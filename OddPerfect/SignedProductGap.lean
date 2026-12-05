import OddPerfect.PrefixProductGap
import OddPerfect.CommonIndexHeight

/-!
# A gap around 2 for the special ratio times a product of t/(t − 1)

Let q be an odd prime, e ≥ 1, and T a finite set of at most k odd numbers at least 3, none
divisible by q. Then σ(q^e)/q^e · ∏_{t ∈ T} t/(t − 1) differs from 2 by at least
1/2^(2^(k + 2)), uniformly in q and e. The condition that q divides no member of T is needed:
q = 7, e = 1, T = {3, 7} gives exactly 2. Fed into the height bound for a common index
prime l ≥ 37 this gives l < 4 k² (2^(k + 2) + k + 4) + 2 when the Euler index has at most
k ≥ 1 prime factors: thresholds 54, 354, 1406, 4610, 13702, 38306 for k = 1, ..., 6. Read the
other way, a common index prime l ≥ 4 k² (2^(k + 2) + k + 4) + 2 forces more than k prime
factors of the Euler index. These are necessary conditions on a hypothetical odd perfect
number whose ordinary exponents share the index prime l; nothing is excluded. Other landed
modules give stronger counts in parts of the range. No published source was checked; novelty
not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private def spg_factor (t : ℕ) : ℚ := (t : ℚ) / ((t : ℚ) - 1)

private def spg_H (x : List ℕ) : ℚ := (x.map spg_factor).prod

private def spg_D (x : List ℕ) : ℕ := (x.map fun t => t - 1).prod

private lemma spg_cons (t : ℕ) (x : List ℕ) :
    spg_H (t :: x) = spg_factor t * spg_H x := rfl

private lemma spg_append (x y : List ℕ) : spg_H (x ++ y) = spg_H x * spg_H y := by
  simp only [spg_H, List.map_append, List.prod_append]

private lemma spg_factor_ge {t : ℕ} (ht : 2 ≤ t) : 1 ≤ spg_factor t := by
  unfold spg_factor
  have ht' : (2 : ℚ) ≤ t := by exact_mod_cast ht
  exact (le_div_iff₀ (by linarith : (0 : ℚ) < (t : ℚ) - 1)).2 (by linarith)

private lemma spg_H_ge {x : List ℕ} (hx : ∀ t ∈ x, 2 ≤ t) : 1 ≤ spg_H x := by
  induction x with
  | nil => exact le_rfl
  | cons t x ih =>
    rw [spg_cons]
    exact one_le_mul_of_one_le_of_one_le (spg_factor_ge (hx t (by simp)))
      (ih fun s hs => hx s (List.mem_cons_of_mem t hs))

private lemma spg_take_all {x : List ℕ} {j : ℕ} (hj : x.length ≤ j) : x.take j = x := by
  induction x generalizing j with
  | nil => simp
  | cons t x ih =>
    cases j with
    | zero => simp at hj
    | succ j => rw [List.take_succ_cons, ih (Nat.le_of_succ_le_succ hj)]

private lemma spg_take_nested (x : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    (x.take j).take i = x.take i := by
  induction i generalizing x j with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases x with
      | nil => simp
      | cons t x =>
        simp only [List.take_succ_cons, ih x (Nat.le_of_succ_le_succ hij)]

private lemma spg_take_split (x : List ℕ) (j t : ℕ) :
    x.take j ++ (x.drop j).take t = x.take (j + t) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    cases x with
    | nil => simp
    | cons s x =>
      rw [Nat.succ_add]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, ih x]

private lemma spg_D_cons (t : ℕ) (x : List ℕ) : spg_D (t :: x) = (t - 1) * spg_D x := rfl

private lemma spg_D_pos {x : List ℕ} (hx : ∀ t ∈ x, 2 ≤ t) : 0 < spg_D x := by
  induction x with
  | nil => exact Nat.one_pos
  | cons t x ih =>
    have ht := hx t (by simp)
    rw [spg_D_cons]
    exact Nat.mul_pos (by omega) (ih fun s hs => hx s (List.mem_cons_of_mem t hs))

private lemma spg_H_div {x : List ℕ} (hx : ∀ t ∈ x, 2 ≤ t) :
    spg_H x = (x.prod : ℚ) / spg_D x := by
  induction x with
  | nil => simp [spg_H, spg_D]
  | cons t x ih =>
    have ht := hx t (by simp)
    simp only [spg_cons, spg_D_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun s hs => hx s (List.mem_cons_of_mem t hs)), spg_factor, div_mul_div_comm,
      Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]

private lemma spg_odd_prod {x : List ℕ} (hx : ∀ t ∈ x, Odd t) : Odd x.prod := by
  induction x with
  | nil => simp
  | cons t x ih =>
    rw [List.prod_cons]
    exact (hx t (by simp)).mul (ih fun s hs => hx s (List.mem_cons_of_mem t hs))

private lemma spg_odd_ne_two {x : List ℕ} (hx : ∀ t ∈ x, 3 ≤ t ∧ Odd t) :
    spg_H x ≠ 2 := by
  have hx' : ∀ t ∈ x, 2 ≤ t := fun t ht => by have := (hx t ht).1; omega
  have hd : (0 : ℚ) < spg_D x := by exact_mod_cast spg_D_pos hx'
  rw [spg_H_div hx']
  intro he
  have h : (x.prod : ℚ) = 2 * (spg_D x : ℚ) := (div_eq_iff hd.ne').1 he
  have hnat : x.prod = 2 * spg_D x := by exact_mod_cast h
  obtain ⟨k, hk⟩ := spg_odd_prod (x := x) (fun t ht => (hx t ht).2)
  omega

private lemma spg_signed_eq {x : List ℕ} {Q : ℕ} (hx : ∀ t ∈ x, 2 ≤ t) (hQ : 2 ≤ Q) :
    spg_H x * (1 - 1 / (Q : ℚ)) =
      ((x.prod * (Q - 1) : ℕ) : ℚ) / ((spg_D x * Q : ℕ) : ℚ) := by
  have hQq : (0 : ℚ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hfrac : 1 - 1 / (Q : ℚ) = ((Q : ℚ) - 1) / Q := by
    rw [sub_div, div_self hQq.ne']
  rw [spg_H_div hx, hfrac, div_mul_div_comm, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]

private lemma spg_signed_ne_two {x : List ℕ} {Q : ℕ} (hx : ∀ t ∈ x, 2 ≤ t) (hQ : 2 ≤ Q)
    (hn : ¬ Q ∣ x.prod) : spg_H x * (1 - 1 / (Q : ℚ)) ≠ 2 := by
  have hd : (0 : ℚ) < ((spg_D x * Q : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (spg_D_pos hx) (show 0 < Q by omega)
  rw [spg_signed_eq hx hQ]
  intro he
  have heq : x.prod * (Q - 1) = 2 * (spg_D x * Q) := by
    exact_mod_cast (div_eq_iff hd.ne').1 he
  have hsum : Q * x.prod = Q * (2 * spg_D x) + x.prod := calc
    Q * x.prod = x.prod * (Q - 1 + 1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ Q), mul_comm]
    _ = Q * (2 * spg_D x) + x.prod := by
      rw [Nat.mul_add, mul_one, heq]
      ac_rfl
  have hsub : Q * x.prod - Q * (2 * spg_D x) = x.prod := by omega
  have hdvd := Nat.dvd_sub (show Q ∣ Q * x.prod from ⟨_, rfl⟩)
    (show Q ∣ Q * (2 * spg_D x) from ⟨_, rfl⟩)
  exact hn (hsub ▸ hdvd)

private lemma spg_recip_mono {i j : ℕ} (h : i ≤ j) :
    1 / (2 : ℚ) ^ j ≤ 1 / (2 : ℚ) ^ i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private lemma spg_above {N D Q : ℕ} (hD : 0 < D) (hQ : 2 ≤ Q) (hN : 2 * D < N)
    (hA : 2 * (D * Q) < N * (Q - 1)) :
    1 / (N : ℚ) ^ 2 ≤
      ((N * (Q - 1) : ℕ) : ℚ) / ((D * Q : ℕ) : ℚ) - 2 := by
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have hq : (0 : ℚ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hn : (1 : ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : (0 : ℚ) < N := lt_of_lt_of_le zero_lt_one hn
  have hdN : 2 * (D : ℚ) < N := by exact_mod_cast hN
  have hE' : 2 * (D : ℚ) + 1 ≤ N := by exact_mod_cast (show 2 * D + 1 ≤ N by omega)
  let U : ℚ := ((N : ℚ) - 2 * D) * Q - N
  have hE : (1 : ℚ) ≤ N - 2 * (D : ℚ) := by linarith only [hE']
  have hA' : 2 * ((D : ℚ) * Q) + 1 ≤ (N : ℚ) * ((Q - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 2 * (D * Q) + 1 ≤ N * (Q - 1) by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one] at hA'
  have hU : 1 ≤ U := by dsimp only [U]; nlinarith only [hA']
  have hquot :
      ((N * (Q - 1) : ℕ) : ℚ) / ((D * Q : ℕ) : ℚ) - 2 = U / ((D : ℚ) * Q) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ Q)]
    apply (eq_div_iff (mul_ne_zero hd.ne' hq.ne')).2
    rw [sub_mul, div_mul_cancel₀ _ (mul_ne_zero hd.ne' hq.ne')]
    dsimp only [U]
    ring
  rw [hquot]
  by_cases hlarge : 2 * N ≤ Q
  · have hl : 2 * (N : ℚ) ≤ Q := by exact_mod_cast hlarge
    have hhalf : (Q : ℚ) / 2 ≤ U := by
      dsimp only [U]
      nlinarith only [hl, mul_le_mul_of_nonneg_right hE hq.le]
    have hsq : 2 * (D : ℚ) ≤ (N : ℚ) ^ 2 := by
      nlinarith only [hdN, mul_le_mul_of_nonneg_left hn hn0.le]
    calc
      1 / (N : ℚ) ^ 2 ≤ 1 / (2 * (D : ℚ)) :=
        one_div_le_one_div_of_le (by positivity) hsq
      _ ≤ U / ((D : ℚ) * Q) := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by
        nlinarith only [mul_le_mul_of_nonneg_right hhalf (show 0 ≤ 2 * (D : ℚ) by positivity)])
  · have hsmall : (Q : ℚ) < 2 * N := by exact_mod_cast (lt_of_not_ge hlarge)
    have hDQ : (D : ℚ) * Q ≤ (N : ℚ) ^ 2 := calc
      _ ≤ (D : ℚ) * (2 * N) := mul_le_mul_of_nonneg_left hsmall.le hd.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hdN.le hn0.le]
    exact (one_div_le_one_div_of_le (mul_pos hd hq) hDQ).trans
      (div_le_div_of_nonneg_right hU (mul_pos hd hq).le)

private lemma spg_tail_gap {y : List ℕ} {a b : ℕ} {Z : ℚ} (ha : 0 < a) (hab : a < b)
    (hy : ∀ t ∈ y, 2 ≤ t) (hs : y.Pairwise (· ≤ ·))
    (hZ : 0 < Z) (hz : Z * ((b : ℚ) / a) = 2)
    (hp : ∀ j ≤ y.length, spg_H (y.take j) ≠ (b : ℚ) / a) :
    2 / ((a : ℚ) + 1) ^ 2 ^ y.length ≤ |2 - Z * spg_H y| := by
  have hne : spg_H y ≠ (b : ℚ) / a := by
    have h := hp y.length le_rfl
    rwa [spg_take_all le_rfl] at h
  rw [← mul_one_div]
  by_cases hlo : spg_H y < (b : ℚ) / a
  · have h := mul_le_mul_of_nonneg_left (prod_div_pred_le_of_lt ha hy hs hlo) hZ.le
    change Z * spg_H y ≤ Z * ((b : ℚ) / a * (1 - 1 / ((a : ℚ) + 1) ^ 2 ^ y.length)) at h
    rw [← mul_assoc, hz] at h
    have hsign := (mul_le_mul_of_nonneg_left hlo.le hZ.le).trans_eq hz
    rw [abs_of_nonneg (sub_nonneg.mpr hsign)]
    linarith only [h]
  · have hhi : (b : ℚ) / a < spg_H y := lt_of_le_of_ne (le_of_not_gt hlo) hne.symm
    have h := mul_lt_mul_of_pos_left
      (lt_prod_div_pred_of_lt ha hab hy hs hhi (fun j hj => hp j hj.le)) hZ
    change Z * ((b : ℚ) / a * (1 + 1 / ((a : ℚ) + 1) ^ 2 ^ y.length)) < Z * spg_H y at h
    rw [← mul_assoc, hz] at h
    have hsign := hz.symm.trans_lt (mul_lt_mul_of_pos_left hhi hZ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsign.le)]
    linarith only [h]

private lemma spg_core {x : List ℕ} {Q : ℕ} (hs : x.Pairwise (· ≤ ·))
    (hx : ∀ t ∈ x, 3 ≤ t ∧ Odd t) (hQ : 2 ≤ Q)
    (hn : ∀ j ≤ x.length, ¬ Q ∣ (x.take j).prod) :
    1 / (2 : ℚ) ^ 2 ^ (x.length + 1) ≤ |2 - spg_H x * (1 - 1 / (Q : ℚ))| := by
  have hx' : ∀ t ∈ x, 2 ≤ t := fun t ht => by have := (hx t ht).1; omega
  have htake (j : ℕ) : ∀ t ∈ x.take j, 3 ≤ t ∧ Odd t :=
    fun t ht => hx t ((List.take_sublist j x).subset ht)
  have hpref (j : ℕ) : ∀ t ∈ x.take j, 2 ≤ t :=
    fun t ht => hx' t ((List.take_sublist j x).subset ht)
  have hne (j : ℕ) (hj : j ≤ x.length) : spg_H (x.take j) * (1 - 1 / (Q : ℚ)) ≠ 2 :=
    spg_signed_ne_two (hpref j) hQ (hn j hj)
  by_cases hlo : spg_H x < 2
  · have hsmall := inv_two_pow_le_abs_two_sub_list_prod hx
    change 1 / (2 : ℚ) ^ (2 ^ x.length - 1) ≤ |2 - spg_H x| at hsmall
    rw [abs_of_nonneg (sub_nonneg.mpr hlo.le)] at hsmall
    have hscale : spg_H x * (1 - 1 / (Q : ℚ)) ≤ spg_H x := calc
      _ ≤ spg_H x * 1 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
          (zero_le_one.trans (spg_H_ge hx'))
      _ = _ := mul_one _
    have hexp : (2 : ℕ) ^ x.length - 1 ≤ 2 ^ (x.length + 1) :=
      (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [abs_of_nonneg (sub_nonneg.mpr (hscale.trans hlo.le))]
    exact (spg_recip_mono hexp).trans (hsmall.trans (sub_le_sub_left hscale 2))
  have hhi : (2 : ℚ) < spg_H x := lt_of_le_of_ne (le_of_not_gt hlo) (spg_odd_ne_two hx).symm
  have hex : ∃ j, (2 : ℚ) < spg_H (x.take j) :=
    ⟨x.length, by rwa [spg_take_all le_rfl]⟩
  let r := Nat.find hex
  have hr : (2 : ℚ) < spg_H (x.take r) := Nat.find_spec hex
  have hrle : r ≤ x.length := by
    apply le_of_not_gt
    intro h
    exact Nat.find_min hex h (by rwa [spg_take_all le_rfl])
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, List.take_zero] at hr
    change (2 : ℚ) < 1 at hr
    norm_num at hr
  have hrpred : r - 1 < r := by omega
  have hprev : spg_H (x.take (r - 1)) < 2 :=
    lt_of_le_of_ne (le_of_not_gt (Nat.find_min hex hrpred)) (spg_odd_ne_two (htake (r - 1)))
  have hlen : (x.take r).length = r := by rw [List.length_take, Nat.min_eq_left hrle]
  have hdrop : (x.take r).dropLast = x.take (r - 1) := by
    rw [List.dropLast_eq_take, hlen, spg_take_nested x (Nat.sub_le r 1)]
  let N := (x.take r).prod
  let D := spg_D (x.take r)
  let y := x.drop r
  let Z := spg_H (x.take r) * (1 - 1 / (Q : ℚ))
  have hN : N < 2 ^ 2 ^ r := by
    have hcross := mul_prod_lt_succ_pow_of_crossing (a := 1) (b := 2) (by decide)
      (hpref r) (hs.sublist (List.take_sublist r x))
      (show spg_H (x.take r).dropLast < (2 : ℚ) / 1 by rwa [hdrop, div_one])
      (show (2 : ℚ) / 1 < spg_H (x.take r) by rwa [div_one])
    simpa only [one_mul, hlen] using hcross
  have hD : 0 < D := spg_D_pos (hpref r)
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have hND : 2 * D < N := by
    rw [spg_H_div (hpref r)] at hr
    exact_mod_cast (lt_div_iff₀ hd).1 hr
  have hN0 : 0 < N := by omega
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN0
  have hDq : (0 : ℚ) < ((D * Q : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos hD (show 0 < Q by omega)
  have hZ : Z = ((N * (Q - 1) : ℕ) : ℚ) / ((D * Q : ℕ) : ℚ) :=
    spg_signed_eq (hpref r) hQ
  have hZne : Z ≠ 2 := hne r hrle
  have hy : ∀ t ∈ y, 2 ≤ t := fun t ht => hx' t ((List.drop_sublist r x).subset ht)
  have hylen : y.length = x.length - r := by simp only [y, List.length_drop]
  have hprod : spg_H x * (1 - 1 / (Q : ℚ)) = Z * spg_H y := calc
    _ = (spg_H (x.take r) * spg_H (x.drop r)) * (1 - 1 / (Q : ℚ)) := by
      rw [← spg_append, List.take_append_drop]
    _ = _ := mul_right_comm _ _ _
  have hsq : N ^ 2 ≤ (2 : ℕ) ^ 2 ^ (r + 1) := calc
    N ^ 2 ≤ (2 ^ 2 ^ r) ^ 2 := Nat.pow_le_pow_left hN.le _
    _ = _ := by rw [← pow_mul, pow_succ (2 : ℕ) r]
  rw [hprod]
  by_cases hgt : 2 < Z
  · have hA : 2 * (D * Q) < N * (Q - 1) := by
      rw [hZ] at hgt
      exact_mod_cast (lt_div_iff₀ hDq).1 hgt
    have hcap : N ^ 2 ≤ (2 : ℕ) ^ 2 ^ (x.length + 1) :=
      hsq.trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hrle 1)))
    have hcapq : (N : ℚ) ^ 2 ≤ (2 : ℚ) ^ 2 ^ (x.length + 1) := by exact_mod_cast hcap
    have hmono := mul_le_mul_of_nonneg_left (spg_H_ge hy) (show 0 ≤ Z by linarith only [hgt])
    rw [mul_one] at hmono
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hgt.le.trans hmono))]
    calc
      _ ≤ 1 / (N : ℚ) ^ 2 := one_div_le_one_div_of_le (pow_pos hNq _) hcapq
      _ ≤ Z - 2 := by rw [hZ]; exact spg_above hD hQ hND hA
      _ ≤ _ := sub_le_sub_right hmono 2
  · have hlt : Z < 2 := lt_of_le_of_ne (le_of_not_gt hgt) hZne
    let a := N * (Q - 1)
    let b := 2 * (D * Q)
    have ha : 0 < a := Nat.mul_pos hN0 (by omega)
    have haq : (0 : ℚ) < a := by exact_mod_cast ha
    have hab : a < b := by
      rw [hZ] at hlt
      exact_mod_cast (div_lt_iff₀ hDq).1 hlt
    have hQlt : Q < N := by
      have hm := Nat.mul_le_mul_right Q (show 2 * D + 1 ≤ N by omega)
      rw [Nat.add_mul, one_mul] at hm
      have he : a + N = N * Q := calc
        _ = N * (Q - 1 + 1) := by
          change N * (Q - 1) + N = N * (Q - 1 + 1)
          rw [Nat.mul_add, mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ Q)]
      have hab' : a < 2 * D * Q := by rw [mul_assoc]; exact hab
      omega
    have haN : a + 1 ≤ N ^ 2 := by
      have ha' := mul_lt_mul_of_pos_left (show Q - 1 < N by omega) hN0
      change N * (Q - 1) + 1 ≤ N ^ 2
      rw [pow_two]
      omega
    have hzpos : 0 < Z := by rw [hZ]; exact div_pos haq hDq
    have hz : Z * ((b : ℚ) / a) = 2 := by
      rw [hZ, div_mul_div_comm]
      apply (div_eq_iff (mul_ne_zero hDq.ne' haq.ne')).2
      have hbq : (b : ℚ) = 2 * ((D * Q : ℕ) : ℚ) := by
        exact_mod_cast (show b = 2 * (D * Q) from rfl)
      change (a : ℚ) * b = 2 * (((D * Q : ℕ) : ℚ) * a)
      rw [hbq]
      ring
    have htail (j : ℕ) (hj : j ≤ y.length) : spg_H (y.take j) ≠ (b : ℚ) / a := by
      intro he
      apply hne (r + j) (by rw [hylen] at hj; omega)
      rw [← spg_take_split, spg_append, mul_right_comm]
      change Z * spg_H (y.take j) = 2
      rw [he, hz]
    have hcap : (a + 1) ^ 2 ^ y.length ≤ (2 : ℕ) ^ 2 ^ (x.length + 1) := calc
      _ ≤ (2 ^ 2 ^ (r + 1)) ^ 2 ^ y.length := Nat.pow_le_pow_left (haN.trans hsq) _
      _ = _ := by
        rw [← pow_mul, ← pow_add, hylen, show r + 1 + (x.length - r) = x.length + 1 by omega]
    have hcapq : ((a : ℚ) + 1) ^ 2 ^ y.length ≤ (2 : ℚ) ^ 2 ^ (x.length + 1) := by
      exact_mod_cast hcap
    have hden : 0 < ((a : ℚ) + 1) ^ 2 ^ y.length := by positivity
    calc
      _ ≤ 1 / ((a : ℚ) + 1) ^ 2 ^ y.length := one_div_le_one_div_of_le hden hcapq
      _ ≤ 2 / ((a : ℚ) + 1) ^ 2 ^ y.length := div_le_div_of_nonneg_right (by norm_num) hden.le
      _ ≤ _ := spg_tail_gap ha hab hy (hs.sublist (List.drop_sublist r x)) hzpos hz htail

private lemma spg_prime_not_dvd_prod {q : ℕ} (hq : q.Prime) {x : List ℕ}
    (hx : ∀ t ∈ x, ¬ q ∣ t) : ¬ q ∣ x.prod := by
  induction x with
  | nil =>
    intro hd
    exact hq.one_lt.ne' (Nat.dvd_one.mp hd)
  | cons t x ih =>
    rw [List.prod_cons]
    intro hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with ht | ht
    · exact hx t (by simp) ht
    · exact ih (fun u hu => hx u (List.mem_cons_of_mem t hu)) ht

private lemma spg_sq_not_dvd_prod {q : ℕ} (hq : q.Prime) {x : List ℕ} (hn : x.Nodup)
    (hx : ∀ t ∈ x, t ≠ q → ¬ q ∣ t) : ¬ q ^ 2 ∣ x.prod := by
  induction x with
  | nil =>
    intro hd
    have hq1 : q ∣ 1 := (show q ∣ q ^ 2 from ⟨q, by rw [pow_two]⟩).trans hd
    exact hq.one_lt.ne' (Nat.dvd_one.mp hq1)
  | cons t x ih =>
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hn
    have hrest : ∀ u ∈ x, u ≠ q → ¬ q ∣ u := fun u hu => hx u (List.mem_cons_of_mem t hu)
    rw [List.prod_cons]
    intro hd
    by_cases ht : t = q
    · subst t
      have hno := spg_prime_not_dvd_prod hq (x := x)
        (fun u hu => hrest u hu (by rintro rfl; exact hnot hu))
      obtain ⟨w, hw⟩ := hd
      apply hno
      refine ⟨w, mul_left_cancel₀ hq.ne_zero ?_⟩
      calc
        q * x.prod = q ^ 2 * w := hw
        _ = q * (q * w) := by rw [pow_two, mul_assoc]
    · have hcop := (hq.coprime_iff_not_dvd.mpr (hx t (by simp) ht)).pow_left 2
      exact ih hnodup hrest (hcop.dvd_of_dvd_mul_left hd)

private lemma spg_sigma_eq {q a : ℕ} (hq : q.Prime) :
    ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) =
      spg_factor q * (1 - 1 / ((q ^ (a + 1) : ℕ) : ℚ)) := by
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (q : ℚ) ≠ 0 := by linarith
  have hp : 1 ≤ q ^ (a + 1) := Nat.one_le_pow _ _ hq.pos
  have hgeom :
      ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) = (q : ℚ) / ((q - 1 : ℕ) : ℚ) *
        (((q ^ (a + 1) - 1 : ℕ) : ℚ) / ((q ^ (a + 1) : ℕ) : ℚ)) := by
    rw [sigma_one_apply_prime_pow hq, Nat.cast_sub hq.one_le, Nat.cast_sub hp]
    push_cast
    rw [← geom_sum_mul (q : ℚ) (a + 1)]
    field_simp
    ring
  have hpow : ((q ^ (a + 1) : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ h0
  rw [hgeom, spg_factor, Nat.cast_sub hq.one_le, Nat.cast_sub hp, Nat.cast_one,
    sub_div, div_self hpow]

/-- The special ratio times the product of ratios for at most k odd integers at least 3,
none divisible by the special prime, differs from 2 by at least one over 2 raised to
the power 2^(k + 2). No published source was checked; novelty not verified. -/
theorem inv_two_pow_le_abs_two_sub_special_mul_prod {q e k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (he : 1 ≤ e) (T : Finset ℕ) (hT : ∀ t ∈ T, 3 ≤ t ∧ Odd t ∧ ¬ q ∣ t) (hk : T.card ≤ k) :
    1 / (2 : ℚ) ^ 2 ^ (k + 2) ≤
      |2 - ((σ 1 (q ^ e) : ℕ) : ℚ) / ((q ^ e : ℕ) : ℚ) *
        ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))| := by
  have hqT : q ∉ T := fun ht => (hT q ht).2.2 (dvd_refl q)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  let x := (insert q T).toList.mergeSort (fun s t : ℕ => decide (s ≤ t))
  have hperm : x.Perm (insert q T).toList :=
    List.mergeSort_perm (insert q T).toList (fun s t : ℕ => decide (s ≤ t))
  have hsort : x.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun s t : ℕ => decide (s ≤ t))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (insert q T).toList).imp
      (fun h => by simpa using h)
  have hnodup : x.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem (t : ℕ) (ht : t ∈ x) : t = q ∨ t ∈ T :=
    Finset.mem_insert.mp (Finset.mem_toList.mp (hperm.mem_iff.mp ht))
  have hx (t : ℕ) (ht : t ∈ x) : 3 ≤ t ∧ Odd t := by
    rcases hmem t ht with rfl | htT
    · exact ⟨hq3, hq.odd_of_ne_two hq2⟩
    · exact ⟨(hT t htT).1, (hT t htT).2.1⟩
  have hlen : x.length = T.card + 1 := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_insert_of_notMem hqT]
  have hprod : spg_H x = spg_factor q * ∏ t ∈ T, spg_factor t := calc
    _ = spg_H (insert q T).toList := (hperm.map spg_factor).prod_eq
    _ = _ := by rw [spg_H, Finset.prod_map_toList, Finset.prod_insert hqT]
  let Q := q ^ (e + 1)
  have hQ : 2 ≤ Q := calc
    2 ≤ q := hq.two_le
    _ = q ^ 1 := (pow_one q).symm
    _ ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
  have hqQ : q ^ 2 ∣ Q := by
    refine ⟨q ^ (e + 1 - 2), ?_⟩
    change q ^ (e + 1) = q ^ 2 * q ^ (e + 1 - 2)
    rw [← pow_add, show 2 + (e + 1 - 2) = e + 1 by omega]
  have hprefix (j : ℕ) : ¬ Q ∣ (x.take j).prod := by
    intro hd
    exact spg_sq_not_dvd_prod hq (hnodup.sublist (List.take_sublist j x))
      (fun t ht htq => (hT t ((hmem t ((List.take_sublist j x).subset ht)).resolve_left htq)).2.2)
      (hqQ.trans hd)
  have heq : spg_H x * (1 - 1 / (Q : ℚ)) =
      ((σ 1 (q ^ e) : ℕ) : ℚ) / ((q ^ e : ℕ) : ℚ) *
        ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) := by
    rw [hprod, spg_sigma_eq hq]
    exact mul_right_comm _ _ _
  have hcore := spg_core hsort hx hQ (fun j _ => hprefix j)
  rw [hlen, show T.card + 1 + 1 = T.card + 2 by omega] at hcore
  rw [← heq]
  have hexp : (2 : ℕ) ^ (T.card + 2) ≤ 2 ^ (k + 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hk 2)
  exact (spg_recip_mono hexp).trans hcore

private lemma spg_three_le_of_mem {N p : ℕ} (h : OddPerfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra hlt
  have he : p = 2 := by omega
  exact h.not_two_dvd (he ▸ Nat.dvd_of_mem_primeFactors hp)

private lemma spg_special_facts {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 ∧ a % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := special_mod_four h hq (hqa ▸ ha)
  rwa [hqa] at h4

private lemma spg_height_two_le (k : ℕ) : 2 ≤ 2 ^ (k + 2) + k + 4 := by
  rw [Nat.add_comm (2 ^ (k + 2) + k) 4]
  exact (show 2 ≤ 4 by decide).trans (Nat.le_add_right _ _)

private lemma spg_height (k : ℕ) :
    8 * (k : ℚ) < (1 / (2 : ℚ) ^ 2 ^ (k + 2)) * (3 ^ (2 ^ (k + 2) + k + 4) - 1) := by
  let g : ℕ := 2 ^ (k + 2) + k + 4
  let X : ℕ := 2 ^ 2 ^ (k + 2)
  have hg : g ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (spg_height_two_le k))
  have hX : 0 < X := by dsimp only [X]; positivity
  have hk2 : k < (2 : ℕ) ^ k := Nat.lt_two_pow_self
  have hpow : (2 : ℕ) ^ g = X * (16 * 2 ^ k) := calc
    _ = X * 2 ^ (k + 4) := by
      change 2 ^ (2 ^ (k + 2) + k + 4) = 2 ^ 2 ^ (k + 2) * 2 ^ (k + 4)
      rw [Nat.add_assoc, pow_add]
    _ = _ := by
      rw [show k + 4 = 4 + k by omega, pow_add, show (2 : ℕ) ^ 4 = 16 by decide]
  have h23 : (2 : ℕ) ^ g < 3 ^ g := Nat.pow_lt_pow_left (by decide) hg
  have hnat : 8 * k * (2 : ℕ) ^ 2 ^ (k + 2) < 3 ^ g - 1 := calc
    8 * k * X < (8 * k + 1) * X := mul_lt_mul_of_pos_right (by omega) hX
    _ ≤ 2 ^ g := by
      rw [hpow, mul_comm X (16 * 2 ^ k)]
      exact Nat.mul_le_mul_right X (by omega)
    _ ≤ 3 ^ g - 1 := by omega
  have h1 : 1 ≤ (3 : ℕ) ^ g := Nat.one_le_pow _ _ (by norm_num)
  have hcast : 8 * (k : ℚ) * (2 : ℚ) ^ 2 ^ (k + 2) < ((3 ^ g - 1 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast [Nat.cast_sub h1] at hcast
  rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
  exact hcast

/-- A common index prime at least 37 is strictly below the stated height bound if the Euler
index has at most k prime factors and k is positive.
No published source was checked; novelty not verified. -/
theorem index_lt_of_common_index_eulerIndex_two_pow {N q a m l k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl37 : 37 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ k) (hk1 : 1 ≤ k) :
    l < 4 * k ^ 2 * (2 ^ (k + 2) + k + 4) + 2 := by
  obtain ⟨hq4, ha4⟩ := spg_special_facts h hq hN hqm
  refine index_lt_of_common_index_of_gap (g := 2 ^ (k + 2) + k + 4)
    (δ := 1 / (2 : ℚ) ^ 2 ^ (k + 2)) h hq hN hqm hl hl37 hdiv hk hk1 (spg_height_two_le k) ?_
    (spg_height k)
  intro T hT hTk
  refine inv_two_pow_le_abs_two_sub_special_mul_prod hq (by omega) (by omega) T ?_ hTk
  intro t ht
  obtain ⟨htq, htN⟩ := Finset.mem_erase.mp (hT ht)
  have ht3 := spg_three_le_of_mem h htN
  have htp := Nat.prime_of_mem_primeFactors htN
  exact ⟨ht3, htp.odd_of_ne_two (by omega),
    fun hd => htq ((Nat.prime_dvd_prime_iff_eq hq htp).mp hd).symm⟩

/-- A common index prime at least 37 that reaches the stated threshold forces the Euler
index to have strictly more than k prime factors when k is positive.
No published source was checked; novelty not verified. -/
theorem lt_card_primeFactors_eulerIndex_of_common_index {N q a m l k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl37 : 37 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) (hk1 : 1 ≤ k)
    (hlk : 4 * k ^ 2 * (2 ^ (k + 2) + k + 4) + 2 ≤ l) :
    k < (eulerIndex q a m).primeFactors.card := by
  by_contra hn
  have hk : (eulerIndex q a m).primeFactors.card ≤ k := le_of_not_gt hn
  have hlt := index_lt_of_common_index_eulerIndex_two_pow h hq hN hqm hl hl37 hdiv hk hk1
  omega

end OddPerfect

#print axioms OddPerfect.inv_two_pow_le_abs_two_sub_special_mul_prod
#print axioms OddPerfect.index_lt_of_common_index_eulerIndex_two_pow
#print axioms OddPerfect.lt_card_primeFactors_eulerIndex_of_common_index
