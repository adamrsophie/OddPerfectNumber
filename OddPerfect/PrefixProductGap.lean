import OddPerfect.EulerProductGap

/-!
# Products of t/(t − 1): prefix comparison and a sharp gap around 2

For a list x of integers at least 2 write H(x) for the product of t/(t − 1) over x.
Comparison: if y is sorted and every prefix product of x is at most the prefix product of y
of the same length, then H(y) ≤ H(x). Crossing: if x is sorted and H crosses a rational b/a
strictly at the last entry of x, then a ∏ x < (a + 1)^(2^k), k the length. Consequences for a
sorted x and a target b/a: if H(x) < b/a then H(x) ≤ (b/a) (1 − (a + 1)^(−2^k)); if
H(x) > b/a and no proper prefix hits b/a exactly then H(x) > (b/a) (1 + (a + 1)^(−2^k)).
At the target 2, for k odd integers at least 3 (repetition allowed):
|2 − H(x)| ≥ 2^(1 − 2^k). The Fermat numbers 3, 5, 17, 257, ... give equality from below
for every k. The condition on prefixes cannot be dropped: H(3, p) tends to 3/2 from above.
These are statements about finite products of rationals; no odd perfect number enters.
No published source was checked; novelty not verified.
-/

namespace OddPerfect

private def ppg_factor (t : ℕ) : ℚ := (t : ℚ) / ((t : ℚ) - 1)

private def ppg_H (l : List ℕ) : ℚ := (l.map ppg_factor).prod

private def ppg_D (l : List ℕ) : ℕ := (l.map fun t => t - 1).prod

private lemma ppg_cons (t : ℕ) (l : List ℕ) :
    ppg_H (t :: l) = ppg_factor t * ppg_H l := rfl

private lemma ppg_append (l r : List ℕ) : ppg_H (l ++ r) = ppg_H l * ppg_H r := by
  simp only [ppg_H, List.map_append, List.prod_append]

private lemma ppg_factor_ge {t : ℕ} (ht : 2 ≤ t) : 1 ≤ ppg_factor t := by
  unfold ppg_factor
  have ht' : (2 : ℚ) ≤ t := by exact_mod_cast ht
  exact (le_div_iff₀ (by linarith : (0 : ℚ) < (t : ℚ) - 1)).2 (by linarith)

private lemma ppg_H_ge {l : List ℕ} (hl : ∀ t ∈ l, 2 ≤ t) : 1 ≤ ppg_H l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    rw [ppg_cons]
    exact one_le_mul_of_one_le_of_one_le (ppg_factor_ge (hl t (by simp)))
      (ih fun s hs => hl s (List.mem_cons_of_mem t hs))

private lemma ppg_bern {u : ℚ} (hu : 0 ≤ u) (n : ℕ) :
    1 + (n : ℚ) * (u - 1) ≤ u ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have hn : (0 : ℚ) ≤ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right ih hu, mul_nonneg hn (sq_nonneg (u - 1))]

private lemma ppg_local {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (t : ℚ) / s ≤ (ppg_factor s / ppg_factor t) ^ (t - 1) := by
  have hs' : (2 : ℚ) ≤ s := by exact_mod_cast hs
  have ht' : (2 : ℚ) ≤ t := by exact_mod_cast ht
  have hs0 : (s : ℚ) - 1 ≠ 0 := by linarith
  have ht0 : (t : ℚ) - 1 ≠ 0 := by linarith
  have hs1 : (s : ℚ) ≠ 0 := by linarith
  have ht1 : (t : ℚ) ≠ 0 := by linarith
  have hratio : ppg_factor s / ppg_factor t - 1 =
      ((t : ℚ) - s) / (((s : ℚ) - 1) * t) := by
    unfold ppg_factor
    field_simp [hs0, ht0, ht1]; ring
  have hu : 0 ≤ ppg_factor s / ppg_factor t :=
    div_nonneg (le_trans zero_le_one (ppg_factor_ge hs))
      (le_trans zero_le_one (ppg_factor_ge ht))
  have he : ((t - 1 : ℕ) : ℚ) = (t : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  refine le_trans ?_ (ppg_bern hu (t - 1))
  rw [he, hratio]
  have hdiff : 1 + ((t : ℚ) - 1) * (((t : ℚ) - s) / (((s : ℚ) - 1) * t)) -
      (t : ℚ) / s = ((t : ℚ) - s) ^ 2 / (((s : ℚ) - 1) * t * s) := by
    field_simp [hs0, ht1, hs1]; ring
  have hden : (0 : ℚ) ≤ ((s : ℚ) - 1) * t * s := by
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith [div_nonneg (sq_nonneg ((t : ℚ) - s)) hden]

private lemma ppg_weight {p u : ℚ} {d e : ℕ} (hp : 1 ≤ p) (hu : 0 ≤ u)
    (hde : d ≤ e) (he : 1 ≤ p * u ^ e) : 1 ≤ p * u ^ d := by
  by_cases h : 1 ≤ u
  · exact one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ h)
  · have hpow : u ^ (e - d) ≤ 1 := pow_le_one₀ hu (le_of_not_ge h)
    calc
      1 ≤ p * u ^ e := he
      _ = (p * u ^ d) * u ^ (e - d) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hde]
      _ ≤ p * u ^ d := mul_le_of_le_one_right (mul_nonneg (by linarith) (pow_nonneg hu _)) hpow

private lemma ppg_compare {x y : List ℕ} (hlen : x.length = y.length)
    (hx : ∀ t ∈ x, 2 ≤ t) (hy : ∀ t ∈ y, 2 ≤ t) (hs : y.Pairwise (· ≤ ·))
    (p : ℚ) (hpre : ∀ j ≤ y.length, ((x.take j).prod : ℚ) ≤ p * ((y.take j).prod : ℚ))
    (d : ℕ) (hd : ∀ t ∈ y, d ≤ t - 1) :
    1 ≤ p * (ppg_H x / ppg_H y) ^ d := by
  induction y generalizing x p d with
  | nil =>
    cases x with
    | nil =>
      have hp : 1 ≤ p := by simpa using hpre 0 (Nat.zero_le _)
      simpa [ppg_H] using hp
    | cons s x => simp at hlen
  | cons t y ih =>
    cases x with
    | nil => simp at hlen
    | cons s x =>
      have hp : 1 ≤ p := by simpa using hpre 0 (Nat.zero_le _)
      have hs' : 2 ≤ s := hx s (by simp)
      have ht : 2 ≤ t := hy t (by simp)
      have hx' : ∀ v ∈ x, 2 ≤ v := fun v hv => hx v (List.mem_cons_of_mem s hv)
      have hy' : ∀ v ∈ y, 2 ≤ v := fun v hv => hy v (List.mem_cons_of_mem t hv)
      have hs0 : (0 : ℚ) < s := by exact_mod_cast (by omega : 0 < s)
      have hst : 0 ≤ (t : ℚ) / s := by positivity
      have hp0 : 0 ≤ p := by linarith
      have hpre' : ∀ j ≤ y.length,
          ((x.take j).prod : ℚ) ≤ (p * ((t : ℚ) / s)) * ((y.take j).prod : ℚ) := by
        intro j hj
        have h := hpre (j + 1) (Nat.succ_le_succ hj)
        simp only [List.take_succ_cons, List.prod_cons, Nat.cast_mul] at h
        calc
          ((x.take j).prod : ℚ) ≤ (p * (t * ((y.take j).prod : ℚ))) / s :=
            (le_div_iff₀ hs0).2 (by rwa [mul_comm _ (s : ℚ)])
          _ = _ := by simp only [div_eq_mul_inv]; ring
      have htail := ih (x := x) (p := p * ((t : ℚ) / s)) (d := t - 1)
        (Nat.succ.inj hlen) hx' hy' (List.pairwise_cons.1 hs).2 hpre'
        (fun v hv => Nat.sub_le_sub_right ((List.pairwise_cons.1 hs).1 v hv) 1)
      have hu : 0 ≤ ppg_H x / ppg_H y :=
        div_nonneg (le_trans zero_le_one (ppg_H_ge hx')) (le_trans zero_le_one (ppg_H_ge hy'))
      apply ppg_weight hp
      · exact div_nonneg (le_trans zero_le_one (ppg_H_ge hx))
          (le_trans zero_le_one (ppg_H_ge hy))
      · exact hd t (by simp)
      · rw [ppg_cons, ppg_cons, ← div_mul_div_comm, mul_pow, ← mul_assoc]
        exact le_trans htail
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ppg_local hs' ht) hp0)
            (pow_nonneg hu _))

/-- A sorted list has at most the product of the ratios of another list of equal length
if each of its prefix products is at least the corresponding prefix product of the other list.
All entries are at least 2. No published source was checked; novelty not verified. -/
theorem prod_div_pred_le_of_take_prod_le {x y : List ℕ} (hlen : x.length = y.length)
    (hx : ∀ t ∈ x, 2 ≤ t) (hy : ∀ t ∈ y, 2 ≤ t) (hsort : y.Pairwise (· ≤ ·))
    (hpre : ∀ j ≤ y.length, (x.take j).prod ≤ (y.take j).prod) :
    (y.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod ≤
      (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod := by
  change ppg_H y ≤ ppg_H x
  have h := ppg_compare hlen hx hy hsort 1
    (fun j hj => by rw [one_mul]; exact_mod_cast hpre j hj) 1
    (fun t ht => by have := hy t ht; omega)
  have hy0 : 0 < ppg_H y := lt_of_lt_of_le zero_lt_one (ppg_H_ge hy)
  have h' : 1 ≤ ppg_H x / ppg_H y := by simpa only [one_mul, pow_one] using h
  simpa only [one_mul] using (le_div_iff₀ hy0).1 h'

private lemma ppg_take_all {l : List ℕ} {j : ℕ} (hj : l.length ≤ j) : l.take j = l := by
  induction l generalizing j with
  | nil => simp
  | cons t l ih =>
    cases j with
    | zero => simp at hj
    | succ j => rw [List.take_succ_cons, ih (Nat.le_of_succ_le_succ hj)]

private lemma ppg_take_nested (l : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    (l.take j).take i = l.take i := by
  induction i generalizing l j with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp
      | cons t l =>
        simp only [List.take_succ_cons, ih l (Nat.le_of_succ_le_succ hij)]

private lemma ppg_take_append (l r : List ℕ) {j : ℕ} (hj : j ≤ l.length) :
    (l ++ r).take j = l.take j := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    cases l with
    | nil => simp at hj
    | cons t l =>
      simp only [List.cons_append, List.take_succ_cons, ih l (Nat.le_of_succ_le_succ hj)]

private lemma ppg_take_split (l : List ℕ) (j t : ℕ) :
    l.take j ++ (l.drop j).take t = l.take (j + t) := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    cases l with
    | nil => simp
    | cons s l =>
      rw [Nat.succ_add]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, ih l]

private lemma ppg_take_ge {l : List ℕ} (hl : ∀ t ∈ l, 2 ≤ t) (j : ℕ) :
    ppg_H (l.take j) ≤ ppg_H l := by
  have h1 := ppg_H_ge (fun t ht => hl t ((List.take_sublist j l).subset ht))
  have h2 := ppg_H_ge (fun t ht => hl t ((List.drop_sublist j l).subset ht))
  calc
    ppg_H (l.take j) = ppg_H (l.take j) * 1 := (mul_one _).symm
    _ ≤ ppg_H (l.take j) * ppg_H (l.drop j) :=
      mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one h1)
    _ = ppg_H l := by rw [← ppg_append, List.take_append_drop]

private lemma ppg_D_cons (t : ℕ) (l : List ℕ) : ppg_D (t :: l) = (t - 1) * ppg_D l := rfl

private lemma ppg_D_pos {l : List ℕ} (hl : ∀ t ∈ l, 2 ≤ t) : 0 < ppg_D l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons t l ih =>
    have ht := hl t (by simp)
    rw [ppg_D_cons]
    exact Nat.mul_pos (by omega) (ih fun s hs => hl s (List.mem_cons_of_mem t hs))

private lemma ppg_N_pos {l : List ℕ} (hl : ∀ t ∈ l, 2 ≤ t) : 0 < l.prod := by
  induction l with
  | nil => exact Nat.one_pos
  | cons t l ih =>
    have ht := hl t (by simp)
    rw [List.prod_cons]
    exact Nat.mul_pos (by omega) (ih fun s hs => hl s (List.mem_cons_of_mem t hs))

private lemma ppg_cancel_le {c s t : ℚ} (hc : 0 < c) (h : c * s ≤ c * t) : s ≤ t :=
  le_of_not_gt fun hlt => (not_lt_of_ge h) (mul_lt_mul_of_pos_left hlt hc)

private lemma ppg_H_div {l : List ℕ} (hl : ∀ t ∈ l, 2 ≤ t) :
    ppg_H l = (l.prod : ℚ) / ppg_D l := by
  induction l with
  | nil => simp [ppg_H, ppg_D]
  | cons t l ih =>
    have ht := hl t (by simp)
    simp only [ppg_cons, ppg_D_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun s hs => hl s (List.mem_cons_of_mem t hs)), ppg_factor, div_mul_div_comm,
      Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]

private def ppg_P (a j : ℕ) : ℕ := (a + 1) ^ 2 ^ j

private def ppg_F (a j : ℕ) : ℚ := 1 - 1 / (ppg_P a j : ℚ)

private def ppg_tail (a : ℕ) (j : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => (ppg_P a j + 1) :: ppg_tail a (j + 1) n

private lemma ppg_P_ge {a : ℕ} (ha : 0 < a) (j : ℕ) : 2 ≤ ppg_P a j := by
  have hj : 0 < (2 : ℕ) ^ j := by positivity
  exact le_trans (by omega : 2 ≤ a + 1) (Nat.le_self_pow (by omega) (a + 1))

private lemma ppg_P_cast_ge {a : ℕ} (ha : 0 < a) (j : ℕ) : (2 : ℚ) ≤ ppg_P a j := by
  exact_mod_cast ppg_P_ge ha j

private lemma ppg_P_succ (a j : ℕ) : ppg_P a (j + 1) = ppg_P a j ^ 2 := by
  unfold ppg_P
  rw [pow_succ (2 : ℕ) j, pow_mul]

private lemma ppg_P_add (a j n : ℕ) : ppg_P a (j + n) = ppg_P a j ^ 2 ^ n := by
  unfold ppg_P
  rw [pow_add (2 : ℕ), pow_mul]

private lemma ppg_P_zero (a : ℕ) : ppg_P a 0 = a + 1 := by
  simp [ppg_P]

private lemma ppg_tail_length (a j n : ℕ) : (ppg_tail a j n).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [ppg_tail, List.length_cons, ih (j + 1)]

private lemma ppg_tail_ge (a j n : ℕ) (ha : 0 < a) :
    ∀ t ∈ ppg_tail a j n, 2 ≤ t := by
  induction n generalizing j with
  | zero => simp [ppg_tail]
  | succ n ih =>
    intro t ht
    change t ∈ (ppg_P a j + 1) :: ppg_tail a (j + 1) n at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · have := ppg_P_ge ha j
      omega
    · exact ih (j + 1) t ht

private lemma ppg_tail_take (a j : ℕ) {t n : ℕ} (ht : t ≤ n) :
    (ppg_tail a j n).take t = ppg_tail a j t := by
  induction t generalizing j n with
  | zero => rfl
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [ppg_tail, List.take_succ_cons, ih (j + 1) (Nat.le_of_succ_le_succ ht)]

private lemma ppg_tail_prod (a j n : ℕ) :
    ((ppg_P a j : ℚ) - 1) * ((ppg_tail a j n).prod : ℚ) = (ppg_P a (j + n) : ℚ) - 1 := by
  induction n generalizing j with
  | zero => simp [ppg_tail]
  | succ n ih =>
    have hstep : ((ppg_P a j : ℚ) - 1) * ((ppg_P a j : ℚ) + 1) =
        (ppg_P a (j + 1) : ℚ) - 1 := by
      rw [ppg_P_succ, Nat.cast_pow]
      ring
    rw [show j + (n + 1) = j + 1 + n by omega]
    simp only [ppg_tail, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, hstep, ih (j + 1)]

private lemma ppg_F_step {a : ℕ} (ha : 0 < a) (j : ℕ) :
    ppg_F a j * ppg_factor (ppg_P a j + 1) = ppg_F a (j + 1) := by
  have h : (ppg_P a j : ℚ) ≠ 0 := by linarith [ppg_P_cast_ge ha j]
  unfold ppg_F ppg_factor
  rw [ppg_P_succ, Nat.cast_pow, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  field_simp [h]; ring

private lemma ppg_F_cancel {a : ℕ} (ha : 0 < a) (j : ℕ) :
    ppg_F a j * ppg_factor (ppg_P a j) = 1 := by
  have h : (ppg_P a j : ℚ) ≠ 0 := by linarith [ppg_P_cast_ge ha j]
  have h' : (ppg_P a j : ℚ) - 1 ≠ 0 := by linarith [ppg_P_cast_ge ha j]
  have hF : ppg_F a j = ((ppg_P a j : ℚ) - 1) / ppg_P a j := by
    rw [ppg_F, sub_div, div_self h]
  rw [hF, ppg_factor, div_mul_div_comm, mul_comm ((ppg_P a j : ℚ) - 1)]
  exact div_self (mul_ne_zero h h')

private lemma ppg_tail_H {a : ℕ} (ha : 0 < a) (j n : ℕ) :
    ppg_F a j * ppg_H (ppg_tail a j n) = ppg_F a (j + n) := by
  induction n generalizing j with
  | zero => simp [ppg_tail, ppg_H]
  | succ n ih =>
    rw [show j + (n + 1) = j + 1 + n by omega]
    simp only [ppg_tail, ppg_cons]
    rw [← mul_assoc, ppg_F_step ha, ih (j + 1)]

private lemma ppg_cross_ref {a : ℕ} (ha : 0 < a) (n : ℕ) :
    ppg_H (ppg_tail a 0 n ++ [ppg_P a n]) = ((a : ℚ) + 1) / a := by
  have hp : (0 : ℚ) < a := by exact_mod_cast ha
  have h : ppg_F a 0 * ppg_H (ppg_tail a 0 n ++ [ppg_P a n]) = 1 := by
    rw [ppg_append, ← mul_assoc, ppg_tail_H ha, Nat.zero_add,
      ppg_cons, show ppg_H [] = 1 from rfl, mul_one, ppg_F_cancel ha]
  have h0 : ppg_F a 0 = (a : ℚ) / ((a : ℚ) + 1) := by
    unfold ppg_F
    rw [ppg_P_zero, Nat.cast_add, Nat.cast_one]
    have hne : (a : ℚ) + 1 ≠ 0 := by positivity
    apply (eq_div_iff hne).2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hne, add_sub_cancel_right]
  rw [h0] at h
  have h1 : (a : ℚ) * ppg_H (ppg_tail a 0 n ++ [ppg_P a n]) = (a : ℚ) + 1 := by
    rw [div_mul_eq_mul_div] at h
    simpa only [one_mul] using (div_eq_iff (by positivity : (a : ℚ) + 1 ≠ 0)).1 h
  exact (eq_div_iff hp.ne').2 (by rwa [mul_comm])

/-- If a sorted list first crosses a rational target strictly at its last entry, its
ordinary product times the target denominator is less than the denominator plus one raised
to two to the list length. No published source was checked; novelty not verified. -/
theorem mul_prod_lt_succ_pow_of_crossing {x : List ℕ} {a b : ℕ} (ha : 0 < a)
    (hx : ∀ t ∈ x, 2 ≤ t) (hsort : x.Pairwise (· ≤ ·))
    (hlo : (x.dropLast.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod < (b : ℚ) / a)
    (hhi : (b : ℚ) / a < (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod) :
    a * x.prod < (a + 1) ^ 2 ^ x.length := by
  change ppg_H x.dropLast < (b : ℚ) / a at hlo
  change (b : ℚ) / a < ppg_H x at hhi
  change a * x.prod < ppg_P a x.length
  suffices h : ∀ k : ℕ, ∀ (l : List ℕ) (u v : ℕ), l.length = k →
      0 < u → (∀ t ∈ l, 2 ≤ t) → l.Pairwise (· ≤ ·) →
      ppg_H l.dropLast < (v : ℚ) / u → (v : ℚ) / u < ppg_H l →
      u * l.prod < ppg_P u k by
    exact h x.length x a b rfl ha hx hsort hlo hhi
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro l u v hk hu hl hs hlow hhigh
    have hk0 : 0 < k := by
      cases l with
      | nil => exact (lt_asymm hlow hhigh).elim
      | cons t l => rw [← hk]; exact Nat.succ_pos _
    have huq : (0 : ℚ) < u := by exact_mod_cast hu
    have huv : (u : ℚ) < v := by
      have hlo1 : 1 ≤ ppg_H l.dropLast := by
        rw [List.dropLast_eq_take]
        exact ppg_H_ge (fun t ht => hl t ((List.take_sublist (l.length - 1) l).subset ht))
      have h := (lt_div_iff₀ huq).1 (lt_of_le_of_lt hlo1 hlow)
      simpa only [one_mul] using h
    by_cases hgood : ∃ j, 0 < j ∧ j < k ∧ u * (l.take j).prod + 1 ≤ ppg_P u j
    · obtain ⟨j, hj0, hjk, hj⟩ := hgood
      let p := l.take j
      let s := l.drop j
      have hp : ∀ t ∈ p, 2 ≤ t := fun t ht => hl t ((List.take_sublist j l).subset ht)
      have hps : p ++ s = l := by
        change l.take j ++ l.drop j = l
        rw [List.take_append_drop]
      have hslen : s.length = k - j := by simp only [s, List.length_drop, hk]
      have hple : ppg_H p * ppg_H s.dropLast = ppg_H l.dropLast := by
        rw [← ppg_append, List.dropLast_eq_take, List.dropLast_eq_take]
        change ppg_H (l.take j ++ (l.drop j).take (s.length - 1)) =
          ppg_H (l.take (l.length - 1))
        rw [ppg_take_split, hslen, show j + (k - j - 1) = l.length - 1 by omega]
      have hpeq : ppg_H p * ppg_H s = ppg_H l := by rw [← ppg_append, hps]
      have hp0 : 0 < ppg_H p := lt_of_lt_of_le zero_lt_one (ppg_H_ge hp)
      have htarget : ((v * ppg_D p : ℕ) : ℚ) / ((u * p.prod : ℕ) : ℚ) =
          ((v : ℚ) / u) / ppg_H p := by
        rw [ppg_H_div hp, Nat.cast_mul, Nat.cast_mul, div_div_eq_mul_div,
          div_mul_eq_mul_div, div_div]
      have hsub := ih (k - j) (by omega) s (u * p.prod) (v * ppg_D p) hslen
        (Nat.mul_pos hu (ppg_N_pos hp))
        (fun t ht => hl t ((List.drop_sublist j l).subset ht))
        (hs.sublist (List.drop_sublist j l))
        (by rw [htarget]; exact (lt_div_iff₀ hp0).2 (by rwa [mul_comm, hple]))
        (by rw [htarget]; exact (div_lt_iff₀ hp0).2 (by rwa [mul_comm, hpeq]))
      calc
        u * l.prod = (u * p.prod) * s.prod := by rw [← hps, List.prod_append, mul_assoc]
        _ < ppg_P (u * p.prod) (k - j) := hsub
        _ ≤ ppg_P u j ^ 2 ^ (k - j) :=
          pow_le_pow_left₀ (Nat.zero_le _) hj _
        _ = ppg_P u k := by rw [← ppg_P_add, Nat.add_sub_of_le hjk.le]
    · apply lt_of_not_ge
      intro hlarge
      let n := k - 1
      have hn : n + 1 = k := by omega
      let f := ppg_tail u 0 n ++ [ppg_P u n]
      have hflen : f.length = k := by
        change (ppg_tail u 0 n ++ [ppg_P u n]).length = k
        rw [List.length_append, ppg_tail_length]
        exact hn
      have hf : ∀ t ∈ f, 2 ≤ t := by
        intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact ppg_tail_ge u 0 n hu t ht
        · have he : t = ppg_P u n := by simpa using ht
          rw [he]
          exact ppg_P_ge hu n
      have hstart : (ppg_P u 0 : ℚ) - 1 = u := by
        rw [ppg_P_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hfprod : ∀ j ≤ k, (f.take j).prod ≤ (l.take j).prod := by
        intro j hj
        by_cases hj0 : j = 0
        · subst j
          exact le_rfl
        by_cases hjk : j < k
        · have hjn : j ≤ n := by omega
          have ht : (f.take j).prod = (ppg_tail u 0 j).prod := by
            rw [ppg_take_append _ _ (by rwa [ppg_tail_length]), ppg_tail_take _ _ hjn]
          have he := ppg_tail_prod u 0 j
          rw [hstart, Nat.zero_add] at he
          have hj' : ppg_P u j ≤ u * (l.take j).prod := by
            have hbad : ¬ u * (l.take j).prod + 1 ≤ ppg_P u j :=
              fun hh => hgood ⟨j, Nat.pos_of_ne_zero hj0, hjk, hh⟩
            omega
          have hq : (ppg_P u j : ℚ) ≤ (u : ℚ) * ((l.take j).prod : ℚ) := by
            exact_mod_cast hj'
          rw [ht]
          have : ((ppg_tail u 0 j).prod : ℚ) ≤ (l.take j).prod :=
            ppg_cancel_le huq (by linarith only [he, hq])
          exact_mod_cast this
        · have hjlen : j = k := by omega
          rw [ppg_take_all (by omega : f.length ≤ j), ppg_take_all (by omega : l.length ≤ j)]
          have he := ppg_tail_prod u 0 n
          rw [hstart, Nat.zero_add] at he
          have hP : (ppg_P u k : ℚ) = (ppg_P u n : ℚ) ^ 2 := by
            rw [← hn, ppg_P_succ, Nat.cast_pow]
          have hq : (ppg_P u k : ℚ) ≤ (u : ℚ) * (l.prod : ℚ) := by exact_mod_cast hlarge
          have hprod : (u : ℚ) * (f.prod : ℚ) = (ppg_P u n : ℚ) ^ 2 - ppg_P u n := by
            simp only [f, List.prod_append, List.prod_cons, List.prod_nil, mul_one, Nat.cast_mul]
            rw [← mul_assoc, he]
            ring
          have : (f.prod : ℚ) ≤ l.prod := ppg_cancel_le huq
            (by linarith only [hprod, hq, hP, ppg_P_cast_ge hu n])
          exact_mod_cast this
      have hcompare : ppg_H l ≤ ppg_H f :=
        prod_div_pred_le_of_take_prod_le (hflen.trans hk.symm) hf hl hs
          (fun j hj => hfprod j (by rwa [hk] at hj))
      have hcap : ((u : ℚ) + 1) / u ≤ (v : ℚ) / u := by
        have hnat : u < v := by exact_mod_cast huv
        have hcast : (u : ℚ) + 1 ≤ v := by exact_mod_cast (Nat.succ_le_of_lt hnat)
        exact div_le_div_of_nonneg_right hcast huq.le
      have he : ppg_H f = ((u : ℚ) + 1) / u := ppg_cross_ref hu n
      exact (not_lt_of_ge (le_trans hcompare (by rwa [he]))) hhigh

private lemma ppg_last (P : ℕ → Prop) (h0 : P 0) (k : ℕ) :
    ∃ j, j ≤ k ∧ P j ∧ ∀ i, j < i → i ≤ k → ¬ P i := by
  classical
  induction k with
  | zero => exact ⟨0, le_rfl, h0, fun i hi hle => by omega⟩
  | succ k ih =>
    by_cases h : P (k + 1)
    · exact ⟨k + 1, le_rfl, h, fun i hi hle => by omega⟩
    · obtain ⟨j, hj, hjP, hjmax⟩ := ih
      refine ⟨j, by omega, hjP, fun i hi hik => ?_⟩
      by_cases hk : i ≤ k
      · exact hjmax i hi hk
      · have he : i = k + 1 := by omega
        rwa [he]

private lemma ppg_below {l : List ℕ} {a b p : ℕ} (ha : 0 < a) (hl : ∀ t ∈ l, 2 ≤ t)
    (hlt : ppg_H l < (b : ℚ) / a) (hp : a * l.prod + 1 ≤ p) :
    ppg_H l ≤ (b : ℚ) / a * (1 - 1 / (p : ℚ)) := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hd : (0 : ℚ) < ppg_D l := by exact_mod_cast ppg_D_pos hl
  have hn : (0 : ℚ) ≤ l.prod := by positivity
  rw [ppg_H_div hl] at hlt ⊢
  have hlt' := (div_lt_div_iff₀ hd ha').1 hlt
  have hnat : l.prod * a < b * ppg_D l := by exact_mod_cast hlt'
  have hgap : (a : ℚ) * (l.prod : ℚ) + 1 ≤ (b : ℚ) * ppg_D l := by
    have h : a * l.prod + 1 ≤ b * ppg_D l := by
      rw [mul_comm a]
      exact Nat.succ_le_of_lt hnat
    exact_mod_cast h
  have hden : (0 : ℚ) < (a : ℚ) * (l.prod : ℚ) + 1 := by positivity
  have hPQ : (a : ℚ) * (l.prod : ℚ) + 1 ≤ p := by exact_mod_cast hp
  calc
    (l.prod : ℚ) / ppg_D l ≤ ((b : ℚ) * (l.prod : ℚ)) / ((a : ℚ) * (l.prod : ℚ) + 1) :=
      (div_le_div_iff₀ hd hden).2 (by nlinarith [mul_le_mul_of_nonneg_left hgap hn])
    _ = (b : ℚ) / a * (1 - 1 / ((a : ℚ) * (l.prod : ℚ) + 1)) := by
      symm
      apply (eq_div_iff hden.ne').2
      rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hden.ne', add_sub_cancel_right,
        ← mul_assoc, div_mul_cancel₀ _ ha'.ne']
    _ ≤ (b : ℚ) / a * (1 - 1 / (p : ℚ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (one_div_le_one_div_of_le hden hPQ) 1)
        (by positivity)

/-- If the product of ratios for a sorted list is below a rational target, its deficit
relative to the target is at least the reciprocal of the denominator plus one raised
to two to the list length. No published source was checked; novelty not verified. -/
theorem prod_div_pred_le_of_lt {x : List ℕ} {a b : ℕ} (ha : 0 < a) (hx : ∀ t ∈ x, 2 ≤ t)
    (hsort : x.Pairwise (· ≤ ·))
    (hlt : (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod < (b : ℚ) / a) :
    (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod ≤
      (b : ℚ) / a * (1 - 1 / ((a : ℚ) + 1) ^ 2 ^ x.length) := by
  change ppg_H x < (b : ℚ) / a at hlt
  have hpow : (ppg_P a x.length : ℚ) = ((a : ℚ) + 1) ^ 2 ^ x.length := by
    simp only [ppg_P, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [← hpow]
  change ppg_H x ≤ (b : ℚ) / a * ppg_F a x.length
  have h0 : a * (x.take 0).prod + 1 ≤ ppg_P a 0 := by
    simp [ppg_P_zero]
  obtain ⟨j, hj, hjP, hjmax⟩ :=
    ppg_last (fun i => a * (x.take i).prod + 1 ≤ ppg_P a i) h0 x.length
  let p := x.take j
  let s := x.drop j
  let f := ppg_tail a j (x.length - j)
  have hp : ∀ t ∈ p, 2 ≤ t := fun t ht => hx t ((List.take_sublist j x).subset ht)
  have hs : ∀ t ∈ s, 2 ≤ t := fun t ht => hx t ((List.drop_sublist j x).subset ht)
  have hslen : s.length = x.length - j := by simp only [s, List.length_drop]
  have hleft : ppg_H p ≤ (b : ℚ) / a * ppg_F a j :=
    ppg_below ha hp (lt_of_le_of_lt (ppg_take_ge hx j) hlt) hjP
  have hpre : ∀ t ≤ s.length, (f.take t).prod ≤ (s.take t).prod := by
    intro t ht
    by_cases h0t : t = 0
    · subst t
      exact le_rfl
    have ht0 : j < j + t := by omega
    have ht1 : j + t ≤ x.length := by omega
    have hnat : ppg_P a (j + t) ≤ a * (x.take (j + t)).prod := by
      have := hjmax (j + t) ht0 ht1
      omega
    have hcast : (ppg_P a (j + t) : ℚ) ≤ (a : ℚ) * ((x.take (j + t)).prod : ℚ) := by
      exact_mod_cast hnat
    have hprod : (x.take (j + t)).prod = p.prod * (s.take t).prod := by
      rw [← ppg_take_split, List.prod_append]
    rw [hprod, Nat.cast_mul, ← mul_assoc] at hcast
    have hbound : (a : ℚ) * (p.prod : ℚ) + 1 ≤ (ppg_P a j : ℚ) := by exact_mod_cast hjP
    have hmul := mul_le_mul_of_nonneg_right hbound
      (by positivity : (0 : ℚ) ≤ (s.take t).prod)
    have hpos : (0 : ℚ) < (ppg_P a j : ℚ) - 1 := by linarith [ppg_P_cast_ge ha j]
    have he : f.take t = ppg_tail a j t := ppg_tail_take a j (by rwa [← hslen])
    rw [he]
    have : ((ppg_tail a j t).prod : ℚ) ≤ (s.take t).prod :=
      ppg_cancel_le hpos (by nlinarith only [hcast, hmul, ppg_tail_prod a j t])
    exact_mod_cast this
  have hright : ppg_H s ≤ ppg_H f :=
    prod_div_pred_le_of_take_prod_le ((ppg_tail_length a j _).trans hslen.symm)
      (ppg_tail_ge a j _ ha) hs (hsort.sublist (List.drop_sublist j x)) hpre
  have hp0 : 0 ≤ (b : ℚ) / a * ppg_F a j :=
    le_trans (le_trans zero_le_one (ppg_H_ge hp)) hleft
  calc
    ppg_H x = ppg_H p * ppg_H s := by rw [← ppg_append, List.take_append_drop]
    _ ≤ ((b : ℚ) / a * ppg_F a j) * ppg_H f :=
      mul_le_mul hleft hright (le_trans zero_le_one (ppg_H_ge hs)) hp0
    _ = (b : ℚ) / a * ppg_F a x.length := by
      rw [mul_assoc, ppg_tail_H ha, Nat.add_sub_of_le hj]

private lemma ppg_above {l : List ℕ} {a b p : ℕ} (ha : 0 < a) (hl : ∀ t ∈ l, 2 ≤ t)
    (hgt : (b : ℚ) / a < ppg_H l) (hp : a * l.prod < p) :
    (b : ℚ) / a * (1 + 1 / (p : ℚ)) < ppg_H l := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hd : (0 : ℚ) < ppg_D l := by exact_mod_cast ppg_D_pos hl
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hp)
  rw [ppg_H_div hl] at hgt ⊢
  have hgt' := (div_lt_div_iff₀ ha' hd).1 hgt
  have hnat : b * ppg_D l < l.prod * a := by exact_mod_cast hgt'
  have hgap : (b : ℚ) * ppg_D l + 1 ≤ (l.prod : ℚ) * a := by
    exact_mod_cast (Nat.succ_le_of_lt hnat)
  have hD : (0 : ℚ) < (a : ℚ) * ppg_D l := mul_pos ha' hd
  have hnum : (b : ℚ) * ppg_D l < p := by
    have hcast : (a : ℚ) * (l.prod : ℚ) < p := by exact_mod_cast hp
    nlinarith only [hgt', hcast]
  have hfrac : (b : ℚ) / a * (1 / (p : ℚ)) < 1 / ((a : ℚ) * ppg_D l) := by
    rw [mul_one_div, div_lt_div_iff₀ hp0 hD, one_mul, ← mul_assoc, div_mul_cancel₀ _ ha'.ne']
    exact hnum
  have hsep : 1 / ((a : ℚ) * ppg_D l) ≤ (l.prod : ℚ) / ppg_D l - (b : ℚ) / a := by
    apply (div_le_iff₀ hD).2
    have hx : ((l.prod : ℚ) / ppg_D l) * ((a : ℚ) * ppg_D l) = (l.prod : ℚ) * a := by
      rw [mul_comm (a : ℚ), ← mul_assoc, div_mul_cancel₀ _ hd.ne']
    have hy : ((b : ℚ) / a) * ((a : ℚ) * ppg_D l) = (b : ℚ) * ppg_D l := by
      rw [← mul_assoc, div_mul_cancel₀ _ ha'.ne']
    rw [sub_mul, hx, hy]
    linarith
  rw [mul_add, mul_one]
  linarith

/-- If a sorted list exceeds a rational target greater than one and no proper prefix
equals the target, its excess relative to the target is greater than the reciprocal
of the denominator plus one raised to two to the list length.
No published source was checked; novelty not verified. -/
theorem lt_prod_div_pred_of_lt {x : List ℕ} {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hx : ∀ t ∈ x, 2 ≤ t) (hsort : x.Pairwise (· ≤ ·))
    (hgt : (b : ℚ) / a < (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod)
    (hne : ∀ j < x.length,
      ((x.take j).map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod ≠ (b : ℚ) / a) :
    (b : ℚ) / a * (1 + 1 / ((a : ℚ) + 1) ^ 2 ^ x.length) <
      (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod := by
  change (b : ℚ) / a < ppg_H x at hgt
  change ∀ j < x.length, ppg_H (x.take j) ≠ (b : ℚ) / a at hne
  have hpow : (ppg_P a x.length : ℚ) = ((a : ℚ) + 1) ^ 2 ^ x.length := by
    simp only [ppg_P, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [← hpow]
  change (b : ℚ) / a * (1 + 1 / (ppg_P a x.length : ℚ)) < ppg_H x
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  have hone : 1 < (b : ℚ) / a := (lt_div_iff₀ ha').2 (by simpa only [one_mul] using hab')
  have hex : ∃ j, (b : ℚ) / a < ppg_H (x.take j) :=
    ⟨x.length, by rwa [ppg_take_all le_rfl]⟩
  let r := Nat.find hex
  have hr : (b : ℚ) / a < ppg_H (x.take r) := Nat.find_spec hex
  have hrle : r ≤ x.length := by
    apply le_of_not_gt
    intro h
    exact Nat.find_min hex h (by rwa [ppg_take_all le_rfl])
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, List.take_zero] at hr
    exact lt_asymm hone hr
  have hrpred : r - 1 < r := by omega
  have hlower : ppg_H (x.take (r - 1)) < (b : ℚ) / a :=
    lt_of_le_of_ne (le_of_not_gt (Nat.find_min hex hrpred)) (hne _ (hrpred.trans_le hrle))
  have hlen : (x.take r).length = r := by rw [List.length_take, Nat.min_eq_left hrle]
  have hdrop : (x.take r).dropLast = x.take (r - 1) := by
    rw [List.dropLast_eq_take, hlen, ppg_take_nested x (Nat.sub_le r 1)]
  have hp : ∀ t ∈ x.take r, 2 ≤ t := fun t ht => hx t ((List.take_sublist r x).subset ht)
  have hcross : a * (x.take r).prod < ppg_P a r := by
    have h := mul_prod_lt_succ_pow_of_crossing ha hp (hsort.sublist (List.take_sublist r x))
      (by rw [hdrop]; exact hlower) hr
    rw [hlen] at h
    exact h
  have hmono : ppg_P a r ≤ ppg_P a x.length := by
    unfold ppg_P
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hrle)
  exact (ppg_above ha hp hr (hcross.trans_le hmono)).trans_le (ppg_take_ge hx r)

private lemma ppg_odd_prod {l : List ℕ} (hl : ∀ t ∈ l, Odd t) : Odd l.prod := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.prod_cons]
    exact (hl t (by simp)).mul (ih fun s hs => hl s (List.mem_cons_of_mem t hs))

private lemma ppg_odd_ne_two {l : List ℕ} (hl : ∀ t ∈ l, 3 ≤ t ∧ Odd t) : ppg_H l ≠ 2 := by
  have hl' : ∀ t ∈ l, 2 ≤ t := fun t ht => by have := (hl t ht).1; omega
  have hd : (0 : ℚ) < ppg_D l := by exact_mod_cast ppg_D_pos hl'
  rw [ppg_H_div hl']
  intro he
  have h : (l.prod : ℚ) = 2 * (ppg_D l : ℚ) := (div_eq_iff hd.ne').1 he
  have hnat : l.prod = 2 * ppg_D l := by exact_mod_cast h
  obtain ⟨k, hk⟩ := ppg_odd_prod (l := l) (fun t ht => (hl t ht).2)
  omega

/-- For any list of odd integers at least 3, the absolute difference between 2 and
the product of the ratios is at least the reciprocal of 2 raised to two to the list
length minus one. No published source was checked; novelty not verified. -/
theorem inv_two_pow_le_abs_two_sub_list_prod {x : List ℕ} (hx : ∀ t ∈ x, 3 ≤ t ∧ Odd t) :
    1 / (2 : ℚ) ^ (2 ^ x.length - 1) ≤
      |2 - (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod| := by
  let y := x.mergeSort (fun s t : ℕ => decide (s ≤ t))
  have hperm : y.Perm x := List.mergeSort_perm x (fun s t : ℕ => decide (s ≤ t))
  have hsort : y.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun s t : ℕ => decide (s ≤ t))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) x).imp
      (fun h => by simpa using h)
  change 1 / (2 : ℚ) ^ (2 ^ x.length - 1) ≤ |2 - ppg_H x|
  have he : ppg_H y = ppg_H x := (hperm.map ppg_factor).prod_eq
  rw [← he, ← hperm.length_eq]
  have hy : ∀ t ∈ y, 3 ≤ t ∧ Odd t := fun t ht => hx t (hperm.mem_iff.1 ht)
  have hy' : ∀ t ∈ y, 2 ≤ t := fun t ht => by have := (hy t ht).1; omega
  have hrecip : 1 / (2 : ℚ) ^ (2 ^ y.length - 1) = 2 / (2 : ℚ) ^ 2 ^ y.length := by
    have hpos : 0 < (2 : ℕ) ^ y.length := by positivity
    have hs : 2 ^ y.length = (2 ^ y.length - 1) + 1 := by omega
    have hp : (2 : ℚ) ^ 2 ^ y.length = (2 : ℚ) ^ (2 ^ y.length - 1) * 2 :=
      (congrArg (fun n : ℕ => (2 : ℚ) ^ n) hs).trans (pow_succ _ _)
    rw [div_eq_div_iff (by positivity) (by positivity), hp]
    ring
  rw [hrecip, ← mul_one_div]
  by_cases hlt : ppg_H y < 2
  · have h := prod_div_pred_le_of_lt (a := 1) (b := 2) (by decide) hy' hsort
      (show ppg_H y < (2 : ℚ) / 1 by simpa only [div_one] using hlt)
    change ppg_H y ≤ (2 : ℚ) / 1 * (1 - 1 / (1 + 1) ^ 2 ^ y.length) at h
    rw [div_one, show (1 : ℚ) + 1 = 2 by norm_num] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    linarith
  · have hgt : (2 : ℚ) < ppg_H y :=
      lt_of_le_of_ne (le_of_not_gt hlt) (ppg_odd_ne_two hy).symm
    have hne : ∀ j < y.length, ppg_H (y.take j) ≠ (2 : ℚ) / 1 := by
      intro j _
      rw [div_one]
      exact ppg_odd_ne_two (fun t ht => hy t ((List.take_sublist j y).subset ht))
    have h := lt_prod_div_pred_of_lt (a := 1) (b := 2) (by decide) (by decide) hy' hsort
      (show (2 : ℚ) / 1 < ppg_H y by simpa only [div_one] using hgt) hne
    change (2 : ℚ) / 1 * (1 + 1 / (1 + 1) ^ 2 ^ y.length) < ppg_H y at h
    rw [div_one, show (1 : ℚ) + 1 = 2 by norm_num] at h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
    linarith

/-- For a finite set of at most n odd integers at least 3, the product of the ratios
differs from 2 by at least the reciprocal of 2 raised to two to the n minus one.
No published source was checked; novelty not verified. -/
theorem inv_two_pow_le_abs_two_sub_prod {n : ℕ} (T : Finset ℕ) (hT : ∀ t ∈ T, 3 ≤ t ∧ Odd t)
    (hn : T.card ≤ n) :
    1 / (2 : ℚ) ^ (2 ^ n - 1) ≤ |2 - ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))| := by
  have h := inv_two_pow_le_abs_two_sub_list_prod (x := T.toList)
    (fun t ht => hT t (Finset.mem_toList.1 ht))
  rw [Finset.prod_map_toList, Finset.length_toList] at h
  have hexp : 2 ^ T.card - 1 ≤ 2 ^ n - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hn) 1
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hexp)).trans h

end OddPerfect

#print axioms OddPerfect.prod_div_pred_le_of_take_prod_le
#print axioms OddPerfect.mul_prod_lt_succ_pow_of_crossing
#print axioms OddPerfect.prod_div_pred_le_of_lt
#print axioms OddPerfect.lt_prod_div_pred_of_lt
#print axioms OddPerfect.inv_two_pow_le_abs_two_sub_list_prod
#print axioms OddPerfect.inv_two_pow_le_abs_two_sub_prod
