import OddPerfect.RowWeightOrder
import OddPerfect.EulerIndexCofactors

/-!
# The cofactor of a row lifts a root of unity; Wieferich primes and their rows

Let N = q^a m^2 be odd perfect with special prime q. For a prime r of m write
row r = σ(r^(e_r)) = q^w c with q ∤ c (c is the cofactor), and d for the order of q modulo r.

Lift. Let r ∤ (a + 1)/2 and t = v_r(σ(q^a)). Then r^t ∣ q^d - 1, and
(1 - r) c q^w = 1 - r^(e_r + 1) ≡ 1 modulo r^t. So for every J with d ∣ w J:
r^t ∣ ((1 - r) c)^J - 1 in ℤ. If c < r^2 + r + 1, then |(1 - r) c| + 1 < r^3 and t < 3 J.
With a squarefree Euler index and σ(q^a)/2 = b^2 u: for a common prime r of b and u outside
(a + 1)/2, t = e_r - 1.

Wieferich. If r^2 ∣ q^(r-1) - 1, then c^(r-1) ≡ 1 - r modulo r^2 (the row is 1 + r modulo
r^2), so some prime y of c has r^2 ∤ y^(r-1) - 1; y divides the Euler index.

No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem rcl_sigma_ne_zero {p : ℕ} (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) ≠ 0 :=
  (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'

private theorem rcl_factorization_pos {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : n ≠ 0) :
    0 < n.factorization p := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
  exact Nat.pos_of_ne_zero hm

private theorem rcl_padic_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.factorization_def _ hp, Nat.padicValNat_def]

private theorem rcl_pow_dvd_iff {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ n.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← rcl_padic_eq_factorization hp, Nat.padicValNat_def]
  exact multiplicity_dvd_iff_le hn

private theorem rcl_ne_two_of_dvd_m {N q a m r : ℕ} (h : OddPerfect N)
    (hN : N = q ^ a * m ^ 2) (hrm : r ∣ m) : r ≠ 2 := by
  have hrN : r ∣ N := hN ▸ (hrm.trans (dvd_pow_self m two_ne_zero)).mul_left _
  intro hr2
  exact h.not_two_dvd (hr2 ▸ hrN)

private theorem rcl_row_factor (q s : ℕ) :
    q ^ s.factorization q * ordCompl[q] s = s := by
  rw [Nat.ordProj_mul_ordCompl_eq_self]

private theorem rcl_ordCompl_pos {q s : ℕ} (hs : s ≠ 0) : 0 < ordCompl[q] s := by
  apply Nat.pos_of_ne_zero
  intro hc
  have hf := rcl_row_factor q s
  rw [hc, mul_zero] at hf
  exact hs hf.symm

private theorem rcl_int_modEq_iff_dvd {M x y : ℤ} :
    x ≡ y [ZMOD M] ↔ M ∣ x - y :=
  ⟨fun h => Int.modEq_iff_dvd.mp h.symm, fun h => (Int.modEq_iff_dvd.mpr h).symm⟩

private theorem rcl_int_modEq_nat_pow {M x k : ℕ} (hx : 0 < x)
    (hd : M ∣ x ^ k - 1) : (x : ℤ) ^ k ≡ 1 [ZMOD (M : ℤ)] := by
  apply rcl_int_modEq_iff_dvd.mpr
  obtain ⟨b, hb⟩ := hd
  refine ⟨(b : ℤ), ?_⟩
  have hz := congrArg (fun n : ℕ => (n : ℤ)) hb
  simpa only [Nat.cast_sub (Nat.one_le_pow _ _ hx), Nat.cast_one, Nat.cast_pow,
    Nat.cast_mul] using hz

private theorem rcl_sigma_mul_pred_int {r : ℕ} (hr : r.Prime) (e : ℕ) :
    ((σ 1 (r ^ e) : ℕ) : ℤ) * ((r : ℤ) - 1) = (r : ℤ) ^ (e + 1) - 1 := by
  have hz := congrArg (fun n : ℕ => (n : ℤ)) (sigma_prime_pow_mul_pred hr e)
  simpa only [Nat.cast_mul, Nat.cast_sub hr.one_lt.le,
    Nat.cast_sub (Nat.one_le_pow _ _ hr.pos), Nat.cast_pow, Nat.cast_one] using hz

private theorem rcl_lift_data {N q a m r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hrm : r ∣ m) (hrn : ¬ r ∣ (a + 1) / 2) :
    r ^ (σ 1 (q ^ a)).factorization r ∣ q ^ orderOf (q : ZMod r) - 1 ∧
      (σ 1 (q ^ a)).factorization r ≤ N.factorization r := by
  let t := (σ 1 (q ^ a)).factorization r
  change r ^ t ∣ q ^ orderOf (q : ZMod r) - 1 ∧ t ≤ N.factorization r
  by_cases ht : t = 0
  · rw [ht, pow_zero]
    exact ⟨one_dvd _, Nat.zero_le _⟩
  obtain ⟨hm, -, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hrq : r ≠ q := fun he => hqm (he ▸ hrm)
  have hr2 := rcl_ne_two_of_dvd_m h hN hrm
  have hrnd : ¬ r ∣ 2 :=
    fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  have hpow : r ^ t ∣ σ 1 (q ^ a) :=
    (rcl_pow_dvd_iff hr (rcl_sigma_ne_zero hq a)).mpr le_rfl
  have hte : t ≤ N.factorization r := by
    have hd := hpow.trans (sigma_special_dvd h hq hN hqm)
    have hc := (hr.coprime_iff_not_dvd.mpr hrnd).pow_left t
    exact ((rcl_pow_dvd_iff hr (pow_ne_zero 2 hm)).mp
      (hc.dvd_of_dvd_mul_left hd)).trans_eq (hfac r hrq).symm
  have hra : ¬ r ∣ a + 1 := by
    have ha' := Nat.odd_iff.mp ha
    have hhalf : a + 1 = 2 * ((a + 1) / 2) := by omega
    rw [hhalf]
    intro hd
    exact hrn ((hr.dvd_mul.mp hd).resolve_left hrnd)
  have hrs := (dvd_pow_self r ht).trans hpow
  obtain ⟨hord, hda, -⟩ :=
    (prime_dvd_sigma_prime_pow hq hr hrs).2.resolve_left (fun hd => hra hd.2)
  have hquot : padicValNat r ((a + 1) / orderOf (q : ZMod r)) = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd fun hd => hra (hd.trans (Nat.div_dvd_of_dvd hda))
  have hv := padicValNat_sigma_prime_pow_of_orderOf_dvd hq hr hr2 hrq.symm hord hda
  simp only [hquot, add_zero, rcl_padic_eq_factorization hr] at hv
  have hqd : q ^ orderOf (q : ZMod r) - 1 ≠ 0 := by
    have hp := Nat.one_lt_pow (show orderOf (q : ZMod r) ≠ 0 by omega) hq.one_lt
    omega
  exact ⟨(rcl_pow_dvd_iff hr hqd).mpr hv.le, hte⟩

/-- Odd perfect `N = q ^ a * m ^ 2`, `r` a prime of `m` outside `(a + 1) / 2`, `c` the part
of the row of `r` prime to `q`, `w` the exponent of `q` in the row, `d` the order of `q`
modulo `r`: if `d ∣ w * J`, then
`r ^ v_r(σ(q ^ a))` divides `((1 - r) * c) ^ J - 1` in `ℤ`.
No published source was checked; novelty not verified. -/
theorem pow_dvd_cofactor_pow_sub_one {N q a m r J : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hrm : r ∣ m) (hrn : ¬ r ∣ (a + 1) / 2)
    (hdJ : orderOf (q : ZMod r) ∣
      (σ 1 (r ^ N.factorization r)).factorization q * J) :
    ((r : ℤ) ^ (σ 1 (q ^ a)).factorization r) ∣
      ((1 - (r : ℤ)) * ((ordCompl[q] (σ 1 (r ^ N.factorization r)) : ℕ) : ℤ)) ^ J - 1 := by
  obtain ⟨hd, hte⟩ := rcl_lift_data h hq hN hqm hr hrm hrn
  let t := (σ 1 (q ^ a)).factorization r
  let e := N.factorization r
  let row := σ 1 (r ^ e)
  let w := row.factorization q
  let c := ordCompl[q] row
  let A : ℤ := (1 - (r : ℤ)) * (c : ℤ)
  let R : ℤ := (r : ℤ) ^ t
  change orderOf (q : ZMod r) ∣ w * J at hdJ
  change t ≤ e at hte
  change R ∣ A ^ J - 1
  have hqdiv : r ^ t ∣ q ^ (w * J) - 1 := by
    refine hd.trans ?_
    obtain ⟨k, hk⟩ := hdJ
    rw [hk, pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  have hqmod : (q : ℤ) ^ (w * J) ≡ 1 [ZMOD R] := by
    simpa only [Nat.cast_pow] using rcl_int_modEq_nat_pow hq.pos hqdiv
  have hsplit : (q : ℤ) ^ w * (c : ℤ) = (row : ℤ) := by
    exact_mod_cast rcl_row_factor q row
  have hgeom : (row : ℤ) * ((r : ℤ) - 1) = (r : ℤ) ^ (e + 1) - 1 :=
    rcl_sigma_mul_pred_int hr e
  have hbase : A * (q : ℤ) ^ w ≡ 1 [ZMOD R] := by
    apply rcl_int_modEq_iff_dvd.mpr
    have heq : A * (q : ℤ) ^ w - 1 = -((r : ℤ) ^ (e + 1)) := by
      calc
        _ = -(((q : ℤ) ^ w * (c : ℤ)) * ((r : ℤ) - 1)) - 1 := by
          dsimp only [A]
          ring
        _ = _ := by rw [hsplit, hgeom]; ring
    rw [heq]
    have hz : (r : ℤ) ^ t ∣ (r : ℤ) ^ (e + 1) := pow_dvd_pow (r : ℤ) (by omega)
    obtain ⟨b, hb⟩ := hz
    exact ⟨-b, by rw [hb, mul_neg]⟩
  have hprod := hbase.pow J
  rw [mul_pow, ← pow_mul, one_pow] at hprod
  have hself : A ^ J ≡ A ^ J [ZMOD R] := rfl
  have hdrop : A ^ J * (q : ℤ) ^ (w * J) ≡ A ^ J [ZMOD R] := by
    simpa only [mul_one] using hself.mul hqmod
  exact rcl_int_modEq_iff_dvd.mp (hdrop.symm.trans hprod)

private theorem rcl_pow_add_one_le {z J : ℕ} (hJ : 0 < J) :
    z ^ J + 1 ≤ (z + 1) ^ J := by
  obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
  clear hJ
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      z ^ (k + 1 + 1) + 1 ≤ (z ^ (k + 1) + 1) * (z + 1) := by
        rw [pow_succ z (k + 1), add_mul, mul_add, one_mul, mul_one]
        omega
      _ ≤ _ := by
        rw [pow_succ (z + 1) (k + 1)]
        exact Nat.mul_le_mul_right _ ih

private theorem rcl_le_pow_add_one_of_dvd {R z J : ℕ} (hR : 0 < R) (hz : 1 < z)
    (hJ : 0 < J) (hd : (R : ℤ) ∣ (-(z : ℤ)) ^ J - 1) : R ≤ z ^ J + 1 := by
  have hRZ : 0 < (R : ℤ) := by exact_mod_cast hR
  have hzZ : 0 ≤ (z : ℤ) := by exact_mod_cast (Nat.zero_le z)
  have hZabs : |(-(z : ℤ)) ^ J| = (z : ℤ) ^ J := by
    rw [abs_pow, abs_neg, abs_of_nonneg hzZ]
  have hlarge : 1 < (z : ℤ) ^ J := by exact_mod_cast Nat.one_lt_pow hJ.ne' hz
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hk
    have hone : (-(z : ℤ)) ^ J = 1 := by omega
    rw [hone, abs_one] at hZabs
    omega
  have hkabs : 1 ≤ |k| := by
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · rw [abs_of_neg hneg]
      omega
    · rw [abs_of_pos hpos]
      omega
  have hle : (R : ℤ) ≤ (z : ℤ) ^ J + 1 := calc
    _ = (R : ℤ) * 1 := (mul_one _).symm
    _ ≤ (R : ℤ) * |k| := mul_le_mul_of_nonneg_left hkabs hRZ.le
    _ = |(-(z : ℤ)) ^ J - 1| := by rw [hk, abs_mul, abs_of_pos hRZ]
    _ ≤ (z : ℤ) ^ J + 1 := by
      simpa only [← sub_eq_add_neg, hZabs, abs_neg, abs_one] using
        (abs_add_le ((-(z : ℤ)) ^ J) (-1))
  exact_mod_cast hle

/-- In the same setting, if the cofactor is less than `r ^ 2 + r + 1` and `J > 0`, then
`v_r(σ(q ^ a)) < 3 * J`.
No published source was checked; novelty not verified. -/
theorem factorization_sigma_special_lt_three_mul {N q a m r J : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hrm : r ∣ m) (hrn : ¬ r ∣ (a + 1) / 2)
    (hc : ordCompl[q] (σ 1 (r ^ N.factorization r)) < r ^ 2 + r + 1)
    (hJ0 : 0 < J)
    (hdJ : orderOf (q : ZMod r) ∣
      (σ 1 (r ^ N.factorization r)).factorization q * J) :
    (σ 1 (q ^ a)).factorization r < 3 * J := by
  let t := (σ 1 (q ^ a)).factorization r
  let row := σ 1 (r ^ N.factorization r)
  let c := ordCompl[q] row
  let z := (r - 1) * c
  change c < r ^ 2 + r + 1 at hc
  have hr2 := rcl_ne_two_of_dvd_m h hN hrm
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hcpos : 0 < c := rcl_ordCompl_pos (rcl_sigma_ne_zero hr _)
  have hz : 1 < z := by
    have hle : (r - 1) * 1 ≤ (r - 1) * c := Nat.mul_le_mul_left _ hcpos
    rw [mul_one] at hle
    change r - 1 ≤ z at hle
    omega
  have hzlt : z + 1 < r ^ 3 := by
    have hzle : z ≤ (r - 1) * (r ^ 2 + r) := Nat.mul_le_mul_left _ (by omega)
    have hpoly : (r - 1) * (r ^ 2 + r) + r = r ^ 3 := by
      zify [hr.one_lt.le]
      ring
    omega
  have hupper : z ^ J + 1 < r ^ (3 * J) := by
    rw [pow_mul]
    exact (rcl_pow_add_one_le hJ0).trans_lt (Nat.pow_lt_pow_left hzlt hJ0.ne')
  have hcast : (1 - (r : ℤ)) * (c : ℤ) = -(z : ℤ) := by
    dsimp only [z]
    rw [Nat.cast_mul, Nat.cast_sub hr.one_lt.le, Nat.cast_one]
    ring
  have hd := pow_dvd_cofactor_pow_sub_one h hq hN hqm hr hrm hrn hdJ
  change (r : ℤ) ^ t ∣ ((1 - (r : ℤ)) * (c : ℤ)) ^ J - 1 at hd
  rw [hcast] at hd
  have hdz : ((r ^ t : ℕ) : ℤ) ∣ (-(z : ℤ)) ^ J - 1 := by
    simpa only [Nat.cast_pow] using hd
  have hle := rcl_le_pow_add_one_of_dvd (pow_pos hr.pos t) hz hJ0 hdz
  exact (Nat.pow_lt_pow_iff_right hr.one_lt).mp (hle.trans_lt hupper)

/-- Squarefree Euler index, `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree: for a common prime
`r` of `b` and `u` outside `(a + 1) / 2` whose cofactor is less than `r ^ 2 + r + 1`, and
`J > 0` with `d ∣ w * J`: `e_r - 1 < 3 * J`.
No published source was checked; novelty not verified. -/
theorem factorization_pred_lt_three_mul_of_squarefree_eulerIndex {N q a m b u r J : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hr : r.Prime) (hrb : r ∣ b) (hru : r ∣ u) (hrn : ¬ r ∣ (a + 1) / 2)
    (hc : ordCompl[q] (σ 1 (r ^ N.factorization r)) < r ^ 2 + r + 1)
    (hJ0 : 0 < J)
    (hdJ : orderOf (q : ZMod r) ∣
      (σ 1 (r ^ N.factorization r)).factorization q * J) :
    N.factorization r - 1 < 3 * J := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hrm : r ∣ m := hmul.symm ▸ hrb.mul_left u
  have hrq : r ≠ q := fun he => hqm (he ▸ hrm)
  have hr2 := rcl_ne_two_of_dvd_m h hN hrm
  have huval : u.factorization r = 1 := by
    have := rcl_factorization_pos hr hru hu0
    have := hu.natFactorization_le_one r
    omega
  have hmval : m.factorization r = u.factorization r + b.factorization r := by
    rw [hmul, Nat.factorization_mul hu0 hb0, Finsupp.add_apply]
  have he := hfac r hrq
  rw [Nat.factorization_pow] at he
  change N.factorization r = 2 * m.factorization r at he
  have hsval := padicValNat_sigma_special_eq_two_mul_add h hq hN hqm hT hr hr2
  simp only [rcl_padic_eq_factorization hr] at hsval
  have hbound :=
    factorization_sigma_special_lt_three_mul h hq hN hqm hr hrm hrn hc hJ0 hdJ
  omega

private theorem rcl_sigma_succ_mul {p : ℕ} (hp : p.Prime) (j : ℕ) :
    σ 1 (p ^ (j + 1)) = 1 + p * σ 1 (p ^ j) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
    Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

private theorem rcl_row_modEq_sq {r e : ℕ} (hr : r.Prime) (he : 2 ≤ e) :
    ((σ 1 (r ^ e) : ℕ) : ℤ) ≡ 1 + (r : ℤ) [ZMOD (r : ℤ) ^ 2] := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 + 1 := ⟨e - 2, by omega⟩
  apply rcl_int_modEq_iff_dvd.mpr
  refine ⟨(σ 1 (r ^ k) : ℕ), ?_⟩
  rw [rcl_sigma_succ_mul hr (k + 1), rcl_sigma_succ_mul hr k]
  push_cast
  ring

private theorem rcl_one_add_pow_modEq (r : ℤ) (k : ℕ) :
    (1 + r) ^ k ≡ 1 + (k : ℤ) * r [ZMOD r ^ 2] := by
  induction k with
  | zero =>
    change (1 + r) ^ 0 % (r ^ 2) = (1 + ((0 : ℕ) : ℤ) * r) % (r ^ 2)
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
  | succ k ih =>
    rw [pow_succ (1 + r) k]
    have hself : 1 + r ≡ 1 + r [ZMOD r ^ 2] := rfl
    refine (ih.mul hself).trans (rcl_int_modEq_iff_dvd.mpr ?_)
    refine ⟨(k : ℤ), ?_⟩
    rw [Nat.cast_succ]
    ring

/-- A prime `r` of `m` with `r ^ 2 ∣ q ^ (r - 1) - 1`: the part `c` of its row prime to `q`
has `r ^ 2 ∤ c ^ (r - 1) - 1`.
No published source was checked; novelty not verified. -/
theorem not_sq_dvd_cofactor_pow_pred_sub_one {N q a m r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hrm : r ∣ m) (hW : r ^ 2 ∣ q ^ (r - 1) - 1) :
    ¬ r ^ 2 ∣ (ordCompl[q] (σ 1 (r ^ N.factorization r))) ^ (r - 1) - 1 := by
  intro hd
  let e := N.factorization r
  let row := σ 1 (r ^ e)
  let c := ordCompl[q] row
  let w := row.factorization q
  let k := r - 1
  let R : ℤ := (r : ℤ) ^ 2
  have hrq : r ≠ q := fun he => hqm (he ▸ hrm)
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have he := hfac r hrq
  rw [Nat.factorization_pow] at he
  change e = 2 * m.factorization r at he
  have hem : 2 ≤ e := by
    have := rcl_factorization_pos hr hrm hm
    omega
  have hcpos : 0 < c := rcl_ordCompl_pos (rcl_sigma_ne_zero hr e)
  have hcmod : (c : ℤ) ^ k ≡ 1 [ZMOD R] := by
    simpa only [Nat.cast_pow] using rcl_int_modEq_nat_pow hcpos hd
  have hqmod : (q : ℤ) ^ k ≡ 1 [ZMOD R] := by
    simpa only [Nat.cast_pow] using rcl_int_modEq_nat_pow hq.pos hW
  have hsplit : (row : ℤ) = (q : ℤ) ^ w * (c : ℤ) := by
    exact_mod_cast (rcl_row_factor q row).symm
  have hpowone : (row : ℤ) ^ k ≡ 1 [ZMOD R] := by
    have hswap : ((q : ℤ) ^ w) ^ k = ((q : ℤ) ^ k) ^ w := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm w k]
    rw [hsplit, mul_pow, hswap]
    simpa only [one_pow, mul_one] using (hqmod.pow w).mul hcmod
  have hrow : (row : ℤ) ≡ 1 + (r : ℤ) [ZMOD R] := rcl_row_modEq_sq hr hem
  have hlast : 1 + (k : ℤ) * (r : ℤ) ≡ 1 - (r : ℤ) [ZMOD R] := by
    apply rcl_int_modEq_iff_dvd.mpr
    refine ⟨1, ?_⟩
    dsimp only [k, R]
    rw [Nat.cast_sub hr.one_lt.le, Nat.cast_one]
    ring
  have hrowpow := ((hrow.pow k).trans (rcl_one_add_pow_modEq (r : ℤ) k)).trans hlast
  have hdiv := rcl_int_modEq_iff_dvd.mp (hpowone.symm.trans hrowpow)
  have heq : (1 : ℤ) - (1 - (r : ℤ)) = (r : ℤ) := by ring
  rw [heq] at hdiv
  change (r : ℤ) ^ 2 ∣ (r : ℤ) at hdiv
  have hrpos : 0 < (r : ℤ) := by exact_mod_cast hr.pos
  have hrone : 1 < (r : ℤ) := by exact_mod_cast hr.one_lt
  have hlt : (r : ℤ) < (r : ℤ) ^ 2 := by
    simpa only [pow_two, one_mul] using mul_lt_mul_of_pos_right hrone hrpos
  exact (not_le_of_gt hlt) (Int.le_of_dvd hrpos hdiv)

private theorem rcl_pow_modEq_one_of_prime_factors {M k n : ℕ} (hn : n ≠ 0)
    (hp : ∀ p, p.Prime → p ∣ n → 1 ≡ p ^ k [MOD M]) : 1 ≡ n ^ k [MOD M] := by
  revert hn hp
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro hn hp
  by_cases hn1 : n = 1
  · subst n
    change 1 % M = 1 ^ k % M
    rw [one_pow]
  obtain ⟨p, hpp, b, hb⟩ := Nat.exists_prime_and_dvd hn1
  have hb0 : b ≠ 0 := fun hz => hn (by rw [hb, hz, mul_zero])
  have hbn : b < n := calc
    _ < 2 * b := by omega
    _ ≤ p * b := Nat.mul_le_mul_right _ hpp.two_le
    _ = _ := hb.symm
  have hbmod := ih b hbn hb0 (fun l hl hlb => hp l hl (hb ▸ hlb.mul_left p))
  have hpmod := hp p hpp ⟨b, hb⟩
  rw [hb, mul_pow]
  simpa only [one_mul] using hpmod.mul hbmod

/-- A prime `r` of `m` with `r ^ 2 ∣ q ^ (r - 1) - 1`: some prime `y` of the Euler index
divides the row of `r`, is different from `q`, and has `r ^ 2 ∤ y ^ (r - 1) - 1`.
No published source was checked; novelty not verified. -/
theorem exists_prime_dvd_row_not_wieferich {N q a m r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hrm : r ∣ m) (hW : r ^ 2 ∣ q ^ (r - 1) - 1) :
    ∃ y, y.Prime ∧ y ≠ q ∧ y ∣ σ 1 (r ^ N.factorization r) ∧ y ∣ eulerIndex q a m ∧
      ¬ r ^ 2 ∣ y ^ (r - 1) - 1 := by
  let row := σ 1 (r ^ N.factorization r)
  let c := ordCompl[q] row
  have hrow0 : row ≠ 0 := rcl_sigma_ne_zero hr _
  have hcpos : 0 < c := rcl_ordCompl_pos hrow0
  have hex : ∃ y, y.Prime ∧ y ∣ c ∧ ¬ r ^ 2 ∣ y ^ (r - 1) - 1 := by
    by_contra hnone
    have hAll : ∀ y, y.Prime → y ∣ c → 1 ≡ y ^ (r - 1) [MOD r ^ 2] := by
      intro y hy hyd
      apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hy.pos)).mpr
      by_contra hbad
      exact hnone ⟨y, hy, hyd, hbad⟩
    have hcmod := rcl_pow_modEq_one_of_prime_factors hcpos.ne' hAll
    have hcdiv := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hcpos)).mp hcmod
    exact not_sq_dvd_cofactor_pow_pred_sub_one h hq hN hqm hr hrm hW hcdiv
  obtain ⟨y, hy, hyc, hyW⟩ := hex
  have hqnc : ¬ q ∣ c := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hrow0)
  have hcrow : c ∣ row :=
    ⟨q ^ row.factorization q, (rcl_row_factor q row).symm.trans (mul_comm _ _)⟩
  exact ⟨y, hy, fun he => hqnc (he ▸ hyc), hyc.trans hcrow,
    hyc.trans (ordCompl_sigma_dvd_eulerIndex h hq hN hqm hr hrm), hyW⟩

end OddPerfect

#print axioms OddPerfect.pow_dvd_cofactor_pow_sub_one
#print axioms OddPerfect.factorization_sigma_special_lt_three_mul
#print axioms OddPerfect.factorization_pred_lt_three_mul_of_squarefree_eulerIndex
#print axioms OddPerfect.not_sq_dvd_cofactor_pow_pred_sub_one
#print axioms OddPerfect.exists_prime_dvd_row_not_wieferich
