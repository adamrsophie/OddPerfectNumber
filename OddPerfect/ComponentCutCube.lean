import OddPerfect.ComponentNormalized
import OddPerfect.Reciprocity

/-!
# Bounds from coprime cuts and pairs of components

Inequalities for a hypothetical odd perfect number.
They do not bound `N` (the cofactor `A` is not bounded) and do not decide existence.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma cut_sigma_mul {N A X Y : ℕ} (h : OddPerfect N) (hN : N = A * (X * Y))
    (hA : Nat.Coprime A (X * Y)) (hXY : Nat.Coprime X Y) :
    σ 1 A * σ 1 X * σ 1 Y = 2 * N := by
  rw [mul_assoc, ← isMultiplicative_sigma.map_mul_of_coprime hXY,
    ← isMultiplicative_sigma.map_mul_of_coprime hA, ← hN, h.sigma_eq]

private lemma cut_sigma_lt_two_mul {N A T : ℕ} (h : OddPerfect N) (hN : N = A * T)
    (hT : 1 < T) : σ 1 A < 2 * A := by
  have hd : A ∣ N := ⟨T, hN⟩
  have hA0 : 0 < A := Nat.pos_of_dvd_of_pos hd h.pos
  have hlt : A < N := by
    calc
      A = A * 1 := (mul_one A).symm
      _ < A * T := Nat.mul_lt_mul_of_pos_left hT hA0
      _ = N := hN.symm
  have hb := abundancy_lt_of_dvd_of_ne h.ne_zero hd hlt.ne
  rw [(perfect_iff_abundancy_eq_two h.pos).mp h.perfect, abundancy,
    div_lt_iff₀ (by exact_mod_cast hA0)] at hb
  exact_mod_cast hb

private lemma cut_lt_sigma {n : ℕ} (hn : 1 < n) : n < σ 1 n := by
  have hn0 : n ≠ 0 := by omega
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩
  have hnn : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩
  have hmem : n ∈ n.divisors.erase 1 := Finset.mem_erase.mpr ⟨hn.ne', hnn⟩
  have hsum : n ≤ ∑ d ∈ n.divisors.erase 1, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) hmem
  rw [sigma_one_apply, ← Finset.sum_erase_add _ _ h1]
  omega

/-- A coprime cut with the stated divisor sum conditions gives a strict cofactor cube bound.
Restricted result; no published source was checked; novelty not verified. -/
theorem lt_cube_of_coprime_cut {N A X Y : ℕ} (h : OddPerfect N) (hN : N = A * (X * Y))
    (hA : Nat.Coprime A (X * Y)) (hXY : Nat.Coprime X Y) (hX : 1 < X) (hY : 1 < Y)
    (hEven : Even (σ 1 A)) (hXX : Nat.Coprime X (σ 1 X)) (hYY : Nat.Coprime Y (σ 1 Y))
    (hXsY : Nat.Coprime X (σ 1 Y)) : N < A ^ 3 := by
  have hX0 : 0 < X := by omega
  have hY0 : 0 < Y := by omega
  have hA0 : 0 < A := Nat.pos_of_dvd_of_pos ⟨X * Y, hN⟩ h.pos
  have hprod := cut_sigma_mul h hN hA hXY
  have hXd : X ∣ σ 1 A * σ 1 X * σ 1 Y := by
    refine ⟨2 * A * Y, ?_⟩
    rw [hprod, hN]
    ring
  have hXS : X ∣ σ 1 A := hXX.dvd_of_dvd_mul_right (hXsY.dvd_of_dvd_mul_right hXd)
  have hX2 : Nat.Coprime X 2 := by
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    intro h2X
    apply h.not_two_dvd
    refine h2X.trans ⟨A * Y, ?_⟩
    rw [hN]
    ring
  obtain ⟨V, hV⟩ := hEven
  have hS : σ 1 A = 2 * V := by omega
  rw [hS] at hXS
  obtain ⟨W, hW⟩ := hX2.dvd_of_dvd_mul_left hXS
  have hSW : σ 1 A = 2 * (X * W) := by rw [hS, hW]
  have hW0 : 0 < W := by
    by_contra hw
    have hz : W = 0 := by omega
    have hs := sigma_pos 1 A hA0.ne'
    simp [hSW, hz] at hs
  have hcancel : W * σ 1 X * σ 1 Y = A * Y := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos two_pos hX0)
    calc
      (2 * X) * (W * σ 1 X * σ 1 Y) = σ 1 A * σ 1 X * σ 1 Y := by rw [hSW]; ring
      _ = 2 * N := hprod
      _ = (2 * X) * (A * Y) := by rw [hN]; ring
  have hXY1 : 1 < X * Y := by
    have hlt := Nat.mul_lt_mul_of_pos_left hY hX0
    rw [mul_one] at hlt
    exact hX.trans hlt
  have hdef := cut_sigma_lt_two_mul h hN hXY1
  have hWXA : X * W < A := by omega
  have hXle : X ≤ X * W := Nat.le_of_dvd (Nat.mul_pos hX0 hW0) ⟨W, rfl⟩
  have hXlt : X < A := hXle.trans_lt hWXA
  have hM0 : 0 < W * σ 1 X := Nat.mul_pos hW0 (sigma_pos 1 X hX0.ne')
  have hM : W * σ 1 X < A := by
    apply Nat.lt_of_mul_lt_mul_right (a := Y)
    calc
      W * σ 1 X * Y < W * σ 1 X * σ 1 Y :=
        Nat.mul_lt_mul_of_pos_left (cut_lt_sigma hY) hM0
      _ = A * Y := hcancel
  have hYd : Y ∣ W * σ 1 X :=
    hYY.dvd_of_dvd_mul_right ⟨A, hcancel.trans (mul_comm A Y)⟩
  have hYlt : Y < A := (Nat.le_of_dvd hM0 hYd).trans_lt hM
  have hcut : X * Y < A * A :=
    (Nat.mul_lt_mul_of_pos_right hXlt hY0).trans (Nat.mul_lt_mul_of_pos_left hYlt hA0)
  calc
    N = A * (X * Y) := hN
    _ < A * (A * A) := Nat.mul_lt_mul_of_pos_left hcut hA0
    _ = A ^ 3 := by ring

private lemma cut_odd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : Even e) : Odd (σ 1 (p ^ e)) := by
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rw [sigma_one_apply_prime_pow hp, Nat.odd_iff, Finset.sum_nat_mod]
  have hpow : ∀ i ∈ Finset.range (e + 1), p ^ i % 2 = 1 := fun i _ => by
    rw [Nat.pow_mod, hpo, one_pow, Nat.one_mod]
  rw [Finset.sum_congr rfl hpow, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  obtain ⟨j, rfl⟩ := he
  omega

private lemma cut_coprime_powers {p q e a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : Nat.Coprime (p ^ e) (q ^ a) :=
  ((Nat.coprime_primes hp hq).mpr hpq).pow e a

private lemma cut_prime_pow_one_lt {N p : ℕ} (h : OddPerfect N) (hp : p.Prime)
    (hpN : p ∣ N) : 1 < p ^ N.factorization p := by
  have he := (hp.dvd_iff_one_le_factorization h.ne_zero).mp hpN
  exact hp.one_lt.trans_le (Nat.le_self_pow (by omega) p)

private lemma cut_even_pair {N p q : ℕ} (h : OddPerfect N) (hp : p.Prime) (hq : q.Prime)
    (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q)
    (he : Even (N.factorization p)) (ha : Even (N.factorization q)) :
    ∃ A, N / (q ^ N.factorization q * p ^ N.factorization p) = A ∧
      N = A * (p ^ N.factorization p * q ^ N.factorization q) ∧ 0 < A ∧
      Nat.Coprime A (p ^ N.factorization p * q ^ N.factorization q) ∧ Even (σ 1 A) := by
  set N1 := ordCompl[q] N with hN1
  have hN1z : N1 ≠ 0 := (Nat.ordCompl_pos q h.ne_zero).ne'
  have hf : N1.factorization p = N.factorization p := by
    rw [hN1, Nat.factorization_ordCompl, Finsupp.erase_ne hpq]
  let A := ordCompl[p] N1
  have hA0 : 0 < A := Nat.ordCompl_pos p hN1z
  have hN1eq : p ^ N.factorization p * A = N1 := by
    rw [← hf]
    exact Nat.ordProj_mul_ordCompl_eq_self N1 p
  have hNeq : q ^ N.factorization q * N1 = N := Nat.ordProj_mul_ordCompl_eq_self N q
  have hcp : Nat.Coprime p A := Nat.coprime_ordCompl hp hN1z
  have hcq : Nat.Coprime q A :=
    Nat.Coprime.coprime_dvd_right (Nat.ordCompl_dvd N1 p) (Nat.coprime_ordCompl hq h.ne_zero)
  have hA : Nat.Coprime A (p ^ N.factorization p * q ^ N.factorization q) :=
    (hcp.symm.pow_right _).mul_right (hcq.symm.pow_right _)
  have hN : N = A * (p ^ N.factorization p * q ^ N.factorization q) := by
    calc
      N = q ^ N.factorization q * N1 := hNeq.symm
      _ = q ^ N.factorization q * (p ^ N.factorization p * A) := by rw [hN1eq]
      _ = A * (p ^ N.factorization p * q ^ N.factorization q) := by ring
  have hAeq : N / (q ^ N.factorization q * p ^ N.factorization p) = A := by
    apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hp.pos _))
    exact hN.trans (congrArg (A * ·) (mul_comm _ _))
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h.not_two_dvd hpN
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact h.not_two_dvd hqN
  have hpodd := cut_odd_sigma_prime_pow hp hp2 he
  have hqodd := cut_odd_sigma_prime_pow hq hq2 ha
  refine ⟨A, hAeq, hN, hA0, hA, ?_⟩
  rcases Nat.even_or_odd (σ 1 A) with hEven | hOdd
  · exact hEven
  · exfalso
    have hprod := cut_sigma_mul h hN hA (cut_coprime_powers hp hq hpq)
    have hmod : (σ 1 A * σ 1 (p ^ N.factorization p) * σ 1 (q ^ N.factorization q)) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.odd_iff.mp hqodd]
      rw [Nat.mul_mod (σ 1 A) (σ 1 (p ^ N.factorization p)), Nat.odd_iff.mp hOdd,
        Nat.odd_iff.mp hpodd]
    rw [hprod] at hmod
    omega

private lemma cut_coprime_sigma_self {p e : ℕ} (hp : p.Prime) :
    Nat.Coprime (p ^ e) (σ 1 (p ^ e)) := by
  apply Nat.Coprime.pow_left
  refine hp.coprime_iff_not_dvd.mpr ?_
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [sigma_prime_pow_mod_self hp e] at hz
  omega

/-- Removing two components whose primes are both three modulo four gives a strict cube bound.
Restricted result; no published source was checked; novelty not verified. -/
theorem lt_complement_cube_of_mod_four_eq_three_pair {N p r : ℕ} (h : OddPerfect N)
    (hp : p.Prime) (hr : r.Prime) (hpN : p ∣ N) (hrN : r ∣ N) (hpr : p ≠ r)
    (hp4 : p % 4 = 3) (hr4 : r % 4 = 3) :
    N < (N / (r ^ N.factorization r * p ^ N.factorization p)) ^ 3 := by
  obtain ⟨s, -, -, hs4, -, hEven⟩ := exists_special_prime h
  have he := hEven p hp (by intro hps; rw [hps] at hp4; omega)
  have hf := hEven r hr (by intro hrs; rw [hrs] at hr4; omega)
  obtain ⟨A, hAeq, hN, -, hA, hAe⟩ := cut_even_pair h hp hr hpN hrN hpr he hf
  rw [hAeq]
  have hX := cut_prime_pow_one_lt h hp hpN
  have hY := cut_prime_pow_one_lt h hr hrN
  have hXY : Nat.Coprime (p ^ N.factorization p) (r ^ N.factorization r) :=
    cut_coprime_powers hp hr hpr
  have hXX : Nat.Coprime (p ^ N.factorization p) (σ 1 (p ^ N.factorization p)) :=
    cut_coprime_sigma_self hp
  have hYY : Nat.Coprime (r ^ N.factorization r) (σ 1 (r ^ N.factorization r)) :=
    cut_coprime_sigma_self hr
  by_cases hd : p ∣ σ 1 (r ^ N.factorization r)
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact r.Prime := ⟨hr⟩
    have hnd : ¬ r ∣ σ 1 (p ^ N.factorization p) := by
      intro hd'
      have hone : legendreSym p r = 1 := legendreSym_eq_one_of_dvd_sigma_even hr hf hd
      have hneg : legendreSym p r = -1 := by
        have hx := legendreSym_receiver_of_dvd_sigma_even (p := p) (r := r)
          (by omega) (by omega) he hd'
        simpa [hp4, hr4] using hx
      rw [hone] at hneg
      norm_num at hneg
    have hN' : N = A * (r ^ N.factorization r * p ^ N.factorization p) :=
      hN.trans (congrArg (A * ·) (mul_comm _ _))
    have hA' : Nat.Coprime A (r ^ N.factorization r * p ^ N.factorization p) := by
      rw [mul_comm (r ^ N.factorization r)]
      exact hA
    exact lt_cube_of_coprime_cut h hN' hA' hXY.symm hY hX hAe hYY hXX
      ((hr.coprime_iff_not_dvd.mpr hnd).pow_left _)
  · exact lt_cube_of_coprime_cut h hN hA hXY hX hY hAe hXX hYY
      ((hp.coprime_iff_not_dvd.mpr hd).pow_left _)

private lemma cut_two_dvd_gcd {A : ℕ} (hEven : Even (σ 1 A)) :
    2 ∣ Nat.gcd (2 * A) (σ 1 A) :=
  Nat.dvd_gcd ⟨A, rfl⟩ hEven.two_dvd

private lemma cut_twice_div_le {m g : ℕ} (hm : 0 < m) (hd : g ∣ m) (hg : 2 ∣ g) :
    2 * (m / g) ≤ m := by
  have hg2 : 2 ≤ g := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hm) hg
  calc
    2 * (m / g) ≤ g * (m / g) := Nat.mul_le_mul_right _ hg2
    _ = m := (mul_comm _ _).trans (Nat.div_mul_cancel hd)

/-- Removing two even exponent components gives the cofactor fifth power bound with factor 54.
Restricted result; no published source was checked; novelty not verified. -/
theorem lt_fifty_four_mul_pow_five_of_even_pair {N p q : ℕ} (h : OddPerfect N)
    (hp : p.Prime) (hq : q.Prime) (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q)
    (he : Even (N.factorization p)) (ha : Even (N.factorization q)) :
    N < 54 * (N / (q ^ N.factorization q * p ^ N.factorization p)) ^ 5 := by
  obtain ⟨A, hAeq, -, hA0, -, hAe⟩ := cut_even_pair h hp hq hpN hqN hpq he ha
  have hbound := lt_mul_complement_normalized h hp hq hpN hqN hpq
  rw [hAeq] at hbound ⊢
  let g := Nat.gcd (2 * A) (σ 1 A)
  have htwice : 2 * (2 * A / g) ≤ 2 * A :=
    cut_twice_div_le (Nat.mul_pos two_pos hA0) (Nat.gcd_dvd_left _ _) (cut_two_dvd_gcd hAe)
  have hU : 2 * A / g ≤ A := by omega
  calc
    N < 54 * A * (2 * A / g) ^ 4 := hbound
    _ ≤ 54 * A * A ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 4)
    _ = 54 * A ^ 5 := by ring

/-- Removing two square components gives a strict cofactor cube bound.
Restricted result; no published source was checked; novelty not verified. -/
theorem lt_complement_cube_of_square_pair {N p q : ℕ} (h : OddPerfect N)
    (hp : p.Prime) (hq : q.Prime) (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q)
    (he : N.factorization p = 2) (ha : N.factorization q = 2) :
    N < (N / (q ^ N.factorization q * p ^ N.factorization p)) ^ 3 := by
  have he' : Even (N.factorization p) := ⟨1, by omega⟩
  have ha' : Even (N.factorization q) := ⟨1, by omega⟩
  obtain ⟨A, hAeq, hN, hA0, -, hAe⟩ := cut_even_pair h hp hq hpN hqN hpq he' ha'
  have hbound := le_mul_complement_sq_of_square_pair h hp hq hpN hqN hpq he ha
  rw [hAeq] at hbound ⊢
  have hX := cut_prime_pow_one_lt h hp hpN
  have hY := cut_prime_pow_one_lt h hq hqN
  have hXY : 1 < p ^ N.factorization p * q ^ N.factorization q := by
    have hlt := Nat.mul_lt_mul_of_pos_left hY (pow_pos hp.pos (N.factorization p))
    rw [mul_one] at hlt
    exact hX.trans hlt
  have hdef := cut_sigma_lt_two_mul h hN hXY
  let g := Nat.gcd (2 * A) (σ 1 A)
  have htwice : 2 * (σ 1 A / g) ≤ σ 1 A :=
    cut_twice_div_le (sigma_pos 1 A hA0.ne') (Nat.gcd_dvd_right _ _) (cut_two_dvd_gcd hAe)
  have hV : σ 1 A / g < A := by omega
  calc
    N ≤ A * (σ 1 A / g) ^ 2 := hbound
    _ < A * A ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hV (by norm_num)) hA0
    _ = A ^ 3 := by ring

end OddPerfect

#print axioms OddPerfect.lt_cube_of_coprime_cut
#print axioms OddPerfect.lt_complement_cube_of_mod_four_eq_three_pair
#print axioms OddPerfect.lt_fifty_four_mul_pow_five_of_even_pair
#print axioms OddPerfect.lt_complement_cube_of_square_pair
