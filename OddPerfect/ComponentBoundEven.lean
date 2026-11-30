import OddPerfect.SpecialPrime
import OddPerfect.Abundancy

/-!
# Bounds for two even exponent components of an odd perfect number

Let `p ^ e` and `q ^ a` be distinct prime power components of an odd perfect number `N`,
with even exponents, and let `A = N / (q ^ a * p ^ e)`. Then
`p ^ e < (p - 1) * A * σ(A)` and `p ^ e < 4 * A ^ 4`.

Both component divisor sums are odd, so multiplicativity makes `σ(A)` even.
This strengthens the integer coefficient estimates in the component argument.
The second bound also uses the deficiency of the proper divisor `A`.
Neither result bounds `N` or decides existence.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- The geometric identity `(p - 1) * σ(p ^ e) + 1 = p ^ (e + 1)`. -/
private lemma compEven_pred_mul_sigma_add_one {p e : ℕ} (hp : p.Prime) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  have h1 := hp.one_lt
  rw [sigma_one_apply_prime_pow hp, mul_comm]
  have := geom_sum_mul_add (p - 1) (e + 1)
  rwa [Nat.sub_add_cancel h1.le] at this

/-- `σ(p ^ e)` is odd for an odd prime `p` and an even exponent `e`. -/
private lemma compEven_odd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : Even e) :
    Odd (σ 1 (p ^ e)) := by
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rw [sigma_one_apply_prime_pow hp, Nat.odd_iff, Finset.sum_nat_mod]
  have : ∀ i ∈ Finset.range (e + 1), p ^ i % 2 = 1 := fun i _ => by
    rw [Nat.pow_mod, hpo, one_pow, Nat.one_mod]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  obtain ⟨j, rfl⟩ := he
  omega

/-- A proper divisor of an odd perfect number is deficient. -/
private lemma compEven_sigma_lt_two_mul {N d : ℕ} (h : OddPerfect N) (hd : d ∣ N)
    (hne : d ≠ N) :
    σ 1 d < 2 * d := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd h.pos
  have h1 := abundancy_lt_of_dvd_of_ne h.ne_zero hd hne
  rw [(perfect_iff_abundancy_eq_two h.pos).mp h.perfect, abundancy,
    div_lt_iff₀ (by exact_mod_cast hd0)] at h1
  exact_mod_cast h1

/-- The integer core uses the evenness of `S` in both coefficient estimates. -/
private lemma compEven_core_int {p q A S X R J T Q s : ℤ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hA : 1 ≤ A) (hS : 1 ≤ S) (hX : 1 ≤ X)
    (hT : 1 ≤ T) (hJ : 1 ≤ J) (h1 : R * S = Q * J) (h2 : (Q + T) * J = 2 * A * X)
    (h3 : (p - 1) * R + 1 = p * X) (hQ : (q - 1) * T + 1 = Q)
    (hJle : J ≤ A * S) (hK : 2 * A * (p - 1) - p * S ≠ 0) (hS2 : S = 2 * s) :
    X < (p - 1) * A * S := by
  set K := 2 * A * (p - 1) - p * S with hKdef
  set k := A * (p - 1) - p * s with hk
  have hK2 : K = 2 * k := by
    rw [hKdef, hk, hS2]
    ring
  have E1 : (p - 1) * T * J = K * X + S := by
    rw [hKdef]
    linear_combination (p - 1) * h2 + (p - 1) * h1 - S * h3
  have E2 : (2 * A * (p - 1) - q * K) * X = q * S + (p - 1) * J := by
    linear_combination -(p - 1) * h2 + q * E1 - (p - 1) * J * hQ
  have hp0 : 0 < p - 1 := by omega
  have hq0 : 0 < q := by omega
  have hS0 : 0 < S := by omega
  have hX0 : 0 ≤ X := by omega
  have hJ0 : 0 < J := by omega
  rcases lt_trichotomy K 0 with hneg | hzero | hpos
  · have hKle : K ≤ -2 := by omega
    have hKX := mul_le_mul_of_nonneg_right hKle hX0
    have hLeft : 0 < (p - 1) * T * J := mul_pos (mul_pos hp0 (by omega)) hJ0
    have hXS : X < S := by linarith only [E1, hLeft, hKX, hX]
    have hPA : 1 ≤ (p - 1) * A := by
      have hmul := mul_le_mul_of_nonneg_left hA hp0.le
      rw [mul_one] at hmul
      linarith only [hp, hmul]
    have hle := mul_le_mul_of_nonneg_right hPA hS0.le
    rw [one_mul] at hle
    exact hXS.trans_le hle
  · exact absurd hzero hK
  · have hKle : 2 ≤ K := by omega
    set c := 2 * A * (p - 1) - q * K with hc
    change c * X = q * S + (p - 1) * J at E2
    have hcEven : c = 2 * (A * (p - 1) - q * k) := by
      rw [hc, hK2]
      ring
    have hrhs : 0 < q * S + (p - 1) * J :=
      add_pos (mul_pos hq0 hS0) (mul_pos hp0 hJ0)
    have hcpos : 0 < c := by
      by_contra hnot
      have hle := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnot) hX0
      linarith only [hle, E2, hrhs]
    have hc2 : 2 ≤ c := by omega
    have hqK := mul_le_mul_of_nonneg_right hKle hq0.le
    rw [mul_comm K q] at hqK
    have hqle : q ≤ A * (p - 1) - 1 := by linarith only [hqK, hc2, hc]
    have hqS := mul_le_mul_of_nonneg_right hqle hS0.le
    have hJbound := mul_le_mul_of_nonneg_left hJle hp0.le
    have hXc := mul_le_mul_of_nonneg_right hc2 hX0
    have hsum : (A * (p - 1) - 1) * S + (p - 1) * (A * S) =
        2 * ((p - 1) * A * S) - S := by ring
    linarith only [E2, hXc, hqS, hJbound, hsum, hS]

/-- The natural number form of the core. -/
private lemma compEven_core_nat {p q A S X R J T Q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hA : 1 ≤ A) (hS : 1 ≤ S) (hX : 1 ≤ X) (hT : 1 ≤ T) (hJ : 1 ≤ J)
    (h1 : R * S = Q * J) (h2 : (Q + T) * J = 2 * A * X)
    (h3 : (p - 1) * R + 1 = p * X) (hQ : (q - 1) * T + 1 = Q)
    (hJle : J ≤ A * S) (hK : 2 * A * (p - 1) ≠ p * S) (hSeven : Even S) :
    X < (p - 1) * A * S := by
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  obtain ⟨s, hs⟩ := hSeven
  have hS2 : S = 2 * s := by omega
  clear hs
  zify [hp1, hq1] at *
  exact compEven_core_int hp hq hA hS hX hT hJ h1 h2 h3 hQ hJle
    (by intro h; exact hK (by linarith)) hS2

/-- The component bound for abstract parts `q ^ a`, `p ^ e`, `A`. -/
private lemma compEven_core {p q a e A : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (ha : 1 ≤ a) (he : Even e) (haEven : Even a)
    (hpA : Nat.Coprime p A) (hA0 : 0 < A)
    (hsig : σ 1 (q ^ a) * (σ 1 (p ^ e) * σ 1 A) = 2 * (q ^ a * (p ^ e * A))) :
    p ^ e < (p - 1) * A * σ 1 A := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hRodd : Odd (σ 1 (p ^ e)) := compEven_odd_sigma_prime_pow hp hp2 he
  have hQodd : Odd (σ 1 (q ^ a)) := compEven_odd_sigma_prime_pow hq hq2 haEven
  have hSeven : Even (σ 1 A) := by
    rcases Nat.even_or_odd (σ 1 A) with hEven | hOdd
    · exact hEven
    · exfalso
      have hRSmod : (σ 1 (p ^ e) * σ 1 A) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.odd_iff.mp hRodd, Nat.odd_iff.mp hOdd]
      have hprodmod : (σ 1 (q ^ a) * (σ 1 (p ^ e) * σ 1 A)) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.odd_iff.mp hQodd, hRSmod]
      rw [hsig] at hprodmod
      omega
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hcopQ : Nat.Coprime (q ^ (b + 1)) (σ 1 (q ^ (b + 1))) :=
    ((coprime_sigma_prime_pow hq (b + 1)).pow_right (b + 1)).symm
  have hQdvd : q ^ (b + 1) ∣ σ 1 (p ^ e) * σ 1 A := by
    refine hcopQ.dvd_of_dvd_mul_right ⟨2 * (p ^ e * A), ?_⟩
    calc σ 1 (p ^ e) * σ 1 A * σ 1 (q ^ (b + 1))
        = σ 1 (q ^ (b + 1)) * (σ 1 (p ^ e) * σ 1 A) := mul_comm _ _
      _ = 2 * (q ^ (b + 1) * (p ^ e * A)) := hsig
      _ = q ^ (b + 1) * (2 * (p ^ e * A)) := by ring
  obtain ⟨J, hJ⟩ := hQdvd
  have hS0 : 0 < σ 1 A := sigma_pos 1 A hA0.ne'
  have hR0 : 0 < σ 1 (p ^ e) := sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)
  have hQ0 : 0 < q ^ (b + 1) := pow_pos hq.pos _
  have hT0 : 0 < σ 1 (q ^ b) := sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)
  have hX0 : 0 < p ^ e := pow_pos hp.pos _
  have hJ0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · rw [h0, mul_zero] at hJ
      exact absurd hJ (Nat.mul_pos hR0 hS0).ne'
    · exact h0
  have hσQ : σ 1 (q ^ (b + 1)) = q ^ (b + 1) + σ 1 (q ^ b) := by
    rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
      Finset.sum_range_succ _ (b + 1)]
    exact add_comm _ _
  have hQT : (q - 1) * σ 1 (q ^ b) + 1 = q ^ (b + 1) := compEven_pred_mul_sigma_add_one hq
  have hR : (p - 1) * σ 1 (p ^ e) + 1 = p * p ^ e := by
    rw [compEven_pred_mul_sigma_add_one hp, pow_succ, mul_comm]
  have h2 : (q ^ (b + 1) + σ 1 (q ^ b)) * J = 2 * A * p ^ e := by
    have : q ^ (b + 1) * ((q ^ (b + 1) + σ 1 (q ^ b)) * J) = q ^ (b + 1) * (2 * A * p ^ e) := by
      calc q ^ (b + 1) * ((q ^ (b + 1) + σ 1 (q ^ b)) * J)
          = σ 1 (q ^ (b + 1)) * (q ^ (b + 1) * J) := by rw [hσQ]; ring
        _ = σ 1 (q ^ (b + 1)) * (σ 1 (p ^ e) * σ 1 A) := by rw [hJ]
        _ = 2 * (q ^ (b + 1) * (p ^ e * A)) := hsig
        _ = q ^ (b + 1) * (2 * A * p ^ e) := by ring
    exact Nat.eq_of_mul_eq_mul_left hQ0 this
  -- `J` divides `2 * A * σ(A)`
  have hcopXR : Nat.Coprime (p ^ e) (σ 1 (p ^ e)) :=
    ((coprime_sigma_prime_pow hp e).pow_right e).symm
  have hJd : J ∣ 2 * A * σ 1 A := by
    have d1 : J ∣ 2 * A * σ 1 A * p ^ e := by
      have : J ∣ 2 * A * p ^ e := ⟨q ^ (b + 1) + σ 1 (q ^ b), by rw [← h2]; ring⟩
      exact this.trans ⟨σ 1 A, by ring⟩
    have d2 : J ∣ 2 * A * σ 1 A * σ 1 (p ^ e) := by
      have : J ∣ σ 1 (p ^ e) * σ 1 A := ⟨q ^ (b + 1), by rw [hJ]; ring⟩
      exact this.trans ⟨2 * A, by ring⟩
    have := Nat.dvd_gcd d1 d2
    rwa [Nat.gcd_mul_left, show Nat.gcd (p ^ e) (σ 1 (p ^ e)) = 1 from hcopXR, mul_one] at this
  -- Oddness of the divisor sum of `p ^ e` excludes equality.
  have hJne : J ≠ 2 * A * σ 1 A := by
    intro hJeq
    rw [hJeq] at hJ
    have hR2 : σ 1 (p ^ e) = 2 * (q ^ (b + 1) * A) := by
      apply Nat.eq_of_mul_eq_mul_right hS0
      rw [hJ]
      ring
    rw [hR2] at hRodd
    exact (Nat.not_even_iff_odd.mpr hRodd) (even_two_mul _)
  have hJle : J ≤ A * σ 1 A := by
    obtain ⟨c, hc⟩ := hJd
    have hpos : 0 < 2 * A * σ 1 A := Nat.mul_pos (Nat.mul_pos two_pos hA0) hS0
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact absurd hc hpos.ne'
    have hc1 : c ≠ 1 := by
      rintro rfl
      rw [mul_one] at hc
      exact hJne hc.symm
    have hc2 : 2 ≤ c := by omega
    have := Nat.mul_le_mul_left J hc2
    linarith
  -- `2 * A * (p - 1) ≠ p * σ(A)`
  have hKnat : 2 * A * (p - 1) ≠ p * σ 1 A := by
    intro hK
    have hdvd : p ∣ 2 * A * (p - 1) := ⟨σ 1 A, hK⟩
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h' | h'
    · rcases (Nat.Prime.dvd_mul hp).mp h' with h'' | h''
      · have := Nat.le_of_dvd two_pos h''
        omega
      · exact (hp.coprime_iff_not_dvd.mp hpA) h''
    · have := Nat.le_of_dvd (by omega) h'
      omega
  exact compEven_core_nat hp3 hq3 hA0 hS0 hX0 hT0 hJ0 hJ h2 hR hQT hJle hKnat hSeven

/-- The decomposition `N = q ^ a * (p ^ e * A)` and the divisor sum equation. -/
private lemma compEven_setup {N p q : ℕ} (h : OddPerfect N) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ∃ A, N / (q ^ N.factorization q * p ^ N.factorization p) = A ∧
      N = q ^ N.factorization q * (p ^ N.factorization p * A) ∧ 0 < A ∧ Nat.Coprime p A ∧
      σ 1 (q ^ N.factorization q) * (σ 1 (p ^ N.factorization p) * σ 1 A) =
        2 * (q ^ N.factorization q * (p ^ N.factorization p * A)) := by
  set N1 := ordCompl[q] N with hN1
  have hN1z : N1 ≠ 0 := (Nat.ordCompl_pos q h.ne_zero).ne'
  have hf : N1.factorization p = N.factorization p := by
    rw [hN1, Nat.factorization_ordCompl, Finsupp.erase_ne hpq]
  set A := ordCompl[p] N1 with hA
  have hA0 : 0 < A := Nat.ordCompl_pos p hN1z
  have hN1eq : p ^ N.factorization p * A = N1 := by
    rw [← hf]
    exact Nat.ordProj_mul_ordCompl_eq_self N1 p
  have hNeq : q ^ N.factorization q * N1 = N := Nat.ordProj_mul_ordCompl_eq_self N q
  have hcq : Nat.Coprime q N1 := Nat.coprime_ordCompl hq h.ne_zero
  have hcp : Nat.Coprime p A := Nat.coprime_ordCompl hp hN1z
  have hN : N = q ^ N.factorization q * (p ^ N.factorization p * A) := by rw [hN1eq, hNeq]
  have hsigXA : σ 1 (p ^ N.factorization p * A) = σ 1 (p ^ N.factorization p) * σ 1 A :=
    isMultiplicative_sigma.map_mul_of_coprime (hcp.pow_left _)
  have hcQ : Nat.Coprime (q ^ N.factorization q) (p ^ N.factorization p * A) := by
    rw [hN1eq]
    exact hcq.pow_left _
  have hsigN : σ 1 N = σ 1 (q ^ N.factorization q) * σ 1 (p ^ N.factorization p * A) := by
    have := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcQ
    rw [← hN] at this
    exact this
  refine ⟨A, ?_, hN, hA0, hcp, ?_⟩
  · refine Nat.div_eq_of_eq_mul_left
      (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hp.pos _)) ?_
    calc N = q ^ N.factorization q * (p ^ N.factorization p * A) := hN
      _ = A * (q ^ N.factorization q * p ^ N.factorization p) := by ring
  · rw [← hsigXA, ← hsigN, h.sigma_eq, ← hN]

/-- For two distinct prime factors `p`, `q` of an odd perfect number `N`, both of even
exponent, let `A = N / (q ^ a * p ^ e)`. Then `p ^ e < (p - 1) * A * σ(A)`.
This result does not bound `N` and does not decide existence.
No published source was checked; novelty not verified. -/
theorem component_lt_mul_of_even_pair {N p q : ℕ} (h : OddPerfect N) (hp : p.Prime)
    (hq : q.Prime) (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q)
    (he : Even (N.factorization p)) (ha : Even (N.factorization q)) :
    p ^ N.factorization p <
      (p - 1) * (N / (q ^ N.factorization q * p ^ N.factorization p)) *
        σ 1 (N / (q ^ N.factorization q * p ^ N.factorization p)) := by
  obtain ⟨A, hAdef, -, hA0, hcp, hsig⟩ := compEven_setup h hp hq hpq
  rw [hAdef]
  have ha1 : 1 ≤ N.factorization q := (hq.dvd_iff_one_le_factorization h.ne_zero).mp hqN
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h.not_two_dvd hpN
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact h.not_two_dvd hqN
  exact compEven_core hp hq hp2 hq2 ha1 he ha hcp hA0 hsig

/-- With the notation of `component_lt_mul_of_even_pair`, `p ^ e < 4 * A ^ 4`.
This result does not bound `N` and does not decide existence.
No published source was checked; novelty not verified. -/
theorem component_lt_four_mul_pow_four_of_even_pair {N p q : ℕ} (h : OddPerfect N)
    (hp : p.Prime) (hq : q.Prime) (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q)
    (he : Even (N.factorization p)) (ha : Even (N.factorization q)) :
    p ^ N.factorization p <
      4 * (N / (q ^ N.factorization q * p ^ N.factorization p)) ^ 4 := by
  have h1 := component_lt_mul_of_even_pair h hp hq hpN hqN hpq he ha
  obtain ⟨A, hAdef, hN, hA0, -, -⟩ := compEven_setup h hp hq hpq
  rw [hAdef] at h1 ⊢
  set X := p ^ N.factorization p
  have he1 : 1 ≤ N.factorization p := (hp.dvd_iff_one_le_factorization h.ne_zero).mp hpN
  have ha1 : 1 ≤ N.factorization q := (hq.dvd_iff_one_le_factorization h.ne_zero).mp hqN
  have he2 : 2 ≤ N.factorization p := by
    obtain ⟨j, hj⟩ := he
    omega
  have hX2 : p ^ 2 ≤ X := Nat.pow_le_pow_right hp.pos he2
  have hQ2 : 2 ≤ q ^ N.factorization q :=
    le_trans hq.two_le (Nat.le_self_pow (by omega) q)
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ hp.pos
  have hAN : A ∣ N := (dvd_mul_of_dvd_right (dvd_mul_left A _) _).trans (dvd_of_eq hN.symm)
  have hAlt : A < N := by
    have hle := Nat.mul_le_mul hQ2 (Nat.mul_le_mul hX1 (le_refl A))
    have hlt : A < q ^ N.factorization q * (X * A) := by linarith only [hA0, hle]
    exact lt_of_lt_of_eq hlt hN.symm
  have hSA : σ 1 A < 2 * A := compEven_sigma_lt_two_mul h hAN hAlt.ne
  have hpPred : 0 < p - 1 := by have := hp.two_le; omega
  have hpPredLt : p - 1 < p := by have := hp.two_le; omega
  have hXlt : X < 2 * (p - 1) * A ^ 2 := calc
    X < (p - 1) * A * σ 1 A := h1
    _ < (p - 1) * A * (2 * A) := Nat.mul_lt_mul_of_pos_left hSA (Nat.mul_pos hpPred hA0)
    _ = 2 * (p - 1) * A ^ 2 := by ring
  have hpp : (p - 1) * (p - 1) < X :=
    (Nat.mul_self_lt_mul_self hpPredLt).trans_le (by simpa only [pow_two] using hX2)
  have hsq : X * X < X * (4 * A ^ 4) := calc
    X * X < (2 * (p - 1) * A ^ 2) * (2 * (p - 1) * A ^ 2) :=
      Nat.mul_self_lt_mul_self hXlt
    _ = ((p - 1) * (p - 1)) * (4 * A ^ 4) := by ring
    _ < X * (4 * A ^ 4) :=
      Nat.mul_lt_mul_of_pos_right hpp (Nat.mul_pos (by norm_num) (pow_pos hA0 4))
  exact lt_of_not_ge fun hge => (not_le_of_gt hsq) (Nat.mul_le_mul_left X hge)

end OddPerfect

#print axioms OddPerfect.component_lt_mul_of_even_pair
#print axioms OddPerfect.component_lt_four_mul_pow_four_of_even_pair
