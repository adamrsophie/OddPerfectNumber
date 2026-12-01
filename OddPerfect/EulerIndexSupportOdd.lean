import OddPerfect.EulerIndexSupportTransfer

/-!
# Euler index support from odd exponents

Odd exponents in half the special divisor sum force the Euler index to contain every
prime factor of the square part. Squarefreeness gives a sufficient condition.

Statements about a hypothetical odd perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma odd_half_sigma_mul_euler_index {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (σ 1 (q ^ a) / 2) * eulerIndex q a m = m ^ 2 := by
  rw [sigma_special_div_two h hq hN hqm]
  exact (mul_comm _ _).trans (Nat.mul_div_cancel' (eulerIndex_dvd_sq h hq hN hqm))

/-- If every prime in half the special divisor sum has odd exponent, the Euler index and
the square part have the same prime factors.
Restricted result; no published source was checked; novelty not verified. -/
theorem primeFactors_eulerIndex_eq_of_odd_factorization_half_sigma {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hodd : ∀ p ∈ (σ 1 (q ^ a) / 2).primeFactors, Odd ((σ 1 (q ^ a) / 2).factorization p)) :
    (eulerIndex q a m).primeFactors = m.primeFactors := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hqm (dvd_zero q)
  have hmul := odd_half_sigma_mul_euler_index h hq hN hqm
  have hH0 : σ 1 (q ^ a) / 2 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hmul
    exact (pow_ne_zero 2 hm) hmul.symm
  have hJ0 : eulerIndex q a m ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    exact (pow_ne_zero 2 hm) hmul.symm
  apply le_antisymm
  · intro p hpJ
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpJ
    have hpm := hp.dvd_of_dvd_pow (hd.trans (eulerIndex_dvd_sq h hq hN hqm))
    exact Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩
  · intro p hpm
    by_contra hpJ
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpm
    have hdJ : ¬ p ∣ eulerIndex q a m := fun hdJ =>
      hpJ (Nat.mem_primeFactors.mpr ⟨hp, hdJ, hJ0⟩)
    have hval : (σ 1 (q ^ a) / 2).factorization p = 2 * m.factorization p := by
      have he := congrArg (fun n : ℕ => n.factorization p) hmul
      change ((σ 1 (q ^ a) / 2) * eulerIndex q a m).factorization p =
        (m ^ 2).factorization p at he
      rw [Nat.factorization_mul hH0 hJ0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hdJ, add_zero, pow_two,
        Nat.factorization_mul hm hm, Finsupp.add_apply, ← two_mul] at he
      exact he
    have hpos := (hp.dvd_iff_one_le_factorization hm).mp hd
    have hdH : p ∣ σ 1 (q ^ a) / 2 := (hp.dvd_iff_one_le_factorization hH0).mpr (by
      rw [hval]
      omega)
    have hpH := Nat.mem_primeFactors.mpr ⟨hp, hdH, hH0⟩
    exact Nat.not_even_iff_odd.mpr (hodd p hpH)
      ⟨m.factorization p, by rw [hval, two_mul]⟩

/-- Odd exponents in half the special divisor sum force at least six prime factors in
the Euler index.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_odd_factorization_half_sigma {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hodd : ∀ p ∈ (σ 1 (q ^ a) / 2).primeFactors, Odd ((σ 1 (q ^ a) / 2).factorization p)) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  have hfilter : ((σ 1 (q ^ a) / 2).primeFactors.filter
      fun p => Even ((σ 1 (q ^ a) / 2).factorization p)) = ∅ := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpH, heven⟩ := Finset.mem_filter.mp hp
      exact (Nat.not_even_iff_odd.mpr (hodd p hpH) heven).elim
    · intro hp
      simp at hp
  have hcard := card_primeFactors_le_eulerIndex_add_half_sigma h hq hN hqm
  rw [hfilter, Finset.card_empty, add_zero] at hcard
  have hseven := seven_le_card_primeFactors h
  omega

/-- A squarefree half divisor sum of the special component forces at least six prime
factors in the Euler index.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_squarefree_half_sigma {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hsf : Squarefree (σ 1 (q ^ a) / 2)) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  apply six_le_card_primeFactors_eulerIndex_of_odd_factorization_half_sigma h hq hN hqm
  intro p hpH
  obtain ⟨hp, hd, hH0⟩ := Nat.mem_primeFactors.mp hpH
  have hpos := (hp.dvd_iff_one_le_factorization hH0).mp hd
  have hone : (σ 1 (q ^ a) / 2).factorization p = 1 := by
    by_contra hne
    have htwo : 2 ≤ (σ 1 (q ^ a) / 2).factorization p := by omega
    have hpow := (hp.pow_dvd_iff_le_factorization hH0).mpr htwo
    have hunit := hsf p (by simpa only [pow_two] using hpow)
    exact hp.ne_one (Nat.isUnit_iff.mp hunit)
  rw [hone]
  exact odd_one

/-- With special exponent one, squarefreeness of `(q + 1) / 2` forces at least six prime
factors in the Euler index.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_special_exponent_one_of_squarefree {N q m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ 1 * m ^ 2) (hqm : ¬ q ∣ m)
    (hsf : Squarefree ((q + 1) / 2)) :
    6 ≤ (eulerIndex q 1 m).primeFactors.card := by
  have hsigma : σ 1 (q ^ 1) = q + 1 := by
    rw [sigma_one_apply_prime_pow hq]
    simp [Finset.sum_range_succ, add_comm]
  apply six_le_card_primeFactors_eulerIndex_of_squarefree_half_sigma h hq hN hqm
  rw [hsigma]
  exact hsf

/-- With special component `13 ^ 1`, the Euler index has at least six prime factors.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_special_thirteen_one {N m : ℕ}
    (h : OddPerfect N) (hN : N = 13 ^ 1 * m ^ 2) (hm : ¬ 13 ∣ m) :
    6 ≤ (eulerIndex 13 1 m).primeFactors.card := by
  have hsf : Squarefree ((13 + 1) / 2 : ℕ) := (show Nat.Prime 7 by norm_num).squarefree
  exact six_le_card_primeFactors_eulerIndex_of_special_exponent_one_of_squarefree
    h (by norm_num) hN hm hsf

end OddPerfect

#print axioms OddPerfect.primeFactors_eulerIndex_eq_of_odd_factorization_half_sigma
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_odd_factorization_half_sigma
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_squarefree_half_sigma
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_exponent_one_of_squarefree
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_thirteen_one
