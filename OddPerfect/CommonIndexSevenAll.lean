import OddPerfect.CommonIndexForcedLow
import OddPerfect.CommonIndexForcedHigh
import OddPerfect.CommonIndexSupportCount

/-!
# Common index bounds of seven and eight

Setting: N = q^a m^2 odd perfect and a prime l that divides e + 1 for every ordinary exponent e.
This module joins the bounds of the single primes with the landed range theorems.
Not covered by the bound seven: l below 29, l = 31, l = 149 when 149 is the special prime
(six there), l above 331 (other modules give six there under conditions).
These gaps are limits of the certificates, not statements about those primes.
A common index prime is not known to exist for an odd perfect number; the number of prime
factors of the Euler index stays unbounded above and the family is not excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- The Euler index has at least seven distinct prime factors for a common index prime
from 29 through 331, with the stated exceptions.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_le_331
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl29 : 29 ≤ l) (hl331 : l ≤ 331)
    (hl31 : l ≠ 31) (h149 : l = 149 → q ≠ 149)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hl29eq : l = 29
  · subst l
    exact seven_le_card_primeFactors_eulerIndex_of_common_index_29 h hq hN hqm hdiv
  by_cases hmem : l ∈ [53, 97, 149, 211, 293]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact seven_le_card_primeFactors_eulerIndex_of_common_index_53 h hq hN hqm hdiv
    · have hcard := eight_le_card_primeFactors_eulerIndex_of_common_index_97 h hq hN hqm hdiv
      omega
    · exact seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne h hq hN hqm
        (Ne.symm (h149 rfl)) hdiv
    · exact seven_le_card_primeFactors_eulerIndex_of_common_index_211 h hq hN hqm hdiv
    · have hcard := eight_le_card_primeFactors_eulerIndex_of_common_index_293 h hq hN hqm hdiv
      omega
  have hl37 : 37 ≤ l := by
    by_contra hlt
    have hsmall : l = 30 ∨ l = 32 ∨ l = 33 ∨ l = 34 ∨ l = 35 ∨ l = 36 := by omega
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ Nat.Prime 30) hl
    · exact (by decide : ¬ Nat.Prime 32) hl
    · exact (by decide : ¬ Nat.Prime 33) hl
    · exact (by decide : ¬ Nat.Prime 34) hl
    · exact (by decide : ¬ Nat.Prime 35) hl
    · exact (by decide : ¬ Nat.Prime 36) hl
  exact seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37_of_count
    h hq hN hqm hl hl37 hl331 hmem hdiv

/-- The Euler index has at least eight distinct prime factors for each listed common index prime.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_forced
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hmem : l ∈ [41, 67, 71, 73, 79, 83, 89, 97, 103, 107, 113, 127, 131, 139, 151,
      167, 173, 179, 191, 233, 239, 251, 263, 271, 277, 281, 293, 307, 311, 331])
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hl41 : l = 41
  · subst l
    exact eight_le_card_primeFactors_eulerIndex_of_common_index_41 h hq hN hqm hdiv
  by_cases hl89 : l = 89
  · subst l
    exact eight_le_card_primeFactors_eulerIndex_of_common_index_89 h hq hN hqm hdiv
  by_cases hl97 : l = 97
  · subst l
    exact eight_le_card_primeFactors_eulerIndex_of_common_index_97 h hq hN hqm hdiv
  by_cases hl113 : l = 113
  · subst l
    have hcard := nine_le_card_primeFactors_eulerIndex_of_common_index_113 h hq hN hqm hdiv
    omega
  by_cases hl139 : l = 139
  · subst l
    exact eight_le_card_primeFactors_eulerIndex_of_common_index_139 h hq hN hqm hdiv
  by_cases hl233 : l = 233
  · subst l
    exact eight_le_card_primeFactors_eulerIndex_of_common_index_233 h hq hN hqm hdiv
  by_cases hl293 : l = 293
  · subst l
    exact eight_le_card_primeFactors_eulerIndex_of_common_index_293 h hq hN hqm hdiv
  have hcount : l ∈ [67, 71, 73, 79, 83, 103, 107, 127, 131, 151, 167, 173, 179, 191, 239,
      251, 263, 271, 277, 281, 307, 311, 331] := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, hl41, hl89, hl97, hl113, hl139,
      hl233, hl293, false_or] using hmem
  exact eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_count h hq hN hqm hcount hdiv

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_le_331
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_forced
