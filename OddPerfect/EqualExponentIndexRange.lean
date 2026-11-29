import OddPerfect.CommonIndexSupportRange
import OddPerfect.EqualExponentSupportAll
import OddPerfect.EqualExponentSpecialTwoTwentyOne

/-!
# Euler index bounds for equal ordinary exponents

Let `N = q ^ a * m ^ 2` be odd perfect with special prime `q` and `q ∤ m`. Let `l` be
an odd prime and suppose each ordinary exponent equals `l - 1`. Then `l` divides each
ordinary exponent plus one.

For every special exponent, the Euler index has at least eight distinct prime factors
at `l = 179, 263, 271`, at least seven at `l = 223`, and at least six at every odd
prime `l ≤ 331`. At most five distinct prime factors force `331 < l` and `221 < a`.

The range restriction on `l` depends on the number of prime factors of the Euler index.
Unconditional bounds on the special exponent and on that number remain open here, as
does exclusion of the equal exponent family.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect

/-- Eight distinct prime factors of the Euler index for `l = 179, 263, 271`, for every
special exponent. This bound leaves other index primes outside its scope.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l = 179 ∨ l = 263 ∨ l = 271)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  have hl1 : 1 ≤ l := by
    rcases hl with h179 | h263 | h271 <;> omega
  have hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1 := by
    intro p hp hpq
    simpa only [hexp p hp hpq, Nat.sub_add_cancel hl1] using (dvd_rfl : l ∣ l)
  rcases hl with rfl | rfl | rfl
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_179 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_263 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_271 h hq hN hqm hdiv

/-- Seven distinct prime factors of the Euler index for `l = 223`, for every special
exponent. This bound leaves other index primes outside its scope.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_equal_exponents_223 {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 223 - 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  apply seven_le_card_primeFactors_eulerIndex_of_common_index_223 h hq hN hqm
  intro p hp hpq
  have h223 : 1 ≤ (223 : ℕ) := by decide
  simpa only [hexp p hp hpq, Nat.sub_add_cancel h223] using (dvd_rfl : (223 : ℕ) ∣ 223)

/-- Six distinct prime factors of the Euler index for every odd prime `l ≤ 331` and
every special exponent. This bound leaves `l > 331` outside its scope.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_equal_exponents_of_index_le_331
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2) (hl331 : l ≤ 331)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hmem : l = 179 ∨ l = 263 ∨ l = 271
  · have h8 :=
      eight_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem h hq hN hqm hmem hexp
    omega
  by_cases h223 : l = 223
  · subst l
    have h7 := seven_le_card_primeFactors_eulerIndex_of_equal_exponents_223 h hq hN hqm hexp
    omega
  have hne : l ≠ 179 ∧ l ≠ 223 ∧ l ≠ 263 ∧ l ≠ 271 :=
    ⟨fun he => hmem (Or.inl he), h223,
      fun he => hmem (Or.inr (Or.inl he)), fun he => hmem (Or.inr (Or.inr he))⟩
  exact six_le_card_primeFactors_eulerIndex_of_index_le_331 h hq hN hqm hl hl2 hl331 hne hexp

/-- At most five distinct prime factors of the Euler index force `l > 331` and
`a > 221`. This implication leaves cases with six or more prime factors outside its
scope and leaves existence when both strict inequalities hold open.
Restricted result; no published source was checked; novelty not verified. -/
theorem index_gt_and_special_gt_of_small_eulerIndex {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1)
    (hJ : (eulerIndex q a m).primeFactors.card ≤ 5) : 331 < l ∧ 221 < a := by
  constructor
  · apply lt_of_not_ge
    intro hl331
    have h6 :=
      six_le_card_primeFactors_eulerIndex_of_equal_exponents_of_index_le_331
        h hq hN hqm hl hl2 hl331 hexp
    omega
  · apply lt_of_not_ge
    intro ha
    have h6 :=
      six_le_card_primeFactors_eulerIndex_of_special_le_221 h hq hN hqm ha hl hl2 hexp
    omega

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_223
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_equal_exponents_of_index_le_331
#print axioms OddPerfect.index_gt_and_special_gt_of_small_eulerIndex
