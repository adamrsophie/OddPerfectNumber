import OddPerfect.CommonIndexPrivateData127
import OddPerfect.CommonIndexPrivateData131
import OddPerfect.CommonIndexPrivateData139
import OddPerfect.CommonIndexPrivateData151
import OddPerfect.CommonIndexPrivateData163
import OddPerfect.CommonIndexPrivateData167
import OddPerfect.CommonIndexPrivateData179
import OddPerfect.CommonIndexPrivateData191
import OddPerfect.CommonIndexPrivateData199
import OddPerfect.CommonIndexPrivateData223
import OddPerfect.CommonIndexPrivateData227
import OddPerfect.CommonIndexPrivateData239
import OddPerfect.CommonIndexPrivateData251
import OddPerfect.CommonIndexPrivateData263
import OddPerfect.CommonIndexPrivateData271
import OddPerfect.CommonIndexPrivateData283
import OddPerfect.CommonIndexSupportRange
import OddPerfect.EqualExponentIndexRange

/-!
# Euler index bounds for common index primes from 127 to 331

Let `N = q ^ a * m ^ 2` be odd perfect with special prime `q` and `q ∤ m`. The Euler
index is `J = eulerIndex q a m`. A common index prime `l` divides `e + 1` for every
ordinary exponent `e`, which may vary among the ordinary primes.

For every special prime and special exponent, the Euler index has at least seven
distinct prime factors for the primes congruent to `3` modulo `4` from `127` to `283`
except `131` and `211`. Seven of the listed primes give at least eight distinct prime
factors. The seven factor bound also holds on the same list when every ordinary
exponent equals `l - 1`. The certificate search gave only six factors at `131` and
`211`, so whether the seven factor bound holds there remains open.

Primes congruent to `1` modulo `4` and primes outside `127 ≤ l ≤ 283` are outside
the scope of the seven and eight factor bounds. The six factor bound applies to all
primes `127 ≤ l ≤ 331` with `l ≠ q`; equality and primes outside that range are
outside its scope. No upper bound on the number of prime factors of the Euler index
is established. No odd perfect number is known to have a common index prime, and
exclusion of this family remains open.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect

/-- Seven distinct prime factors of the Euler index for the listed common index primes,
for every special prime and special exponent. All index primes outside the list are
outside the scope of this bound.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_of_mem {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l ∈ [127, 139, 151, 163, 167, 179, 191, 199, 223, 227, 239, 251, 263, 271, 283])
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_127 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_139 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_151 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_163 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_167 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_179 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_191 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_199 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_223 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_227 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_239 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_251 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_263 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_271 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_283 h hq hN hqm hdiv

/-- Eight distinct prime factors of the Euler index for the seven listed common index
primes, for every special prime and special exponent. Other index primes are outside
the scope of this bound.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l ∈ [167, 179, 191, 239, 251, 263, 271])
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_167 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_179 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_191 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_239 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_251 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_263 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_271 h hq hN hqm hdiv

/-- Seven distinct prime factors of the Euler index for every special prime and special
exponent when the common index prime is `3` modulo `4` and lies between `127` and `283`,
except at `131` and `211`. The certificate search gave only six factors at those two
primes, leaving the seven factor bound there open. Primes congruent to `1` modulo `4`
and primes outside the stated range are also outside the scope of this bound.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_of_mod_four {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl4 : l % 4 = 3) (hl127 : 127 ≤ l) (hl283 : l ≤ 283)
    (hne : l ≠ 131 ∧ l ≠ 211)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  have hmem : l ∈ [127, 139, 151, 163, 167, 179, 191, 199, 223, 227, 239, 251, 263, 271, 283] := by
    clear h hq hN hqm hdiv
    interval_cases l <;>
      first
      | decide
      | (exfalso; exact hne.1 rfl)
      | (exfalso; exact hne.2 rfl)
      | (exfalso; revert hl4; decide)
      | norm_num at hl
  exact seven_le_card_primeFactors_eulerIndex_of_common_index_of_mem h hq hN hqm hmem hdiv

/-- Six distinct prime factors of the Euler index for every common index prime from `127`
to `331` that differs from the special prime, for every special exponent. The case `q = l`
and primes less than `127` or greater than `331` are outside the scope of this bound.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_127 {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hl127 : 127 ≤ l) (hl331 : l ≤ 331) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases h127 : l = 127
  · subst l
    have h7 :=
      seven_le_card_primeFactors_eulerIndex_of_common_index_of_mem h hq hN hqm (by decide) hdiv
    omega
  by_cases h131 : l = 131
  · subst l
    exact six_le_card_primeFactors_eulerIndex_of_common_index_131 h hq hN hqm hdiv
  have hl137 : 137 ≤ l := by
    by_contra hlt
    have hl128 : 128 ≤ l := by omega
    have hl136 : l ≤ 136 := by omega
    interval_cases l <;> first | exact h131 rfl | norm_num at hl
  exact six_le_card_primeFactors_eulerIndex_of_common_index_range
    h hq hN hqm hl hl137 hl331 hlq hdiv

/-- Seven distinct prime factors of the Euler index when all ordinary exponents equal
`l - 1` for a listed index prime `l`, for every special prime and special exponent.
Other index primes are outside the scope of this bound.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l ∈ [127, 139, 151, 163, 167, 179, 191, 199, 223, 227, 239, 251, 263, 271, 283])
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  have hl1 : 1 ≤ l := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl <;> decide
  have hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1 := by
    intro p hp hpq
    simpa only [hexp p hp hpq, Nat.sub_add_cancel hl1] using (dvd_rfl : l ∣ l)
  exact seven_le_card_primeFactors_eulerIndex_of_common_index_of_mem h hq hN hqm hl hdiv

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_mem
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_mod_four
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_127
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem
