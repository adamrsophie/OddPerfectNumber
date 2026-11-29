import OddPerfect.CommonIndexSupportAll
import OddPerfect.CommonIndexPrivateData179
import OddPerfect.CommonIndexPrivateData223
import OddPerfect.CommonIndexPrivateData263
import OddPerfect.CommonIndexPrivateData271

/-!
# Common index prime from 137 to 331: at least six prime factors of the Euler index

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and a
prime `l ≠ q` with `137 ≤ l ≤ 331` divides `e + 1` for every ordinary exponent `e` (exponents
may differ). The landed `six_le_card_primeFactors_eulerIndex_of_common_index` proves six
prime factors of the Euler index outside the primes 179, 223, 263, 271; the private parts
certificates give eight at 179, 263, 271 and seven at 223. Together: six for every prime of
the range.

The case `q = l`, every `l < 137` and every `l > 331` are not covered; the number of prime
factors of the Euler index stays unbounded and the family is not excluded.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect

/-- Let `l` be a prime with `137 ≤ l ≤ 331` that divides `e + 1` for every ordinary exponent
`e` (exponents may differ) and differs from the special prime `q`. Then the Euler index has at
least six prime factors, for every special prime and every special exponent. The case `q = l`,
every `l < 137` and every `l > 331` are not covered; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_range {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hl137 : 137 ≤ l) (hl331 : l ≤ 331) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases h179 : l = 179
  · subst h179
    have := eight_le_card_primeFactors_eulerIndex_of_common_index_179 h hq hN hqm hdiv
    omega
  by_cases h223 : l = 223
  · subst h223
    have := seven_le_card_primeFactors_eulerIndex_of_common_index_223 h hq hN hqm hdiv
    omega
  by_cases h263 : l = 263
  · subst h263
    have := eight_le_card_primeFactors_eulerIndex_of_common_index_263 h hq hN hqm hdiv
    omega
  by_cases h271 : l = 271
  · subst h271
    have := eight_le_card_primeFactors_eulerIndex_of_common_index_271 h hq hN hqm hdiv
    omega
  exact six_le_card_primeFactors_eulerIndex_of_common_index h hq hN hqm hl hl137 hl331
    ⟨h179, h223, h263, h271⟩ hlq hdiv

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_range
