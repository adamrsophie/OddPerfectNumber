import OddPerfect.CommonIndexUniformSixSpecial
import OddPerfect.CommonIndexSupportSix

/-!
# Six Euler index prime factors for common index primes from 23

Setting: N = q^a m^2 odd perfect and a prime l that
divides e + 1 for every ordinary exponent e. A common index prime is not known to exist for
an odd perfect number; the number of prime factors of the Euler index stays unbounded above
and the family is not excluded. Not covered: l below 23; above 331 the special primes with
q ^ 78 > 79 ^ (l - 6) (in particular q is then larger than l).
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem not_prime_of_proper_divisor {d n : ℕ} (hd : 1 < d) (hdn : d < n)
    (hdiv : d ∣ n) : ¬ n.Prime := by
  intro hn
  rcases (Nat.dvd_prime hn).mp hdiv with h | h
  · omega
  · omega

private theorem commonIndex_le_331_or_ge_337 {l : ℕ} (hl : l.Prime) :
    l ≤ 331 ∨ 337 ≤ l := by
  by_contra hgap
  have hlo : 332 ≤ l := by omega
  have hhi : l ≤ 336 := by omega
  interval_cases l
  · exact not_prime_of_proper_divisor (d := 2) (n := 332) (by omega) (by omega) ⟨166, rfl⟩ hl
  · exact not_prime_of_proper_divisor (d := 3) (n := 333) (by omega) (by omega) ⟨111, rfl⟩ hl
  · exact not_prime_of_proper_divisor (d := 2) (n := 334) (by omega) (by omega) ⟨167, rfl⟩ hl
  · exact not_prime_of_proper_divisor (d := 5) (n := 335) (by omega) (by omega) ⟨67, rfl⟩ hl
  · exact not_prime_of_proper_divisor (d := 2) (n := 336) (by omega) (by omega) ⟨168, rfl⟩ hl

/-- A common index prime from `23` through `331` forces at least six distinct Euler index
prime factors. Above `331`, the same bound holds if `q ^ 78 ≤ 79 ^ (l - 6)`.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_small_of_ge_23
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl23 : 23 ≤ l)
    (hsmall : q ^ 78 ≤ 79 ^ (l - 6) ∨ l ≤ 331)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  rcases commonIndex_le_331_or_ge_337 hl with hl331 | hl337
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_le_331
      h hq hN hqm hl hl23 hl331 hdiv
  · have hnot331 : ¬ l ≤ 331 := by omega
    exact six_le_card_primeFactors_eulerIndex_of_common_index_of_small
      h hq hN hqm hl hl337 (hsmall.resolve_right hnot331) hdiv

/-- A common index prime at least `23` and at least as large as the special prime forces
at least six distinct Euler index prime factors.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_special_le {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl23 : 23 ≤ l) (hql : q ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  apply six_le_card_primeFactors_eulerIndex_of_common_index_of_small_of_ge_23
    h hq hN hqm hl hl23 _ hdiv
  rcases commonIndex_le_331_or_ge_337 hl with hl331 | hl337
  · exact Or.inr hl331
  · exact Or.inl ((Nat.pow_le_pow_left hql 78).trans (pow_le_pow_of_ge_337 hl337))

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_small_of_ge_23
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_le
