import OddPerfect.Reciprocity
import OddPerfect.SpecialPrime

/-!
# Two primes 3 mod 4 do not divide each other's rows

Let r and s be distinct primes, both 3 modulo 4, and e, f even. If s divides σ(r^e), then r
does not divide σ(s^f): the first divisibility makes r a square modulo s, the second would
make s a square modulo r, and quadratic reciprocity forbids both. `SevenModTwelve` has the
case e = f = 2. For an odd perfect number every prime 3 modulo 4 has an even exponent, so
no two prime factors 3 modulo 4 divide each other's rows.

A necessary condition; nothing is excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem tmfr_isSquare_of_dvd_sigma_even {p r e : ℕ} (hp : p.Prime)
    (he : Even e) (hd : r ∣ σ 1 (p ^ e)) : IsSquare (p : ZMod r) := by
  let x : ZMod r := p
  have hsum : ∑ i ∈ Finset.range (e + 1), x ^ i = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    rw [sigma_one_apply_prime_pow hp] at hz
    push_cast at hz
    exact hz
  have hpow : x ^ (e + 1) = 1 := by
    have hg := geom_sum_mul x (e + 1)
    rw [hsum, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  obtain ⟨b, rfl⟩ := he
  have hsq : x = (x ^ (b + 1)) ^ 2 := by
    rw [← pow_mul, show (b + 1) * 2 = (b + b + 1) + 1 by omega, pow_succ, hpow, one_mul]
  exact ⟨x ^ (b + 1), hsq.trans (pow_two _)⟩

/-- Distinct primes `r`, `s`, both 3 modulo 4, and even `e`, `f`: if `s ∣ σ(r ^ e)`, then
`r ∤ σ(s ^ f)`.
No published source was checked; novelty not verified. -/
theorem not_dvd_sigma_of_dvd_sigma_of_three_mod_four {r s e f : ℕ} (hr : r.Prime)
    (hs : s.Prime) (hrs : r ≠ s) (hr4 : r % 4 = 3) (hs4 : s % 4 = 3) (he : Even e)
    (hf : Even f) (h1 : s ∣ σ 1 (r ^ e)) :
    ¬ r ∣ σ 1 (s ^ f) := by
  intro h2
  have : Fact r.Prime := ⟨hr⟩
  have : Fact s.Prime := ⟨hs⟩
  exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hr4 hs4 hrs).1
    (tmfr_isSquare_of_dvd_sigma_even hs hf h2) (tmfr_isSquare_of_dvd_sigma_even hr he h1)

/-- In an odd perfect number, two distinct primes that are 3 modulo 4 do not divide each
other's rows.
No published source was checked; novelty not verified. -/
theorem not_dvd_sigma_factorization_of_dvd_sigma_of_three_mod_four {N r s : ℕ}
    (h : OddPerfect N) (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (hr4 : r % 4 = 3)
    (hs4 : s % 4 = 3) (h1 : s ∣ σ 1 (r ^ N.factorization r)) :
    ¬ r ∣ σ 1 (s ^ N.factorization s) := by
  obtain ⟨q, -, -, hq4, -, hev⟩ := exists_special_prime h
  have hrq : r ≠ q := by
    rintro rfl
    omega
  have hsq : s ≠ q := by
    rintro rfl
    omega
  exact not_dvd_sigma_of_dvd_sigma_of_three_mod_four hr hs hrs hr4 hs4
    (hev r hr hrq) (hev s hs hsq) h1

end OddPerfect

#print axioms OddPerfect.not_dvd_sigma_of_dvd_sigma_of_three_mod_four
#print axioms OddPerfect.not_dvd_sigma_factorization_of_dvd_sigma_of_three_mod_four
