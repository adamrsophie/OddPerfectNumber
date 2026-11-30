import OddPerfect.CommonIndexSupport
import OddPerfect.SpecialPrime

/-! # The special prime as a common index

Let `N = q ^ a * m ^ 2` be odd perfect in Euler form, with special prime `q` and `q ∤ m`.
The Euler index `J = eulerIndex q a m` is `σ(m ^ 2) / q ^ a`. A common index prime `l`
divides every ordinary exponent plus one.

When `l = q`, every prime divisor other than `l` of an ordinary row of length `l` belongs
to `J.primeFactors`. The row divides `q ^ a * J`, and `J` divides `m ^ 2`.
Odd prime divisors of `q + 1` are ordinary prime factors of `N`. The special prime is
`1` modulo `4`, so a common index prime that is `3` modulo `4` differs from it.

Restricted result; no published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- If the common index prime is the special prime, the prime factors of the Euler index hold
every prime factor other than `l` of every row of length `l` of an ordinary prime.

Restricted result; no published source was checked; novelty not verified.
-/
theorem exists_receivers_of_common_index_of_special_eq {N q a m l k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hlq : l = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ k) :
    ∃ R : Finset ℕ, R.card ≤ k ∧ (∀ r ∈ R, r.Prime ∧ r ≠ l) ∧
      ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R := by
  let J := eulerIndex q a m
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hJm : J ∣ m ^ 2 := eulerIndex_dvd_sq h hq hN hqm
  have hJ0 : J ≠ 0 := fun h0 => (pow_ne_zero 2 hm) (Nat.eq_zero_of_zero_dvd (h0 ▸ hJm))
  have hqJ : ¬ q ∣ J := fun hd => hqm (hq.dvd_of_dvd_pow (hd.trans hJm))
  refine ⟨J.primeFactors, hk, ?_, ?_⟩
  · intro r hr
    refine ⟨Nat.prime_of_mem_primeFactors hr, ?_⟩
    intro hrl
    apply hqJ
    rw [← hrl.trans hlq]
    exact Nat.dvd_of_mem_primeFactors hr
  · intro p hp hpq s hs hd
    have hg : EqSupport.Good N q p :=
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpq⟩
    have hrow : (∑ i ∈ Finset.range l, p ^ i) ∣ q ^ a * J := by
      have hσ := EqSupport.row_dvd_common h hq hN hqm hl hdiv hg
      rw [sigma_one_apply_prime_pow hg.1, Nat.sub_add_cancel hl.one_lt.le] at hσ
      exact hσ
    rcases (Nat.Prime.dvd_mul hs).mp (hd.trans hrow) with hsq | hsJ
    · have heq := (Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hsq)
      exact Or.inl (heq.trans hlq.symm)
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hs, hsJ, hJ0⟩)

/-- An odd prime factor of `q + 1`, with `q` the special prime, is an ordinary prime factor.

Restricted result; no published source was checked; novelty not verified.
-/
theorem mem_primeFactors_of_dvd_special_succ {N q p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hodd : Odd (N.factorization q)) (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ∣ q + 1) :
    p ∈ N.primeFactors ∧ p ≠ q := by
  obtain ⟨hpN, hne⟩ := prime_dvd_of_dvd_succ_special h hq hodd hp hp2 hpq
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, h.ne_zero⟩, hne⟩

/-- A common index prime that is `3` modulo `4` differs from the special prime.

Restricted result; no published source was checked; novelty not verified.
-/
theorem ne_special_of_mod_four_eq_three {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl4 : l % 4 = 3) : l ≠ q := by
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hq4 := (special_mod_four h hq hodd).1
  intro hlq
  rw [hlq] at hl4
  omega

end OddPerfect

#print axioms OddPerfect.exists_receivers_of_common_index_of_special_eq
#print axioms OddPerfect.mem_primeFactors_of_dvd_special_succ
#print axioms OddPerfect.ne_special_of_mod_four_eq_three
