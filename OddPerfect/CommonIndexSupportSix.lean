import OddPerfect.CommonIndexClosureExcluded
import OddPerfect.CommonIndexSupportTail
import OddPerfect.EulerIndexSupportTransfer

/-!
# Six prime factors of the Euler index for common index primes from 23 to 331

For an odd perfect number in Euler form, if a prime `l` with `23 ≤ l ≤ 331` divides
every ordinary exponent plus one, the Euler index has at least six distinct prime factors.
The cap tests at `71` and `149` fill the exceptions in the previous bound.

A common index prime is not known to exist for an odd perfect number; the number of prime
factors of the Euler index stays unbounded and the family is not excluded. No published source
was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect.PrivParts

/-- Cap test at `71` when the special prime is `1` modulo `71`.
Restricted result; no published source was checked; novelty not verified. -/
theorem capE_71_six :
    capOKTX 600 5 2 rows71 [71] []
      (((2 * 71 + 1 : ℕ) : ℚ) / ((2 * 71 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test at `71` when the special prime is `5` and `17` is absent.
Restricted result; no published source was checked; novelty not verified. -/
theorem capF_71_six : capOKTX 600 (5 - 1) 2 rows71 [3, 71] [17] (5 / 4) = true := by
  decide +kernel

/-- Cap test at `71` when the special prime is at least `13` and is not `1` modulo `71`.
Restricted result; no published source was checked; novelty not verified. -/
theorem capG_71_six : capOKTX 600 (5 - 1) 2 rows71 [71] [] (13 / 12) = true := by
  decide +kernel

/-- Cap test at `149` when the special prime is `149` and `7` is absent.
Restricted result; no published source was checked; novelty not verified. -/
theorem capS_149_six :
    capOKTX 1200 5 2 rows149 [3, 5] [7]
      (((149 : ℕ) : ℚ) / (((149 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

private lemma false_of_abundant_divisor_six {N d : ℕ} (h : OddPerfect N) (hd : d ∣ N)
    (hs : 2 * d < σ 1 d) : False := by
  rw [sigma_one_apply] at hs
  have hab := (Nat.abundant_iff_sum_divisors.mpr hs).of_dvd hd h.ne_zero
  exact ((Nat.perfect_iff_not_abundant_and_not_deficient h.pos.ne).mp h.perfect).1 hab

/-- With common index prime `71` and special component `5 ^ a` for `a ≠ 1`,
the prime `17` does not divide the odd perfect number.
Restricted result; no published source was checked; novelty not verified. -/
theorem seventeen_not_mem_primeFactors_of_common_index_71 {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ a * m ^ 2) (hm : ¬ 5 ∣ m) (ha : a ≠ 1)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ 5 → 71 ∣ N.factorization p + 1) :
    17 ∉ N.primeFactors := by
  intro h17mem
  obtain ⟨-, h5a, hao, -⟩ := EqSupport.euler_frame h Nat.prime_five hN hm
  have hodd : Odd (N.factorization 5) := h5a ▸ hao
  have ha3 : 3 ≤ a := by
    have hamod := Nat.odd_iff.mp hao
    omega
  have h5 : 5 ^ 3 ∣ N :=
    (Nat.prime_five.pow_dvd_iff_le_factorization h.ne_zero).mpr (by omega)
  have hp71 : Nat.Prime 71 := by decide
  have h71 : 71 ∣ N := dvd_of_dvd_succ h Nat.prime_five hodd hp71 (by decide) hdiv
  have h3mem := three_mem_primeFactors_of_special_five h hodd
  have h3le : 71 ≤ N.factorization 3 + 1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (hdiv 3 h3mem (by decide))
  have h3 : 3 ^ 4 ∣ N := (Nat.prime_three.pow_dvd_iff_le_factorization h.ne_zero).mpr (by omega)
  have hp17 : Nat.Prime 17 := by decide
  have h17le : 71 ≤ N.factorization 17 + 1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (hdiv 17 h17mem (by decide))
  have h17 : 17 ^ 2 ∣ N := (hp17.pow_dvd_iff_le_factorization h.ne_zero).mpr (by omega)
  have hd : 5 ^ 3 * 3 ^ 4 * 71 * 17 ^ 2 ∣ N :=
    (show Nat.Coprime (5 ^ 3 * 3 ^ 4 * 71) (17 ^ 2) by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime (5 ^ 3 * 3 ^ 4) 71 by decide).mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime (5 ^ 3) (3 ^ 4) by decide).mul_dvd_of_dvd_of_dvd h5 h3) h71) h17
  have hs71 : σ 1 71 = 72 := by
    rw [show (71 : ℕ) = 71 ^ 1 by norm_num, sigma_one_apply_prime_pow hp71]
    decide
  apply false_of_abundant_divisor_six h hd
  repeat' rw [isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [sigma_one_apply_prime_pow Nat.prime_five, sigma_one_apply_prime_pow Nat.prime_three,
    hs71, sigma_one_apply_prime_pow hp17]
  decide

/-- Common index prime `71` forces at least six distinct prime factors of the Euler index.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_71 {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 71 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hspecial : q = 5 ∧ a = 1
  · obtain ⟨rfl, rfl⟩ := hspecial
    exact six_le_card_primeFactors_eulerIndex_of_special_five_one h hN hqm
  · have hlq : 71 ≠ q := ne_special_of_mod_four_eq_three h hq hN hqm (by decide)
    have hexF : q = 5 → ∀ p ∈ [17], p ∉ N.primeFactors := by
      intro hq5 p hp
      subst q
      rw [List.mem_singleton] at hp
      subst p
      exact seventeen_not_mem_primeFactors_of_common_index_71 h hN hqm
        (fun ha => hspecial ⟨rfl, ha⟩) hdiv
    exact succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne_of_excluded
      (l := 71) (k := 5) (B := 600) (DE := 6) (tE := 2) (DF := 6) (tF := 2)
      (rows := PrivParts.rows71) (exE := []) (exF := [17]) (exG := []) h hq hN hqm
      (by decide) (by decide) hlq hdiv (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      PrivParts.walk_71 PrivParts.cover_71 (by simp) hexF (by simp)
      PrivParts.capE_71_six PrivParts.capF_71_six PrivParts.capG_71_six

/-- Common index prime `149` forces at least six distinct prime factors of the Euler index
when `149` is the special prime.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hlq : 149 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 149 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization 149) := hqa ▸ hao
  have h3 := (mem_primeFactors_of_dvd_special_succ h hq hodd Nat.prime_three
    (by decide) (by decide)).1
  have h5 := (mem_primeFactors_of_dvd_special_succ h hq hodd Nat.prime_five
    (by decide) (by decide)).1
  have hexcl : ∀ p ∈ [7], p ∉ N.primeFactors := by
    intro p hp hpm
    rw [List.mem_singleton] at hp
    subst p
    exact not_seven_dvd_of_three_five h (Nat.dvd_of_mem_primeFactors h3)
      (Nat.dvd_of_mem_primeFactors h5) (Nat.dvd_of_mem_primeFactors hpm)
  exact succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_excluded
    (l := 149) (k := 5) (B := 1200) (D := 8) (t := 2) (rows := PrivParts.rows149)
    (mand := [3, 5]) (excl := [7]) h hq hN hqm hq rfl hdiv (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    PrivParts.walk_149 PrivParts.cover_149 hexcl PrivParts.capS_149_six

/-- Common index prime `149` forces at least six distinct prime factors of the Euler index.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_149 {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 149 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 149 = q
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq h hq hN hqm hlq hdiv
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne h hq hN hqm hlq hdiv
    omega

/-- Every common index prime from `23` through `331` forces at least six distinct prime
factors of the Euler index.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_le_331
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl23 : 23 ≤ l) (hl331 : l ≤ 331)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hl71 : l = 71
  · subst l
    exact six_le_card_primeFactors_eulerIndex_of_common_index_71 h hq hN hqm hdiv
  by_cases hl149 : l = 149
  · subst l
    exact six_le_card_primeFactors_eulerIndex_of_common_index_149 h hq hN hqm hdiv
  exact six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23 h hq hN hqm
    hl hl23 hl331 (by simp [hl71, hl149]) hdiv

end OddPerfect

#print axioms OddPerfect.PrivParts.capE_71_six
#print axioms OddPerfect.PrivParts.capF_71_six
#print axioms OddPerfect.PrivParts.capG_71_six
#print axioms OddPerfect.PrivParts.capS_149_six
#print axioms OddPerfect.seventeen_not_mem_primeFactors_of_common_index_71
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_71
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_149
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_le_331
