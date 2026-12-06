import OddPerfect.SquareRowLevels
import OddPerfect.SquareRowQ12289Data
import OddPerfect.SquareRowQ786433Data

/-!
# Special primes 12289 and 786433: a row with q^513 when m ≤ q^a

Setting: N = q^a m^2 odd perfect with special prime q, for q = 12289 and q = 786433. If
m ≤ q^a, then some prime p with p^2 exactly dividing N has q^513 dividing p^2 + p + 1, and
a ≥ 513. So q^a < m whenever a ≤ 512. The tables of `SquareRowQ12289Data` and
`SquareRowQ786433Data` cover the levels 1 to 512. Both keep no root: every root of a level
is removed by a test of the table. A row without a factor q is supplied by an odd prime
factor of q + 1: by 5 for q = 12289 (5 divides 12290) and by 11 for q = 786433 (11 divides
786434).

The row is the content. The bound on a alone is weak: in this branch N ≤ q^(3a), so a size
bound 10^6282 ≤ N (for 12289) or 10^9056 ≤ N (for 786433) would give a ≥ 513 without a row
argument. Neither special prime is excluded and q^a < m is not proved for a ≥ 513. No
published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

open SquareRowTable

private lemma ssl_q786433_level_succ : (512 : ℕ) + 1 = 513 := by decide

/-- If the ordinary part's square root is at most the special power of 12289, some prime
factor of exponent two has a row sum divisible by 12289 to the power 513.
No published source was checked; novelty not verified. -/
theorem exists_row_q12289_pow_513_dvd_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 12289 ^ a * m ^ 2) (hm : ¬ 12289 ∣ m) (hle : m ≤ 12289 ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 12289 ^ 513 ∣ p ^ 2 + p + 1 := by
  have hq : Nat.Prime 12289 := by norm_num
  have hs : 5 ∈ N.primeFactors.erase 12289 :=
    mem_erase_of_dvd_succ (t := 5) h hq hN hm (by norm_num) (by decide) (by decide)
  have he := (even_factorization_of_mem_erase hq hN hs).2
  obtain ⟨hw, hc⟩ := Q12289.cost_ok 5 (by
    change 5 ∈ ([5] : List ℕ)
    decide)
  have hrow : ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧
      12289 ^ (512 + 1) ∣ p ^ 2 + p + 1 := by
    refine exists_square_row_above (q := 12289) (k := 12) (B := 1000) (V := 512)
      (tab := Q12289.tab) (kept := Q12289.kept) (inside := Q12289.inside)
      (weights := Q12289.weights) (insideWeights := Q12289.insideWeights)
      (forced := Q12289.forced) h hq hN hm (by norm_num) hle
      Q12289.tab_ok Q12289.tab_length Q12289.tab_kept Q12289.weights_ok
      Q12289.weights_cube Q12289.weights_pos ?_ Q12289.forced_ok
      Q12289.kept_split Q12289.inside_ok Q12289.inside_pos ?_
    · rw [Q12289.weights_prod]
      norm_num
    · refine ⟨5, hs, hc, hw, ?_⟩
      rw [Q12289.inside_prod]
      exact (by norm_num : 1 < (5 : ℕ) ^ 2).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) he)
  /- Keep the power symbolic when transporting the exponent equality. -/
  have htransport := congrArg
    (fun v : ℕ => ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 12289 ^ v ∣ p ^ 2 + p + 1)
    ssl_q786433_level_succ
  exact Eq.mp htransport hrow

/-- If the ordinary part's square root is at most the special power of 12289, the special
exponent is at least 513.
No published source was checked; novelty not verified. -/
theorem special_exponent_q12289_ge_513_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 12289 ^ a * m ^ 2) (hm : ¬ 12289 ∣ m) (hle : m ≤ 12289 ^ a) : 513 ≤ a := by
  obtain ⟨p, hp, he, hd⟩ := exists_row_q12289_pow_513_dvd_of_le_special_pow h hN hm hle
  have hd' := Eq.mpr (congrArg (fun v : ℕ => 12289 ^ v ∣ p ^ 2 + p + 1) ssl_q786433_level_succ) hd
  show 512 + 1 ≤ a
  exact succ_le_special_exponent_of_square_row (V := 512) h (by norm_num : Nat.Prime 12289)
    hN hm (Nat.prime_of_mem_primeFactors hp) he hd'

/-- If the special exponent of 12289 is at most 512, the special power is strictly less
than the ordinary part's square root.
No published source was checked; novelty not verified. -/
theorem special_pow_q12289_lt_of_special_exponent_le_512 {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 12289 ^ a * m ^ 2) (hm : ¬ 12289 ∣ m) (ha : a ≤ 512) : 12289 ^ a < m := by
  by_contra hlt
  have hge := special_exponent_q12289_ge_513_of_le_special_pow h hN hm (le_of_not_gt hlt)
  omega

/-- If the ordinary part's square root is at most the special power of 786433, some prime
factor of exponent two has a row sum divisible by 786433 to the power 513.
No published source was checked; novelty not verified. -/
theorem exists_row_q786433_pow_513_dvd_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 786433 ^ a * m ^ 2) (hm : ¬ 786433 ∣ m) (hle : m ≤ 786433 ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 786433 ^ 513 ∣ p ^ 2 + p + 1 := by
  have hq : Nat.Prime 786433 := by norm_num
  have hs : 11 ∈ N.primeFactors.erase 786433 :=
    mem_erase_of_dvd_succ (t := 11) h hq hN hm (by norm_num) (by decide) (by decide)
  have he := (even_factorization_of_mem_erase hq hN hs).2
  obtain ⟨hw, hc⟩ := Q786433.cost_ok 11 (by
    change 11 ∈ ([11] : List ℕ)
    decide)
  have hrow : ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧
      786433 ^ (512 + 1) ∣ p ^ 2 + p + 1 := by
    refine exists_square_row_above (q := 786433) (k := 18) (B := 1000) (V := 512)
      (tab := Q786433.tab) (kept := Q786433.kept) (inside := Q786433.inside)
      (weights := Q786433.weights) (insideWeights := Q786433.insideWeights)
      (forced := Q786433.forced) h hq hN hm (by norm_num) hle
      Q786433.tab_ok Q786433.tab_length Q786433.tab_kept Q786433.weights_ok
      Q786433.weights_cube Q786433.weights_pos ?_ Q786433.forced_ok
      Q786433.kept_split Q786433.inside_ok Q786433.inside_pos ?_
    · rw [Q786433.weights_prod]
      norm_num
    · refine ⟨11, hs, hc, hw, ?_⟩
      rw [Q786433.inside_prod]
      exact (by norm_num : 1 < (11 : ℕ) ^ 2).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) he)
  /- Keep the power symbolic when transporting the exponent equality. -/
  have htransport := congrArg
    (fun v : ℕ => ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 786433 ^ v ∣ p ^ 2 + p + 1)
    ssl_q786433_level_succ
  exact Eq.mp htransport hrow

/-- If the ordinary part's square root is at most the special power of 786433, the special
exponent is at least 513.
No published source was checked; novelty not verified. -/
theorem special_exponent_q786433_ge_513_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 786433 ^ a * m ^ 2) (hm : ¬ 786433 ∣ m) (hle : m ≤ 786433 ^ a) : 513 ≤ a := by
  obtain ⟨p, hp, he, hd⟩ := exists_row_q786433_pow_513_dvd_of_le_special_pow h hN hm hle
  have hd' := Eq.mpr (congrArg (fun v : ℕ => 786433 ^ v ∣ p ^ 2 + p + 1) ssl_q786433_level_succ) hd
  show 512 + 1 ≤ a
  exact succ_le_special_exponent_of_square_row (V := 512) h (by norm_num : Nat.Prime 786433)
    hN hm (Nat.prime_of_mem_primeFactors hp) he hd'

/-- If the special exponent of 786433 is at most 512, the special power is strictly less
than the ordinary part's square root.
No published source was checked; novelty not verified. -/
theorem special_pow_q786433_lt_of_special_exponent_le_512 {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 786433 ^ a * m ^ 2) (hm : ¬ 786433 ∣ m) (ha : a ≤ 512) : 786433 ^ a < m := by
  by_contra hlt
  have hge := special_exponent_q786433_ge_513_of_le_special_pow h hN hm (le_of_not_gt hlt)
  omega

end OddPerfect

#print axioms OddPerfect.exists_row_q12289_pow_513_dvd_of_le_special_pow
#print axioms OddPerfect.special_exponent_q12289_ge_513_of_le_special_pow
#print axioms OddPerfect.special_pow_q12289_lt_of_special_exponent_le_512
#print axioms OddPerfect.exists_row_q786433_pow_513_dvd_of_le_special_pow
#print axioms OddPerfect.special_exponent_q786433_ge_513_of_le_special_pow
#print axioms OddPerfect.special_pow_q786433_lt_of_special_exponent_le_512
