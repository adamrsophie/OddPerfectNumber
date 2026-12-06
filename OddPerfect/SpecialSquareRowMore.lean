import OddPerfect.SquareRowLevels
import OddPerfect.SquareRowOneNinetyThreeData
import OddPerfect.SquareRowSevenSixtyNineData

/-!
# Special primes 193 and 769: a row with q^1025 when m ≤ q^a

Setting: N = q^a m^2 odd perfect with special prime q, for q = 193 and q = 769. If m ≤ q^a,
then some prime p with p^2 exactly dividing N has q^1025 dividing p^2 + p + 1, and a ≥ 1025.
So q^a < m whenever a ≤ 1024. The tables of `SquareRowOneNinetyThreeData` and
`SquareRowSevenSixtyNineData` cover the levels 1 to 1024. For 193 one root is kept (level
810), for 769 four roots are kept (levels 5, 13, 99, 334); the kept roots are not shown
composite. Each kept root forces a prime factor above 1000 whose row has no factor q. A row
without a factor q is supplied by an odd prime factor of q + 1: by 97 for q = 193
(193 + 1 = 2 * 97) and by 5 for q = 769 (5 divides 770).

The row is the content. The bound on a alone is weak: in this branch N ≤ q^(3a), so a size
bound 10^7022 ≤ N (for 193) or 10^8866 ≤ N (for 769) would give a ≥ 1025 without a row
argument. Neither special prime is excluded and q^a < m is not proved for a ≥ 1025. No
published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

open SquareRowTable

private lemma ssm_level_succ : (1024 : ℕ) + 1 = 1025 := by decide

/-- If the ordinary part's square root is at most the special power of 193, some prime
factor of exponent two has a row sum divisible by 193 to the power 1025.
No published source was checked; novelty not verified. -/
theorem exists_row_oneninetythree_pow_1025_dvd_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 193 ^ a * m ^ 2) (hm : ¬ 193 ∣ m) (hle : m ≤ 193 ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 193 ^ 1025 ∣ p ^ 2 + p + 1 := by
  have hq : Nat.Prime 193 := by norm_num
  have hs : 97 ∈ N.primeFactors.erase 193 :=
    mem_erase_of_dvd_succ (t := 97) h hq hN hm (by norm_num) (by decide) (by decide)
  have he := (even_factorization_of_mem_erase hq hN hs).2
  obtain ⟨hw, hc⟩ := OneNinetyThree.cost_ok 97 (by
    change 97 ∈ ([97] : List ℕ)
    decide)
  have hrow : ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧
      193 ^ (1024 + 1) ∣ p ^ 2 + p + 1 := by
    refine exists_square_row_above (q := 193) (k := 6) (B := 1000) (V := 1024)
      (tab := OneNinetyThree.tab) (kept := OneNinetyThree.kept) (inside := OneNinetyThree.inside)
      (weights := OneNinetyThree.weights) (insideWeights := OneNinetyThree.insideWeights)
      (forced := OneNinetyThree.forced) h hq hN hm (by norm_num) hle
      OneNinetyThree.tab_ok OneNinetyThree.tab_length OneNinetyThree.tab_kept
      OneNinetyThree.weights_ok OneNinetyThree.weights_cube OneNinetyThree.weights_pos
      ?_ OneNinetyThree.forced_ok OneNinetyThree.kept_split OneNinetyThree.inside_ok
      OneNinetyThree.inside_pos ?_
    · rw [OneNinetyThree.weights_prod]
      norm_num
    · refine ⟨97, hs, hc, hw, ?_⟩
      rw [OneNinetyThree.inside_prod]
      exact (by norm_num : 1 < (97 : ℕ) ^ 2).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (97 : ℕ)) he)
  /- Keep the power symbolic when transporting the exponent equality. -/
  have htransport := congrArg
    (fun v : ℕ => ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 193 ^ v ∣ p ^ 2 + p + 1)
    ssm_level_succ
  exact Eq.mp htransport hrow

/-- If the ordinary part's square root is at most the special power of 193, the special
exponent is at least 1025.
No published source was checked; novelty not verified. -/
theorem special_exponent_oneninetythree_ge_1025_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 193 ^ a * m ^ 2) (hm : ¬ 193 ∣ m) (hle : m ≤ 193 ^ a) : 1025 ≤ a := by
  obtain ⟨p, hp, he, hd⟩ :=
    exists_row_oneninetythree_pow_1025_dvd_of_le_special_pow h hN hm hle
  have hd' := Eq.mpr (congrArg (fun v : ℕ => 193 ^ v ∣ p ^ 2 + p + 1) ssm_level_succ) hd
  show 1024 + 1 ≤ a
  exact succ_le_special_exponent_of_square_row (V := 1024) h (by norm_num : Nat.Prime 193)
    hN hm (Nat.prime_of_mem_primeFactors hp) he hd'

/-- If the special exponent of 193 is at most 1024, the special power is strictly less than
the ordinary part's square root.
No published source was checked; novelty not verified. -/
theorem special_pow_oneninetythree_lt_of_special_exponent_le_1024 {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 193 ^ a * m ^ 2) (hm : ¬ 193 ∣ m) (ha : a ≤ 1024) : 193 ^ a < m := by
  by_contra hlt
  have hge :=
    special_exponent_oneninetythree_ge_1025_of_le_special_pow h hN hm (le_of_not_gt hlt)
  omega

/-- If the ordinary part's square root is at most the special power of 769, some prime
factor of exponent two has a row sum divisible by 769 to the power 1025.
No published source was checked; novelty not verified. -/
theorem exists_row_sevensixtynine_pow_1025_dvd_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 769 ^ a * m ^ 2) (hm : ¬ 769 ∣ m) (hle : m ≤ 769 ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 769 ^ 1025 ∣ p ^ 2 + p + 1 := by
  have hq : Nat.Prime 769 := by norm_num
  have hs : 5 ∈ N.primeFactors.erase 769 :=
    mem_erase_of_dvd_succ (t := 5) h hq hN hm (by norm_num) (by decide) (by decide)
  have he := (even_factorization_of_mem_erase hq hN hs).2
  obtain ⟨hw, hc⟩ := SevenSixtyNine.cost_ok 5 (by
    change 5 ∈ ([5] : List ℕ)
    decide)
  have hrow : ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧
      769 ^ (1024 + 1) ∣ p ^ 2 + p + 1 := by
    refine exists_square_row_above (q := 769) (k := 8) (B := 1000) (V := 1024)
      (tab := SevenSixtyNine.tab) (kept := SevenSixtyNine.kept) (inside := SevenSixtyNine.inside)
      (weights := SevenSixtyNine.weights) (insideWeights := SevenSixtyNine.insideWeights)
      (forced := SevenSixtyNine.forced) h hq hN hm (by norm_num) hle
      SevenSixtyNine.tab_ok SevenSixtyNine.tab_length SevenSixtyNine.tab_kept
      SevenSixtyNine.weights_ok SevenSixtyNine.weights_cube SevenSixtyNine.weights_pos
      ?_ SevenSixtyNine.forced_ok SevenSixtyNine.kept_split SevenSixtyNine.inside_ok
      SevenSixtyNine.inside_pos ?_
    · rw [SevenSixtyNine.weights_prod]
      norm_num
    · refine ⟨5, hs, hc, hw, ?_⟩
      rw [SevenSixtyNine.inside_prod]
      exact (by norm_num : 1 < (5 : ℕ) ^ 2).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) he)
  have htransport := congrArg
    (fun v : ℕ => ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 769 ^ v ∣ p ^ 2 + p + 1)
    ssm_level_succ
  exact Eq.mp htransport hrow

/-- If the ordinary part's square root is at most the special power of 769, the special
exponent is at least 1025.
No published source was checked; novelty not verified. -/
theorem special_exponent_sevensixtynine_ge_1025_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 769 ^ a * m ^ 2) (hm : ¬ 769 ∣ m) (hle : m ≤ 769 ^ a) : 1025 ≤ a := by
  obtain ⟨p, hp, he, hd⟩ :=
    exists_row_sevensixtynine_pow_1025_dvd_of_le_special_pow h hN hm hle
  have hd' := Eq.mpr (congrArg (fun v : ℕ => 769 ^ v ∣ p ^ 2 + p + 1) ssm_level_succ) hd
  show 1024 + 1 ≤ a
  exact succ_le_special_exponent_of_square_row (V := 1024) h (by norm_num : Nat.Prime 769)
    hN hm (Nat.prime_of_mem_primeFactors hp) he hd'

/-- If the special exponent of 769 is at most 1024, the special power is strictly less than
the ordinary part's square root.
No published source was checked; novelty not verified. -/
theorem special_pow_sevensixtynine_lt_of_special_exponent_le_1024 {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 769 ^ a * m ^ 2) (hm : ¬ 769 ∣ m) (ha : a ≤ 1024) : 769 ^ a < m := by
  by_contra hlt
  have hge :=
    special_exponent_sevensixtynine_ge_1025_of_le_special_pow h hN hm (le_of_not_gt hlt)
  omega

end OddPerfect

#print axioms OddPerfect.exists_row_oneninetythree_pow_1025_dvd_of_le_special_pow
#print axioms OddPerfect.special_exponent_oneninetythree_ge_1025_of_le_special_pow
#print axioms OddPerfect.special_pow_oneninetythree_lt_of_special_exponent_le_1024
#print axioms OddPerfect.exists_row_sevensixtynine_pow_1025_dvd_of_le_special_pow
#print axioms OddPerfect.special_exponent_sevensixtynine_ge_1025_of_le_special_pow
#print axioms OddPerfect.special_pow_sevensixtynine_lt_of_special_exponent_le_1024
