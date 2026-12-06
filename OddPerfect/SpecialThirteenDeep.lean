import OddPerfect.SquareRowLevels
import OddPerfect.SquareRowThirteenData

/-!
# Special prime 13: a row with 13^2049 when m ≤ 13^a

Setting: N = 13^a m^2 odd perfect with special prime 13. If m ≤ 13^a, then some prime p with
p^2 exactly dividing N has 13^2049 dividing p^2 + p + 1, and a ≥ 2049. So 13^a < m whenever
a ≤ 2048. The table of `SquareRowThirteenData` covers the levels 1 to 2048: eight roots are
kept (not shown composite); six of them force a prime factor above 1000 whose row has no
factor 13, and the weights of the other two are below the cost of the row of 7 or of 19.

The row is the content. The bound on a alone is weak: in this branch N ≤ 13^(3a), so a size
bound 10^6845 ≤ N would give a ≥ 2049 without a row argument. The special prime 13 is not
excluded and 13^a < m is not proved for a ≥ 2049. This extends the result of
`SpecialThirteenRow` (levels 1 to 79). No published source was checked; novelty not
verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

open SquareRowTable

private lemma std_thirteen_cost {N a m : ℕ} (h : OddPerfect N) (h13 : Nat.Prime 13)
    (hN : N = 13 ^ a * m ^ 2) (hm : ¬ 13 ∣ m) :
    ∃ s ∈ N.primeFactors.erase 13, s ^ 3 % 13 ≠ 1 ∧ weightOf Thirteen.insideWeights s = 1 ∧
      (Thirteen.insideWeights.map (fun e => max 1 e.2)).prod < s ^ N.factorization s := by
  have hp7 : Nat.Prime 7 := by decide
  have h7 : 7 ∈ N.primeFactors.erase 13 :=
    mem_erase_of_dvd_succ h h13 hN hm hp7 (by decide) (by decide)
  obtain ⟨heven, htwo⟩ := even_factorization_of_mem_erase h13 hN h7
  by_cases hfour : 4 ≤ N.factorization 7
  · have hc := Thirteen.cost_ok 7 (by simp [Thirteen.costPrimes])
    refine ⟨7, h7, hc.2, hc.1, ?_⟩
    rw [Thirteen.inside_prod]
    exact (show 57 < (7 : ℕ) ^ 4 by decide).trans_le (Nat.pow_le_pow_right hp7.pos hfour)
  · have he : N.factorization 7 = 2 := by
      obtain ⟨j, hj⟩ := heven
      omega
    have hp19 : Nat.Prime 19 := by decide
    have hd19 : 19 ∣ N := dvd_of_prime_dvd_square_row h hp7 he hp19 (by decide) (by decide)
    have h19 : 19 ∈ N.primeFactors.erase 13 :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp19, hd19, h.ne_zero⟩⟩
    have htwo19 := (even_factorization_of_mem_erase h13 hN h19).2
    have hc := Thirteen.cost_ok 19 (by simp [Thirteen.costPrimes])
    refine ⟨19, h19, hc.2, hc.1, ?_⟩
    rw [Thirteen.inside_prod]
    exact (show 57 < (19 : ℕ) ^ 2 by decide).trans_le (Nat.pow_le_pow_right hp19.pos htwo19)

private lemma std_level_succ : (2048 : ℕ) + 1 = 2049 := by decide

/-- If the square root of the ordinary part is at most the special prime power of 13,
some prime dividing the odd perfect number to exponent two has its square row sum divisible
by 13 to the power 2049.
No published source was checked; novelty not verified. -/
theorem exists_row_thirteen_pow_2049_dvd_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hm : ¬ 13 ∣ m) (hle : m ≤ 13 ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 13 ^ 2049 ∣ p ^ 2 + p + 1 := by
  have h13 : Nat.Prime 13 := by norm_num
  have hB : (Thirteen.weights.map (fun e => max 1 e.2)).prod < (1000 + 1) ^ 2 := by
    rw [Thirteen.weights_prod]
    norm_num
  have hrow : ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧
      13 ^ (2048 + 1) ∣ p ^ 2 + p + 1 :=
    exists_square_row_above (q := 13) (k := 2) (B := 1000) (V := 2048)
      h h13 hN hm (by decide) hle
      (tab := Thirteen.tab) (kept := Thirteen.kept) (inside := Thirteen.inside)
      (weights := Thirteen.weights) (insideWeights := Thirteen.insideWeights)
      (forced := Thirteen.forced) Thirteen.tab_ok Thirteen.tab_length Thirteen.tab_kept
      Thirteen.weights_ok Thirteen.weights_cube Thirteen.weights_pos hB Thirteen.forced_ok
      Thirteen.kept_split Thirteen.inside_ok Thirteen.inside_pos (std_thirteen_cost h h13 hN hm)
  have htransport := congrArg
    (fun v : ℕ => ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 13 ^ v ∣ p ^ 2 + p + 1)
    std_level_succ
  exact Eq.mp htransport hrow

/-- If the square root of the ordinary part is at most the special prime power of 13,
the special exponent is at least 2049.
No published source was checked; novelty not verified. -/
theorem special_exponent_thirteen_ge_2049_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hm : ¬ 13 ∣ m) (hle : m ≤ 13 ^ a) : 2049 ≤ a := by
  obtain ⟨p, hp, he, hd⟩ := exists_row_thirteen_pow_2049_dvd_of_le_special_pow h hN hm hle
  have hd' := Eq.mpr (congrArg (fun v : ℕ => 13 ^ v ∣ p ^ 2 + p + 1) std_level_succ) hd
  show 2048 + 1 ≤ a
  exact succ_le_special_exponent_of_square_row (q := 13) (V := 2048) h (by decide) hN hm
    (Nat.prime_of_mem_primeFactors hp) he hd'

/-- If the special prime is 13 and its exponent is at most 2048, its power is strictly
less than the square root of the ordinary part of the odd perfect number.
No published source was checked; novelty not verified. -/
theorem special_pow_thirteen_lt_of_special_exponent_le_2048 {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hm : ¬ 13 ∣ m) (ha : a ≤ 2048) : 13 ^ a < m := by
  by_contra hn
  have hge := special_exponent_thirteen_ge_2049_of_le_special_pow h hN hm (le_of_not_gt hn)
  exact (show ¬ (2049 : ℕ) ≤ 2048 by decide) (hge.trans ha)

end OddPerfect

#print axioms OddPerfect.exists_row_thirteen_pow_2049_dvd_of_le_special_pow
#print axioms OddPerfect.special_exponent_thirteen_ge_2049_of_le_special_pow
#print axioms OddPerfect.special_pow_thirteen_lt_of_special_exponent_le_2048
