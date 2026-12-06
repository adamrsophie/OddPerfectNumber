import OddPerfect.SquareRowLevels
import OddPerfect.SquareRowNinetySevenData

/-!
# Special prime 97: a row with 97^1025 when m ≤ 97^a

Setting: N = 97^a m^2 odd perfect with special prime 97. If m ≤ 97^a, then some prime p with
p^2 exactly dividing N has 97^1025 dividing p^2 + p + 1, and a ≥ 1025. So 97^a < m whenever
a ≤ 1024. The table of `SquareRowNinetySevenData` covers the levels 1 to 1024: four roots are
kept (not shown composite); three of them force a prime factor above 1000 whose row has no
factor 97, and the weight 3 of the fourth is below the cost 49 of the row of 7.

The row is the content. The bound on a alone is weak: in this branch N ≤ 97^(3a), so a size
bound 10^6104 ≤ N would give a ≥ 1025 without a row argument. The special prime 97 is not
excluded and 97^a < m is not proved for a ≥ 1025. No published source was checked; novelty
not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

open SquareRowTable

private lemma sns_level_succ : (1024 : ℕ) + 1 = 1025 := by decide

/-- If the ordinary part's square root is at most the special power of 97, some prime
factor of exponent two has a row sum divisible by 97 to the power 1025.
No published source was checked; novelty not verified. -/
theorem exists_row_ninetyseven_pow_1025_dvd_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 97 ^ a * m ^ 2) (hm : ¬ 97 ∣ m) (hle : m ≤ 97 ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 97 ^ 1025 ∣ p ^ 2 + p + 1 := by
  have hq : Nat.Prime 97 := by norm_num
  have hs : 7 ∈ N.primeFactors.erase 97 :=
    mem_erase_of_dvd_succ (t := 7) h hq hN hm (by norm_num) (by decide) (by decide)
  have he := (even_factorization_of_mem_erase hq hN hs).2
  obtain ⟨hw, hc⟩ := NinetySeven.cost_ok 7 (by
    change 7 ∈ ([7] : List ℕ)
    decide)
  have hrow : ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧
      97 ^ (1024 + 1) ∣ p ^ 2 + p + 1 := by
    refine exists_square_row_above (q := 97) (k := 5) (B := 1000) (V := 1024)
      (tab := NinetySeven.tab) (kept := NinetySeven.kept) (inside := NinetySeven.inside)
      (weights := NinetySeven.weights) (insideWeights := NinetySeven.insideWeights)
      (forced := NinetySeven.forced) h hq hN hm (by norm_num) hle
      NinetySeven.tab_ok NinetySeven.tab_length NinetySeven.tab_kept NinetySeven.weights_ok
      NinetySeven.weights_cube NinetySeven.weights_pos ?_ NinetySeven.forced_ok
      NinetySeven.kept_split NinetySeven.inside_ok NinetySeven.inside_pos ?_
    · rw [NinetySeven.weights_prod]
      norm_num
    · refine ⟨7, hs, hc, hw, ?_⟩
      rw [NinetySeven.inside_prod]
      exact (by norm_num : 3 < (7 : ℕ) ^ 2).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (7 : ℕ)) he)
  /- Keep the power symbolic when transporting the exponent equality. -/
  have htransport := congrArg
    (fun v : ℕ => ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 97 ^ v ∣ p ^ 2 + p + 1)
    sns_level_succ
  exact Eq.mp htransport hrow

/-- If the ordinary part's square root is at most the special power of 97, the special
exponent is at least 1025.
No published source was checked; novelty not verified. -/
theorem special_exponent_ninetyseven_ge_1025_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 97 ^ a * m ^ 2) (hm : ¬ 97 ∣ m) (hle : m ≤ 97 ^ a) : 1025 ≤ a := by
  obtain ⟨p, hp, he, hd⟩ := exists_row_ninetyseven_pow_1025_dvd_of_le_special_pow h hN hm hle
  have hd' := Eq.mpr (congrArg (fun v : ℕ => 97 ^ v ∣ p ^ 2 + p + 1) sns_level_succ) hd
  show 1024 + 1 ≤ a
  exact succ_le_special_exponent_of_square_row (V := 1024) h (by norm_num : Nat.Prime 97)
    hN hm (Nat.prime_of_mem_primeFactors hp) he hd'

/-- If the special exponent of 97 is at most 1024, the special power is strictly less than
the ordinary part's square root.
No published source was checked; novelty not verified. -/
theorem special_pow_ninetyseven_lt_of_special_exponent_le_1024 {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 97 ^ a * m ^ 2) (hm : ¬ 97 ∣ m) (ha : a ≤ 1024) : 97 ^ a < m := by
  by_contra hlt
  have hge := special_exponent_ninetyseven_ge_1025_of_le_special_pow h hN hm (le_of_not_gt hlt)
  omega

end OddPerfect

#print axioms OddPerfect.exists_row_ninetyseven_pow_1025_dvd_of_le_special_pow
#print axioms OddPerfect.special_exponent_ninetyseven_ge_1025_of_le_special_pow
#print axioms OddPerfect.special_pow_ninetyseven_lt_of_special_exponent_le_1024
