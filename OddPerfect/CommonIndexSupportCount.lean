import OddPerfect.CommonIndexSupportTail
import OddPerfect.CommonIndexCountReceivers

/-! # Euler index support bounds from counting certificates

Counting certificates extend the lists of common index primes for which the Euler index
of an odd perfect number has at least seven or eight distinct prime factors.

A common index prime is not known to exist for an odd perfect number; the number of prime
factors of the Euler index stays unbounded above and the family is not excluded.
The excepted primes are limits of the certificate searches, not statements about these primes.
-/

namespace OddPerfect

/-- At least seven distinct prime factors of the Euler index for common index primes from
`37` to `331`, except `53`, `97`, `149`, `211`, and `293`.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37_of_count
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl37 : 37 ≤ l) (hl331 : l ≤ 331)
    (hne : l ∉ [53, 97, 149, 211, 293])
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hl61 : l = 61
  · subst l
    by_cases hlq : 61 = q
    · exact seven_le_card_primeFactors_eulerIndex_of_common_index_61_of_eq h hq hN hqm hlq hdiv
    · have hcard := succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
        (l := 61) h hq hN hqm (by decide) hlq hdiv
      exact Nat.le_trans (by decide) hcard
  by_cases hcount : l ∈ [71, 131]
  · have hcert : l ∈ [71, 79, 83, 103, 107, 127, 131] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcount
      rcases hcount with rfl | rfl <;> decide
    have hcard :=
      succ_le_card_primeFactors_eulerIndex_of_common_index_of_count h hq hN hqm hcert hdiv
    exact Nat.le_trans (by omega) hcard
  have htail : l ∉ [53, 61, 71, 97, 131, 149, 211, 293] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne hcount ⊢
    obtain ⟨h53, h97, h149, h211, h293⟩ := hne
    exact ⟨h53, hl61, hcount.1, h97, hcount.2, h149, h211, h293⟩
  exact seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37
    h hq hN hqm hl hl37 hl331 htail hdiv

/-- At least seven distinct prime factors of the Euler index for common index primes from
`29` to `331` that differ from the special prime, except `31` and `211`.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_of_count
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl29 : 29 ≤ l) (hl331 : l ≤ 331)
    (hne : l ∉ [31, 211]) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hcount : l ∈ [61, 71, 131]
  · have hcert : l ∈ [61, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcount
      rcases hcount with rfl | rfl | rfl <;> decide
    have hcard :=
      succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
        h hq hN hqm hcert hlq hdiv
    exact Nat.le_trans (by omega) hcard
  have htail : l ∉ [31, 61, 71, 131, 211] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne hcount ⊢
    obtain ⟨h61, h71, h131⟩ := hcount
    exact ⟨hne.1, h61, h71, h131, hne.2⟩
  exact seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne
    h hq hN hqm hl hl29 hl331 htail hlq hdiv

/-- At least eight distinct prime factors of the Euler index for every common index prime
in the given list.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_count
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hl : l ∈ [67, 71, 73, 79, 83, 103, 107, 127, 131, 151, 167, 173, 179, 191, 239, 251, 263,
      271, 277, 281, 307, 311, 331])
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hl73 : l = 73
  · subst l
    by_cases hlq : 73 = q
    · exact eight_le_card_primeFactors_eulerIndex_of_common_index_73_of_eq h hq hN hqm hlq hdiv
    · have hcard := succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
        (l := 73) h hq hN hqm (by decide) hlq hdiv
      exact Nat.le_trans (by decide) hcard
  by_cases hcount : l ∈ [71, 79, 83, 103, 107, 127, 131]
  · have hmin : 8 ≤ l + 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcount
      rcases hcount with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact Nat.le_trans hmin
      (succ_le_card_primeFactors_eulerIndex_of_common_index_of_count h hq hN hqm hcount hdiv)
  have htail :
      l ∈ [67, 79, 151, 167, 173, 179, 191, 239, 251, 263, 271, 277, 281, 307, 311, 331] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hcount
    obtain ⟨h71, h79, h83, h103, h107, h127, h131⟩ := hcount
    simpa only [List.mem_cons, List.not_mem_nil, or_false, hl73, h71, h79, h83, h103, h107,
      h127, h131, false_or] using hl
  exact eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail h hq hN hqm htail hdiv

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37_of_count
#print axioms
  OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_of_count
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_count
