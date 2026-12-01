import OddPerfect.CommonIndexForced
import OddPerfect.CommonIndexCountReceivers
import OddPerfect.CommonIndexTailData113
import OddPerfect.CommonIndexPrivateData139
import OddPerfect.CommonIndexTailData173
import OddPerfect.CommonIndexTailData211
import OddPerfect.CommonIndexTailData233
import OddPerfect.CommonIndexTailData281
import OddPerfect.CommonIndexTailData293

/-!
# Common index primes: bounds from forced mandatory primes, primes 113 to 293

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and a
prime `l` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the special
exponent is free). The private parts argument is run on the landed row lists with longer
mandatory lists: a prime `r` that divides the row of a mandatory prime and is not the special
prime is mandatory too (`CommonIndexForced`), and when `q = 5` the prime `7` is absent. No new
row list is searched here. All tests are evaluated by the kernel. At `89`, `97`, `113` with `l ≠
q` the landed counting certificates already give `l + 1` prime factors; only the case `l = q` is
new there.

Bounds for the number of prime factors of the Euler index `J = σ(m ^ 2) / q ^ a`:

* `113`: nine when `q = 113`
* `113`: nine for every special prime
* `139`: eight
* `173`: nine when `q ≠ 173`
* `211`: seven
* `233`: nine when `q ≠ 233`
* `233`: eight when `q = 233`
* `233`: eight for every special prime
* `281`: nine when `q ≠ 281`
* `281`: nine for every special prime
* `293`: nine when `q ≠ 293`
* `293`: eight when `q = 293`
* `293`: eight for every special prime

The family is not excluded: the number of prime factors of the Euler index stays unbounded
above, and no odd perfect number is known to have a common index prime. Primes without an entry
here keep their landed bounds; that is a limit of this method, not a statement about those
primes.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- Forced primes at `113`, special prime `113`. -/
theorem forcedS_113 : forcedOK 113 [3, 19] [(3, 227)] = true := by decide +kernel

/-- Cap test at `113`, special prime `113`. -/
theorem capS_113_forced :
    capOKTX 600 8 3 rows113 (forcedList [3, 19] [(3, 227)]) []
      (((113 : ℕ) : ℚ) / (((113 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

/-- Forced primes at `139`, special prime `1` modulo `139`. -/
theorem forcedE_139 : forcedOK 139 [139] [] = true := by decide +kernel

/-- Forced primes at `139`, special prime `5`. -/
theorem forcedF_139 : forcedOK 139 [3, 139] [(139, 557)] = true := by decide +kernel

/-- Forced primes at `139`, special prime not `5`, not `1` modulo `139`, not `139`. -/
theorem forcedG_139 : forcedOK 139 [139] [(139, 557)] = true := by decide +kernel

/-- Cap test at `139`, special prime `1` modulo `139`. -/
theorem capE_139_forced :
    capOKTX 600 7 2 rows139 (forcedList [139] []) []
      (((2 * 139 + 1 : ℕ) : ℚ) / ((2 * 139 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test at `139`, special prime `5`; the prime `7` is absent. -/
theorem capF_139_forced :
    capOKTX 600 (7 - 1) 2 rows139 (forcedList [3, 139] [(139, 557)]) [7]
      (5 / 4) = true := by
  decide +kernel

/-- Cap test at `139`, special prime not `5`, not `1` modulo `139`, not `139`. -/
theorem capG_139_forced :
    capOKTX 600 (7 - 1) 2 rows139 (forcedList [139] [(139, 557)]) []
      (13 / 12) = true := by
  decide +kernel

/-- Forced primes at `173`, special prime `1` modulo `173`. -/
theorem forcedE_173 : forcedOK 173 [173] [(173, 347)] = true := by decide +kernel

/-- Forced primes at `173`, special prime `5`. -/
theorem forcedF_173 : forcedOK 173 [3, 173] [(3, 347)] = true := by decide +kernel

/-- Forced primes at `173`, special prime not `5`, not `1` modulo `173`, not `173`. -/
theorem forcedG_173 : forcedOK 173 [173] [(173, 347)] = true := by decide +kernel

/-- Cap test at `173`, special prime `1` modulo `173`. -/
theorem capE_173_forced :
    capOKTX 600 8 2 rows173 (forcedList [173] [(173, 347)]) []
      (((2 * 173 + 1 : ℕ) : ℚ) / ((2 * 173 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test at `173`, special prime `5`; the prime `7` is absent. -/
theorem capF_173_forced :
    capOKTX 600 (8 - 1) 2 rows173 (forcedList [3, 173] [(3, 347)]) [7]
      (5 / 4) = true := by
  decide +kernel

/-- Cap test at `173`, special prime not `5`, not `1` modulo `173`, not `173`. -/
theorem capG_173_forced :
    capOKTX 600 (8 - 1) 2 rows173 (forcedList [173] [(173, 347)]) []
      (13 / 12) = true := by
  decide +kernel

/-- Forced primes at `211`, special prime `1` modulo `211`. -/
theorem forcedE_211 : forcedOK 211 [211] [] = true := by decide +kernel

/-- Forced primes at `211`, special prime `5`. -/
theorem forcedF_211 : forcedOK 211 [3, 211] [] = true := by decide +kernel

/-- Forced primes at `211`, special prime not `5`, not `1` modulo `211`, not `211`. -/
theorem forcedG_211 : forcedOK 211 [211] [] = true := by decide +kernel

/-- Cap test at `211`, special prime `1` modulo `211`. -/
theorem capE_211_forced :
    capOKTX 600 6 2 rows211 (forcedList [211] []) []
      (((2 * 211 + 1 : ℕ) : ℚ) / ((2 * 211 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test at `211`, special prime `5`; the prime `7` is absent. -/
theorem capF_211_forced :
    capOKTX 600 (6 - 1) 1 rows211 (forcedList [3, 211] []) [7]
      (5 / 4) = true := by
  decide +kernel

/-- Cap test at `211`, special prime not `5`, not `1` modulo `211`, not `211`. -/
theorem capG_211_forced :
    capOKTX 600 (6 - 1) 1 rows211 (forcedList [211] []) []
      (13 / 12) = true := by
  decide +kernel

/-- Forced primes at `233`, special prime `1` modulo `233`. -/
theorem forcedE_233 : forcedOK 233 [233] [(233, 467)] = true := by decide +kernel

/-- Forced primes at `233`, special prime `5`. -/
theorem forcedF_233 : forcedOK 233 [3, 233] [(3, 467)] = true := by decide +kernel

/-- Forced primes at `233`, special prime not `5`, not `1` modulo `233`, not `233`. -/
theorem forcedG_233 : forcedOK 233 [233] [(233, 467)] = true := by decide +kernel

/-- Cap test at `233`, special prime `1` modulo `233`. -/
theorem capE_233_forced :
    capOKTX 600 8 2 rows233 (forcedList [233] [(233, 467)]) []
      (((2 * 233 + 1 : ℕ) : ℚ) / ((2 * 233 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test at `233`, special prime `5`; the prime `7` is absent. -/
theorem capF_233_forced :
    capOKTX 600 (8 - 1) 2 rows233 (forcedList [3, 233] [(3, 467)]) [7]
      (5 / 4) = true := by
  decide +kernel

/-- Cap test at `233`, special prime not `5`, not `1` modulo `233`, not `233`. -/
theorem capG_233_forced :
    capOKTX 600 (8 - 1) 2 rows233 (forcedList [233] [(233, 467)]) []
      (13 / 12) = true := by
  decide +kernel

/-- Forced primes at `233`, special prime `233`. -/
theorem forcedS_233 : forcedOK 233 [3, 13] [(3, 467)] = true := by decide +kernel

/-- Cap test at `233`, special prime `233`. -/
theorem capS_233_forced :
    capOKTX 600 7 2 rows233 (forcedList [3, 13] [(3, 467)]) []
      (((233 : ℕ) : ℚ) / (((233 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

/-- Forced primes at `281`, special prime `1` modulo `281`. -/
theorem forcedE_281 : forcedOK 281 [281] [(281, 563)] = true := by decide +kernel

/-- Forced primes at `281`, special prime `5`. -/
theorem forcedF_281 : forcedOK 281 [3, 281] [(3, 563)] = true := by decide +kernel

/-- Forced primes at `281`, special prime not `5`, not `1` modulo `281`, not `281`. -/
theorem forcedG_281 : forcedOK 281 [281] [(281, 563)] = true := by decide +kernel

/-- Cap test at `281`, special prime `1` modulo `281`. -/
theorem capE_281_forced :
    capOKTX 600 8 2 rows281 (forcedList [281] [(281, 563)]) []
      (((2 * 281 + 1 : ℕ) : ℚ) / ((2 * 281 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test at `281`, special prime `5`; the prime `7` is absent. -/
theorem capF_281_forced :
    capOKTX 600 (8 - 1) 2 rows281 (forcedList [3, 281] [(3, 563)]) [7]
      (5 / 4) = true := by
  decide +kernel

/-- Cap test at `281`, special prime not `5`, not `1` modulo `281`, not `281`. -/
theorem capG_281_forced :
    capOKTX 600 (8 - 1) 2 rows281 (forcedList [281] [(281, 563)]) []
      (13 / 12) = true := by
  decide +kernel

/-- Forced primes at `293`, special prime `1` modulo `293`. -/
theorem forcedE_293 : forcedOK 293 [293] [(293, 587)] = true := by decide +kernel

/-- Forced primes at `293`, special prime `5`. -/
theorem forcedF_293 : forcedOK 293 [3, 293] [(3, 587)] = true := by decide +kernel

/-- Forced primes at `293`, special prime not `5`, not `1` modulo `293`, not `293`. -/
theorem forcedG_293 : forcedOK 293 [293] [(293, 587)] = true := by decide +kernel

/-- Cap test at `293`, special prime `1` modulo `293`. -/
theorem capE_293_forced :
    capOKTX 600 8 2 rows293 (forcedList [293] [(293, 587)]) []
      (((2 * 293 + 1 : ℕ) : ℚ) / ((2 * 293 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test at `293`, special prime `5`; the prime `7` is absent. -/
theorem capF_293_forced :
    capOKTX 600 (8 - 1) 2 rows293 (forcedList [3, 293] [(3, 587)]) [7]
      (5 / 4) = true := by
  decide +kernel

/-- Cap test at `293`, special prime not `5`, not `1` modulo `293`, not `293`. -/
theorem capG_293_forced :
    capOKTX 600 (8 - 1) 2 rows293 (forcedList [293] [(293, 587)]) []
      (13 / 12) = true := by
  decide +kernel

/-- Forced primes at `293`, special prime `293`. -/
theorem forcedS_293 : forcedOK 293 [3, 7] [(3, 587)] = true := by decide +kernel

/-- Cap test at `293`, special prime `293`; the prime `5` is absent. -/
theorem capS_293_forced :
    capOKTX 600 7 2 rows293 (forcedList [3, 7] [(3, 587)]) [5]
      (((293 : ℕ) : ℚ) / (((293 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `113` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least nine prime factors. Nothing is proved for an Euler index with
9 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem nine_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 113 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 113 ∣ N.factorization p + 1) :
    9 ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  exact succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_forced (l := 113)
    (k := 8) (B := 600) (D := 5) (t := 3) (rows := PrivParts.rows113)
    (seeds := [3, 19]) (eS := [(3, 227)]) (excl := [])
    h hq hN hqm hq rfl hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) PrivParts.forcedS_113 (by decide) (by decide)
    PrivParts.walk_113 PrivParts.cover_113 (fun p hp => by simp at hp) PrivParts.capS_113_forced

/-- If the prime `113` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least nine prime factors. Nothing is proved for an Euler index with 9 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem nine_le_card_primeFactors_eulerIndex_of_common_index_113
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 113 ∣ N.factorization p + 1) :
    9 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 113 = q
  · have := nine_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq h hq hN hqm hlq hdiv
    omega
  · have := succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne (l := 113)
      h hq hN hqm (by decide) hlq hdiv
    omega

/-- If the prime `139` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_139
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 139 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne_of_forced (l := 139) (k := 7)
    (B := 600) (DE := 8) (tE := 2) (DF := 8) (tF := 2) (rows := PrivParts.rows139)
    (eE := []) (eF := [(139, 557)]) (eG := [(139, 557)])
    (exE := []) (exF := [7]) (exG := [])
    h hq hN hqm (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_139 PrivParts.cover_139
    PrivParts.forcedE_139 (by decide) PrivParts.forcedF_139 PrivParts.forcedG_139
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ p hp => by simp at hp)
    (fun hq5 p hp => by
      rw [List.mem_singleton] at hp
      subst hp
      exact seven_not_mem_primeFactors_of_special_five h hq hN hqm hq5)
    (fun _ _ p hp => by simp at hp)
    PrivParts.capE_139_forced PrivParts.capF_139_forced PrivParts.capG_139_forced

/-- If the prime `173` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `173` is not the special prime, then the
Euler index has at least nine prime factors. Nothing is proved for an Euler index with
9 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem nine_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 173 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 173 ∣ N.factorization p + 1) :
    9 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne_of_forced (l := 173) (k := 8)
    (B := 600) (DE := 9) (tE := 2) (DF := 9) (tF := 2) (rows := PrivParts.rows173)
    (eE := [(173, 347)]) (eF := [(3, 347)]) (eG := [(173, 347)])
    (exE := []) (exF := [7]) (exG := [])
    h hq hN hqm (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_173 PrivParts.cover_173
    PrivParts.forcedE_173 (by decide) PrivParts.forcedF_173 PrivParts.forcedG_173
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ p hp => by simp at hp)
    (fun hq5 p hp => by
      rw [List.mem_singleton] at hp
      subst hp
      exact seven_not_mem_primeFactors_of_special_five h hq hN hqm hq5)
    (fun _ _ p hp => by simp at hp)
    PrivParts.capE_173_forced PrivParts.capF_173_forced PrivParts.capG_173_forced

/-- If the prime `211` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_211
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 211 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne_of_forced (l := 211) (k := 6)
    (B := 600) (DE := 9) (tE := 2) (DF := 20) (tF := 1) (rows := PrivParts.rows211)
    (eE := []) (eF := []) (eG := [])
    (exE := []) (exF := [7]) (exG := [])
    h hq hN hqm (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_211 PrivParts.cover_211
    PrivParts.forcedE_211 (by decide) PrivParts.forcedF_211 PrivParts.forcedG_211
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ p hp => by simp at hp)
    (fun hq5 p hp => by
      rw [List.mem_singleton] at hp
      subst hp
      exact seven_not_mem_primeFactors_of_special_five h hq hN hqm hq5)
    (fun _ _ p hp => by simp at hp)
    PrivParts.capE_211_forced PrivParts.capF_211_forced PrivParts.capG_211_forced

/-- If the prime `233` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `233` is not the special prime, then the
Euler index has at least nine prime factors. Nothing is proved for an Euler index with
9 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem nine_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 233 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 233 ∣ N.factorization p + 1) :
    9 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne_of_forced (l := 233) (k := 8)
    (B := 600) (DE := 10) (tE := 2) (DF := 10) (tF := 2) (rows := PrivParts.rows233)
    (eE := [(233, 467)]) (eF := [(3, 467)]) (eG := [(233, 467)])
    (exE := []) (exF := [7]) (exG := [])
    h hq hN hqm (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_233 PrivParts.cover_233
    PrivParts.forcedE_233 (by decide) PrivParts.forcedF_233 PrivParts.forcedG_233
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ p hp => by simp at hp)
    (fun hq5 p hp => by
      rw [List.mem_singleton] at hp
      subst hp
      exact seven_not_mem_primeFactors_of_special_five h hq hN hqm hq5)
    (fun _ _ p hp => by simp at hp)
    PrivParts.capE_233_forced PrivParts.capF_233_forced PrivParts.capG_233_forced

/-- If the prime `233` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 233 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 233 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  exact succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_forced (l := 233)
    (k := 7) (B := 600) (D := 10) (t := 2) (rows := PrivParts.rows233)
    (seeds := [3, 13]) (eS := [(3, 467)]) (excl := [])
    h hq hN hqm hq rfl hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) PrivParts.forcedS_233 (by decide) (by decide)
    PrivParts.walk_233 PrivParts.cover_233 (fun p hp => by simp at hp) PrivParts.capS_233_forced

/-- If the prime `233` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_233
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 233 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 233 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq h hq hN hqm hlq hdiv
    omega
  · have := nine_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne h hq hN hqm hlq hdiv
    omega

/-- If the prime `281` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `281` is not the special prime, then the
Euler index has at least nine prime factors. Nothing is proved for an Euler index with
9 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 281 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 281 ∣ N.factorization p + 1) :
    9 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne_of_forced (l := 281) (k := 8)
    (B := 600) (DE := 10) (tE := 2) (DF := 10) (tF := 2) (rows := PrivParts.rows281)
    (eE := [(281, 563)]) (eF := [(3, 563)]) (eG := [(281, 563)])
    (exE := []) (exF := [7]) (exG := [])
    h hq hN hqm (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_281 PrivParts.cover_281
    PrivParts.forcedE_281 (by decide) PrivParts.forcedF_281 PrivParts.forcedG_281
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ p hp => by simp at hp)
    (fun hq5 p hp => by
      rw [List.mem_singleton] at hp
      subst hp
      exact seven_not_mem_primeFactors_of_special_five h hq hN hqm hq5)
    (fun _ _ p hp => by simp at hp)
    PrivParts.capE_281_forced PrivParts.capF_281_forced PrivParts.capG_281_forced

/-- If the prime `281` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least nine prime factors. Nothing is proved for an Euler index with 9 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem nine_le_card_primeFactors_eulerIndex_of_common_index_281
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 281 ∣ N.factorization p + 1) :
    9 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 281 = q
  · have := nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_eq h hq hN hqm hlq hdiv
    omega
  · have := nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne h hq hN hqm hlq hdiv
    omega

/-- If the prime `293` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `293` is not the special prime, then the
Euler index has at least nine prime factors. Nothing is proved for an Euler index with
9 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem nine_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 293 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 293 ∣ N.factorization p + 1) :
    9 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne_of_forced (l := 293) (k := 8)
    (B := 600) (DE := 11) (tE := 2) (DF := 11) (tF := 2) (rows := PrivParts.rows293)
    (eE := [(293, 587)]) (eF := [(3, 587)]) (eG := [(293, 587)])
    (exE := []) (exF := [7]) (exG := [])
    h hq hN hqm (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_293 PrivParts.cover_293
    PrivParts.forcedE_293 (by decide) PrivParts.forcedF_293 PrivParts.forcedG_293
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ p hp => by simp at hp)
    (fun hq5 p hp => by
      rw [List.mem_singleton] at hp
      subst hp
      exact seven_not_mem_primeFactors_of_special_five h hq hN hqm hq5)
    (fun _ _ p hp => by simp at hp)
    PrivParts.capE_293_forced PrivParts.capF_293_forced PrivParts.capG_293_forced

/-- If the prime `293` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 293 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 293 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization 293) := hqa ▸ hao
  have h3 := (mem_primeFactors_of_dvd_special_succ h hq hodd Nat.prime_three
    (by decide) (by decide)).1
  have ho := (mem_primeFactors_of_dvd_special_succ h hq hodd (by norm_num : Nat.Prime 7)
    (by decide) (by decide)).1
  have hexcl : ∀ p ∈ [5], p ∉ N.primeFactors := by
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    refine not_mem_primeFactors_of_three_five_seven h (by decide) ?_
    intro r hr hne
    rcases hr with rfl | rfl | rfl
    · exact Nat.dvd_of_mem_primeFactors h3
    · exact absurd rfl hne
    · exact Nat.dvd_of_mem_primeFactors ho
  exact succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_forced (l := 293)
    (k := 7) (B := 600) (D := 11) (t := 2) (rows := PrivParts.rows293)
    (seeds := [3, 7]) (eS := [(3, 587)]) (excl := [5])
    h hq hN hqm hq rfl hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) PrivParts.forcedS_293 (by decide) (by decide)
    PrivParts.walk_293 PrivParts.cover_293 hexcl PrivParts.capS_293_forced

/-- If the prime `293` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_293
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 293 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 293 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq h hq hN hqm hlq hdiv
    omega
  · have := nine_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq
#print axioms OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_113
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_139
#print axioms OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_211
#print axioms OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_233
#print axioms OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne
#print axioms OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_281
#print axioms OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_293
