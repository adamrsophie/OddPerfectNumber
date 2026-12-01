import OddPerfect.CommonIndexForced
import OddPerfect.CommonIndexCountReceivers
import OddPerfect.CommonIndexTailData29
import OddPerfect.CommonIndexTailData37
import OddPerfect.CommonIndexTailData41
import OddPerfect.CommonIndexTailData53
import OddPerfect.CommonIndexTailData89
import OddPerfect.CommonIndexTailData97

/-!
# Common index primes: bounds from forced mandatory primes, primes 29 to 97

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and a
prime `l` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the special
exponent is free). The private parts argument is run on the landed row lists with longer
mandatory lists: a prime `r` that divides the row of a mandatory prime and is not the special
prime is mandatory too (`CommonIndexForced`), and when `q = 5` the prime `7` is absent. No new
row list is searched here. All tests are evaluated by the kernel. At `89`, `97`, `113` with `l ≠
q` the landed counting certificates already give `l + 1` prime factors; only the case `l = q` is
new there.

Bounds for the number of prime factors of the Euler index `J = σ(m ^ 2) / q ^ a`:

* `29`: seven when `q = 29`
* `29`: seven for every special prime
* `37`: nine when `q = 37`
* `41`: eight when `q ≠ 41`
* `41`: eight when `q = 41`
* `41`: eight for every special prime
* `53`: eight when `q ≠ 53`
* `53`: seven when `q = 53`
* `53`: seven for every special prime
* `89`: eight when `q = 89`
* `89`: eight for every special prime
* `97`: eight when `q = 97`
* `97`: eight for every special prime

The family is not excluded: the number of prime factors of the Euler index stays unbounded
above, and no odd perfect number is known to have a common index prime. Primes without an entry
here keep their landed bounds; that is a limit of this method, not a statement about those
primes.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- Forced primes at `29`, special prime `29`. -/
theorem forcedS_29 : forcedOK 29 [3, 5] [(3, 59)] = true := by decide +kernel

/-- Cap test at `29`, special prime `29`; the prime `7` is absent. -/
theorem capS_29_forced :
    capOKTX 1200 6 6 rows29 (forcedList [3, 5] [(3, 59)]) [7]
      (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

/-- Forced primes at `37`, special prime `37`. -/
theorem forcedS_37 : forcedOK 37 [19] [(19, 149)] = true := by decide +kernel

/-- Cap test at `37`, special prime `37`. -/
theorem capS_37_forced :
    capOKTX 600 8 7 rows37 (forcedList [19] [(19, 149)]) []
      (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

/-- Forced primes at `41`, special prime `1` modulo `41`. -/
theorem forcedE_41 : forcedOK 41 [41] [(41, 83)] = true := by decide +kernel

/-- Forced primes at `41`, special prime `5`. -/
theorem forcedF_41 : forcedOK 41 [3, 41] [(3, 83)] = true := by decide +kernel

/-- Forced primes at `41`, special prime not `5`, not `1` modulo `41`, not `41`. -/
theorem forcedG_41 : forcedOK 41 [41] [(41, 83)] = true := by decide +kernel

/-- Cap test at `41`, special prime `1` modulo `41`. -/
theorem capE_41_forced :
    capOKTX 600 7 7 rows41 (forcedList [41] [(41, 83)]) []
      (((2 * 41 + 1 : ℕ) : ℚ) / ((2 * 41 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test at `41`, special prime `5`; the prime `7` is absent. -/
theorem capF_41_forced :
    capOKTX 600 (7 - 1) 4 rows41 (forcedList [3, 41] [(3, 83)]) [7]
      (5 / 4) = true := by
  decide +kernel

/-- Cap test at `41`, special prime not `5`, not `1` modulo `41`, not `41`. -/
theorem capG_41_forced :
    capOKTX 600 (7 - 1) 4 rows41 (forcedList [41] [(41, 83)]) []
      (13 / 12) = true := by
  decide +kernel

/-- Forced primes at `41`, special prime `41`. -/
theorem forcedS_41 : forcedOK 41 [3, 7] [(3, 83)] = true := by decide +kernel

/-- Cap test at `41`, special prime `41`; the prime `5` is absent. -/
theorem capS_41_forced :
    capOKTX 600 7 7 rows41 (forcedList [3, 7] [(3, 83)]) [5]
      (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

/-- Forced primes at `53`, special prime `1` modulo `53`. -/
theorem forcedE_53 : forcedOK 53 [53] [(53, 107)] = true := by decide +kernel

/-- Forced primes at `53`, special prime `5`. -/
theorem forcedF_53 : forcedOK 53 [3, 53] [(3, 107)] = true := by decide +kernel

/-- Forced primes at `53`, special prime not `5`, not `1` modulo `53`, not `53`. -/
theorem forcedG_53 : forcedOK 53 [53] [(53, 107)] = true := by decide +kernel

/-- Cap test at `53`, special prime `1` modulo `53`. -/
theorem capE_53_forced :
    capOKTX 1200 7 4 rows53 (forcedList [53] [(53, 107)]) []
      (((2 * 53 + 1 : ℕ) : ℚ) / ((2 * 53 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test at `53`, special prime `5`; the prime `7` is absent. -/
theorem capF_53_forced :
    capOKTX 1200 (7 - 1) 3 rows53 (forcedList [3, 53] [(3, 107)]) [7]
      (5 / 4) = true := by
  decide +kernel

/-- Cap test at `53`, special prime not `5`, not `1` modulo `53`, not `53`. -/
theorem capG_53_forced :
    capOKTX 1200 (7 - 1) 3 rows53 (forcedList [53] [(53, 107)]) []
      (13 / 12) = true := by
  decide +kernel

/-- Forced primes at `53`, special prime `53`. -/
theorem forcedS_53 : forcedOK 53 [3] [(3, 107)] = true := by decide +kernel

/-- Cap test at `53`, special prime `53`. -/
theorem capS_53_forced :
    capOKTX 1200 6 3 rows53 (forcedList [3] [(3, 107)]) []
      (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

/-- Forced primes at `89`, special prime `89`. -/
theorem forcedS_89 : forcedOK 89 [3, 5] [(3, 179)] = true := by decide +kernel

/-- Cap test at `89`, special prime `89`; the prime `7` is absent. -/
theorem capS_89_forced :
    capOKTX 600 7 3 rows89 (forcedList [3, 5] [(3, 179)]) [7]
      (((89 : ℕ) : ℚ) / (((89 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

/-- Forced primes at `97`, special prime `97`. -/
theorem forcedS_97 : forcedOK 97 [7] [(7, 389)] = true := by decide +kernel

/-- Cap test at `97`, special prime `97`. -/
theorem capS_97_forced :
    capOKTX 600 7 3 rows97 (forcedList [7] [(7, 389)]) []
      (((97 : ℕ) : ℚ) / (((97 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `29` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 29 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 29 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization 29) := hqa ▸ hao
  have h3 := (mem_primeFactors_of_dvd_special_succ h hq hodd Nat.prime_three
    (by decide) (by decide)).1
  have ho := (mem_primeFactors_of_dvd_special_succ h hq hodd (by norm_num : Nat.Prime 5)
    (by decide) (by decide)).1
  have hexcl : ∀ p ∈ [7], p ∉ N.primeFactors := by
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    refine not_mem_primeFactors_of_three_five_seven h (by decide) ?_
    intro r hr hne
    rcases hr with rfl | rfl | rfl
    · exact Nat.dvd_of_mem_primeFactors h3
    · exact Nat.dvd_of_mem_primeFactors ho
    · exact absurd rfl hne
  exact succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_forced (l := 29)
    (k := 6) (B := 1200) (D := 2) (t := 6) (rows := PrivParts.rows29)
    (seeds := [3, 5]) (eS := [(3, 59)]) (excl := [7])
    h hq hN hqm hq rfl hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) PrivParts.forcedS_29 (by decide) (by decide)
    PrivParts.walk_29 PrivParts.cover_29 hexcl PrivParts.capS_29_forced

/-- If the prime `29` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_29
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 29 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 29 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_ne h hq hN hqm hlq hdiv
    omega

/-- If the prime `37` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least nine prime factors. Nothing is proved for an Euler index with
9 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem nine_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 37 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 37 ∣ N.factorization p + 1) :
    9 ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  exact succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_forced (l := 37)
    (k := 8) (B := 600) (D := 2) (t := 7) (rows := PrivParts.rows37)
    (seeds := [19]) (eS := [(19, 149)]) (excl := [])
    h hq hN hqm hq rfl hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) PrivParts.forcedS_37 (by decide) (by decide)
    PrivParts.walk_37 PrivParts.cover_37 (fun p hp => by simp at hp) PrivParts.capS_37_forced

/-- If the prime `41` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `41` is not the special prime, then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 41 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 41 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne_of_forced (l := 41) (k := 7)
    (B := 600) (DE := 2) (tE := 7) (DF := 3) (tF := 4) (rows := PrivParts.rows41)
    (eE := [(41, 83)]) (eF := [(3, 83)]) (eG := [(41, 83)])
    (exE := []) (exF := [7]) (exG := [])
    h hq hN hqm (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_41 PrivParts.cover_41
    PrivParts.forcedE_41 (by decide) PrivParts.forcedF_41 PrivParts.forcedG_41
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ p hp => by simp at hp)
    (fun hq5 p hp => by
      rw [List.mem_singleton] at hp
      subst hp
      exact seven_not_mem_primeFactors_of_special_five h hq hN hqm hq5)
    (fun _ _ p hp => by simp at hp)
    PrivParts.capE_41_forced PrivParts.capF_41_forced PrivParts.capG_41_forced

/-- If the prime `41` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 41 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 41 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization 41) := hqa ▸ hao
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
  exact succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_forced (l := 41)
    (k := 7) (B := 600) (D := 2) (t := 7) (rows := PrivParts.rows41)
    (seeds := [3, 7]) (eS := [(3, 83)]) (excl := [5])
    h hq hN hqm hq rfl hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) PrivParts.forcedS_41 (by decide) (by decide)
    PrivParts.walk_41 PrivParts.cover_41 hexcl PrivParts.capS_41_forced

/-- If the prime `41` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_41
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 41 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 41 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq h hq hN hqm hlq hdiv
    omega
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne h hq hN hqm hlq hdiv
    omega

/-- If the prime `53` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `53` is not the special prime, then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 53 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 53 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne_of_forced (l := 53) (k := 7)
    (B := 1200) (DE := 3) (tE := 4) (DF := 4) (tF := 3) (rows := PrivParts.rows53)
    (eE := [(53, 107)]) (eF := [(3, 107)]) (eG := [(53, 107)])
    (exE := []) (exF := [7]) (exG := [])
    h hq hN hqm (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_53 PrivParts.cover_53
    PrivParts.forcedE_53 (by decide) PrivParts.forcedF_53 PrivParts.forcedG_53
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ p hp => by simp at hp)
    (fun hq5 p hp => by
      rw [List.mem_singleton] at hp
      subst hp
      exact seven_not_mem_primeFactors_of_special_five h hq hN hqm hq5)
    (fun _ _ p hp => by simp at hp)
    PrivParts.capE_53_forced PrivParts.capF_53_forced PrivParts.capG_53_forced

/-- If the prime `53` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 53 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 53 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  exact succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_forced (l := 53)
    (k := 6) (B := 1200) (D := 4) (t := 3) (rows := PrivParts.rows53)
    (seeds := [3]) (eS := [(3, 107)]) (excl := [])
    h hq hN hqm hq rfl hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) PrivParts.forcedS_53 (by decide) (by decide)
    PrivParts.walk_53 PrivParts.cover_53 (fun p hp => by simp at hp) PrivParts.capS_53_forced

/-- If the prime `53` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_53
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 53 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 53 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq h hq hN hqm hlq hdiv
    omega
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne h hq hN hqm hlq hdiv
    omega

/-- If the prime `89` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 89 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 89 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization 89) := hqa ▸ hao
  have h3 := (mem_primeFactors_of_dvd_special_succ h hq hodd Nat.prime_three
    (by decide) (by decide)).1
  have ho := (mem_primeFactors_of_dvd_special_succ h hq hodd (by norm_num : Nat.Prime 5)
    (by decide) (by decide)).1
  have hexcl : ∀ p ∈ [7], p ∉ N.primeFactors := by
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    refine not_mem_primeFactors_of_three_five_seven h (by decide) ?_
    intro r hr hne
    rcases hr with rfl | rfl | rfl
    · exact Nat.dvd_of_mem_primeFactors h3
    · exact Nat.dvd_of_mem_primeFactors ho
    · exact absurd rfl hne
  exact succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_forced (l := 89)
    (k := 7) (B := 600) (D := 5) (t := 3) (rows := PrivParts.rows89)
    (seeds := [3, 5]) (eS := [(3, 179)]) (excl := [7])
    h hq hN hqm hq rfl hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) PrivParts.forcedS_89 (by decide) (by decide)
    PrivParts.walk_89 PrivParts.cover_89 hexcl PrivParts.capS_89_forced

/-- If the prime `89` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_89
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 89 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 89 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq h hq hN hqm hlq hdiv
    omega
  · have := succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne (l := 89)
      h hq hN hqm (by decide) hlq hdiv
    omega

/-- If the prime `97` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 97 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 97 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  exact succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_forced (l := 97)
    (k := 7) (B := 600) (D := 5) (t := 3) (rows := PrivParts.rows97)
    (seeds := [7]) (eS := [(7, 389)]) (excl := [])
    h hq hN hqm hq rfl hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) PrivParts.forcedS_97 (by decide) (by decide)
    PrivParts.walk_97 PrivParts.cover_97 (fun p hp => by simp at hp) PrivParts.capS_97_forced

/-- If the prime `97` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_97
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 97 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 97 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq h hq hN hqm hlq hdiv
    omega
  · have := succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne (l := 97)
      h hq hN hqm (by decide) hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_29
#print axioms OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_41
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_53
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_89
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_97
