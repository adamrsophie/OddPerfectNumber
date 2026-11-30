import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 181: at least seven prime factors of the Euler index when `181` is not the
special prime, at least eight when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `181` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 181`, at least eight when `q = 181`, hence at least seven in both cases.

The certificate `rows181` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 181, p ^ i` and a witness (40 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `181`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 181`; `q = 5`; `q = 181`, where the odd prime factors of `181 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `181`: odd primes `p ≤ 600`, shared part, witness. -/
def rows181 : List (ℕ × ℕ × ℕ) := [
  (3, 90863, 2), (5, 1, 0), (7, 1811, 2), (11, 1, 2), (13, 163185257, 2), (17, 1087, 2),
  (19, 56631643, 2), (23, 10499, 2), (29, 1, 0), (31, 9413, 2), (37, 1, 0), (41, 1, 2),
  (43, 1811, 0), (47, 1, 0), (53, 1, 2), (59, 1, 2), (61, 1, 2), (67, 1, 2), (71, 1, 2),
  (73, 1, 2), (79, 1, 2), (83, 3259, 2), (89, 1, 2), (97, 703510290667, 2), (101, 1, 2),
  (103, 945408332899, 2), (107, 1, 2), (109, 1, 0), (113, 1, 2), (127, 1811, 2), (131, 1, 2),
  (137, 1, 2), (139, 1087, 2), (149, 3259, 2), (151, 1087, 2), (157, 1, 2), (163, 1, 2),
  (167, 1, 2), (173, 1087, 2), (179, 1811, 2), (181, 3149039, 2), (191, 1, 2), (193, 1, 2),
  (197, 17699629, 2), (199, 1, 2), (211, 1, 2), (223, 135660949, 0), (227, 1087, 0),
  (229, 2897, 0), (233, 1, 0), (239, 17377, 0), (241, 1, 0), (251, 1, 0), (257, 2897, 0),
  (263, 2897, 0), (269, 1, 0), (271, 1087, 0), (277, 1087, 0), (281, 986863043, 0), (283, 1, 0),
  (293, 1, 0), (307, 1087, 0), (311, 1, 0), (313, 1, 0), (317, 1, 0), (331, 13033, 0),
  (337, 1, 0), (347, 1, 0), (349, 1, 0), (353, 1, 0), (359, 1, 0), (367, 1, 0), (373, 1, 0),
  (379, 5246467, 0), (383, 1087, 0), (389, 1, 0), (397, 146196794377, 0), (401, 2897, 0),
  (409, 10499, 0), (419, 1, 0), (421, 3259, 0), (431, 1, 0), (433, 1, 0), (439, 1, 0),
  (443, 10861, 0), (449, 1, 0), (457, 1, 0), (461, 45236969, 0), (463, 1, 0), (467, 1, 0),
  (479, 1, 0), (487, 1, 0), (491, 3259, 0), (499, 1, 0), (503, 1, 0), (509, 1, 0),
  (521, 1087, 0), (523, 1, 0), (541, 1, 0), (547, 13033, 0), (557, 1, 0), (563, 1087, 0),
  (569, 341792922167, 0), (571, 1, 0), (577, 1, 0), (587, 1, 0), (593, 1, 0), (599, 17377, 0)]

/-- The walk accepts `rows181`. -/
theorem walk_181 : walk 181 1 1 rows181 = true := by decide +kernel

/-- `rows181` covers every odd prime up to `600`. -/
theorem cover_181 : coverOK 600 rows181 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `181`. -/
theorem capE_181 :
    capOKT 600 6 2 rows181 [181] (((2 * 181 + 1 : ℕ) : ℚ) / ((2 * 181 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_181 : capOKT 600 (6 - 1) 2 rows181 [3, 181] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `181` and not `181`. -/
theorem capG_181 : capOKT 600 (6 - 1) 2 rows181 [181] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `181`. -/
theorem capS_181 :
    capOKT 600 7 2 rows181 [7, 13] (((181 : ℕ) : ℚ) / (((181 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `181` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `181` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_181_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 181 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 181 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 9) (tE := 2) (DF := 9) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_181 PrivParts.cover_181 PrivParts.capE_181 PrivParts.capF_181
    PrivParts.capG_181

/-- If the prime `181` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_181_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 181 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 181 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 7) (B := 600)
    (D := 9) (t := 2) (mand := [7, 13]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_181 PrivParts.cover_181 PrivParts.capS_181

/-- If the prime `181` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_181
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 181 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 181 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_181_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_181_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_181_of_ne
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_181_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_181
