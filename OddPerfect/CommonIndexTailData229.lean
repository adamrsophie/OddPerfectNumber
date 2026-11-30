import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 229: at least seven prime factors of the Euler index when `229` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `229` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 229`, at least seven when `q = 229`, hence at least seven in both cases.

The certificate `rows229` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 229, p ^ i` and a witness (31 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `229`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 229`; `q = 5`; `q = 229`, where the odd prime factors of `229 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `229`: odd primes `p ≤ 600`, shared part, witness. -/
def rows229 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 146051621, 2), (7, 1, 2), (11, 1, 2), (13, 1, 2), (17, 1, 2), (19, 1, 2),
  (23, 1, 2), (29, 57251, 2), (31, 1, 2), (37, 1, 2), (41, 2749, 2), (43, 6871, 2), (47, 1, 2),
  (53, 1, 2), (59, 1, 0), (61, 1, 2), (67, 1, 2), (71, 1, 2), (73, 1, 2), (79, 33893, 2),
  (83, 33893, 2), (89, 6871, 2), (97, 511047851, 2), (101, 359887086113, 2), (103, 1, 2),
  (107, 70991, 2), (109, 57251, 2), (113, 1, 2), (127, 1, 2), (131, 1, 2), (137, 1, 0),
  (139, 1, 0), (149, 1, 0), (151, 1, 0), (157, 45343, 0), (163, 650348551, 0), (167, 1, 0),
  (173, 1, 0), (179, 14657, 0), (181, 1, 0), (191, 1, 0), (193, 1, 0), (197, 1, 0),
  (199, 2543278692211, 0), (211, 1, 0), (223, 1365619908049, 0), (227, 6871, 0), (229, 1, 2),
  (233, 1, 0), (239, 1, 0), (241, 1, 0), (251, 5039, 0), (257, 1, 0), (263, 1, 0), (269, 1, 0),
  (271, 10993, 0), (277, 1, 0), (281, 1, 0), (283, 1, 0), (293, 1, 0), (307, 1, 0), (311, 1, 0),
  (313, 1, 0), (317, 1, 0), (331, 1, 0), (337, 1, 0), (347, 10993, 0), (349, 5039, 0),
  (353, 11909, 0), (359, 1, 0), (367, 1, 0), (373, 1, 0), (379, 1, 0), (383, 5039, 0),
  (389, 1, 0), (397, 45343, 0), (401, 1, 0), (409, 5039, 0), (419, 9161, 0), (421, 1, 0),
  (431, 26442631, 0), (433, 1, 0), (439, 1, 0), (443, 9161, 0), (449, 1, 0), (457, 1, 0),
  (461, 53129, 0), (463, 1, 0), (467, 1, 0), (479, 5039, 0), (487, 1, 0), (491, 1, 0),
  (499, 1, 0), (503, 1, 0), (509, 1, 0), (521, 1, 0), (523, 1057317733, 0), (541, 1, 0),
  (547, 2749, 0), (557, 1, 0), (563, 10993, 0), (569, 1, 0), (571, 1, 0), (577, 1, 0),
  (587, 1, 0), (593, 1, 0), (599, 1, 0)]

/-- The walk accepts `rows229`. -/
theorem walk_229 : walk 229 1 1 rows229 = true := by decide +kernel

/-- `rows229` covers every odd prime up to `600`. -/
theorem cover_229 : coverOK 600 rows229 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `229`. -/
theorem capE_229 :
    capOKT 600 6 2 rows229 [229] (((2 * 229 + 1 : ℕ) : ℚ) / ((2 * 229 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_229 : capOKT 600 (6 - 1) 1 rows229 [3, 229] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `229` and not `229`. -/
theorem capG_229 : capOKT 600 (6 - 1) 1 rows229 [229] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `229`. -/
theorem capS_229 :
    capOKT 600 6 2 rows229 [5, 23] (((229 : ℕ) : ℚ) / (((229 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `229` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `229` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 229 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 229 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 10) (tE := 2) (DF := 20) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_229 PrivParts.cover_229 PrivParts.capE_229 PrivParts.capF_229
    PrivParts.capG_229

/-- If the prime `229` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 229 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 229 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 10) (t := 2) (mand := [5, 23]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_229 PrivParts.cover_229 PrivParts.capS_229

/-- If the prime `229` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_229
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 229 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 229 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_229
