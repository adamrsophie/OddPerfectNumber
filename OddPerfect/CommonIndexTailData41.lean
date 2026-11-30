import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 41: at least seven prime factors of the Euler index when `41` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `41` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 41`, at least seven when `q = 41`, hence at least seven in both cases.

The certificate `rows41` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 41, p ^ i` and a witness (96 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `41`, and coprime to all
shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1 mod
41`; `q = 5`; `q = 41`, where the odd prime factors of `41 + 1` are mandatory ordinary primes;
otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated by the
kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `41`: odd primes `p ≤ 600`, shared part, witness. -/
def rows41 : List (ℕ × ℕ × ℕ) := [
  (3, 83, 2), (5, 1, 2), (7, 83, 2), (11, 2764903553, 2), (13, 1, 2), (17, 83, 2), (19, 1, 2),
  (23, 83, 2), (29, 231487, 2), (31, 83, 2), (37, 181128161, 2), (41, 83, 2), (43, 1, 2),
  (47, 1, 2), (53, 1, 0), (59, 83, 2), (61, 449279, 2), (67, 1, 2), (71, 1, 0), (73, 2707, 2),
  (79, 1, 2), (83, 1, 2), (89, 1, 2), (97, 7549823, 2), (101, 1, 2), (103, 1, 2), (107, 1, 2),
  (109, 83, 2), (113, 83, 2), (127, 83, 2), (131, 83, 0), (137, 1, 2), (139, 5413, 0),
  (149, 1, 2), (151, 61337, 2), (157, 1, 2), (163, 1, 2), (167, 1, 2), (173, 83, 2), (179, 1, 2),
  (181, 1, 2), (191, 61337, 2), (193, 83, 2), (197, 83, 2), (199, 83, 2), (211, 1, 0),
  (223, 1, 2), (227, 61337, 2), (229, 83, 2), (233, 1, 2), (239, 1, 2), (241, 83, 2),
  (251, 2953, 2), (257, 1, 2), (263, 1, 2), (269, 1, 2), (271, 1, 0), (277, 61337, 2),
  (281, 24847, 2), (283, 739, 2), (293, 5090971, 2), (307, 1, 2), (311, 1, 2), (313, 83, 2),
  (317, 83, 2), (331, 1559, 2), (337, 24847, 2), (347, 1279939, 2), (349, 83, 2), (353, 83, 2),
  (359, 83, 2), (367, 1697483, 2), (373, 83, 2), (379, 1, 2), (383, 1659840557, 2), (389, 1, 2),
  (397, 703692841, 2), (401, 5090971, 2), (409, 83, 0), (419, 83, 2), (421, 1, 2),
  (431, 129397, 2), (433, 1, 0), (439, 1, 0), (443, 61337, 2), (449, 1, 2), (457, 1, 2),
  (461, 1, 2), (463, 106234937, 0), (467, 1, 2), (479, 83, 2), (487, 739, 2), (491, 1, 2),
  (499, 2953, 0), (503, 1, 2), (509, 83, 2), (521, 829297571, 0), (523, 83, 2), (541, 739, 2),
  (547, 245099, 2), (557, 231487, 2), (563, 68143, 2), (569, 1, 2), (571, 1, 2), (577, 1, 2),
  (587, 1231, 2), (593, 83, 2), (599, 1, 2)]

/-- The walk accepts `rows41`. -/
theorem walk_41 : walk 41 1 1 rows41 = true := by decide +kernel

/-- `rows41` covers every odd prime up to `600`. -/
theorem cover_41 : coverOK 600 rows41 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `41`. -/
theorem capE_41 :
    capOKT 600 6 4 rows41 [41] (((2 * 41 + 1 : ℕ) : ℚ) / ((2 * 41 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_41 : capOKT 600 (6 - 1) 4 rows41 [3, 41] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `41` and not `41`. -/
theorem capG_41 : capOKT 600 (6 - 1) 4 rows41 [41] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `41`. -/
theorem capS_41 :
    capOKT 600 6 4 rows41 [3, 7] (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `41` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `41` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 41 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 41 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 3) (tE := 4) (DF := 3) (tF := 4) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_41 PrivParts.cover_41 PrivParts.capE_41 PrivParts.capF_41
    PrivParts.capG_41

/-- If the prime `41` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 41 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 41 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 3) (t := 4) (mand := [3, 7]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_41 PrivParts.cover_41 PrivParts.capS_41

/-- If the prime `41` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_41
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 41 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 41 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_41
