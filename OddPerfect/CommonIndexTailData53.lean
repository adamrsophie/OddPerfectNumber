import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 53: at least seven prime factors of the Euler index when `53` is not the
special prime, at least six when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `53` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 53`, at least six when `q = 53`, hence at least six in both cases.

The certificate `rows53` lists every odd prime `p ≤ 1200` with a shared part `b` of its row `∑ i
< 53, p ^ i` and a witness (179 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `53`, and coprime to all
shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1 mod
53`; `q = 5`; `q = 53`, where the odd prime factors of `53 + 1` are mandatory ordinary primes;
otherwise), with the tail above `1200` bounded by shell capacity. All tests are evaluated by the
kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 6 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `53`: odd primes `p ≤ 1200`, shared part, witness. -/
def rows53 : List (ℕ × ℕ × ℕ) := [
  (3, 2586083, 0), (5, 1, 2), (7, 8269, 2), (11, 107, 2), (13, 107, 2), (17, 1, 2), (19, 107, 2),
  (23, 107, 2), (29, 1134307, 0), (31, 218149, 2), (37, 84350561, 2), (41, 107, 2), (43, 1, 2),
  (47, 107, 2), (53, 107, 2), (59, 1, 2), (61, 249631, 0), (67, 1, 2), (71, 1, 2), (73, 1, 2),
  (79, 249631, 2), (83, 107, 2), (89, 107, 2), (97, 1, 2), (101, 107, 2), (103, 1, 2),
  (107, 1, 2), (109, 1, 2), (113, 1061, 0), (127, 743, 2), (131, 1, 2), (137, 107, 2),
  (139, 1, 2), (149, 107, 2), (151, 107, 2), (157, 6361, 0), (163, 107, 2), (167, 1, 2),
  (173, 1061, 2), (179, 1, 2), (181, 1061, 2), (191, 1697, 2), (193, 107, 2), (197, 578549, 2),
  (199, 107, 2), (211, 1, 2), (223, 107, 2), (227, 107, 2), (229, 8269, 2), (233, 107, 2),
  (239, 79501, 2), (241, 79501, 2), (251, 107, 2), (257, 1, 2), (263, 107, 2), (269, 8269, 2),
  (271, 79501, 2), (277, 1, 2), (281, 1, 2), (283, 107, 2), (293, 107, 2), (307, 1, 0),
  (311, 1, 2), (313, 23341943, 2), (317, 1697, 2), (331, 113527, 2), (337, 107, 2), (347, 1, 2),
  (349, 25643309, 2), (353, 1, 2), (359, 1, 2), (367, 1061, 2), (373, 760021, 2), (379, 1, 0),
  (383, 107, 2), (389, 1, 2), (397, 2495347, 2), (401, 1, 2), (409, 5407, 2), (419, 1, 2),
  (421, 453787, 0), (431, 107, 2), (433, 1, 2), (439, 107, 2), (443, 1, 2), (449, 63839773, 2),
  (457, 107, 2), (461, 107, 2), (463, 2803583719, 2), (467, 107, 2), (479, 10601, 2),
  (487, 1, 2), (491, 1, 2), (499, 1, 2), (503, 107, 2), (509, 107, 2), (521, 23321, 2),
  (523, 5174497, 2), (541, 15053, 2), (547, 107, 2), (557, 1, 2), (563, 1, 2), (569, 374393, 2),
  (571, 107, 2), (577, 181579, 2), (587, 107, 2), (593, 2333, 2), (599, 760021, 2), (601, 1, 2),
  (607, 1, 2), (613, 1, 2), (617, 1697, 2), (619, 1, 2), (631, 1, 2), (641, 6679, 2),
  (643, 1697, 2), (647, 1, 2), (653, 79501, 2), (659, 1, 2), (661, 340367, 2), (673, 1, 2),
  (677, 340367, 0), (683, 107, 2), (691, 107, 0), (701, 743, 2), (709, 1, 2), (719, 1, 2),
  (727, 107, 0), (733, 1, 2), (739, 1, 2), (743, 107, 2), (751, 1, 2), (757, 1, 2),
  (761, 107, 2), (769, 4877, 2), (773, 1, 2), (787, 1, 2), (797, 107, 2), (809, 6043, 2),
  (811, 646601, 0), (821, 2333, 2), (823, 1, 2), (827, 1, 2), (829, 3923, 2), (839, 107, 2),
  (853, 1, 2), (857, 1, 2), (859, 107, 2), (863, 1, 2), (877, 1, 2), (881, 107, 2),
  (883, 107, 2), (887, 21497390633, 0), (907, 1, 2), (911, 1, 2), (919, 743, 2), (929, 1, 0),
  (937, 107, 2), (941, 79501, 2), (947, 3923, 2), (953, 1, 2), (967, 28396579879, 2),
  (971, 1, 2), (977, 107, 2), (983, 8693, 2), (991, 1, 2), (997, 107, 2), (1009, 7103, 0),
  (1013, 6361, 2), (1019, 107, 2), (1021, 743, 2), (1031, 1, 2), (1033, 1, 2), (1039, 453787, 2),
  (1049, 1134307, 2), (1051, 1, 2), (1061, 1, 2), (1063, 107, 2), (1069, 1, 2), (1087, 1, 2),
  (1091, 1, 2), (1093, 107, 2), (1097, 760021, 2), (1103, 107, 2), (1109, 340367, 2),
  (1117, 107, 2), (1123, 107, 2), (1129, 30529, 2), (1151, 107, 2), (1153, 113527, 2),
  (1163, 1, 2), (1171, 107, 2), (1181, 107, 0), (1187, 79501, 2), (1193, 107, 2)]

/-- The walk accepts `rows53`. -/
theorem walk_53 : walk 53 1 1 rows53 = true := by decide +kernel

/-- `rows53` covers every odd prime up to `1200`. -/
theorem cover_53 : coverOK 1200 rows53 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `53`. -/
theorem capE_53 :
    capOKT 1200 6 3 rows53 [53] (((2 * 53 + 1 : ℕ) : ℚ) / ((2 * 53 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_53 : capOKT 1200 (6 - 1) 2 rows53 [3, 53] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `53` and not `53`. -/
theorem capG_53 : capOKT 1200 (6 - 1) 2 rows53 [53] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `53`. -/
theorem capS_53 :
    capOKT 1200 5 2 rows53 [3] (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `53` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `53` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 53 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 53 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 1200)
    (DE := 4) (tE := 3) (DF := 5) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_53 PrivParts.cover_53 PrivParts.capE_53 PrivParts.capF_53
    PrivParts.capG_53

/-- If the prime `53` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least six prime factors. Nothing is proved for an Euler index with
6 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 53 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 53 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 5) (B := 1200)
    (D := 5) (t := 2) (mand := [3]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_53 PrivParts.cover_53 PrivParts.capS_53

/-- If the prime `53` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least six prime factors. Nothing is proved for an Euler index with 6 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_53
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 53 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 53 = q
  · have := six_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_53
