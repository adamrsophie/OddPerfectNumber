import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 149: at least seven prime factors of the Euler index when `149` is not the
special prime, at least five when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `149` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 149`, at least five when `q = 149`, hence at least five in both cases.

The certificate `rows149` lists every odd prime `p ≤ 1200` with a shared part `b` of its row `∑
i < 149, p ^ i` and a witness (58 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `149`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 149`; `q = 5`; `q = 149`, where the odd prime factors of `149 + 1` are mandatory ordinary
primes; otherwise), with the tail above `1200` bounded by shell capacity. All tests are
evaluated by the kernel. The rows were found by an own search; only the kernel checks are
trusted.

The family is not excluded: nothing is proved once the Euler index has 5 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `149`: odd primes `p ≤ 1200`, shared part, witness. -/
def rows149 : List (ℕ × ℕ × ℕ) := [
  (3, 7451, 2), (5, 1, 0), (7, 1, 0), (11, 1, 2), (13, 1, 2), (17, 1, 2), (19, 1, 2), (23, 1, 2),
  (29, 1, 2), (31, 41578451, 2), (37, 2546739589, 2), (41, 1, 2), (43, 1, 2), (47, 1, 2),
  (53, 40529, 2), (59, 1, 2), (61, 247941508531, 2), (67, 13411, 2), (71, 1, 2), (73, 1, 2),
  (79, 1, 0), (83, 1, 2), (89, 1, 2), (97, 1, 2), (101, 15199, 2), (103, 1, 2), (107, 1193, 2),
  (109, 62581, 2), (113, 1, 2), (127, 1, 0), (131, 1, 2), (137, 1789, 2), (139, 1, 2),
  (149, 1193, 2), (151, 1193, 2), (157, 1, 2), (163, 1, 2), (167, 1, 2), (173, 8941, 2),
  (179, 1, 2), (181, 1, 2), (191, 1, 2), (193, 67349, 2), (197, 1, 2), (199, 1, 2), (211, 1, 2),
  (223, 140073709, 2), (227, 1, 2), (229, 1, 2), (233, 1193, 2), (239, 2087, 2), (241, 1, 2),
  (251, 1, 2), (257, 1, 2), (263, 54833, 2), (269, 1193, 2), (271, 1, 2), (277, 1, 2),
  (281, 1, 2), (283, 1, 2), (293, 1, 2), (307, 1, 2), (311, 1193, 0), (313, 251513, 0),
  (317, 67349, 0), (331, 2087, 0), (337, 1193, 0), (347, 1, 0), (349, 1, 0), (353, 1, 0),
  (359, 1, 0), (367, 1, 0), (373, 1, 0), (379, 1, 0), (383, 33377, 0), (389, 1, 0),
  (397, 1789, 0), (401, 1, 0), (409, 1, 0), (419, 1, 0), (421, 1, 0), (431, 1, 0), (433, 1, 0),
  (439, 1, 0), (443, 33377, 0), (449, 1, 0), (457, 1, 0), (461, 12517, 0), (463, 4799887, 0),
  (467, 15995449, 0), (479, 1, 0), (487, 20563, 0), (491, 1, 0), (499, 1789, 0), (503, 1, 0),
  (509, 1, 0), (521, 1193, 0), (523, 1, 0), (541, 1, 0), (547, 2683, 0), (557, 1, 0),
  (563, 1, 0), (569, 2683, 0), (571, 1193, 0), (577, 20563, 0), (587, 1789, 0), (593, 2087, 0),
  (599, 1, 0), (601, 12517, 0), (607, 1, 0), (613, 251513, 0), (617, 8941, 0), (619, 1, 0),
  (631, 1, 0), (641, 1193, 0), (643, 1, 0), (647, 1, 0), (653, 1, 0), (659, 2087, 0),
  (661, 1, 0), (673, 3766238731, 0), (677, 10729, 0), (683, 1, 0), (691, 221713, 0), (701, 1, 0),
  (709, 1, 0), (719, 1789, 0), (727, 2489791, 0), (733, 47681, 0), (739, 1, 0),
  (743, 2489791, 0), (751, 54833, 0), (757, 99125231, 0), (761, 1, 0), (769, 26821, 0),
  (773, 170885419, 0), (787, 1, 0), (797, 68839789, 0), (809, 1, 0), (811, 2683, 0), (821, 1, 0),
  (823, 7451, 0), (827, 1, 0), (829, 1789, 0), (839, 85301309, 0), (853, 1, 0), (857, 1, 0),
  (859, 2683, 0), (863, 74659133, 0), (877, 48351097, 0), (881, 26821, 0), (883, 1193, 0),
  (887, 117413, 0), (907, 1, 0), (911, 1, 0), (919, 11027, 0), (929, 1, 0), (937, 2683, 0),
  (941, 139034669017, 0), (947, 13411, 0), (953, 119210955673, 0), (967, 13411, 0),
  (971, 10729, 0), (977, 1, 0), (983, 1, 0), (991, 1, 0), (997, 1, 0), (1009, 15199, 0),
  (1013, 7451, 0), (1019, 1, 0), (1021, 1, 0), (1031, 275651, 0), (1033, 2087, 0), (1039, 1, 0),
  (1049, 1, 0), (1051, 8941, 0), (1061, 1, 0), (1063, 1, 0), (1069, 1, 0), (1087, 2087, 0),
  (1091, 1193, 0), (1093, 1, 0), (1097, 1, 0), (1103, 1, 0), (1109, 1, 0), (1117, 16987, 0),
  (1123, 1, 0), (1129, 1, 0), (1151, 1193, 0), (1153, 1, 0), (1163, 1, 0), (1171, 1, 0),
  (1181, 23013349, 0), (1187, 1, 0), (1193, 1, 0)]

/-- The walk accepts `rows149`. -/
theorem walk_149 : walk 149 1 1 rows149 = true := by decide +kernel

/-- `rows149` covers every odd prime up to `1200`. -/
theorem cover_149 : coverOK 1200 rows149 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `149`. -/
theorem capE_149 :
    capOKT 1200 6 2 rows149 [149] (((2 * 149 + 1 : ℕ) : ℚ) / ((2 * 149 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_149 : capOKT 1200 (6 - 1) 2 rows149 [3, 149] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `149` and not `149`. -/
theorem capG_149 : capOKT 1200 (6 - 1) 2 rows149 [149] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `149`. -/
theorem capS_149 :
    capOKT 1200 4 1 rows149 [3, 5] (((149 : ℕ) : ℚ) / (((149 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `149` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `149` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 149 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 149 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 1200)
    (DE := 8) (tE := 2) (DF := 8) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_149 PrivParts.cover_149 PrivParts.capE_149 PrivParts.capF_149
    PrivParts.capG_149

/-- If the prime `149` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least five prime factors. Nothing is proved for an Euler index with
5 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem five_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 149 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 149 ∣ N.factorization p + 1) :
    5 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 4) (B := 1200)
    (D := 16) (t := 1) (mand := [3, 5]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_149 PrivParts.cover_149 PrivParts.capS_149

/-- If the prime `149` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least five prime factors. Nothing is proved for an Euler index with 5 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem five_le_card_primeFactors_eulerIndex_of_common_index_149
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 149 ∣ N.factorization p + 1) :
    5 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 149 = q
  · have := five_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne
#print axioms OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq
#print axioms OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_149
