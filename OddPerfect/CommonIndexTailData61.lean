import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 61: at least six prime factors of the Euler index when `61` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `61` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least six prime
factors when `q ≠ 61`, at least seven when `q = 61`, hence at least six in both cases.

The certificate `rows61` lists every odd prime `p ≤ 1200` with a shared part `b` of its row `∑ i
< 61, p ^ i` and a witness (180 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `61`, and coprime to all
shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1 mod
61`; `q = 5`; `q = 61`, where the odd prime factors of `61 + 1` are mandatory ordinary primes;
otherwise), with the tail above `1200` bounded by shell capacity. All tests are evaluated by the
kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 6 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `61`: odd primes `p ≤ 1200`, shared part, witness. -/
def rows61 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 0), (5, 8419, 2), (7, 1746553, 2), (11, 1, 2), (13, 19164493, 2), (17, 1, 2),
  (19, 1, 0), (23, 1, 2), (29, 1, 0), (31, 1, 2), (37, 1, 2), (41, 1, 2), (43, 8663, 2),
  (47, 367, 2), (53, 1, 2), (59, 895847, 2), (61, 977, 2), (67, 3934379, 2), (71, 1, 2),
  (73, 1, 0), (79, 1, 2), (83, 111143, 2), (89, 8821333, 2), (97, 1, 2), (101, 358559, 2),
  (103, 2441, 2), (107, 367, 2), (109, 1, 2), (113, 1, 2), (127, 1, 2), (131, 3457603, 2),
  (137, 367, 2), (139, 1, 0), (149, 1, 2), (151, 2507711, 2), (157, 5857, 2), (163, 1, 2),
  (167, 1, 2), (173, 4271, 2), (179, 977, 2), (181, 5003, 2), (191, 127247, 0), (193, 1, 2),
  (197, 733, 2), (199, 367, 2), (211, 1477909, 2), (223, 1, 2), (227, 1, 2),
  (229, 352175449343, 2), (233, 97967, 2), (239, 1709, 2), (241, 1, 2), (251, 1, 2), (257, 1, 2),
  (263, 4472033, 2), (269, 4530349, 2), (271, 1, 2), (277, 1, 2), (281, 6313501, 2),
  (283, 6101, 2), (293, 9151, 2), (307, 1, 2), (311, 1, 2), (313, 977, 2), (317, 977, 2),
  (331, 239137447, 2), (337, 1, 2), (347, 1, 2), (349, 977, 2), (353, 1, 2), (359, 1709, 2),
  (367, 578631971, 2), (373, 1, 2), (379, 1, 2), (383, 1, 2), (389, 8550127, 2), (397, 1, 2),
  (401, 3539, 2), (409, 1, 2), (419, 367, 2), (421, 1, 0), (431, 262823747, 2), (433, 1, 2),
  (439, 367, 2), (443, 1, 2), (449, 1, 2), (457, 4271, 2), (461, 1, 2), (463, 8297, 2),
  (467, 1, 0), (479, 1, 2), (487, 2955451, 2), (491, 367, 2), (499, 367, 2), (503, 1, 2),
  (509, 2441, 2), (521, 1, 2), (523, 1, 2), (541, 34649, 2), (547, 1, 2), (557, 367, 2),
  (563, 1, 2), (569, 1, 2), (571, 6313501, 2), (577, 1, 2), (587, 367, 0), (593, 367, 2),
  (599, 8297, 2), (601, 8053, 2), (607, 733, 2), (613, 1, 2), (617, 1709, 2), (619, 1, 2),
  (631, 127247, 2), (641, 1, 2), (643, 1, 2), (647, 1, 2), (653, 977, 2), (659, 627203, 2),
  (661, 1, 2), (673, 1, 2), (677, 34649, 2), (683, 1, 2), (691, 1, 2), (701, 4271, 2),
  (709, 1, 0), (719, 111143, 2), (727, 1, 2), (733, 1, 2), (739, 4171669, 2), (743, 269011, 2),
  (751, 4637, 2), (757, 1, 2), (761, 1, 2), (769, 77042269, 2), (773, 1, 2), (787, 8419, 2),
  (797, 11014771, 2), (809, 26651720939, 2), (811, 1, 2), (821, 367, 2), (823, 8053, 2),
  (827, 1, 2), (829, 1, 2), (839, 367, 2), (853, 1, 2), (857, 977, 2), (859, 4759, 2),
  (863, 1, 2), (877, 8053, 2), (881, 1, 2), (883, 1, 2), (887, 1, 2), (907, 1, 2), (911, 1, 2),
  (919, 1, 2), (929, 1709, 2), (937, 1, 0), (941, 1, 2), (947, 1, 2), (953, 733, 0),
  (967, 30013, 2), (971, 1, 0), (977, 1, 2), (983, 1, 2), (991, 977, 2), (997, 3539, 2),
  (1009, 1, 2), (1013, 1, 2), (1019, 1, 2), (1021, 1, 2), (1031, 5857, 2), (1033, 3179321, 2),
  (1039, 4271, 0), (1049, 1, 2), (1051, 1, 2), (1061, 367, 2), (1063, 367, 0), (1069, 1, 2),
  (1087, 1, 2), (1091, 6833, 2), (1093, 1, 2), (1097, 1252697, 2), (1103, 1, 2), (1109, 367, 2),
  (1117, 14805067, 2), (1123, 1, 2), (1129, 1, 2), (1151, 1, 2), (1153, 367, 2), (1163, 1, 2),
  (1171, 1, 2), (1181, 1, 2), (1187, 1, 2), (1193, 1, 2)]

/-- The walk accepts `rows61`. -/
theorem walk_61 : walk 61 1 1 rows61 = true := by decide +kernel

/-- `rows61` covers every odd prime up to `1200`. -/
theorem cover_61 : coverOK 1200 rows61 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `61`. -/
theorem capE_61 :
    capOKT 1200 5 3 rows61 [61] (((2 * 61 + 1 : ℕ) : ℚ) / ((2 * 61 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_61 : capOKT 1200 (5 - 1) 2 rows61 [3, 61] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `61` and not `61`. -/
theorem capG_61 : capOKT 1200 (5 - 1) 2 rows61 [61] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `61`. -/
theorem capS_61 :
    capOKT 1200 6 3 rows61 [31] (((61 : ℕ) : ℚ) / (((61 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `61` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `61` is not the special prime, then the
Euler index has at least six prime factors. Nothing is proved for an Euler index with
6 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_61_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 61 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 61 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 5) (B := 1200)
    (DE := 4) (tE := 3) (DF := 6) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_61 PrivParts.cover_61 PrivParts.capE_61 PrivParts.capF_61
    PrivParts.capG_61

/-- If the prime `61` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_61_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 61 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 61 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 1200)
    (D := 4) (t := 3) (mand := [31]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_61 PrivParts.cover_61 PrivParts.capS_61

/-- If the prime `61` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least six prime factors. Nothing is proved for an Euler index with 6 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_61
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 61 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 61 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_61_of_eq h hq hN hqm hlq hdiv
    omega
  · have := six_le_card_primeFactors_eulerIndex_of_common_index_61_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_61_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_61_of_eq
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_61
