import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 101: at least seven prime factors of the Euler index when `101` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `101` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 101`, at least seven when `q = 101`, hence at least seven in both cases.

The certificate `rows101` lists every odd prime `p ≤ 1200` with a shared part `b` of its row `∑
i < 101, p ^ i` and a witness (116 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `101`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 101`; `q = 5`; `q = 101`, where the odd prime factors of `101 + 1` are mandatory ordinary
primes; otherwise), with the tail above `1200` bounded by shell capacity. All tests are
evaluated by the kernel. The rows were found by an own search; only the kernel checks are
trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `101`: odd primes `p ≤ 1200`, shared part, witness. -/
def rows101 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 1, 2), (7, 3075527569, 0), (11, 1, 2), (13, 1213, 0), (17, 10303, 2),
  (19, 1, 2), (23, 1, 2), (29, 1, 2), (31, 4243, 2), (37, 11717, 2), (41, 1, 0), (43, 1, 2),
  (47, 607, 0), (53, 1, 2), (59, 1, 2), (61, 1, 2), (67, 1, 2), (71, 1, 2), (73, 10909, 2),
  (79, 1, 2), (83, 1, 2), (89, 809, 2), (97, 9091, 2), (101, 4165198187, 2), (103, 1, 2),
  (107, 1, 2), (109, 1, 2), (113, 809, 2), (127, 1, 0), (131, 1, 2), (137, 607, 2), (139, 1, 2),
  (149, 1, 2), (151, 607, 2), (157, 11717, 2), (163, 5657, 2), (167, 607, 2), (173, 3637, 2),
  (179, 1, 2), (181, 1, 2), (191, 1, 2), (193, 607, 2), (197, 1, 2), (199, 1, 2), (211, 1, 2),
  (223, 607, 2), (227, 6869, 2), (229, 10909, 2), (233, 1, 2), (239, 1, 0), (241, 1, 2),
  (251, 1, 2), (257, 1, 2), (263, 33533, 2), (269, 1, 2), (271, 607, 2), (277, 6263, 2),
  (281, 809, 2), (283, 1, 2), (293, 1, 2), (307, 1, 2), (311, 607, 2), (313, 5886079, 2),
  (317, 1, 2), (331, 6263, 2), (337, 1, 2), (347, 736291, 2), (349, 809, 2), (353, 1, 2),
  (359, 1, 0), (367, 7879, 2), (373, 1, 2), (379, 1, 2), (383, 8081, 2), (389, 1, 2),
  (397, 1, 2), (401, 66283069, 2), (409, 809, 2), (419, 1213, 2), (421, 3637, 2),
  (431, 64237, 2), (433, 1, 2), (439, 1, 2), (443, 8081, 2), (449, 1, 2), (457, 1213, 2),
  (461, 1, 0), (463, 1, 2), (467, 1, 2), (479, 1, 2), (487, 1, 2), (491, 85712843, 2),
  (499, 24847, 2), (503, 1, 2), (509, 1, 2), (521, 809, 2), (523, 1, 2), (541, 1, 2),
  (547, 1213, 2), (557, 20201, 2), (563, 1, 2), (569, 1, 2), (571, 385417, 2), (577, 1, 2),
  (587, 5657, 2), (593, 6263, 2), (599, 1, 2), (601, 607, 2), (607, 1, 2), (613, 7354619, 2),
  (617, 1, 0), (619, 1, 2), (631, 1, 2), (641, 1, 2), (643, 4905167, 2), (647, 1, 2),
  (653, 1, 2), (659, 1213, 2), (661, 1, 2), (673, 1, 2), (677, 1, 2), (683, 491063, 2),
  (691, 1, 2), (701, 1, 2), (709, 1, 0), (719, 1, 0), (727, 5657, 0), (733, 1, 0), (739, 809, 0),
  (743, 9293, 0), (751, 1, 0), (757, 1, 0), (761, 1, 0), (769, 607, 0), (773, 5051, 0),
  (787, 1, 0), (797, 5657, 0), (809, 1, 0), (811, 736291, 0), (821, 607, 0), (823, 1, 0),
  (827, 3637, 0), (829, 607, 0), (839, 1213, 0), (853, 1, 0), (857, 1, 0), (859, 607, 0),
  (863, 1, 0), (877, 607, 0), (881, 51967733, 0), (883, 1, 0), (887, 1, 0), (907, 76402663, 0),
  (911, 1, 0), (919, 5657, 0), (929, 1, 0), (937, 5518237, 0), (941, 809, 0), (947, 607, 0),
  (953, 607, 0), (967, 1, 0), (971, 33533, 0), (977, 607, 0), (983, 491063, 0), (991, 42017, 0),
  (997, 3637, 0), (1009, 24847, 0), (1013, 8081, 0), (1019, 1, 0), (1021, 1, 0), (1031, 809, 0),
  (1033, 9293, 0), (1039, 1, 0), (1049, 1, 0), (1051, 171692344403, 0), (1061, 607, 0),
  (1063, 1, 0), (1069, 809, 0), (1087, 6621763, 0), (1091, 1, 0), (1093, 1, 0),
  (1097, 3970951351, 0), (1103, 1, 0), (1109, 1, 0), (1117, 6869, 0), (1123, 9091, 0),
  (1129, 1, 0), (1151, 809, 0), (1153, 809, 0), (1163, 809, 0), (1171, 1, 0), (1181, 607, 0),
  (1187, 607, 0), (1193, 1, 0)]

/-- The walk accepts `rows101`. -/
theorem walk_101 : walk 101 1 1 rows101 = true := by decide +kernel

/-- `rows101` covers every odd prime up to `1200`. -/
theorem cover_101 : coverOK 1200 rows101 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `101`. -/
theorem capE_101 :
    capOKT 1200 6 2 rows101 [101] (((2 * 101 + 1 : ℕ) : ℚ) / ((2 * 101 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_101 : capOKT 1200 (6 - 1) 2 rows101 [3, 101] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `101` and not `101`. -/
theorem capG_101 : capOKT 1200 (6 - 1) 2 rows101 [101] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `101`. -/
theorem capS_101 :
    capOKT 1200 6 2 rows101 [3, 17] (((101 : ℕ) : ℚ) / (((101 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `101` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `101` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 101 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 101 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 1200)
    (DE := 7) (tE := 2) (DF := 7) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_101 PrivParts.cover_101 PrivParts.capE_101 PrivParts.capF_101
    PrivParts.capG_101

/-- If the prime `101` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 101 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 101 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 1200)
    (D := 7) (t := 2) (mand := [3, 17]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_101 PrivParts.cover_101 PrivParts.capS_101

/-- If the prime `101` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_101
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 101 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 101 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_101
