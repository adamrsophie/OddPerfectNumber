import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 73: at least seven prime factors of the Euler index when `73` is not the
special prime, at least eight when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `73` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 73`, at least eight when `q = 73`, hence at least seven in both cases.

The certificate `rows73` lists every odd prime `p ≤ 1200` with a shared part `b` of its row `∑ i
< 73, p ^ i` and a witness (182 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `73`, and coprime to all
shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1 mod
73`; `q = 5`; `q = 73`, where the odd prime factors of `73 + 1` are mandatory ordinary primes;
otherwise), with the tail above `1200` bounded by shell capacity. All tests are evaluated by the
kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `73`: odd primes `p ≤ 1200`, shared part, witness. -/
def rows73 : List (ℕ × ℕ × ℕ) := [
  (3, 11243, 2), (5, 1, 2), (7, 439, 2), (11, 1, 0), (13, 1, 2), (17, 293, 2), (19, 1, 2),
  (23, 1, 2), (29, 1, 2), (31, 1, 2), (37, 1, 2), (41, 1, 2), (43, 877, 2), (47, 1, 0),
  (53, 293, 2), (59, 256961, 2), (61, 439, 2), (67, 1, 0), (71, 1, 2), (73, 128627, 2),
  (79, 43211743079, 2), (83, 4673, 2), (89, 6133, 2), (97, 28909, 2), (101, 1, 2),
  (103, 3012857, 2), (107, 1, 2), (109, 128627, 2), (113, 8761, 2), (127, 3458011, 2),
  (131, 877, 2), (137, 206703589, 0), (139, 1, 2), (149, 293, 2), (151, 1, 2), (157, 1, 2),
  (163, 3359, 2), (167, 1409339, 2), (173, 1, 2), (179, 18809911, 2), (181, 1, 2), (191, 293, 2),
  (193, 1, 2), (197, 293, 2), (199, 877, 2), (211, 1, 2), (223, 2884669, 2), (227, 1, 2),
  (229, 293, 2), (233, 1, 2), (239, 1, 2), (241, 3797, 2), (251, 439, 2), (257, 1, 2),
  (263, 1, 2), (269, 1, 2), (271, 439, 2), (277, 1, 2), (281, 1, 2), (283, 293, 2),
  (293, 4673, 2), (307, 1, 2), (311, 1, 2), (313, 1, 2), (317, 293, 2), (331, 128627, 2),
  (337, 1607, 2), (347, 25978523579, 2), (349, 1925303, 2), (353, 293, 2), (359, 6571, 0),
  (367, 1, 2), (373, 1, 2), (379, 1, 2), (383, 293, 2), (389, 1, 2), (397, 439, 2), (401, 1, 2),
  (409, 6863, 2), (419, 256961, 2), (421, 1, 0), (431, 1, 2), (433, 128627, 2), (439, 1, 2),
  (443, 128627, 2), (449, 9929, 2), (457, 439, 2), (461, 1, 2), (463, 1, 2), (467, 674910259, 2),
  (479, 293, 2), (487, 1, 2), (491, 9491, 2), (499, 293, 2), (503, 128627, 2), (509, 3797, 2),
  (521, 1, 2), (523, 1, 2), (541, 1, 2), (547, 1, 2), (557, 2817071, 2), (563, 1, 2),
  (569, 439, 2), (571, 293, 2), (577, 450452633, 2), (587, 1, 2), (593, 8067523, 2),
  (599, 1753, 2), (601, 439, 2), (607, 1753, 2), (613, 1, 2), (617, 18251, 2), (619, 293, 2),
  (631, 1, 0), (641, 293, 2), (643, 513629, 2), (647, 1, 2), (653, 3797, 2), (659, 128627, 2),
  (661, 1, 2), (673, 1, 2), (677, 293, 2), (683, 1474601, 2), (691, 439, 2), (701, 293, 2),
  (709, 470851, 2), (719, 293, 2), (727, 128627, 2), (733, 1, 2), (739, 1, 2), (743, 27449, 2),
  (751, 1, 2), (757, 16006127, 2), (761, 3797, 2), (769, 1, 2), (773, 177616056427763, 0),
  (787, 9219901, 2), (797, 1, 2), (809, 1, 2), (811, 293, 2), (821, 85849, 2), (823, 1, 2),
  (827, 1, 2), (829, 877, 2), (839, 6863, 2), (853, 30661, 2), (857, 705473, 2), (859, 1, 2),
  (863, 9929, 2), (877, 1, 2), (881, 1, 2), (883, 1, 2), (887, 439, 2), (907, 1, 2),
  (911, 15252037, 2), (919, 5293777793, 2), (929, 1, 0), (937, 1, 0), (941, 439, 2),
  (947, 16637723, 2), (953, 1, 2), (967, 260518459, 2), (971, 1, 2), (977, 1, 2), (983, 1, 2),
  (991, 1, 2), (997, 1, 2), (1009, 1, 2), (1013, 8067523, 0), (1019, 128627, 2), (1021, 1, 0),
  (1031, 1, 2), (1033, 10513, 2), (1039, 1, 2), (1049, 1, 0), (1051, 2909197, 2),
  (1061, 3797, 2), (1063, 1, 2), (1069, 1, 2), (1087, 439, 2), (1091, 1, 2), (1093, 1, 2),
  (1097, 12347218979, 2), (1103, 20153257, 2), (1109, 1, 2), (1117, 6863, 2), (1123, 293, 2),
  (1129, 128627, 2), (1151, 293, 2), (1153, 877, 2), (1163, 293, 2), (1171, 1, 2),
  (1181, 6336401, 2), (1187, 1, 2), (1193, 1, 2)]

/-- The walk accepts `rows73`. -/
theorem walk_73 : walk 73 1 1 rows73 = true := by decide +kernel

/-- `rows73` covers every odd prime up to `1200`. -/
theorem cover_73 : coverOK 1200 rows73 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `73`. -/
theorem capE_73 :
    capOKT 1200 6 3 rows73 [73] (((2 * 73 + 1 : ℕ) : ℚ) / ((2 * 73 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_73 : capOKT 1200 (6 - 1) 2 rows73 [3, 73] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `73` and not `73`. -/
theorem capG_73 : capOKT 1200 (6 - 1) 2 rows73 [73] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `73`. -/
theorem capS_73 :
    capOKT 1200 7 3 rows73 [37] (((73 : ℕ) : ℚ) / (((73 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `73` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `73` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_73_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 73 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 73 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 1200)
    (DE := 5) (tE := 3) (DF := 6) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_73 PrivParts.cover_73 PrivParts.capE_73 PrivParts.capF_73
    PrivParts.capG_73

/-- If the prime `73` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_73_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 73 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 73 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 7) (B := 1200)
    (D := 5) (t := 3) (mand := [37]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_73 PrivParts.cover_73 PrivParts.capS_73

/-- If the prime `73` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_73
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 73 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 73 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_73_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_73_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_73_of_ne
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_73_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_73
