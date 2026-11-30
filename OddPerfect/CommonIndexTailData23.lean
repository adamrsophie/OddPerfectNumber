import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 23: the Euler index has at least six prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `23` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least six prime
factors.

The certificate `rows23` lists every odd prime `p ≤ 1200` with a shared part `b` of its row `∑ i
< 23, p ^ i` and a witness (159 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `23`, and coprime to all
shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q ≡ 1
mod 23`; `q = 5`; otherwise; `q = 23` is impossible because `23` is `3` modulo `4`), with the
tail above `1200` bounded by shell capacity. All tests are evaluated by the kernel. The rows
were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 6 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `23`: odd primes `p ≤ 1200`, shared part, witness. -/
def rows23 : List (ℕ × ℕ × ℕ) := [
  (3, 47, 0), (5, 1, 2), (7, 144901, 0), (11, 829, 2), (13, 1381, 0), (17, 47, 0),
  (19, 650119, 2), (23, 594229, 2), (29, 1, 2), (31, 1, 2), (37, 47, 2), (41, 28429, 2),
  (43, 1, 2), (47, 1, 2), (53, 2209, 2), (59, 38963, 2), (61, 47, 0), (67, 1, 2), (71, 2209, 2),
  (73, 1, 0), (79, 6533, 2), (83, 47, 0), (89, 47, 2), (97, 47, 2), (101, 47, 0),
  (103, 28153, 0), (107, 1, 2), (109, 5521, 2), (113, 1, 0), (127, 1, 0), (131, 1809641, 0),
  (137, 1381, 2), (139, 1, 2), (149, 47, 2), (151, 599, 2), (157, 10436590217, 2), (163, 1, 2),
  (167, 461, 2), (173, 6533, 2), (179, 1, 2), (181, 461, 0), (191, 6533, 2), (193, 1, 2),
  (197, 47, 2), (199, 1151, 2), (211, 277, 2), (223, 1398953, 0), (227, 1, 2), (229, 461, 0),
  (233, 599, 0), (239, 6533, 2), (241, 47, 2), (251, 6533, 0), (257, 1, 0), (263, 240029, 2),
  (269, 47, 2), (271, 32477, 2), (277, 47, 2), (281, 1, 2), (283, 967, 2), (293, 277, 0),
  (307, 13019, 2), (311, 691, 2), (313, 5107, 2), (317, 1381, 2), (331, 47, 2), (337, 47, 2),
  (347, 47, 2), (349, 967, 2), (353, 47, 2), (359, 461, 2), (367, 1, 2), (373, 1, 0),
  (379, 19453723, 2), (383, 47, 2), (389, 1, 2), (397, 110309, 2), (401, 47, 0), (409, 139, 2),
  (419, 1, 2), (421, 1151, 2), (431, 47, 2), (433, 1, 2), (439, 80752909, 2), (443, 4831, 2),
  (449, 1933, 2), (457, 47, 0), (461, 139, 2), (463, 1, 2), (467, 1151, 2), (479, 2209, 2),
  (487, 47, 2), (491, 21667, 0), (499, 1, 2), (503, 2347, 2), (509, 1, 2), (521, 47, 2),
  (523, 6533, 2), (541, 13019, 0), (547, 1, 2), (557, 3727, 2), (563, 47657, 2), (569, 1933, 2),
  (571, 47, 2), (577, 4463, 0), (587, 1, 2), (593, 1, 2), (599, 1, 0), (601, 6533, 2),
  (607, 5107, 2), (613, 6533, 2), (617, 28153, 2), (619, 6533, 2), (631, 1, 2), (641, 967, 2),
  (643, 47, 2), (647, 6533, 0), (653, 47, 2), (659, 691, 2), (661, 47, 2), (673, 1, 2),
  (677, 1, 2), (683, 47, 2), (691, 1, 2), (701, 83261, 2), (709, 13019, 2), (719, 47, 2),
  (727, 33168347, 2), (733, 47, 0), (739, 6533, 2), (743, 1, 2), (751, 1, 2), (757, 277, 2),
  (761, 47, 2), (769, 47, 2), (773, 144901, 2), (787, 4831, 2), (797, 3727, 2),
  (809, 2227091, 2), (811, 311343181, 0), (821, 1427, 2), (823, 47, 2), (827, 13019, 2),
  (829, 1, 2), (839, 5521, 2), (853, 32404103, 2), (857, 1, 0), (859, 1, 2), (863, 47, 2),
  (877, 461, 2), (881, 1421263, 2), (883, 13019, 2), (887, 1, 2), (907, 54097, 0),
  (911, 6533, 2), (919, 1, 2), (929, 47, 2), (937, 1151, 2), (941, 1970687, 2), (947, 47, 2),
  (953, 967, 2), (967, 47, 2), (971, 17159, 2), (977, 60583, 2), (983, 599, 2), (991, 47, 2),
  (997, 1, 0), (1009, 140807, 2), (1013, 1933, 2), (1019, 47, 2), (1021, 209761, 2),
  (1031, 1, 2), (1033, 1, 2), (1039, 967, 2), (1049, 277, 2), (1051, 47, 2), (1061, 47, 2),
  (1063, 1, 2), (1069, 1, 0), (1087, 13019, 2), (1091, 691, 2), (1093, 47, 2), (1097, 28153, 2),
  (1103, 461, 2), (1109, 47, 0), (1117, 47, 2), (1123, 47, 2), (1129, 1381, 2), (1151, 461, 2),
  (1153, 47, 0), (1163, 967, 0), (1171, 1, 2), (1181, 47, 2), (1187, 1336163, 2), (1193, 47, 2)]

/-- The walk accepts `rows23`. -/
theorem walk_23 : walk 23 1 1 rows23 = true := by decide +kernel

/-- `rows23` covers every odd prime up to `1200`. -/
theorem cover_23 : coverOK 1200 rows23 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `23`. -/
theorem capE_23 :
    capOKT 1200 5 5 rows23 [23] (((2 * 23 + 1 : ℕ) : ℚ) / ((2 * 23 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_23 : capOKT 1200 (5 - 1) 5 rows23 [3, 23] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `23` and not `23`. -/
theorem capG_23 : capOKT 1200 (5 - 1) 5 rows23 [23] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `23` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least six prime factors. Nothing is proved for an Euler index with 6 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_23
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 23 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 5) (B := 1200)
    (DE := 2) (tE := 5) (DF := 2) (tF := 5) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_23 PrivParts.cover_23 PrivParts.capE_23 PrivParts.capF_23
    PrivParts.capG_23

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_23
