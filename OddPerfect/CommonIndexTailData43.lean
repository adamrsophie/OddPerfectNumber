import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 43: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `43` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors.

The certificate `rows43` lists every odd prime `p ≤ 1200` with a shared part `b` of its row `∑ i
< 43, p ^ i` and a witness (170 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `43`, and coprime to all
shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q ≡ 1
mod 43`; `q = 5`; otherwise; `q = 43` is impossible because `43` is `3` modulo `4`), with the
tail above `1200` bounded by shell capacity. All tests are evaluated by the kernel. The rows
were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `43`: odd primes `p ≤ 1200`, shared part, witness. -/
def rows43 : List (ℕ × ℕ × ℕ) := [
  (3, 431, 0), (5, 1, 2), (7, 1, 2), (11, 1, 2), (13, 1, 2), (17, 1549, 2), (19, 1, 2),
  (23, 173, 2), (29, 173, 2), (31, 1, 2), (37, 1, 2), (41, 947, 0), (43, 173, 2),
  (47, 223343, 2), (53, 1, 2), (59, 1, 2), (61, 1, 2), (67, 1291, 2), (71, 1, 2), (73, 4903, 0),
  (79, 1, 2), (83, 173, 0), (89, 1, 0), (97, 1, 2), (101, 1, 2), (103, 1979, 2), (107, 1, 2),
  (109, 1785533, 2), (113, 1033, 2), (127, 947, 2), (131, 947, 2), (137, 1, 2), (139, 173, 2),
  (149, 74563, 2), (151, 1, 0), (157, 1, 2), (163, 1, 0), (167, 1, 2), (173, 1, 2),
  (179, 173, 2), (181, 1979, 0), (191, 1, 2), (193, 22963, 2), (197, 12041, 0), (199, 1, 2),
  (211, 1, 2), (223, 1, 2), (227, 2554889, 0), (229, 431, 0), (233, 223343, 2), (239, 947, 2),
  (241, 26317, 2), (251, 1, 2), (257, 173, 0), (263, 1033, 2), (269, 342367, 2), (271, 1, 2),
  (277, 1466903, 2), (281, 1, 2), (283, 1466903, 2), (293, 1, 2), (307, 1, 2), (311, 173, 0),
  (313, 173, 2), (317, 1777793, 2), (331, 610171, 2), (337, 74563, 2), (347, 947, 2),
  (349, 1, 2), (353, 1, 2), (359, 20200283, 2), (367, 1, 2), (373, 2044307, 0), (379, 1, 2),
  (383, 1, 2), (389, 173, 0), (397, 173, 2), (401, 3527, 2), (409, 1, 0), (419, 1033, 2),
  (421, 1, 2), (431, 387001, 2), (433, 431, 2), (439, 431, 2), (443, 431, 2), (449, 2113193, 2),
  (457, 1, 0), (461, 1, 2), (463, 74563, 2), (467, 431, 2), (479, 77023579, 2), (487, 1721, 2),
  (491, 1, 2), (499, 1, 2), (503, 431, 2), (509, 1, 2), (521, 1033, 0), (523, 7330727, 2),
  (541, 70611161, 0), (547, 1291, 2), (557, 1, 2), (563, 1600117, 2), (569, 21157, 2),
  (571, 173, 2), (577, 1, 2), (587, 3527, 2), (593, 431, 2), (599, 2044307, 2), (601, 1, 2),
  (607, 1, 2), (613, 3527, 2), (617, 1, 2), (619, 173, 2), (631, 1, 2), (641, 5591, 2),
  (643, 173, 2), (647, 431, 2), (653, 1, 0), (659, 173, 2), (661, 178709, 2), (673, 7741, 2),
  (677, 173, 2), (683, 173, 2), (691, 108662893, 2), (701, 1, 2), (709, 1, 0), (719, 556421, 2),
  (727, 1, 2), (733, 18061, 2), (739, 173, 2), (743, 520903, 2), (751, 1, 2), (757, 1, 2),
  (761, 964147, 2), (769, 1, 2), (773, 173, 2), (787, 1785533, 0), (797, 1, 2), (809, 173, 2),
  (811, 173, 2), (821, 1, 0), (823, 1, 2), (827, 173, 2), (829, 1333603, 2), (839, 1, 2),
  (853, 1, 2), (857, 1, 2), (859, 1979, 2), (863, 1, 2), (877, 1, 0), (881, 173, 2),
  (883, 3613, 2), (887, 3660161, 2), (907, 1, 2), (911, 1, 2), (919, 1979, 2), (929, 1, 2),
  (937, 3011, 2), (941, 1549, 2), (947, 1, 2), (953, 1, 2), (967, 1, 2), (971, 2722847, 2),
  (977, 947, 2), (983, 173, 2), (991, 1033, 2), (997, 178709, 2), (1009, 1, 2), (1013, 173, 2),
  (1019, 1, 2), (1021, 1, 2), (1031, 1, 2), (1033, 1, 2), (1039, 1, 2), (1049, 1, 2),
  (1051, 3065471, 2), (1061, 714317, 2), (1063, 1, 2), (1069, 1, 0), (1087, 11402827, 2),
  (1091, 431, 2), (1093, 18061, 2), (1097, 2044307, 2), (1103, 1, 2), (1109, 1, 2),
  (1117, 1979, 2), (1123, 173, 2), (1129, 1, 2), (1151, 7741, 2), (1153, 1, 2), (1163, 5591, 2),
  (1171, 3972599, 2), (1181, 1, 2), (1187, 2722847, 2), (1193, 2554889, 2)]

/-- The walk accepts `rows43`. -/
theorem walk_43 : walk 43 1 1 rows43 = true := by decide +kernel

/-- `rows43` covers every odd prime up to `1200`. -/
theorem cover_43 : coverOK 1200 rows43 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `43`. -/
theorem capE_43 :
    capOKT 1200 6 4 rows43 [43] (((2 * 43 + 1 : ℕ) : ℚ) / ((2 * 43 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_43 : capOKT 1200 (6 - 1) 3 rows43 [3, 43] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `43` and not `43`. -/
theorem capG_43 : capOKT 1200 (6 - 1) 3 rows43 [43] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `43` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_43
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 43 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 1200)
    (DE := 3) (tE := 4) (DF := 4) (tF := 3) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_43 PrivParts.cover_43 PrivParts.capE_43 PrivParts.capF_43
    PrivParts.capG_43

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_43
