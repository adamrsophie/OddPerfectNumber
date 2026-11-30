import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 151: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `151` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors.

The certificate `rows151b` lists every odd prime `p ≤ 1200` with a shared part `b` of its row `∑
i < 151, p ^ i` and a witness (58 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `151`, and coprime to
all shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q
≡ 1 mod 151`; `q = 5`; otherwise; `q = 151` is impossible because `151` is `3` modulo `4`), with
the tail above `1200` bounded by shell capacity. All tests are evaluated by the kernel. The rows
were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `151`: odd primes `p ≤ 1200`, shared part, witness. -/
def rows151b : List (ℕ × ℕ × ℕ) := [
  (3, 1511, 2), (5, 1, 2), (7, 1, 2), (11, 1, 2), (13, 1, 2), (17, 1, 2), (19, 907, 2),
  (23, 37241074433, 0), (29, 1, 0), (31, 1, 2), (37, 21077789, 2), (41, 13591, 2), (43, 1, 2),
  (47, 1, 2), (53, 907, 2), (59, 1, 2), (61, 1, 2), (67, 1, 2), (71, 2719, 2), (73, 2719, 2),
  (79, 1, 2), (83, 1, 2), (89, 1511, 2), (97, 1, 2), (101, 1511, 2), (103, 17798069, 2),
  (107, 7122671, 2), (109, 72691898996413, 2), (113, 1, 2), (127, 1, 2), (131, 11779, 2),
  (137, 18980701, 2), (139, 5753101, 2), (149, 2719, 2), (151, 36499117, 2), (157, 1, 2),
  (163, 3312442909, 2), (167, 1, 2), (173, 1, 2), (179, 1, 2), (181, 1, 2), (191, 907, 2),
  (193, 1, 2), (197, 2417, 2), (199, 16790899, 2), (211, 1, 2), (223, 1, 2), (227, 1, 2),
  (229, 907, 2), (233, 1, 2), (239, 1, 2), (241, 7853, 2), (251, 1, 2), (257, 1, 2), (263, 1, 2),
  (269, 1, 2), (271, 4931359, 2), (277, 2417, 2), (281, 1511, 2), (283, 1, 2), (293, 1, 0),
  (307, 3323, 0), (311, 1, 0), (313, 1, 0), (317, 1, 0), (331, 1, 0), (337, 1, 0),
  (347, 1511, 0), (349, 1, 0), (353, 1, 0), (359, 1, 0), (367, 1511, 0), (373, 1, 0),
  (379, 5021053, 0), (383, 1370477, 0), (389, 1511, 0), (397, 1, 0), (401, 182711, 0),
  (409, 1, 0), (419, 1, 0), (421, 1, 0), (431, 2719, 0), (433, 2466133, 0), (439, 1, 0),
  (443, 18671817562847, 0), (449, 36953929, 0), (457, 5437, 0), (461, 5437, 0), (463, 3323, 0),
  (467, 2719, 0), (479, 1511, 0), (487, 6343, 0), (491, 3323, 0), (499, 907, 0), (503, 1, 0),
  (509, 36241, 0), (521, 1, 0), (523, 1, 0), (541, 1, 0), (547, 1, 0), (557, 1, 0), (563, 1, 0),
  (569, 2719, 0), (571, 1, 0), (577, 1, 0), (587, 1, 0), (593, 907, 0), (599, 1, 0), (601, 1, 0),
  (607, 1, 0), (613, 1, 0), (617, 1511, 0), (619, 1, 0), (631, 907, 0), (641, 1, 0), (643, 1, 0),
  (647, 3013961, 0), (653, 3323, 0), (659, 16007, 0), (661, 238169437343, 0), (673, 1, 0),
  (677, 1, 0), (683, 1511, 0), (691, 1, 0), (701, 1, 0), (709, 1, 0), (719, 1, 0), (727, 907, 0),
  (733, 10683553, 0), (739, 6300929, 0), (743, 2417, 0), (751, 4229, 0), (757, 1, 0),
  (761, 1, 0), (769, 1, 0), (773, 1, 0), (787, 907, 0), (797, 3013961, 0), (809, 1, 0),
  (811, 4229, 0), (821, 3323, 0), (823, 1, 0), (827, 14518349, 0), (829, 1, 0), (839, 1, 0),
  (853, 1511, 0), (857, 1, 0), (859, 1, 0), (863, 1, 0), (877, 1, 0), (881, 907, 0),
  (883, 2719, 0), (887, 2719, 0), (907, 65837, 0), (911, 1, 0), (919, 11779, 0),
  (929, 15331031, 0), (937, 1511, 0), (941, 2466133, 0), (947, 1, 0), (953, 6343, 0),
  (967, 1, 0), (971, 907, 0), (977, 1, 0), (983, 1, 0), (991, 1, 0), (997, 1, 0),
  (1009, 101532401, 0), (1013, 1, 0), (1019, 16007, 0), (1021, 6571823, 0), (1031, 1, 0),
  (1033, 1, 0), (1039, 907, 0), (1049, 6947, 0), (1051, 6300929, 0), (1061, 1, 0), (1063, 1, 0),
  (1069, 1, 0), (1087, 1, 0), (1091, 3323, 0), (1093, 1, 0), (1097, 907, 0), (1103, 907, 0),
  (1109, 907, 0), (1117, 5753101, 0), (1123, 1370477, 0), (1129, 42281, 0), (1151, 1, 0),
  (1153, 400618673801, 0), (1163, 2417, 0), (1171, 42281, 0), (1181, 907, 0), (1187, 1, 0),
  (1193, 907, 0)]

/-- The walk accepts `rows151b`. -/
theorem walk_151b : walk 151 1 1 rows151b = true := by decide +kernel

/-- `rows151b` covers every odd prime up to `1200`. -/
theorem cover_151b : coverOK 1200 rows151b = true := by decide +kernel

/-- Cap test, special prime `1` modulo `151`. -/
theorem capE_151b :
    capOKT 1200 7 2 rows151b [151] (((2 * 151 + 1 : ℕ) : ℚ) / ((2 * 151 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_151b : capOKT 1200 (7 - 1) 2 rows151b [3, 151] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `151` and not `151`. -/
theorem capG_151b : capOKT 1200 (7 - 1) 2 rows151b [151] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `151` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_151
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 151 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 1200)
    (DE := 8) (tE := 2) (DF := 8) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_151b PrivParts.cover_151b PrivParts.capE_151b PrivParts.capF_151b
    PrivParts.capG_151b

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_151
