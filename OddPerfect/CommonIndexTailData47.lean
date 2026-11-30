import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 47: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `47` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors.

The certificate `rows47` lists every odd prime `p ≤ 1200` with a shared part `b` of its row `∑ i
< 47, p ^ i` and a witness (180 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `47`, and coprime to all
shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q ≡ 1
mod 47`; `q = 5`; otherwise; `q = 47` is impossible because `47` is `3` modulo `4`), with the
tail above `1200` bounded by shell capacity. All tests are evaluated by the kernel. The rows
were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `47`: odd primes `p ≤ 1200`, shared part, witness. -/
def rows47 : List (ℕ × ℕ × ℕ) := [
  (3, 26902331, 2), (5, 1, 0), (7, 1, 2), (11, 2069, 2), (13, 1, 2), (17, 1, 0), (19, 1, 0),
  (23, 1, 2), (29, 283, 2), (31, 1, 2), (37, 11939, 2), (41, 1, 2), (43, 1, 2), (47, 1693, 2),
  (53, 1, 2), (59, 6898943, 2), (61, 283, 2), (67, 1, 2), (71, 283, 2), (73, 659, 2), (79, 1, 2),
  (83, 1, 2), (89, 1, 0), (97, 1129, 2), (101, 1, 2), (103, 1, 2), (107, 4231, 2), (109, 1, 2),
  (113, 4231, 2), (127, 283, 2), (131, 1, 2), (137, 2069, 2), (139, 1177633, 2), (149, 1, 2),
  (151, 346109, 0), (157, 1, 0), (163, 718537, 0), (167, 1, 2), (173, 659, 2), (179, 1, 2),
  (181, 283, 2), (191, 1, 2), (193, 1, 2), (197, 1, 0), (199, 283, 2), (211, 1, 2), (223, 1, 2),
  (227, 2633, 2), (229, 1, 2), (233, 1, 2), (239, 1, 2), (241, 4705171, 0), (251, 283, 2),
  (257, 1, 2), (263, 1, 2), (269, 1, 2), (271, 1693, 2), (277, 4513, 2), (281, 505721, 2),
  (283, 1, 2), (293, 1129, 2), (307, 1, 2), (311, 1, 2), (313, 1, 2), (317, 1, 2), (331, 1, 2),
  (337, 283, 2), (347, 283, 2), (349, 283, 2), (353, 1, 2), (359, 1, 2), (367, 1129, 2),
  (373, 10841209, 2), (379, 1, 2), (383, 1, 2), (389, 5852723, 2), (397, 1, 2), (401, 1, 2),
  (409, 1, 2), (419, 3761, 2), (421, 1, 2), (431, 1, 2), (433, 11671229, 2), (439, 1, 0),
  (443, 1, 0), (449, 1, 2), (457, 1, 2), (461, 659, 2), (463, 9871, 2), (467, 1, 2),
  (479, 35012933, 2), (487, 283, 2), (491, 1, 2), (499, 319507, 2), (503, 1, 2), (509, 1, 2),
  (521, 1, 2), (523, 701415217, 2), (541, 659, 2), (547, 283, 2), (557, 941, 2), (563, 1, 2),
  (569, 1, 2), (571, 1, 2), (577, 1, 2), (587, 1, 0), (593, 2633, 2), (599, 1, 2), (601, 1, 2),
  (607, 1, 2), (613, 1735147, 2), (617, 283, 2), (619, 1, 2), (631, 1150843, 2), (641, 1, 2),
  (643, 2866531, 0), (647, 1, 2), (653, 1, 2), (659, 1223, 2), (661, 1, 2), (673, 659, 2),
  (677, 283, 2), (683, 1, 2), (691, 1, 2), (701, 1, 2), (709, 22605967, 2), (719, 1, 2),
  (727, 283, 2), (733, 1, 2), (739, 620119, 2), (743, 18841643, 2), (751, 1, 2), (757, 1, 2),
  (761, 1, 2), (769, 1593113, 2), (773, 283, 2), (787, 1223, 2), (797, 941, 2), (809, 1, 2),
  (811, 1129, 2), (821, 1, 2), (823, 1, 2), (827, 1, 2), (829, 1, 2), (839, 1, 2),
  (853, 186497, 2), (857, 1, 2), (859, 1, 2), (863, 1, 2), (877, 1, 2), (881, 1, 2), (883, 1, 2),
  (887, 300656087, 2), (907, 1, 2), (911, 1, 0), (919, 1, 2), (929, 1, 2), (937, 1, 2),
  (941, 1, 2), (947, 1, 2), (953, 1, 2), (967, 1, 0), (971, 2633, 2), (977, 9871, 2),
  (983, 283, 2), (991, 1, 2), (997, 1, 2), (1009, 1, 2), (1013, 20423099, 2), (1019, 1, 2),
  (1021, 1, 2), (1031, 1, 2), (1033, 1129, 2), (1039, 1223, 2), (1049, 1, 2), (1051, 1, 2),
  (1061, 1, 2), (1063, 3761, 2), (1069, 1693, 2), (1087, 1, 2), (1091, 2633, 2),
  (1093, 1277179, 2), (1097, 1693, 2), (1103, 1, 2), (1109, 1, 2), (1117, 1, 2), (1123, 1, 2),
  (1129, 11939, 2), (1151, 1, 2), (1153, 1, 2), (1163, 1, 2), (1171, 21997, 2), (1181, 1, 2),
  (1187, 1, 2), (1193, 4655633, 2)]

/-- The walk accepts `rows47`. -/
theorem walk_47 : walk 47 1 1 rows47 = true := by decide +kernel

/-- `rows47` covers every odd prime up to `1200`. -/
theorem cover_47 : coverOK 1200 rows47 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `47`. -/
theorem capE_47 :
    capOKT 1200 6 4 rows47 [47] (((2 * 47 + 1 : ℕ) : ℚ) / ((2 * 47 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_47 : capOKT 1200 (6 - 1) 3 rows47 [3, 47] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `47` and not `47`. -/
theorem capG_47 : capOKT 1200 (6 - 1) 3 rows47 [47] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `47` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_47
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 47 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 1200)
    (DE := 3) (tE := 4) (DF := 4) (tF := 3) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_47 PrivParts.cover_47 PrivParts.capE_47 PrivParts.capF_47
    PrivParts.capG_47

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_47
