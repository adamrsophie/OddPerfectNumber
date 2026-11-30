import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 29: at least seven prime factors of the Euler index when `29` is not the
special prime, at least six when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `29` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 29`, at least six when `q = 29`, hence at least six in both cases.

The certificate `rows29` lists every odd prime `p ≤ 1200` with a shared part `b` of its row `∑ i
< 29, p ^ i` and a witness (178 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `29`, and coprime to all
shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1 mod
29`; `q = 5`; `q = 29`, where the odd prime factors of `29 + 1` are mandatory ordinary primes;
otherwise), with the tail above `1200` bounded by shell capacity. All tests are evaluated by the
kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 6 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `29`: odd primes `p ≤ 1200`, shared part, witness. -/
def rows29 : List (ℕ × ℕ × ℕ) := [
  (3, 59, 2), (5, 59, 2), (7, 59, 2), (11, 523, 0), (13, 10061377, 2), (17, 424387, 2),
  (19, 13747, 2), (23, 405653, 2), (29, 59, 2), (31, 3765361, 2), (37, 233, 2), (41, 20591, 2),
  (43, 5490977, 2), (47, 1, 2), (53, 3481, 2), (59, 1, 2), (61, 1, 2), (67, 349, 2),
  (71, 13747, 2), (73, 10465753, 2), (79, 59, 2), (83, 1, 2), (89, 1, 2), (97, 1, 2),
  (101, 1, 2), (103, 154677800131333, 2), (107, 59, 2), (109, 7193, 2), (113, 1, 2),
  (127, 59, 2), (131, 9401801, 2), (137, 3481, 2), (139, 59, 2), (149, 1, 2), (151, 1, 0),
  (157, 1, 2), (163, 59, 2), (167, 59, 2), (173, 18590219, 2), (179, 2437, 2), (181, 595487, 2),
  (191, 523, 2), (193, 59, 2), (197, 59, 2), (199, 59, 2), (211, 1, 2), (223, 59, 2),
  (227, 1, 2), (229, 1, 0), (233, 1, 2), (239, 59, 2), (241, 13747, 0), (251, 59, 2),
  (257, 20591, 2), (263, 20591, 2), (269, 349, 0), (271, 13747, 2), (277, 59, 2), (281, 59, 2),
  (283, 1, 0), (293, 65077, 2), (307, 13747, 2), (311, 59, 2), (313, 349, 2), (317, 59, 2),
  (331, 59, 2), (337, 1, 2), (347, 1347979, 2), (349, 3135829, 0), (353, 1, 2), (359, 13747, 2),
  (367, 4931, 2), (373, 835027, 2), (379, 54811, 2), (383, 59, 2), (389, 59, 2), (397, 1, 2),
  (401, 1, 2), (409, 1, 2), (419, 1, 2), (421, 1, 2), (431, 1, 2), (433, 143783, 2),
  (439, 143783, 2), (443, 3307, 2), (449, 59, 0), (457, 2089, 2), (461, 59, 2), (463, 1, 2),
  (467, 349, 2), (479, 59, 2), (487, 59, 2), (491, 208801, 2), (499, 59, 2), (503, 233, 0),
  (509, 1, 2), (521, 54811, 2), (523, 59, 2), (541, 15654839, 2), (547, 508848037, 2),
  (557, 59, 2), (563, 1, 2), (569, 1, 2), (571, 1, 2), (577, 20591, 2), (587, 1, 0),
  (593, 59, 0), (599, 59, 2), (601, 233, 2), (607, 143783, 2), (613, 1, 2), (617, 92453, 2),
  (619, 59, 2), (631, 59, 2), (641, 17554919, 2), (643, 59, 2), (647, 595487, 2),
  (653, 20591, 2), (659, 1, 0), (661, 20591, 2), (673, 485867, 2), (677, 59, 2), (683, 523, 2),
  (691, 1, 2), (701, 233, 0), (709, 1, 2), (719, 929, 2), (727, 59, 2), (733, 921034781, 2),
  (739, 349, 2), (743, 59, 2), (751, 8237, 2), (757, 160960673, 2), (761, 59, 2), (769, 1, 2),
  (773, 567821, 0), (787, 65077, 2), (797, 11717, 2), (809, 1, 2), (811, 1, 2), (821, 1, 2),
  (823, 1, 2), (827, 558479797, 2), (829, 59, 2), (839, 3307, 2), (853, 59, 2),
  (857, 22598773, 2), (859, 1, 0), (863, 1, 2), (877, 59, 2), (881, 1, 2), (883, 13747, 2),
  (887, 1, 2), (907, 59, 2), (911, 59, 2), (919, 1277, 2), (929, 1, 2), (937, 1, 2), (941, 1, 2),
  (947, 20591, 2), (953, 59, 2), (967, 349, 2), (971, 59, 2), (977, 1, 0), (983, 81317, 2),
  (991, 1, 2), (997, 59, 2), (1009, 1, 2), (1013, 523, 0), (1019, 64460273, 2), (1021, 1, 2),
  (1031, 59, 2), (1033, 1, 2), (1039, 59, 2), (1049, 39082721, 2), (1051, 59, 2), (1061, 1, 2),
  (1063, 1, 2), (1069, 59, 2), (1087, 485983, 2), (1091, 59, 2), (1093, 1, 2), (1097, 59, 2),
  (1103, 691303, 2), (1109, 1, 2), (1117, 1, 2), (1123, 1, 2), (1129, 1, 2), (1151, 4583, 2),
  (1153, 1, 2), (1163, 1, 2), (1171, 1, 2), (1181, 233, 2), (1187, 59, 2), (1193, 1, 2)]

/-- The walk accepts `rows29`. -/
theorem walk_29 : walk 29 1 1 rows29 = true := by decide +kernel

/-- `rows29` covers every odd prime up to `1200`. -/
theorem cover_29 : coverOK 1200 rows29 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `29`. -/
theorem capE_29 :
    capOKT 1200 6 6 rows29 [29] (((2 * 29 + 1 : ℕ) : ℚ) / ((2 * 29 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_29 : capOKT 1200 (6 - 1) 6 rows29 [3, 29] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `29` and not `29`. -/
theorem capG_29 : capOKT 1200 (6 - 1) 6 rows29 [29] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `29`. -/
theorem capS_29 :
    capOKT 1200 5 6 rows29 [3, 5] (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `29` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `29` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 29 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 29 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 1200)
    (DE := 2) (tE := 6) (DF := 2) (tF := 6) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_29 PrivParts.cover_29 PrivParts.capE_29 PrivParts.capF_29
    PrivParts.capG_29

/-- If the prime `29` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least six prime factors. Nothing is proved for an Euler index with
6 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 29 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 29 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 5) (B := 1200)
    (D := 2) (t := 6) (mand := [3, 5]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_29 PrivParts.cover_29 PrivParts.capS_29

/-- If the prime `29` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least six prime factors. Nothing is proved for an Euler index with 6 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_29
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 29 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 29 = q
  · have := six_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_ne
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_29
