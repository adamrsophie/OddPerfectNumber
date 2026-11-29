import OddPerfect.CommonIndexClosure

/-!
# Common index prime 223: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `223` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
seven prime factors.

The certificate `rows223` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 223, p ^ i` and a witness (10 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `223`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 223`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `223`: odd primes `p ≤ 600`, shared part, witness. -/
def rows223 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 355909, 0), (7, 1, 2), (11, 453137, 2), (13, 6691, 2), (17, 1, 2),
  (19, 2677, 2), (23, 2677, 2), (29, 1, 2), (31, 1, 2), (37, 46831, 0), (41, 1, 0),
  (43, 2677, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 41479, 0), (67, 1, 0), (71, 6691, 0),
  (73, 513846413, 0), (79, 29437, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (101, 702451, 0),
  (103, 37019, 0), (107, 1, 0), (109, 58427, 0), (113, 1, 0), (127, 1, 0), (131, 1, 0),
  (137, 1, 0), (139, 2677, 0), (149, 1, 0), (151, 1, 0), (157, 1, 0), (163, 1, 0), (167, 1, 0),
  (173, 1, 0), (179, 9440205723517, 0), (181, 10928339, 0), (191, 2677, 0), (193, 1, 0),
  (197, 1, 0), (199, 2677, 0), (211, 1, 0), (223, 1, 2), (227, 1, 0), (229, 1, 0),
  (233, 1214570393, 0), (239, 1423187, 0), (241, 3022543, 0), (251, 7583, 0), (257, 1, 0),
  (263, 1, 0), (269, 1, 0), (271, 2677, 0), (277, 235043, 0), (281, 1, 0), (283, 2677, 0),
  (293, 1, 0), (307, 1, 0), (311, 1, 0), (313, 1, 0), (317, 1, 0), (331, 1, 0), (337, 56197, 0),
  (347, 408091, 0), (349, 1, 0), (353, 1, 0), (359, 122651, 0), (367, 1, 0),
  (373, 10125616051, 0), (379, 1, 0), (383, 390935057, 0), (389, 75221023, 0), (397, 1, 0),
  (401, 18287, 0), (409, 12043, 0), (419, 1, 0), (421, 1, 0), (431, 1, 0), (433, 1, 0),
  (439, 1, 0), (443, 1, 0), (449, 3279439, 0), (457, 2677, 0), (461, 1, 0),
  (463, 2328852295814683, 0), (467, 2677, 0), (479, 271169, 0), (487, 1119907, 0), (491, 1, 0),
  (499, 119083, 0), (503, 6691, 0), (509, 18287, 0), (521, 1, 0), (523, 4090267, 0), (541, 1, 0),
  (547, 1, 0), (557, 1, 0), (563, 20071, 0), (569, 1, 0), (571, 1, 0), (577, 1, 0),
  (587, 119083, 0), (593, 1, 0), (599, 1, 0)]

/-- The walk accepts `rows223`. -/
theorem walk_223 : walk 223 1 1 rows223 = true := by decide +kernel

/-- `rows223` covers every odd prime up to `600`. -/
theorem cover_223 : coverOK 600 rows223 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `223`. -/
theorem capE_223 :
    capOK 600 6 rows223 [223] (((2 * 223 + 1 : ℕ) : ℚ) / ((2 * 223 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_223 : capOK 600 (6 - 1) rows223 [3, 223] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `223`. -/
theorem capG_223 : capOK 600 (6 - 1) rows223 [223] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `223` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_223
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 223 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 6) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_223 PrivParts.cover_223 PrivParts.capE_223 PrivParts.capF_223
    PrivParts.capG_223

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_223
