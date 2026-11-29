import OddPerfect.CommonIndexClosure

/-!
# Common index prime 179: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `179` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
eight prime factors.

The certificate `rows179` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 179, p ^ i` and a witness (11 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `179`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 179`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `179`: odd primes `p ≤ 600`, shared part, witness. -/
def rows179 : List (ℕ × ℕ × ℕ) := [
  (3, 2037141945541, 2), (5, 97111352081, 2), (7, 41887, 2), (11, 359, 2), (13, 1, 2),
  (17, 813522668663, 2), (19, 1, 2), (23, 109886669, 2), (29, 1, 2), (31, 1433, 2),
  (37, 921430768039, 0), (41, 43096768531, 0), (43, 1, 0), (47, 359, 0), (53, 1, 0), (59, 1, 0),
  (61, 1, 0), (67, 1, 0), (71, 21839, 0), (73, 37528783, 0), (79, 359, 0), (83, 6803, 0),
  (89, 3581, 0), (97, 1401571, 0), (101, 7183223461, 0), (103, 1, 0), (107, 50895071, 0),
  (109, 6157601, 0), (113, 255971, 0), (127, 359, 0), (131, 1285579, 0), (137, 1433, 0),
  (139, 105253, 0), (149, 10924729, 0), (151, 359, 0), (157, 1, 0), (163, 320053, 0),
  (167, 1, 0), (173, 2827047539647, 0), (179, 1, 2), (181, 1842234707, 0), (191, 359, 0),
  (193, 359, 0), (197, 21839, 0), (199, 2111843, 0), (211, 193679, 0), (223, 1, 0), (227, 1, 0),
  (229, 7711679, 0), (233, 102689437, 0), (239, 1, 0), (241, 359, 0), (251, 20407, 0),
  (257, 8951, 0), (263, 18617, 0), (269, 1, 0), (271, 1, 0), (277, 31147, 0), (281, 359, 0),
  (283, 359, 0), (293, 845985863, 0), (307, 359, 0), (311, 1433, 0), (313, 1, 0),
  (317, 291102689, 0), (331, 231712185637, 0), (337, 1, 0), (347, 14321, 0), (349, 304301, 0),
  (353, 1, 0), (359, 1, 0), (367, 2975991935706259, 0), (373, 1089524671, 0), (379, 359, 0),
  (383, 359, 0), (389, 359, 0), (397, 947627, 0), (401, 1, 0), (409, 8745793937, 0),
  (419, 359, 0), (421, 1, 0), (431, 40998877, 0), (433, 32773469, 0), (439, 3960662833, 0),
  (443, 1, 0), (449, 359, 0), (457, 10924729, 0), (461, 359, 0), (463, 1, 0), (467, 40998877, 0),
  (479, 4223948145289, 0), (487, 514447, 0), (491, 359, 0), (499, 6803, 0), (503, 359, 0),
  (509, 8288255617, 0), (521, 359, 0), (523, 26767532607658261, 0), (541, 359, 0), (547, 359, 0),
  (557, 359, 0), (563, 359, 0), (569, 3350788055665859, 0), (571, 1, 0), (577, 31147, 0),
  (587, 1, 0), (593, 6803, 0), (599, 2442277, 0)]

/-- The walk accepts `rows179`. -/
theorem walk_179 : walk 179 1 1 rows179 = true := by decide +kernel

/-- `rows179` covers every odd prime up to `600`. -/
theorem cover_179 : coverOK 600 rows179 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `179`. -/
theorem capE_179 :
    capOK 600 7 rows179 [179] (((2 * 179 + 1 : ℕ) : ℚ) / ((2 * 179 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_179 : capOK 600 (7 - 1) rows179 [3, 179] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `179`. -/
theorem capG_179 : capOK 600 (7 - 1) rows179 [179] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `179` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_179
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 179 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 7) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_179 PrivParts.cover_179 PrivParts.capE_179 PrivParts.capF_179
    PrivParts.capG_179

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_179
