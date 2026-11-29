import OddPerfect.CommonIndexClosure

/-!
# Common index prime 199: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `199` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
seven prime factors.

The certificate `rows199` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 199, p ^ i` and a witness (10 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `199`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 199`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `199`: odd primes `p ≤ 600`, shared part, witness. -/
def rows199 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 1, 0), (7, 3583, 2), (11, 797, 2), (13, 4441681, 2), (17, 1, 2), (19, 21493, 2),
  (23, 1, 2), (29, 1, 2), (31, 1, 2), (37, 1, 0), (41, 797, 0), (43, 797, 0), (47, 1, 0),
  (53, 1, 0), (59, 2389, 0), (61, 797, 0), (67, 1, 0), (71, 1, 0), (73, 797, 0), (79, 1, 0),
  (83, 1, 0), (89, 17129921, 0), (97, 1, 0), (101, 1, 0), (103, 1, 0), (107, 11941, 0),
  (109, 2389, 0), (113, 1, 0), (127, 797, 0), (131, 1, 0), (137, 42789379, 0), (139, 1, 0),
  (149, 1, 0), (151, 1, 0), (157, 797, 0), (163, 797, 0), (167, 1, 0), (173, 1, 0),
  (179, 797, 0), (181, 797, 0), (191, 2389, 0), (193, 1, 0), (197, 1, 0), (199, 797, 2),
  (211, 1, 0), (223, 1, 0), (227, 1, 0), (229, 3583, 0), (233, 17911, 0), (239, 1, 0),
  (241, 1, 0), (251, 1, 0), (257, 797, 0), (263, 1, 0), (269, 1, 0), (271, 3583, 0),
  (277, 797, 0), (281, 1, 0), (283, 1, 0), (293, 1, 0), (307, 2855651, 0), (311, 1, 0),
  (313, 797, 0), (317, 1, 0), (331, 1, 0), (337, 797, 0), (347, 1, 0), (349, 1, 0),
  (353, 1904033, 0), (359, 5573, 0), (367, 1, 0), (373, 1, 0), (379, 797, 0), (383, 1, 0),
  (389, 5573, 0), (397, 797, 0), (401, 1, 0), (409, 11941, 0), (419, 1, 0), (421, 797, 0),
  (431, 1, 0), (433, 1, 0), (439, 1, 0), (443, 1, 0), (449, 797, 0), (457, 1, 0),
  (461, 2855651, 0), (463, 1, 0), (467, 3583, 0), (479, 21493, 0), (487, 1, 0), (491, 2389, 0),
  (499, 797, 0), (503, 797, 0), (509, 1, 0), (521, 797, 0), (523, 1, 0), (541, 1, 0),
  (547, 797, 0), (557, 2855651, 0), (563, 1, 0), (569, 4441681, 0), (571, 1, 0), (577, 1, 0),
  (587, 797, 0), (593, 13313897, 0), (599, 2389, 0)]

/-- The walk accepts `rows199`. -/
theorem walk_199 : walk 199 1 1 rows199 = true := by decide +kernel

/-- `rows199` covers every odd prime up to `600`. -/
theorem cover_199 : coverOK 600 rows199 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `199`. -/
theorem capE_199 :
    capOK 600 6 rows199 [199] (((2 * 199 + 1 : ℕ) : ℚ) / ((2 * 199 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_199 : capOK 600 (6 - 1) rows199 [3, 199] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `199`. -/
theorem capG_199 : capOK 600 (6 - 1) rows199 [199] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `199` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_199
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 199 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 6) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_199 PrivParts.cover_199 PrivParts.capE_199 PrivParts.capF_199
    PrivParts.capG_199

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_199
