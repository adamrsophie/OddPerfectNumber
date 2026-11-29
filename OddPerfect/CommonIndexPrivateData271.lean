import OddPerfect.CommonIndexClosure

/-!
# Common index prime 271: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `271` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
eight prime factors.

The certificate `rows271` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 271, p ^ i` and a witness (11 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `271`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 271`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `271`: odd primes `p ≤ 600`, shared part, witness. -/
def rows271 : List (ℕ × ℕ × ℕ) := [
  (3, 3253, 2), (5, 1, 2), (7, 1, 2), (11, 7056299, 2), (13, 1, 2), (17, 2711, 2), (19, 1, 2),
  (23, 34147, 2), (29, 1, 2), (31, 1517059, 2), (37, 2504410187, 0), (41, 4180447, 0),
  (43, 2711, 0), (47, 1, 0), (53, 373758323, 0), (59, 1157713, 0), (61, 1627, 0), (67, 1, 0),
  (71, 18520141, 0), (73, 3253, 0), (79, 1, 0), (83, 1527899, 0), (89, 1441721, 0), (97, 1, 0),
  (101, 472485791, 0), (103, 1, 0), (107, 1, 0), (109, 214091, 0), (113, 1, 0),
  (127, 7371743, 0), (131, 1, 0), (137, 1, 0), (139, 32913493, 0), (149, 1, 0), (151, 1, 0),
  (157, 1627, 0), (163, 2711, 0), (167, 1, 0), (173, 2711, 0), (179, 16696806473, 0),
  (181, 1, 0), (191, 1, 0), (193, 7589, 0), (197, 1627, 0), (199, 1, 0), (211, 7589, 0),
  (223, 1, 0), (227, 2455261, 0), (229, 1, 0), (233, 1, 0), (239, 1, 0), (241, 22954140647, 0),
  (251, 26017, 0), (257, 1, 0), (263, 4337, 0), (269, 13002813218807, 0), (271, 4337, 2),
  (277, 2711, 0), (281, 273287783, 0), (283, 1, 0), (293, 12373791709, 0), (307, 1, 0),
  (311, 21139, 0), (313, 121951, 0), (317, 242447441, 0), (331, 145799, 0), (337, 7589, 0),
  (347, 1627, 0), (349, 549589, 0), (353, 204525869, 0), (359, 425471, 0), (367, 1627, 0),
  (373, 1, 0), (379, 26017, 0), (383, 567175204073, 0), (389, 4337, 0), (397, 2150852747, 0),
  (401, 1, 0), (409, 333169027, 0), (419, 1, 0), (421, 95393, 0), (431, 1, 0), (433, 1, 0),
  (439, 5292631, 0), (443, 14348322641, 0), (449, 1627, 0), (457, 1, 0), (461, 571811, 0),
  (463, 1, 0), (467, 1627, 0), (479, 1, 0), (487, 4337, 0), (491, 56420033, 0), (499, 1, 0),
  (503, 1, 0), (509, 3253, 0), (521, 1, 0), (523, 145799, 0), (541, 4337, 0), (547, 1627, 0),
  (557, 11757607, 0), (563, 1627, 0), (569, 1, 0), (571, 1, 0), (577, 11383, 0), (587, 1, 0),
  (593, 11383, 0), (599, 1, 0)]

/-- The walk accepts `rows271`. -/
theorem walk_271 : walk 271 1 1 rows271 = true := by decide +kernel

/-- `rows271` covers every odd prime up to `600`. -/
theorem cover_271 : coverOK 600 rows271 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `271`. -/
theorem capE_271 :
    capOK 600 7 rows271 [271] (((2 * 271 + 1 : ℕ) : ℚ) / ((2 * 271 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_271 : capOK 600 (7 - 1) rows271 [3, 271] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `271`. -/
theorem capG_271 : capOK 600 (7 - 1) rows271 [271] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `271` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_271
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 271 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 7) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_271 PrivParts.cover_271 PrivParts.capE_271 PrivParts.capF_271
    PrivParts.capG_271

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_271
