import OddPerfect.CommonIndexClosure

/-!
# Common index prime 163: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `163` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
seven prime factors.

The certificate `rows163` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 163, p ^ i` and a witness (10 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `163`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 163`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `163`: odd primes `p ≤ 600`, shared part, witness. -/
def rows163 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 1, 2), (7, 6386993, 2), (11, 1, 2), (13, 1, 2), (17, 5869, 2), (19, 653, 2),
  (23, 1, 2), (29, 2609, 2), (31, 653, 2), (37, 7499, 0), (41, 9781, 0), (43, 1, 0),
  (47, 653, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 8803, 0), (73, 10218797, 0),
  (79, 8803, 0), (83, 1, 0), (89, 13367, 0), (97, 1, 0), (101, 1, 0), (103, 1, 0), (107, 653, 0),
  (109, 653, 0), (113, 8803, 0), (127, 653, 0), (131, 653, 0), (137, 653, 0), (139, 1, 0),
  (149, 1, 0), (151, 653, 0), (157, 1, 0), (163, 1703677, 0), (167, 1, 0), (173, 2609, 0),
  (179, 653, 0), (181, 16301, 0), (191, 653, 0), (193, 1, 0), (197, 426409, 0), (199, 7499, 0),
  (211, 1, 0), (223, 7499, 0), (227, 13367, 0), (229, 5005922993, 0), (233, 17669527, 0),
  (239, 1, 0), (241, 307093, 0), (251, 1, 0), (257, 653, 0), (263, 1, 0), (269, 653, 0),
  (271, 1, 0), (277, 178571717, 0), (281, 1, 0), (283, 1, 0), (293, 653, 0), (307, 1, 0),
  (311, 2609, 0), (313, 1, 0), (317, 1213210205549, 0), (331, 1, 0), (337, 1, 0), (347, 1, 0),
  (349, 11411, 0), (353, 1, 0), (359, 2609, 0), (367, 1, 0), (373, 15649, 0), (379, 1, 0),
  (383, 7499, 0), (389, 1, 0), (397, 1, 0), (401, 1, 0), (409, 1, 0), (419, 1, 0), (421, 653, 0),
  (431, 1, 0), (433, 1, 0), (439, 5869, 0), (443, 1, 0), (449, 653, 0), (457, 17669527, 0),
  (461, 1, 0), (463, 653, 0), (467, 1, 0), (479, 2609, 0), (487, 1, 0), (491, 1, 0),
  (499, 40099, 0), (503, 653, 0), (509, 653, 0), (521, 2609, 0), (523, 40099, 0), (541, 1, 0),
  (547, 1, 0), (557, 1, 0), (563, 1, 0), (569, 18257, 0), (571, 1, 0), (577, 26610403, 0),
  (587, 653, 0), (593, 653, 0), (599, 653, 0)]

/-- The walk accepts `rows163`. -/
theorem walk_163 : walk 163 1 1 rows163 = true := by decide +kernel

/-- `rows163` covers every odd prime up to `600`. -/
theorem cover_163 : coverOK 600 rows163 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `163`. -/
theorem capE_163 :
    capOK 600 6 rows163 [163] (((2 * 163 + 1 : ℕ) : ℚ) / ((2 * 163 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_163 : capOK 600 (6 - 1) rows163 [3, 163] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `163`. -/
theorem capG_163 : capOK 600 (6 - 1) rows163 [163] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `163` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_163
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 163 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 6) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_163 PrivParts.cover_163 PrivParts.capE_163 PrivParts.capF_163
    PrivParts.capG_163

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_163
