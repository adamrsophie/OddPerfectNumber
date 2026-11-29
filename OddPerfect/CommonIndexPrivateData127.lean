import OddPerfect.CommonIndexClosure

/-!
# Common index prime 127: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `127` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
seven prime factors.

The certificate `rows127` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 127, p ^ i` and a witness (10 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `127`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 127`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `127`: odd primes `p ≤ 600`, shared part, witness. -/
def rows127 : List (ℕ × ℕ × ℕ) := [
  (3, 5843, 2), (5, 1, 0), (7, 1, 2), (11, 1, 2), (13, 1, 2), (17, 23063976479, 2), (19, 1, 2),
  (23, 3879089, 2), (29, 1, 2), (31, 1, 2), (37, 170348657, 0), (41, 1, 0), (43, 509, 0),
  (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 9907, 0), (67, 509, 0), (71, 19813, 0), (73, 1, 0),
  (79, 11177, 0), (83, 1, 0), (89, 1, 0), (97, 509, 0), (101, 1, 0), (103, 1164083, 0),
  (107, 509, 0), (109, 1, 0), (113, 509, 0), (127, 509, 2), (131, 1, 0), (137, 509, 0),
  (139, 1, 0), (149, 1, 0), (151, 1, 0), (157, 11620247, 0), (163, 1, 0), (167, 7757669, 0),
  (173, 1, 0), (179, 5042663, 0), (181, 509, 0), (191, 5081, 0), (193, 1, 0), (197, 1, 0),
  (199, 509, 0), (211, 3879089, 0), (223, 1, 0), (227, 1, 0), (229, 1, 0), (233, 1, 0),
  (239, 2586229, 0), (241, 509, 0), (251, 509, 0), (257, 1, 0), (263, 3557, 0), (269, 1, 0),
  (271, 1, 0), (277, 2287, 0), (281, 509, 0), (283, 35053, 0), (293, 509, 0), (307, 1, 0),
  (311, 1, 0), (313, 1, 0), (317, 1, 0), (331, 1, 0), (337, 509, 0), (347, 3557, 0), (349, 1, 0),
  (353, 1, 0), (359, 509, 0), (367, 1, 0), (373, 1, 0), (379, 5843, 0), (383, 509, 0),
  (389, 509, 0), (397, 1, 0), (401, 1, 0), (409, 509, 0), (419, 1, 0), (421, 11177, 0),
  (431, 1, 0), (433, 1, 0), (439, 509, 0), (443, 1, 0), (449, 1, 0), (457, 1, 0), (461, 1, 0),
  (463, 1, 0), (467, 2287, 0), (479, 1, 0), (487, 1, 0), (491, 1, 0), (499, 9907, 0),
  (503, 1810513, 0), (509, 35053, 0), (521, 1, 0), (523, 509, 0), (541, 1, 0), (547, 509, 0),
  (557, 1, 0), (563, 509, 0), (569, 1, 0), (571, 1164083, 0), (577, 1, 0), (587, 1, 0),
  (593, 1, 0), (599, 1, 0)]

/-- The walk accepts `rows127`. -/
theorem walk_127 : walk 127 1 1 rows127 = true := by decide +kernel

/-- `rows127` covers every odd prime up to `600`. -/
theorem cover_127 : coverOK 600 rows127 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `127`. -/
theorem capE_127 :
    capOK 600 6 rows127 [127] (((2 * 127 + 1 : ℕ) : ℚ) / ((2 * 127 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_127 : capOK 600 (6 - 1) rows127 [3, 127] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `127`. -/
theorem capG_127 : capOK 600 (6 - 1) rows127 [127] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `127` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_127
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 127 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 6) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_127 PrivParts.cover_127 PrivParts.capE_127 PrivParts.capF_127
    PrivParts.capG_127

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_127
