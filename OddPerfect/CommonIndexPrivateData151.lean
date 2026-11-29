import OddPerfect.CommonIndexClosure

/-!
# Common index prime 151: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `151` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
seven prime factors.

The certificate `rows151` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 151, p ^ i` and a witness (9 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `151`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 151`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `151`: odd primes `p ≤ 600`, shared part, witness. -/
def rows151 : List (ℕ × ℕ × ℕ) := [
  (3, 1511, 2), (5, 1, 2), (7, 1, 2), (11, 1, 2), (13, 1, 2), (17, 1, 2), (19, 907, 2),
  (23, 37241074433, 0), (29, 1, 0), (31, 1, 2), (37, 21077789, 0), (41, 13591, 0), (43, 1, 0),
  (47, 1, 0), (53, 907, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 2719, 0), (73, 2719, 0),
  (79, 1, 0), (83, 1, 0), (89, 1511, 0), (97, 1, 0), (101, 1511, 0), (103, 17798069, 0),
  (107, 7122671, 0), (109, 13591, 0), (113, 1, 0), (127, 1, 0), (131, 11779, 0),
  (137, 18980701, 0), (139, 5753101, 0), (149, 2719, 0), (151, 36499117, 2), (157, 1, 0),
  (163, 3312442909, 0), (167, 1, 0), (173, 1, 0), (179, 1, 0), (181, 1, 0), (191, 907, 0),
  (193, 1, 0), (197, 2417, 0), (199, 2417, 0), (211, 1, 0), (223, 1, 0), (227, 1, 0),
  (229, 907, 0), (233, 1, 0), (239, 1, 0), (241, 7853, 0), (251, 1, 0), (257, 1, 0), (263, 1, 0),
  (269, 1, 0), (271, 4931359, 0), (277, 2417, 0), (281, 1511, 0), (283, 1, 0), (293, 1, 0),
  (307, 3323, 0), (311, 1, 0), (313, 1, 0), (317, 1, 0), (331, 1, 0), (337, 1, 0),
  (347, 1511, 0), (349, 1, 0), (353, 1, 0), (359, 1, 0), (367, 1511, 0), (373, 1, 0),
  (379, 5021053, 0), (383, 1370477, 0), (389, 1511, 0), (397, 1, 0), (401, 182711, 0),
  (409, 1, 0), (419, 1, 0), (421, 1, 0), (431, 2719, 0), (433, 2466133, 0), (439, 1, 0),
  (443, 441612487, 0), (449, 36953929, 0), (457, 5437, 0), (461, 5437, 0), (463, 3323, 0),
  (467, 2719, 0), (479, 1511, 0), (487, 6343, 0), (491, 3323, 0), (499, 907, 0), (503, 1, 0),
  (509, 1, 0), (521, 1, 0), (523, 1, 0), (541, 1, 0), (547, 1, 0), (557, 1, 0), (563, 1, 0),
  (569, 2719, 0), (571, 1, 0), (577, 1, 0), (587, 1, 0), (593, 907, 0), (599, 1, 0)]

/-- The walk accepts `rows151`. -/
theorem walk_151 : walk 151 1 1 rows151 = true := by decide +kernel

/-- `rows151` covers every odd prime up to `600`. -/
theorem cover_151 : coverOK 600 rows151 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `151`. -/
theorem capE_151 :
    capOK 600 6 rows151 [151] (((2 * 151 + 1 : ℕ) : ℚ) / ((2 * 151 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_151 : capOK 600 (6 - 1) rows151 [3, 151] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `151`. -/
theorem capG_151 : capOK 600 (6 - 1) rows151 [151] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `151` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_151
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 151 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 6) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_151 PrivParts.cover_151 PrivParts.capE_151 PrivParts.capF_151
    PrivParts.capG_151

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_151
