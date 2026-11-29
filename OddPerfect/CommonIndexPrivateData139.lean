import OddPerfect.CommonIndexClosure

/-!
# Common index prime 139: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `139` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
seven prime factors.

The certificate `rows139` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 139, p ^ i` and a witness (10 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `139`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 139`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `139`: odd primes `p ≤ 600`, shared part, witness. -/
def rows139 : List (ℕ × ℕ × ℕ) := [
  (3, 1669, 2), (5, 1, 2), (7, 19739, 2), (11, 1, 0), (13, 1, 2), (17, 7229, 2), (19, 557, 2),
  (23, 1, 2), (29, 1669, 2), (31, 1, 2), (37, 1, 0), (41, 1, 0), (43, 557, 0), (47, 1, 0),
  (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 557, 0), (71, 7229, 0), (73, 1, 0), (79, 1, 0),
  (83, 557, 0), (89, 1, 0), (97, 1, 0), (101, 4026553, 0), (103, 1, 0), (107, 1, 0),
  (109, 1669, 0), (113, 1669, 0), (127, 557, 0), (131, 557, 0), (137, 1, 0), (139, 557, 2),
  (149, 1, 0), (151, 2503, 0), (157, 224372411, 0), (163, 40867, 0), (167, 37073229877, 0),
  (173, 557, 0), (179, 1, 0), (181, 1, 0), (191, 1, 0), (193, 1, 0), (197, 557, 0), (199, 1, 0),
  (211, 1, 0), (223, 39199, 0), (227, 557, 0), (229, 4026553, 0), (233, 36440683967, 0),
  (239, 19739, 0), (241, 1, 0), (251, 1, 0), (257, 1, 0), (263, 1, 0), (269, 7229, 0),
  (271, 1, 0), (277, 557, 0), (281, 557, 0), (283, 1, 0), (293, 1, 0), (307, 2503, 0),
  (311, 1, 0), (313, 1, 0), (317, 1, 0), (331, 40867, 0), (337, 5839, 0), (347, 1, 0),
  (349, 2503, 0), (353, 1, 0), (359, 1, 0), (367, 3252323, 0), (373, 1, 0), (379, 1, 0),
  (383, 929633, 0), (389, 2503, 0), (397, 557, 0), (401, 557, 0), (409, 11399, 0), (419, 1, 0),
  (421, 1669, 0), (431, 1, 0), (433, 1, 0), (439, 1, 0), (443, 1, 0), (449, 1, 0), (457, 1, 0),
  (461, 1, 0), (463, 557, 0), (467, 1, 0), (479, 1, 0), (487, 2503, 0), (491, 1, 0), (499, 1, 0),
  (503, 6349243, 0), (509, 1, 0), (521, 1, 0), (523, 9745291, 0), (541, 1, 0), (547, 557, 0),
  (557, 402823, 0), (563, 557, 0), (569, 1, 0), (571, 1, 0), (577, 1, 0), (587, 1, 0),
  (593, 557, 0), (599, 2503, 0)]

/-- The walk accepts `rows139`. -/
theorem walk_139 : walk 139 1 1 rows139 = true := by decide +kernel

/-- `rows139` covers every odd prime up to `600`. -/
theorem cover_139 : coverOK 600 rows139 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `139`. -/
theorem capE_139 :
    capOK 600 6 rows139 [139] (((2 * 139 + 1 : ℕ) : ℚ) / ((2 * 139 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_139 : capOK 600 (6 - 1) rows139 [3, 139] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `139`. -/
theorem capG_139 : capOK 600 (6 - 1) rows139 [139] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `139` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_139
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 139 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 6) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_139 PrivParts.cover_139 PrivParts.capE_139 PrivParts.capF_139
    PrivParts.capG_139

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_139
