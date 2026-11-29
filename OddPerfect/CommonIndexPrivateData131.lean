import OddPerfect.CommonIndexClosure

/-!
# Common index prime 131: the Euler index has at least six prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `131` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
six prime factors.

The certificate `rows131` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 131, p ^ i` and a witness (8 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `131`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 131`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 6 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `131`: odd primes `p ≤ 600`, shared part, witness. -/
def rows131 : List (ℕ × ℕ × ℕ) := [
  (3, 263, 0), (5, 2621, 2), (7, 1, 0), (11, 263, 2), (13, 263, 2), (17, 263, 0), (19, 1049, 2),
  (23, 1033853, 2), (29, 1, 2), (31, 206981, 2), (37, 263, 0), (41, 3407, 0), (43, 1447289, 0),
  (47, 1, 0), (53, 3573943, 0), (59, 3931, 0), (61, 275887, 0), (67, 1, 0), (71, 1, 0),
  (73, 5155637, 0), (79, 1, 0), (83, 263, 0), (89, 263, 0), (97, 1, 0), (101, 1, 0),
  (103, 689323, 0), (107, 6551, 0), (109, 263, 0), (113, 8123, 0), (127, 1, 0), (131, 1049, 2),
  (137, 263, 0), (139, 787, 0), (149, 896041, 0), (151, 263, 0), (157, 263, 0), (163, 3407, 0),
  (167, 825563, 0), (173, 263, 0), (179, 4930913623, 0), (181, 263, 0), (191, 1, 0), (193, 1, 0),
  (197, 1, 0), (199, 1, 0), (211, 1, 0), (223, 206981, 0), (227, 787, 0), (229, 1, 0),
  (233, 263, 0), (239, 787, 0), (241, 2062727, 0), (251, 1049, 0), (257, 1, 0), (263, 1, 0),
  (269, 206981, 0), (271, 8397987919, 0), (277, 1, 0), (281, 263, 0), (283, 1, 0), (293, 1, 0),
  (307, 206981, 0), (311, 263, 0), (313, 263, 0), (317, 263, 0), (331, 1447289, 0),
  (337, 206981, 0), (347, 1, 0), (349, 263, 0), (353, 1, 0), (359, 2274161, 0), (367, 263, 0),
  (373, 787, 0), (379, 1, 0), (383, 1, 0), (389, 1, 0), (397, 1049, 0), (401, 2274161, 0),
  (409, 1, 0), (419, 2709728713, 0), (421, 1, 0), (431, 31931513, 0), (433, 787, 0),
  (439, 1447289, 0), (443, 1, 0), (449, 206981, 0), (457, 787, 0), (461, 263, 0), (463, 263, 0),
  (467, 28611944840033, 0), (479, 263, 0), (487, 1, 0), (491, 1, 0), (499, 1, 0), (503, 1, 0),
  (509, 73701222251, 0), (521, 263, 0), (523, 1, 0), (541, 3407, 0), (547, 1049, 0),
  (557, 263, 0), (563, 206981, 0), (569, 235658783, 0), (571, 2621, 0), (577, 206981, 0),
  (587, 263, 0), (593, 1, 0), (599, 8123, 0)]

/-- The walk accepts `rows131`. -/
theorem walk_131 : walk 131 1 1 rows131 = true := by decide +kernel

/-- `rows131` covers every odd prime up to `600`. -/
theorem cover_131 : coverOK 600 rows131 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `131`. -/
theorem capE_131 :
    capOK 600 5 rows131 [131] (((2 * 131 + 1 : ℕ) : ℚ) / ((2 * 131 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_131 : capOK 600 (5 - 1) rows131 [3, 131] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `131`. -/
theorem capG_131 : capOK 600 (5 - 1) rows131 [131] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `131` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least six prime factors. Nothing is proved for an Euler index with 6 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_131
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 131 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 5) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_131 PrivParts.cover_131 PrivParts.capE_131 PrivParts.capF_131
    PrivParts.capG_131

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_131
