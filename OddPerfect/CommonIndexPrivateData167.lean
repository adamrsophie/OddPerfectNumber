import OddPerfect.CommonIndexClosure

/-!
# Common index prime 167: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `167` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
eight prime factors.

The certificate `rows167` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 167, p ^ i` and a witness (11 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `167`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 167`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `167`: odd primes `p ≤ 600`, shared part, witness. -/
def rows167 : List (ℕ × ℕ × ℕ) := [
  (3, 58451, 2), (5, 1, 2), (7, 1, 2), (11, 2339, 2), (13, 1, 2), (17, 1, 2), (19, 1, 2),
  (23, 1, 2), (29, 1, 2), (31, 28057, 2), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
  (53, 1, 0), (59, 2339, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
  (83, 2339, 0), (89, 1, 0), (97, 1, 0), (101, 1, 0), (103, 35157509, 0), (107, 1, 0),
  (109, 1, 0), (113, 1, 0), (127, 1, 0), (131, 1, 0), (137, 1, 0), (139, 7349, 0), (149, 1, 0),
  (151, 1, 0), (157, 36825839, 0), (163, 1, 0), (167, 16033, 2), (173, 1, 0), (179, 8017, 0),
  (181, 2339, 0), (191, 1, 0), (193, 2339, 0), (197, 1, 0), (199, 1, 0), (211, 1, 0),
  (223, 1, 0), (227, 1, 0), (229, 1, 0), (233, 1, 0), (239, 1, 0), (241, 1, 0), (251, 1, 0),
  (257, 1, 0), (263, 7349, 0), (269, 5011, 0), (271, 1, 0), (277, 1, 0), (281, 1, 0),
  (283, 1, 0), (293, 1, 0), (307, 16033, 0), (311, 1, 0), (313, 1, 0), (317, 5011, 0),
  (331, 1, 0), (337, 1, 0), (347, 5011, 0), (349, 62459, 0), (353, 1, 0), (359, 28057, 0),
  (367, 7349, 0), (373, 1, 0), (379, 2339, 0), (383, 1, 0), (389, 184369, 0), (397, 1, 0),
  (401, 1, 0), (409, 1, 0), (419, 2339, 0), (421, 1, 0), (431, 1, 0), (433, 1, 0), (439, 1, 0),
  (443, 184369, 0), (449, 1, 0), (457, 1, 0), (461, 1, 0), (463, 1, 0), (467, 58451, 0),
  (479, 35157509, 0), (487, 1, 0), (491, 1, 0), (499, 1, 0), (503, 62459, 0), (509, 8017, 0),
  (521, 1, 0), (523, 1, 0), (541, 1, 0), (547, 1, 0), (557, 1, 0), (563, 1, 0), (569, 1, 0),
  (571, 1, 0), (577, 1, 0), (587, 1, 0), (593, 1, 0), (599, 1, 0)]

/-- The walk accepts `rows167`. -/
theorem walk_167 : walk 167 1 1 rows167 = true := by decide +kernel

/-- `rows167` covers every odd prime up to `600`. -/
theorem cover_167 : coverOK 600 rows167 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `167`. -/
theorem capE_167 :
    capOK 600 7 rows167 [167] (((2 * 167 + 1 : ℕ) : ℚ) / ((2 * 167 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_167 : capOK 600 (7 - 1) rows167 [3, 167] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `167`. -/
theorem capG_167 : capOK 600 (7 - 1) rows167 [167] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `167` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_167
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 167 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 7) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_167 PrivParts.cover_167 PrivParts.capE_167 PrivParts.capF_167
    PrivParts.capG_167

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_167
