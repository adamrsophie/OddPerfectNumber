import OddPerfect.CommonIndexClosure

/-!
# Common index prime 283: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `283` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
seven prime factors.

The certificate `rows283` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 283, p ^ i` and a witness (10 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `283`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 283`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `283`: odd primes `p ≤ 600`, shared part, witness. -/
def rows283 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 1699, 2), (7, 1, 2), (11, 1, 2), (13, 1, 0), (17, 1699, 2), (19, 23773, 2),
  (23, 43275229, 2), (29, 1, 2), (31, 6793, 2), (37, 1, 0), (41, 1, 0), (43, 1, 0),
  (47, 18679, 0), (53, 77543, 0), (59, 1, 0), (61, 1, 0), (67, 65657, 0), (71, 1, 0), (73, 1, 0),
  (79, 1, 0), (83, 6793, 0), (89, 18679, 0), (97, 111551243, 0), (101, 1, 0), (103, 1, 0),
  (107, 25471, 0), (109, 11321, 0), (113, 1, 0), (127, 11541307, 0), (131, 1, 0),
  (137, 201497, 0), (139, 1, 0), (149, 1, 0), (151, 1, 0), (157, 1, 0), (163, 1, 0), (167, 1, 0),
  (173, 1699, 0), (179, 1, 0), (181, 1, 0), (191, 1, 0), (193, 1, 0), (197, 1, 0), (199, 1, 0),
  (211, 1, 0), (223, 1, 0), (227, 42451, 0), (229, 9623, 0), (233, 1, 0), (239, 1699, 0),
  (241, 1699, 0), (251, 1, 0), (257, 1, 0), (263, 1, 0), (269, 1, 0), (271, 1, 0), (277, 1, 0),
  (281, 1, 0), (283, 14717, 2), (293, 1699, 0), (307, 6793, 0), (311, 28867, 0), (313, 1, 0),
  (317, 1, 0), (331, 1, 0), (337, 1, 0), (347, 18679, 0), (349, 1, 0), (353, 1, 0), (359, 1, 0),
  (367, 288369643, 0), (373, 1, 0), (379, 1, 0), (383, 1699, 0), (389, 1, 0), (397, 23773, 0),
  (401, 1, 0), (409, 6793, 0), (419, 1, 0), (421, 11321, 0), (431, 1699, 0), (433, 1, 0),
  (439, 77543, 0), (443, 9623, 0), (449, 1699, 0), (457, 1, 0), (461, 1, 0), (463, 99972581, 0),
  (467, 1, 0), (479, 1, 0), (487, 23773, 0), (491, 201497, 0), (499, 1, 0), (503, 1, 0),
  (509, 1, 0), (521, 1, 0), (523, 1, 0), (541, 1, 0), (547, 1, 0), (557, 49045033, 0),
  (563, 1, 0), (569, 1, 0), (571, 1699, 0), (577, 9623, 0), (587, 1, 0), (593, 1, 0),
  (599, 1, 0)]

/-- The walk accepts `rows283`. -/
theorem walk_283 : walk 283 1 1 rows283 = true := by decide +kernel

/-- `rows283` covers every odd prime up to `600`. -/
theorem cover_283 : coverOK 600 rows283 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `283`. -/
theorem capE_283 :
    capOK 600 6 rows283 [283] (((2 * 283 + 1 : ℕ) : ℚ) / ((2 * 283 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_283 : capOK 600 (6 - 1) rows283 [3, 283] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `283`. -/
theorem capG_283 : capOK 600 (6 - 1) rows283 [283] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `283` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_283
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 283 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 6) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_283 PrivParts.cover_283 PrivParts.capE_283 PrivParts.capF_283
    PrivParts.capG_283

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_283
