import OddPerfect.CommonIndexClosure

/-!
# Common index prime 191: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `191` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
eight prime factors.

The certificate `rows191` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 191, p ^ i` and a witness (11 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `191`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 191`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `191`: odd primes `p ≤ 600`, shared part, witness. -/
def rows191 : List (ℕ × ℕ × ℕ) := [
  (3, 383, 2), (5, 1, 2), (7, 383, 2), (11, 1, 2), (13, 1, 2), (17, 383, 2), (19, 383, 2),
  (23, 96594147703, 2), (29, 383, 2), (31, 119093467, 2), (37, 1, 0), (41, 3821, 0),
  (43, 383, 0), (47, 36494371, 0), (53, 1, 0), (59, 1, 0), (61, 6113, 0), (67, 383, 0),
  (71, 383, 0), (73, 1463443, 0), (79, 1, 0), (83, 1, 0), (89, 2293, 0), (97, 1, 0),
  (101, 383, 0), (103, 383, 0), (107, 1, 0), (109, 1, 0), (113, 383, 0), (127, 3821, 0),
  (131, 1, 0), (137, 383, 0), (139, 1902361, 0), (149, 1463443, 0), (151, 1, 0), (157, 1, 0),
  (163, 1, 0), (167, 3821, 0), (173, 383, 0), (179, 1, 0), (181, 1, 0), (191, 1, 2),
  (193, 383, 0), (197, 1, 0), (199, 1, 0), (211, 2293, 0), (223, 383, 0), (227, 383, 0),
  (229, 383, 0), (233, 1, 0), (239, 2293, 0), (241, 120331, 0), (251, 96594147703, 0),
  (257, 16427, 0), (263, 383, 0), (269, 1, 0), (271, 310949, 0), (277, 383, 0), (281, 2293, 0),
  (283, 1, 0), (293, 2341279, 0), (307, 1, 0), (311, 1, 0), (313, 383, 0), (317, 383, 0),
  (331, 383, 0), (337, 1, 0), (347, 1, 0), (349, 1, 0), (353, 383, 0), (359, 1, 0), (367, 1, 0),
  (373, 878219, 0), (379, 6113, 0), (383, 1, 0), (389, 383, 0), (397, 383, 0), (401, 383, 0),
  (409, 1, 0), (419, 383, 0), (421, 383, 0), (431, 383, 0), (433, 4362113773, 0), (439, 383, 0),
  (443, 4967, 0), (449, 3821, 0), (457, 16427, 0), (461, 4967, 0), (463, 1, 0), (467, 878219, 0),
  (479, 383, 0), (487, 1, 0), (491, 383, 0), (499, 383, 0), (503, 1, 0), (509, 383, 0),
  (521, 46086773, 0), (523, 11389331, 0), (541, 1, 0), (547, 1, 0), (557, 18169449911, 0),
  (563, 1, 0), (569, 1463443, 0), (571, 2293, 0), (577, 1, 0), (587, 383, 0), (593, 1, 0),
  (599, 383, 0)]

/-- The walk accepts `rows191`. -/
theorem walk_191 : walk 191 1 1 rows191 = true := by decide +kernel

/-- `rows191` covers every odd prime up to `600`. -/
theorem cover_191 : coverOK 600 rows191 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `191`. -/
theorem capE_191 :
    capOK 600 7 rows191 [191] (((2 * 191 + 1 : ℕ) : ℚ) / ((2 * 191 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_191 : capOK 600 (7 - 1) rows191 [3, 191] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `191`. -/
theorem capG_191 : capOK 600 (7 - 1) rows191 [191] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `191` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_191
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 191 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 7) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_191 PrivParts.cover_191 PrivParts.capE_191 PrivParts.capF_191
    PrivParts.capG_191

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_191
