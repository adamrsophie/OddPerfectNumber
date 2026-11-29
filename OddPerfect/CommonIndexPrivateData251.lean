import OddPerfect.CommonIndexClosure

/-!
# Common index prime 251: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `251` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
eight prime factors.

The certificate `rows251` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 251, p ^ i` and a witness (11 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `251`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 251`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `251`: odd primes `p ≤ 600`, shared part, witness. -/
def rows251 : List (ℕ × ℕ × ℕ) := [
  (3, 503, 2), (5, 1, 2), (7, 13888333, 2), (11, 503, 2), (13, 503, 2), (17, 1, 2), (19, 1, 2),
  (23, 13888333, 2), (29, 1, 2), (31, 27611, 2), (37, 1, 0), (41, 54449431, 0), (43, 503, 0),
  (47, 289035033499, 0), (53, 1, 0), (59, 12120791, 0), (61, 503, 0), (67, 7070671, 0),
  (71, 1, 0), (73, 503, 0), (79, 503, 0), (83, 503, 0), (89, 9539, 0), (97, 503, 0),
  (101, 9539, 0), (103, 1, 0), (107, 1, 0), (109, 1, 0), (113, 503, 0), (127, 1, 0),
  (131, 503, 0), (137, 1, 0), (139, 1, 0), (149, 4519, 0), (151, 1, 0), (157, 1, 0), (163, 1, 0),
  (167, 4519, 0), (173, 503, 0), (179, 15061, 0), (181, 1, 0), (191, 4519, 0), (193, 12049, 0),
  (197, 310328611973, 0), (199, 503, 0), (211, 1, 0), (223, 2273057, 0), (227, 1, 0),
  (229, 503, 0), (233, 503, 0), (239, 4519, 0), (241, 1, 0), (251, 1, 2), (257, 503, 0),
  (263, 2525563, 0), (269, 38153, 0), (271, 239596126241, 0), (277, 1, 0), (281, 7070671, 0),
  (283, 503, 0), (293, 503, 0), (307, 5021, 0), (311, 1, 0), (313, 1, 0), (317, 503, 0),
  (331, 1, 0), (337, 25603, 0), (347, 1, 0), (349, 1, 0), (353, 12049, 0), (359, 1, 0),
  (367, 15908381, 0), (373, 503, 0), (379, 2525563, 0), (383, 503, 0), (389, 2525563, 0),
  (397, 503, 0), (401, 503, 0), (409, 1, 0), (419, 1, 0), (421, 2273057, 0), (431, 1, 0),
  (433, 503, 0), (439, 1, 0), (443, 503, 0), (449, 1, 0), (457, 1, 0), (461, 47189, 0),
  (463, 2273057, 0), (467, 47189, 0), (479, 1, 0), (487, 1, 0), (491, 1, 0), (499, 5021, 0),
  (503, 1, 0), (509, 503, 0), (521, 503, 0), (523, 1, 0), (541, 1, 0), (547, 503, 0),
  (557, 503, 0), (563, 1, 0), (569, 11413019197, 0), (571, 25603, 0), (577, 1, 0), (587, 503, 0),
  (593, 1, 0), (599, 503, 0)]

/-- The walk accepts `rows251`. -/
theorem walk_251 : walk 251 1 1 rows251 = true := by decide +kernel

/-- `rows251` covers every odd prime up to `600`. -/
theorem cover_251 : coverOK 600 rows251 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `251`. -/
theorem capE_251 :
    capOK 600 7 rows251 [251] (((2 * 251 + 1 : ℕ) : ℚ) / ((2 * 251 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_251 : capOK 600 (7 - 1) rows251 [3, 251] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `251`. -/
theorem capG_251 : capOK 600 (7 - 1) rows251 [251] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `251` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_251
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 251 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 7) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_251 PrivParts.cover_251 PrivParts.capE_251 PrivParts.capF_251
    PrivParts.capG_251

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_251
