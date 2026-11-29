import OddPerfect.CommonIndexClosure

/-!
# Common index prime 263: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `263` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
eight prime factors.

The certificate `rows263` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 263, p ^ i` and a witness (11 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `263`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 263`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `263`: odd primes `p ≤ 600`, shared part, witness. -/
def rows263 : List (ℕ × ℕ × ℕ) := [
  (3, 4233275353, 2), (5, 1, 2), (7, 1, 2), (11, 1579, 2), (13, 1, 2), (17, 205141, 2),
  (19, 58118267, 2), (23, 1, 2), (29, 1, 2), (31, 1579, 2), (37, 2205122449, 0), (41, 1579, 0),
  (43, 19463, 0), (47, 1, 0), (53, 1579, 0), (59, 105727, 0), (61, 1, 0), (67, 1579, 0),
  (71, 1, 0), (73, 1579, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1579, 0),
  (101, 30732077, 0), (103, 3763514221, 0), (107, 1, 0), (109, 13151, 0), (113, 108883, 0),
  (127, 1, 0), (131, 1, 0), (137, 688677624827, 0), (139, 1, 0), (149, 5261, 0), (151, 1, 0),
  (157, 17443213, 0), (163, 1, 0), (167, 1, 0), (173, 198829, 0), (179, 1, 0), (181, 1, 0),
  (191, 1, 0), (193, 2894053, 0), (197, 1, 0), (199, 22093, 0), (211, 1579, 0), (223, 5261, 0),
  (227, 1106179, 0), (229, 1, 0), (233, 297191, 0), (239, 1, 0), (241, 1579, 0), (251, 13151, 0),
  (257, 7068389, 0), (263, 1, 2), (269, 1544514124741519, 0), (271, 1, 0), (277, 131501, 0),
  (281, 1, 0), (283, 1, 0), (293, 1, 0), (307, 1, 0), (311, 1, 0), (313, 1, 0), (317, 239857, 0),
  (331, 1, 0), (337, 1, 0), (347, 166942933, 0), (349, 69187411, 0), (353, 36821, 0),
  (359, 1, 0), (367, 1, 0), (373, 1, 0), (379, 1, 0), (383, 1, 0), (389, 41607269922313717, 0),
  (397, 78901, 0), (401, 1, 0), (409, 1, 0), (419, 1579, 0), (421, 1579, 0), (431, 68107007, 0),
  (433, 1617977, 0), (439, 13151, 0), (443, 1, 0), (449, 169373, 0), (457, 1, 0), (461, 1, 0),
  (463, 224603, 0), (467, 435529, 0), (479, 333276759157, 0), (487, 7511281, 0), (491, 1, 0),
  (499, 1, 0), (503, 1, 0), (509, 163061, 0), (521, 1, 0), (523, 1, 0), (541, 1, 0), (547, 1, 0),
  (557, 1, 0), (563, 1, 0), (569, 1, 0), (571, 4622489, 0), (577, 1579, 0), (587, 1579, 0),
  (593, 1579, 0), (599, 1, 0)]

/-- The walk accepts `rows263`. -/
theorem walk_263 : walk 263 1 1 rows263 = true := by decide +kernel

/-- `rows263` covers every odd prime up to `600`. -/
theorem cover_263 : coverOK 600 rows263 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `263`. -/
theorem capE_263 :
    capOK 600 7 rows263 [263] (((2 * 263 + 1 : ℕ) : ℚ) / ((2 * 263 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_263 : capOK 600 (7 - 1) rows263 [3, 263] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `263`. -/
theorem capG_263 : capOK 600 (7 - 1) rows263 [263] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `263` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_263
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 263 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 7) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_263 PrivParts.cover_263 PrivParts.capE_263 PrivParts.capF_263
    PrivParts.capG_263

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_263
