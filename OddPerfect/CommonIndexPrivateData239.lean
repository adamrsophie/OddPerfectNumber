import OddPerfect.CommonIndexClosure

/-!
# Common index prime 239: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `239` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least
eight prime factors.

The certificate `rows239` lists every odd prime `p ≤ 600` with a shared part `b` of its row
`∑ i < 239, p ^ i` and a witness (11 rows carry the witness `2`, the others none). The walk
of `PrivParts` checks that the private parts are pairwise coprime, free of `239`, and coprime
to all shared parts; the cap test bounds the abundancy in the three roles of the special prime
(`q ≡ 1 mod 239`; `q = 5`; otherwise), with the tail above `600` bounded by shell capacity.
All five tests are evaluated by the kernel. The rows were found by an own search; only the
kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime
factors, and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `239`: odd primes `p ≤ 600`, shared part, witness. -/
def rows239 : List (ℕ × ℕ × ℕ) := [
  (3, 479, 2), (5, 479, 2), (7, 479, 2), (11, 479, 2), (13, 1, 2), (17, 1913, 2), (19, 1, 2),
  (23, 479, 2), (29, 10039, 2), (31, 359908189, 2), (37, 1, 0), (41, 1, 0), (43, 1, 0),
  (47, 1, 0), (53, 1, 0), (59, 3347, 0), (61, 14893062731, 0), (67, 1913, 0), (71, 479, 0),
  (73, 479, 0), (79, 3347, 0), (83, 10039, 0), (89, 479, 0), (97, 479, 0), (101, 1913, 0),
  (103, 5256967999, 0), (107, 479, 0), (109, 23354603, 0), (113, 1913, 0), (127, 40153, 0),
  (131, 479, 0), (137, 479, 0), (139, 529745029601, 0), (149, 1, 0), (151, 479, 0), (157, 1, 0),
  (163, 479, 0), (167, 479, 0), (173, 916327, 0), (179, 5737, 0), (181, 110341367519, 0),
  (191, 1913, 0), (193, 479, 0), (197, 479, 0), (199, 1, 0), (211, 916327, 0), (223, 1, 0),
  (227, 1, 0), (229, 1913, 0), (233, 916327, 0), (239, 1, 2), (241, 4808681, 0), (251, 479, 0),
  (257, 916327, 0), (263, 1913, 0), (269, 1, 0), (271, 1350806882917, 0), (277, 479, 0),
  (281, 1, 0), (283, 1, 0), (293, 20836021, 0), (307, 916327, 0), (311, 1, 0), (313, 2748023, 0),
  (317, 43499, 0), (331, 12262976237, 0), (337, 1, 0), (347, 1, 0), (349, 479, 0), (353, 1, 0),
  (359, 1, 0), (367, 1, 0), (373, 916327, 0), (379, 1, 0), (383, 1248237854671, 0),
  (389, 14341, 0), (397, 479, 0), (401, 4808681, 0), (409, 1, 0), (419, 1913, 0),
  (421, 9158959, 0), (431, 1, 0), (433, 1, 0), (439, 10039, 0), (443, 14341, 0), (449, 1, 0),
  (457, 1, 0), (461, 1, 0), (463, 3347, 0), (467, 1, 0), (479, 1, 0), (487, 1603213, 0),
  (491, 479, 0), (499, 7785187, 0), (503, 27704881, 0), (509, 479, 0), (521, 479, 0),
  (523, 479, 0), (541, 3347, 0), (547, 1, 0), (557, 5737, 0), (563, 479, 0), (569, 479, 0),
  (571, 479, 0), (577, 916327, 0), (587, 17172629, 0), (593, 7649, 0), (599, 1603213, 0)]

/-- The walk accepts `rows239`. -/
theorem walk_239 : walk 239 1 1 rows239 = true := by decide +kernel

/-- `rows239` covers every odd prime up to `600`. -/
theorem cover_239 : coverOK 600 rows239 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `239`. -/
theorem capE_239 :
    capOK 600 7 rows239 [239] (((2 * 239 + 1 : ℕ) : ℚ) / ((2 * 239 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_239 : capOK 600 (7 - 1) rows239 [3, 239] (5 / 4) = true := by decide +kernel

/-- Cap test, special prime at least `13` and not `1` modulo `239`. -/
theorem capG_239 : capOK 600 (7 - 1) rows239 [239] (13 / 12) = true := by decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `239` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_239
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 239 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts (k := 7) (B := 600) h hq hN hqm
    (by norm_num) (by norm_num) (by norm_num) hdiv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) PrivParts.walk_239 PrivParts.cover_239 PrivParts.capE_239 PrivParts.capF_239
    PrivParts.capG_239

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_239
