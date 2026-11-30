import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 71: the Euler index has at least five prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `71` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least five prime
factors.

The certificate `rows71` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 71, p ^ i` and a witness (95 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `71`, and coprime to all
shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q ≡ 1
mod 71`; `q = 5`; otherwise; `q = 71` is impossible because `71` is `3` modulo `4`), with the
tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows were
found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 5 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `71`: odd primes `p ≤ 600`, shared part, witness. -/
def rows71 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 0), (5, 569, 0), (7, 1, 2), (11, 1847, 2), (13, 12923, 0), (17, 1, 0), (19, 17041, 2),
  (23, 2131, 2), (29, 1, 2), (31, 1, 0), (37, 1, 0), (41, 1, 2), (43, 1279, 2), (47, 1, 2),
  (53, 1, 2), (59, 1847, 2), (61, 2557, 2), (67, 147639389, 0), (71, 1, 2), (73, 1, 2),
  (79, 1, 2), (83, 853, 2), (89, 1, 0), (97, 1, 2), (101, 569, 2), (103, 1, 2), (107, 569, 2),
  (109, 2699, 2), (113, 569, 0), (127, 1, 2), (131, 1, 2), (137, 1, 2), (139, 2557, 2),
  (149, 1, 2), (151, 12781, 0), (157, 2131, 0), (163, 1, 2), (167, 1, 2), (173, 1, 2),
  (179, 1, 2), (181, 1, 2), (191, 4261, 2), (193, 1, 2), (197, 1, 2), (199, 1, 2), (211, 1, 0),
  (223, 1, 2), (227, 853, 2), (229, 2131, 2), (233, 1, 2), (239, 1, 2), (241, 23606507, 2),
  (251, 569, 2), (257, 1, 2), (263, 1, 2), (269, 1, 2), (271, 1, 2), (277, 853, 2), (281, 1, 2),
  (283, 12923, 2), (293, 569, 2), (307, 1, 2), (311, 1, 2), (313, 1, 2), (317, 569, 2),
  (331, 2699, 2), (337, 853, 2), (347, 1279, 2), (349, 61937780953, 2), (353, 1, 2), (359, 1, 2),
  (367, 1, 2), (373, 1, 2), (379, 1, 2), (383, 1847, 2), (389, 1, 2), (397, 1, 2), (401, 1, 2),
  (409, 1, 2), (419, 1, 2), (421, 1, 0), (431, 1, 2), (433, 1847, 2), (439, 569, 2), (443, 1, 2),
  (449, 1, 2), (457, 1, 2), (461, 3452021, 2), (463, 1, 2), (467, 1, 2), (479, 1, 2),
  (487, 34649, 2), (491, 2131, 2), (499, 1212539, 2), (503, 1, 2), (509, 1, 2), (521, 2131, 2),
  (523, 1, 2), (541, 853, 2), (547, 853, 2), (557, 1, 2), (563, 1, 2), (569, 1, 2), (571, 1, 2),
  (577, 853, 2), (587, 569, 2), (593, 1, 2), (599, 1, 2)]

/-- The walk accepts `rows71`. -/
theorem walk_71 : walk 71 1 1 rows71 = true := by decide +kernel

/-- `rows71` covers every odd prime up to `600`. -/
theorem cover_71 : coverOK 600 rows71 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `71`. -/
theorem capE_71 :
    capOKT 600 4 2 rows71 [71] (((2 * 71 + 1 : ℕ) : ℚ) / ((2 * 71 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_71 : capOKT 600 (4 - 1) 1 rows71 [3, 71] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `71` and not `71`. -/
theorem capG_71 : capOKT 600 (4 - 1) 1 rows71 [71] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `71` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least five prime factors. Nothing is proved for an Euler index with 5 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem five_le_card_primeFactors_eulerIndex_of_common_index_71
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 71 ∣ N.factorization p + 1) :
    5 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 4) (B := 600)
    (DE := 6) (tE := 2) (DF := 11) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_71 PrivParts.cover_71 PrivParts.capE_71 PrivParts.capF_71
    PrivParts.capG_71

end OddPerfect

#print axioms OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_71
