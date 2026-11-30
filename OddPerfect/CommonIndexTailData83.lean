import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 83: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `83` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors.

The certificate `rows83` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 83, p ^ i` and a witness (102 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `83`, and coprime to all
shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q ≡ 1
mod 83`; `q = 5`; otherwise; `q = 83` is impossible because `83` is `3` modulo `4`), with the
tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows were
found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `83`: odd primes `p ≤ 600`, shared part, witness. -/
def rows83 : List (ℕ × ℕ × ℕ) := [
  (3, 2023873, 2), (5, 1, 2), (7, 167, 2), (11, 2023873, 2), (13, 12451, 2), (17, 1, 2),
  (19, 167, 0), (23, 1, 2), (29, 167, 2), (31, 83333, 2), (37, 1, 2), (41, 1, 0), (43, 1, 2),
  (47, 167, 2), (53, 4649, 2), (59, 1163, 0), (61, 167, 2), (67, 497503, 2), (71, 12451, 2),
  (73, 1, 2), (79, 1, 2), (83, 2657, 2), (89, 167, 2), (97, 167, 2), (101, 1, 2), (103, 1, 2),
  (107, 167, 2), (109, 67319904937, 2), (113, 1, 2), (127, 83333, 2), (131, 1, 2), (137, 167, 2),
  (139, 1, 2), (149, 1, 2), (151, 1, 2), (157, 167, 2), (163, 4649, 2), (167, 499, 2),
  (173, 167, 2), (179, 167, 2), (181, 167, 2), (191, 167, 2), (193, 1, 2), (197, 1, 2),
  (199, 194221, 2), (211, 83333, 2), (223, 167, 2), (227, 1, 2), (229, 166499, 2),
  (233, 914993, 2), (239, 167, 2), (241, 1, 2), (251, 96916279, 2), (257, 997, 2),
  (263, 83333, 2), (269, 1, 2), (271, 5479, 2), (277, 499, 2), (281, 35098574869, 2),
  (283, 167, 2), (293, 167, 2), (307, 26921549, 2), (311, 167, 2), (313, 1, 2), (317, 167, 2),
  (331, 15439, 2), (337, 83333, 2), (347, 1163, 2), (349, 1, 2), (353, 9009817, 2),
  (359, 167, 2), (367, 167, 2), (373, 1, 2), (379, 1, 2), (383, 167, 2), (389, 1, 2),
  (397, 167, 0), (401, 1, 2), (409, 167, 2), (419, 914993, 2), (421, 83083001, 2),
  (431, 166499, 2), (433, 2938699, 2), (439, 1, 2), (443, 1, 2), (449, 167, 2), (457, 1, 2),
  (461, 167, 2), (463, 1, 2), (467, 1134412129, 2), (479, 1, 2), (487, 8780903, 2),
  (491, 83083001, 2), (499, 1, 2), (503, 83333, 2), (509, 167, 2), (521, 997, 2),
  (523, 83333, 2), (541, 2657, 2), (547, 1, 2), (557, 167, 2), (563, 83333, 2), (569, 1, 2),
  (571, 1, 2), (577, 167, 0), (587, 1, 2), (593, 1, 0), (599, 2079317, 2)]

/-- The walk accepts `rows83`. -/
theorem walk_83 : walk 83 1 1 rows83 = true := by decide +kernel

/-- `rows83` covers every odd prime up to `600`. -/
theorem cover_83 : coverOK 600 rows83 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `83`. -/
theorem capE_83 :
    capOKT 600 6 2 rows83 [83] (((2 * 83 + 1 : ℕ) : ℚ) / ((2 * 83 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_83 : capOKT 600 (6 - 1) 2 rows83 [3, 83] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `83` and not `83`. -/
theorem capG_83 : capOKT 600 (6 - 1) 2 rows83 [83] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `83` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_83
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 83 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 6) (tE := 2) (DF := 6) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_83 PrivParts.cover_83 PrivParts.capE_83 PrivParts.capF_83
    PrivParts.capG_83

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_83
