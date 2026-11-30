import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 31: the Euler index has at least six prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `31` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least six prime
factors.

The certificate `rows31` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 31, p ^ i` and a witness (85 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `31`, and coprime to all
shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q ≡ 1
mod 31`; `q = 5`; otherwise; `q = 31` is impossible because `31` is `3` modulo `4`), with the
tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows were
found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 6 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `31`: odd primes `p ≤ 600`, shared part, witness. -/
def rows31 : List (ℕ × ℕ × ℕ) := [
  (3, 683, 2), (5, 1, 2), (7, 311, 2), (11, 1, 2), (13, 347387, 0), (17, 4093, 2), (19, 1, 0),
  (23, 1, 2), (29, 1, 2), (31, 1, 0), (37, 1, 2), (41, 373, 2), (43, 1, 2), (47, 311, 2),
  (53, 1, 0), (59, 1, 0), (61, 1, 2), (67, 683, 2), (71, 1, 0), (73, 1, 2), (79, 247381, 2),
  (83, 311, 2), (89, 347387, 0), (97, 1, 2), (101, 1, 0), (103, 1, 2), (107, 2357, 2),
  (109, 373, 2), (113, 311, 2), (127, 1, 0), (131, 1, 0), (137, 1, 2), (139, 1, 2), (149, 1, 2),
  (151, 1, 2), (157, 247381, 2), (163, 2081713, 2), (167, 1, 2), (173, 1, 2), (179, 1, 0),
  (181, 1, 2), (191, 1, 2), (193, 1, 2), (197, 1, 0), (199, 1303, 2), (211, 1, 2), (223, 1, 2),
  (227, 1, 2), (229, 1, 2), (233, 1, 2), (239, 4093, 2), (241, 1, 0), (251, 1, 2), (257, 1, 2),
  (263, 1, 2), (269, 1, 2), (271, 1613, 2), (277, 1613, 0), (281, 3163, 2), (283, 1, 0),
  (293, 1, 0), (307, 1, 2), (311, 683, 2), (313, 2357, 2), (317, 1, 2), (331, 347387, 2),
  (337, 1, 2), (347, 683, 0), (349, 1, 2), (353, 1, 2), (359, 5581, 2), (367, 683, 2),
  (373, 1, 0), (379, 1, 0), (383, 1, 2), (389, 1, 2), (397, 1, 2), (401, 1, 2), (409, 1, 2),
  (419, 4121389, 2), (421, 1, 2), (431, 1, 2), (433, 1, 2), (439, 1, 2), (443, 683, 0),
  (449, 1117, 2), (457, 311, 2), (461, 1, 0), (463, 1, 2), (467, 1, 2), (479, 311, 2),
  (487, 1, 2), (491, 1, 0), (499, 1, 2), (503, 1, 2), (509, 1, 2), (521, 1303, 2), (523, 1, 2),
  (541, 1117, 2), (547, 1, 2), (557, 1, 2), (563, 1, 2), (569, 1, 0), (571, 212413, 2),
  (577, 1, 2), (587, 1, 2), (593, 1, 2), (599, 1, 2)]

/-- The walk accepts `rows31`. -/
theorem walk_31 : walk 31 1 1 rows31 = true := by decide +kernel

/-- `rows31` covers every odd prime up to `600`. -/
theorem cover_31 : coverOK 600 rows31 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `31`. -/
theorem capE_31 :
    capOKT 600 5 6 rows31 [31] (((2 * 31 + 1 : ℕ) : ℚ) / ((2 * 31 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_31 : capOKT 600 (5 - 1) 3 rows31 [3, 31] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `31` and not `31`. -/
theorem capG_31 : capOKT 600 (5 - 1) 3 rows31 [31] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `31` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least six prime factors. Nothing is proved for an Euler index with 6 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_31
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 31 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 5) (B := 600)
    (DE := 2) (tE := 6) (DF := 3) (tF := 3) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_31 PrivParts.cover_31 PrivParts.capE_31 PrivParts.capF_31
    PrivParts.capG_31

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_31
