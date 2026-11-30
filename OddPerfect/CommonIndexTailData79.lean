import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 79: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `79` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors.

The certificate `rows79` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 79, p ^ i` and a witness (102 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `79`, and coprime to all
shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q ≡ 1
mod 79`; `q = 5`; otherwise; `q = 79` is impossible because `79` is `3` modulo `4`), with the
tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows were
found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `79`: odd primes `p ≤ 600`, shared part, witness. -/
def rows79 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 317, 2), (13, 3793, 2), (17, 676279896107, 2),
  (19, 336157957, 2), (23, 317, 2), (29, 1, 2), (31, 317, 2), (37, 1, 2), (41, 1, 2),
  (43, 2103929, 2), (47, 1, 2), (53, 1, 2), (59, 317, 2), (61, 1, 2), (67, 317, 2), (71, 1, 2),
  (73, 1423, 2), (79, 317, 2), (83, 2371, 0), (89, 317, 2), (97, 1, 2), (101, 317, 0),
  (103, 317, 2), (107, 1, 2), (109, 1, 2), (113, 317, 2), (127, 1, 2), (131, 851779, 2),
  (137, 1, 2), (139, 5689, 2), (149, 317, 2), (151, 1, 2), (157, 1, 2), (163, 1, 2), (167, 1, 2),
  (173, 317, 2), (179, 317, 2), (181, 317, 2), (191, 1, 2), (193, 1452811, 2), (197, 1, 2),
  (199, 1, 2), (211, 2213, 2), (223, 317, 2), (227, 317, 2), (229, 2371, 2), (233, 1, 2),
  (239, 8095447, 2), (241, 1, 2), (251, 851779, 2), (257, 1202381, 2), (263, 1, 2), (269, 1, 2),
  (271, 1, 0), (277, 751607, 2), (281, 1, 2), (283, 1, 2), (293, 1, 2), (307, 665237716453, 2),
  (311, 2103929, 0), (313, 2805133, 2), (317, 1, 2), (331, 8769949, 2), (337, 1, 2), (347, 1, 2),
  (349, 1, 2), (353, 1953671, 2), (359, 317, 2), (367, 1, 2), (373, 1, 2), (379, 1, 2),
  (383, 1, 2), (389, 1, 2), (397, 1, 2), (401, 1, 2), (409, 1, 2), (419, 1, 2),
  (421, 3444614881, 2), (431, 1, 2), (433, 1, 2), (439, 8849, 2), (443, 1423, 2), (449, 1, 2),
  (457, 1, 2), (461, 1, 2), (463, 106563733, 2), (467, 317, 2), (479, 6163, 2), (487, 1, 2),
  (491, 1, 0), (499, 317, 2), (503, 1, 2), (509, 1, 2), (521, 2213, 0), (523, 39659, 2),
  (541, 1, 2), (547, 15151365919, 2), (557, 451091, 2), (563, 1, 2), (569, 1, 2), (571, 1, 2),
  (577, 1, 2), (587, 211247, 2), (593, 1, 2), (599, 1, 2)]

/-- The walk accepts `rows79`. -/
theorem walk_79 : walk 79 1 1 rows79 = true := by decide +kernel

/-- `rows79` covers every odd prime up to `600`. -/
theorem cover_79 : coverOK 600 rows79 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `79`. -/
theorem capE_79 :
    capOKT 600 7 3 rows79 [79] (((2 * 79 + 1 : ℕ) : ℚ) / ((2 * 79 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_79 : capOKT 600 (7 - 1) 2 rows79 [3, 79] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `79` and not `79`. -/
theorem capG_79 : capOKT 600 (7 - 1) 2 rows79 [79] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `79` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_79
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 79 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 5) (tE := 3) (DF := 6) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_79 PrivParts.cover_79 PrivParts.capE_79 PrivParts.capF_79
    PrivParts.capG_79

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_79
