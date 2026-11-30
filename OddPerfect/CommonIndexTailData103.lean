import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 103: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `103` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors.

The certificate `rows103` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 103, p ^ i` and a witness (105 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `103`, and coprime to
all shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q
≡ 1 mod 103`; `q = 5`; otherwise; `q = 103` is impossible because `103` is `3` modulo `4`), with
the tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows
were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `103`: odd primes `p ≤ 600`, shared part, witness. -/
def rows103 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 0), (5, 3709, 2), (7, 1, 2), (11, 1, 2), (13, 5563, 2), (17, 1, 2), (19, 1, 2),
  (23, 1, 2), (29, 1031, 2), (31, 4591123, 2), (37, 1237, 2), (41, 1, 2), (43, 1, 2), (47, 1, 2),
  (53, 1, 2), (59, 1, 2), (61, 3709, 2), (67, 1, 2), (71, 765703, 2), (73, 619, 2),
  (79, 2678413, 2), (83, 23279, 2), (89, 619, 2), (97, 1, 2), (101, 2473, 2), (103, 1237, 2),
  (107, 638189, 2), (109, 7417, 2), (113, 2267, 2), (127, 2295871, 2), (131, 1, 2),
  (137, 1275347, 2), (139, 1, 2), (149, 1, 2), (151, 1, 2), (157, 1, 2), (163, 4327, 2),
  (167, 1, 2), (173, 1, 2), (179, 1, 2), (181, 7417, 2), (191, 1, 2), (193, 1, 2),
  (197, 1237, 2), (199, 12979, 2), (211, 789439793, 2), (223, 2678413, 2), (227, 1, 2),
  (229, 1, 2), (233, 6881431, 2), (239, 3709, 2), (241, 1, 2), (251, 1, 2), (257, 1, 2),
  (263, 11743, 2), (269, 1, 2), (271, 1, 2), (277, 1, 2), (281, 7417, 2), (283, 619, 2),
  (293, 619, 2), (307, 765703, 2), (311, 1, 2), (313, 1, 2), (317, 619, 2), (331, 1031, 2),
  (337, 1, 2), (347, 1, 2), (349, 1, 2), (353, 1, 2), (359, 765703, 2), (367, 1, 2),
  (373, 23279, 2), (379, 1, 2), (383, 619, 0), (389, 619, 2), (397, 1, 2), (401, 619, 2),
  (409, 1, 2), (419, 1, 2), (421, 1, 0), (431, 1237, 2), (433, 2267, 2), (439, 12979, 2),
  (443, 1, 2), (449, 2473, 2), (457, 2267, 2), (461, 1, 2), (463, 1, 2), (467, 2267, 2),
  (479, 1, 2), (487, 2549663, 2), (491, 24904213853, 2), (499, 1237, 2), (503, 1, 2),
  (509, 1, 2), (521, 11797849073, 2), (523, 1, 2), (541, 1, 2), (547, 619, 2), (557, 1031, 2),
  (563, 1, 2), (569, 1403273, 2), (571, 1, 2), (577, 1, 2), (587, 1031, 2), (593, 1, 2),
  (599, 1, 2)]

/-- The walk accepts `rows103`. -/
theorem walk_103 : walk 103 1 1 rows103 = true := by decide +kernel

/-- `rows103` covers every odd prime up to `600`. -/
theorem cover_103 : coverOK 600 rows103 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `103`. -/
theorem capE_103 :
    capOKT 600 6 2 rows103 [103] (((2 * 103 + 1 : ℕ) : ℚ) / ((2 * 103 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_103 : capOKT 600 (6 - 1) 2 rows103 [3, 103] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `103` and not `103`. -/
theorem capG_103 : capOKT 600 (6 - 1) 2 rows103 [103] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `103` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_103
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 103 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 7) (tE := 2) (DF := 7) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_103 PrivParts.cover_103 PrivParts.capE_103 PrivParts.capF_103
    PrivParts.capG_103

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_103
