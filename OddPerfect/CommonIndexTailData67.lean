import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 67: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `67` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors.

The certificate `rows67` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 67, p ^ i` and a witness (101 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `67`, and coprime to all
shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q ≡ 1
mod 67`; `q = 5`; otherwise; `q = 67` is impossible because `67` is `3` modulo `4`), with the
tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows were
found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `67`: odd primes `p ≤ 600`, shared part, witness. -/
def rows67 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 432821, 2), (7, 1, 2), (11, 15277, 2), (13, 1, 2), (17, 1, 2), (19, 1, 2),
  (23, 269, 2), (29, 4691, 2), (31, 1, 2), (37, 269, 2), (41, 269, 2), (43, 1, 2), (47, 269, 2),
  (53, 269, 2), (59, 1, 2), (61, 269, 2), (67, 1081649, 2), (71, 1, 2), (73, 1, 2), (79, 1, 2),
  (83, 1, 2), (89, 1, 2), (97, 1, 2), (101, 1, 2), (103, 1, 0), (107, 61428817, 2), (109, 1, 2),
  (113, 4423, 0), (127, 3217, 2), (131, 829327, 2), (137, 3083, 2), (139, 1, 2), (149, 1, 2),
  (151, 1, 0), (157, 1, 2), (163, 1, 2), (167, 1, 2), (173, 432821, 2), (179, 1877, 2),
  (181, 4423, 2), (191, 1, 2), (193, 1, 2), (197, 1, 0), (199, 1, 2), (211, 3217, 2),
  (223, 1, 2), (227, 1, 2), (229, 4691, 2), (233, 4423, 2), (239, 269, 2), (241, 5897, 2),
  (251, 1, 2), (257, 1, 2), (263, 504913, 0), (269, 1, 2), (271, 14462353, 2), (277, 3083, 2),
  (281, 1, 2), (283, 269, 2), (293, 269, 2), (307, 269, 2), (311, 1, 2), (313, 269, 2),
  (317, 4021, 2), (331, 269, 2), (337, 1, 2), (347, 5911813, 2), (349, 269, 2), (353, 1, 2),
  (359, 1, 2), (367, 1, 2), (373, 9649, 2), (379, 1, 2), (383, 1, 2), (389, 269, 2), (397, 1, 2),
  (401, 3217, 2), (409, 1, 2), (419, 1, 2), (421, 1, 2), (431, 1, 2), (433, 1, 2),
  (439, 5897, 2), (443, 9649, 2), (449, 269, 2), (457, 1, 2), (461, 1, 2), (463, 1, 2),
  (467, 21977, 2), (479, 1, 0), (487, 269, 2), (491, 1, 0), (499, 1, 2), (503, 1877, 2),
  (509, 1877, 2), (521, 1, 2), (523, 1, 2), (541, 1, 2), (547, 1, 2), (557, 1, 2), (563, 269, 2),
  (569, 1, 2), (571, 1, 2), (577, 1, 2), (587, 1, 2), (593, 1, 2), (599, 269, 2)]

/-- The walk accepts `rows67`. -/
theorem walk_67 : walk 67 1 1 rows67 = true := by decide +kernel

/-- `rows67` covers every odd prime up to `600`. -/
theorem cover_67 : coverOK 600 rows67 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `67`. -/
theorem capE_67 :
    capOKT 600 7 3 rows67 [67] (((2 * 67 + 1 : ℕ) : ℚ) / ((2 * 67 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_67 : capOKT 600 (7 - 1) 3 rows67 [3, 67] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `67` and not `67`. -/
theorem capG_67 : capOKT 600 (7 - 1) 3 rows67 [67] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `67` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_67
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 67 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 4) (tE := 3) (DF := 4) (tF := 3) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_67 PrivParts.cover_67 PrivParts.capE_67 PrivParts.capF_67
    PrivParts.capG_67

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_67
