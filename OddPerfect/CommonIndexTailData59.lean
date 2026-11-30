import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 59: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `59` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors.

The certificate `rows59` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 59, p ^ i` and a witness (102 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `59`, and coprime to all
shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q ≡ 1
mod 59`; `q = 5`; otherwise; `q = 59` is impossible because `59` is `3` modulo `4`), with the
tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows were
found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `59`: odd primes `p ≤ 600`, shared part, witness. -/
def rows59 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1181, 2), (13, 1, 2), (17, 2008007, 2), (19, 1, 0),
  (23, 1, 2), (29, 1, 2), (31, 1, 2), (37, 1, 2), (41, 3659, 2), (43, 1, 2), (47, 1, 2),
  (53, 1, 2), (59, 709, 2), (61, 1181, 2), (67, 1, 2), (71, 1063, 2), (73, 1, 2), (79, 1, 2),
  (83, 2243, 2), (89, 1, 2), (97, 1, 2), (101, 1181, 2), (103, 3659, 2), (107, 1181, 2),
  (109, 1, 2), (113, 1, 2), (127, 1, 2), (131, 1, 2), (137, 1, 2), (139, 1, 2), (149, 586343, 2),
  (151, 1, 2), (157, 1255403, 2), (163, 709, 0), (167, 1, 2), (173, 1, 2), (179, 1, 2),
  (181, 2594231, 2), (191, 827, 2), (193, 3541, 2), (197, 1, 2), (199, 1, 2), (211, 1063, 2),
  (223, 1, 2), (227, 827, 2), (229, 17560289, 2), (233, 3541, 2), (239, 33749, 2), (241, 1, 2),
  (251, 1, 2), (257, 1, 0), (263, 1181, 2), (269, 1, 2), (271, 2243, 2), (277, 1, 2),
  (281, 827, 2), (283, 709, 2), (293, 1, 2), (307, 2833, 2), (311, 1, 2), (313, 1889, 2),
  (317, 1, 2), (331, 1, 2), (337, 33749, 2), (347, 1, 2), (349, 1, 2), (353, 827, 2),
  (359, 1, 0), (367, 1, 2), (373, 1, 2), (379, 827, 2), (383, 1, 2), (389, 1, 2), (397, 827, 0),
  (401, 1, 2), (409, 827, 2), (419, 1, 2), (421, 1, 2), (431, 1, 2), (433, 1, 2), (439, 1, 2),
  (443, 2243, 2), (449, 1, 2), (457, 1, 2), (461, 1, 0), (463, 1, 2), (467, 1, 2),
  (479, 4705923833927, 2), (487, 1, 2), (491, 1, 2), (499, 1, 2), (503, 1, 2), (509, 1, 2),
  (521, 1, 2), (523, 1181, 2), (541, 1, 2), (547, 14869, 2), (557, 1, 2), (563, 1, 2),
  (569, 1, 2), (571, 1, 2), (577, 1063, 2), (587, 1, 2), (593, 1063, 2), (599, 1, 2)]

/-- The walk accepts `rows59`. -/
theorem walk_59 : walk 59 1 1 rows59 = true := by decide +kernel

/-- `rows59` covers every odd prime up to `600`. -/
theorem cover_59 : coverOK 600 rows59 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `59`. -/
theorem capE_59 :
    capOKT 600 6 3 rows59 [59] (((2 * 59 + 1 : ℕ) : ℚ) / ((2 * 59 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_59 : capOKT 600 (6 - 1) 3 rows59 [3, 59] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `59` and not `59`. -/
theorem capG_59 : capOKT 600 (6 - 1) 3 rows59 [59] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `59` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_59
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 59 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 4) (tE := 3) (DF := 4) (tF := 3) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_59 PrivParts.cover_59 PrivParts.capE_59 PrivParts.capF_59
    PrivParts.capG_59

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_59
