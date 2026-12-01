import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 211: the Euler index has at least six prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `211` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least six prime
factors.

The certificate `rows211` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 211, p ^ i` and a witness (34 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `211`, and coprime to
all shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q
≡ 1 mod 211`; `q = 5`; otherwise; `q = 211` is impossible because `211` is `3` modulo `4`), with
the tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows
were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 6 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `211`: odd primes `p ≤ 600`, shared part, witness. -/
def rows211 : List (ℕ × ℕ × ℕ) := [
  (3, 2111, 2), (5, 1, 2), (7, 1, 0), (11, 1, 2), (13, 1, 2), (17, 1, 2), (19, 1, 2),
  (23, 4643, 2), (29, 2111, 2), (31, 9801373, 2), (37, 1, 2), (41, 1, 2), (43, 1, 2), (47, 1, 2),
  (53, 1, 2), (59, 1, 2), (61, 1, 2), (67, 12239, 2), (71, 1, 2), (73, 1, 2), (79, 9801373, 2),
  (83, 1, 2), (89, 1, 2), (97, 1, 2), (101, 1, 2), (103, 1, 2), (107, 2111, 2), (109, 1, 2),
  (113, 1, 2), (127, 1, 2), (131, 8863, 2), (137, 1, 2), (139, 268861462763, 2), (149, 10973, 2),
  (151, 1, 2), (157, 8863, 0), (163, 1, 0), (167, 4643, 0), (173, 1, 0), (179, 1, 0),
  (181, 1, 0), (191, 1, 0), (193, 22367, 0), (197, 14771, 0), (199, 1, 0), (211, 1, 0),
  (223, 32072423, 0), (227, 2111, 0), (229, 8863, 0), (233, 22367, 0), (239, 1, 0), (241, 1, 0),
  (251, 1, 0), (257, 1, 0), (263, 1, 0), (269, 1, 0), (271, 2111, 0), (277, 1, 0), (281, 1, 0),
  (283, 1, 0), (293, 14771, 0), (307, 1, 0), (311, 1, 0), (313, 1, 0), (317, 1, 0), (331, 1, 0),
  (337, 4643, 0), (347, 1, 0), (349, 1, 0), (353, 1, 0), (359, 1, 0), (367, 1, 0), (373, 1, 0),
  (379, 1, 0), (383, 1, 0), (389, 1, 0), (397, 1, 0), (401, 4643, 0), (409, 1, 0), (419, 1, 0),
  (421, 1, 0), (431, 1, 0), (433, 1, 0), (439, 1, 0), (443, 27431, 0), (449, 1, 0),
  (457, 15193, 0), (461, 1, 0), (463, 1, 0), (467, 1, 0), (479, 1, 0), (487, 1, 0),
  (491, 12239, 0), (499, 1, 0), (503, 1, 0), (509, 27431, 0), (521, 1, 0), (523, 1, 0),
  (541, 1, 0), (547, 1, 0), (557, 1, 0), (563, 50947639, 0), (569, 2111, 0), (571, 2111, 0),
  (577, 1, 0), (587, 1, 0), (593, 1, 0), (599, 1, 0)]

/-- The walk accepts `rows211`. -/
theorem walk_211 : walk 211 1 1 rows211 = true := by decide +kernel

/-- `rows211` covers every odd prime up to `600`. -/
theorem cover_211 : coverOK 600 rows211 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `211`. -/
theorem capE_211 :
    capOKT 600 5 1 rows211 [211] (((2 * 211 + 1 : ℕ) : ℚ) / ((2 * 211 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_211 : capOKT 600 (5 - 1) 1 rows211 [3, 211] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `211` and not `211`. -/
theorem capG_211 : capOKT 600 (5 - 1) 1 rows211 [211] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `211` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least six prime factors. Nothing is proved for an Euler index with 6 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_211
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 211 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 5) (B := 600)
    (DE := 20) (tE := 1) (DF := 20) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_211 PrivParts.cover_211 PrivParts.capE_211 PrivParts.capF_211
    PrivParts.capG_211

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_211
