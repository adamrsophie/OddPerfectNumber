import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 331: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `331` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors.

The certificate `rows331` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 331, p ^ i` and a witness (21 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `331`, and coprime to
all shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q
≡ 1 mod 331`; `q = 5`; otherwise; `q = 331` is impossible because `331` is `3` modulo `4`), with
the tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows
were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `331`: odd primes `p ≤ 600`, shared part, witness. -/
def rows331 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 1, 2), (7, 7283, 2), (11, 1, 2), (13, 7283, 2), (17, 1, 2), (19, 1, 2),
  (23, 1, 2), (29, 9931, 2), (31, 1, 2), (37, 13903, 2), (41, 9931, 2), (43, 1, 2),
  (47, 1987, 2), (53, 13903, 2), (59, 273521189, 2), (61, 1, 2), (67, 5297, 2), (71, 1, 2),
  (73, 1, 0), (79, 1, 0), (83, 1, 2), (89, 1, 0), (97, 1, 0), (101, 5297, 0), (103, 13903, 0),
  (107, 1947652327, 0), (109, 1, 0), (113, 1, 0), (127, 1, 0), (131, 14471321, 0),
  (137, 1987, 0), (139, 1, 0), (149, 1, 0), (151, 1987, 0), (157, 1, 0), (163, 1, 0),
  (167, 1, 0), (173, 1987, 0), (179, 1, 0), (181, 1987, 0), (191, 1, 0), (193, 1, 0),
  (197, 1, 0), (199, 1, 0), (211, 1987, 0), (223, 1, 0), (227, 5297, 0), (229, 1, 0),
  (233, 10525139, 0), (239, 19861, 0), (241, 5297, 0), (251, 1987, 0), (257, 1, 0),
  (263, 1987, 0), (269, 1, 0), (271, 1, 0), (277, 1987, 0), (281, 1, 0), (283, 29129, 0),
  (293, 1, 0), (307, 1, 0), (311, 1, 0), (313, 19861, 0), (317, 9931, 0), (331, 29129, 2),
  (337, 1, 0), (347, 7283, 0), (349, 1, 0), (353, 1, 0), (359, 1, 0), (367, 1, 0),
  (373, 7283, 0), (379, 101255549, 0), (383, 1, 0), (389, 1, 0), (397, 1, 0), (401, 1, 0),
  (409, 1, 0), (419, 14471321, 0), (421, 1, 0), (431, 1, 0), (433, 7283, 0), (439, 1987, 0),
  (443, 1, 0), (449, 51637, 0), (457, 1, 0), (461, 1, 0), (463, 1, 0), (467, 1, 0), (479, 1, 0),
  (487, 1, 0), (491, 1987, 0), (499, 10525139, 0), (503, 66863, 0), (509, 5297, 0),
  (521, 1987, 0), (523, 1987, 0), (541, 1, 0), (547, 1, 0), (557, 1987, 0), (563, 1, 0),
  (569, 1987, 0), (571, 1, 0), (577, 1, 0), (587, 1987, 0), (593, 29129, 0), (599, 1, 0)]

/-- The walk accepts `rows331`. -/
theorem walk_331 : walk 331 1 1 rows331 = true := by decide +kernel

/-- `rows331` covers every odd prime up to `600`. -/
theorem cover_331 : coverOK 600 rows331 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `331`. -/
theorem capE_331 :
    capOKT 600 7 2 rows331 [331] (((2 * 331 + 1 : ℕ) : ℚ) / ((2 * 331 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_331 : capOKT 600 (7 - 1) 1 rows331 [3, 331] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `331` and not `331`. -/
theorem capG_331 : capOKT 600 (7 - 1) 1 rows331 [331] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `331` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_331
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 331 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 11) (tE := 2) (DF := 25) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_331 PrivParts.cover_331 PrivParts.capE_331 PrivParts.capF_331
    PrivParts.capG_331

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_331
