import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 107: the Euler index has at least seven prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `107` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors.

The certificate `rows107` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 107, p ^ i` and a witness (100 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `107`, and coprime to
all shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q
≡ 1 mod 107`; `q = 5`; otherwise; `q = 107` is impossible because `107` is `3` modulo `4`), with
the tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows
were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `107`: odd primes `p ≤ 600`, shared part, witness. -/
def rows107 : List (ℕ × ℕ × ℕ) := [
  (3, 50077, 2), (5, 6421, 2), (7, 1, 2), (11, 1, 2), (13, 2141, 2), (17, 1, 2), (19, 1, 0),
  (23, 1, 2), (29, 1, 2), (31, 1, 2), (37, 1, 2), (41, 1499, 2), (43, 857, 2), (47, 1, 2),
  (53, 1, 2), (59, 10487, 2), (61, 1, 0), (67, 1090022911, 2), (71, 1, 2), (73, 3853, 2),
  (79, 1, 2), (83, 1, 2), (89, 2141, 2), (97, 1, 2), (101, 1, 2), (103, 1, 2), (107, 1, 2),
  (109, 1, 2), (113, 50077, 0), (127, 6421, 2), (131, 643, 2), (137, 1, 2), (139, 1, 2),
  (149, 857, 2), (151, 1, 2), (157, 1, 0), (163, 643, 2), (167, 2063617837, 0), (173, 1, 2),
  (179, 1, 2), (181, 2477479, 2), (191, 1, 2), (193, 643, 2), (197, 1, 2), (199, 14767, 2),
  (211, 963857, 2), (223, 1, 2), (227, 1, 2), (229, 1, 2), (233, 1, 2), (239, 14767, 2),
  (241, 643, 2), (251, 1, 2), (257, 643, 2), (263, 2141, 2), (269, 2141, 2), (271, 1, 2),
  (277, 1, 2), (281, 643, 2), (283, 59921, 2), (293, 1, 2), (307, 1, 2), (311, 3853, 2),
  (313, 1, 2), (317, 551051, 2), (331, 1, 2), (337, 1, 2), (347, 1, 0), (349, 1, 0), (353, 1, 2),
  (359, 20627503657, 2), (367, 1, 2), (373, 643, 0), (379, 1, 2), (383, 1, 2), (389, 2141, 2),
  (397, 1, 2), (401, 1, 2), (409, 9203, 2), (419, 1, 2), (421, 1, 2), (431, 1, 2),
  (433, 1499, 2), (439, 1, 2), (443, 551051, 2), (449, 1, 2), (457, 1, 2), (461, 1, 2),
  (463, 29461964863, 2), (467, 1499, 2), (479, 1, 2), (487, 18191, 2), (491, 1, 2),
  (499, 1499, 2), (503, 1, 2), (509, 1, 2), (521, 1, 2), (523, 643, 2), (541, 1, 2), (547, 1, 2),
  (557, 10487, 2), (563, 643, 2), (569, 1, 2), (571, 5917529, 2), (577, 1, 2), (587, 1, 2),
  (593, 643, 2), (599, 1, 2)]

/-- The walk accepts `rows107`. -/
theorem walk_107 : walk 107 1 1 rows107 = true := by decide +kernel

/-- `rows107` covers every odd prime up to `600`. -/
theorem cover_107 : coverOK 600 rows107 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `107`. -/
theorem capE_107 :
    capOKT 600 6 2 rows107 [107] (((2 * 107 + 1 : ℕ) : ℚ) / ((2 * 107 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_107 : capOKT 600 (6 - 1) 2 rows107 [3, 107] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `107` and not `107`. -/
theorem capG_107 : capOKT 600 (6 - 1) 2 rows107 [107] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `107` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_107
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 107 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 7) (tE := 2) (DF := 7) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_107 PrivParts.cover_107 PrivParts.capE_107 PrivParts.capF_107
    PrivParts.capG_107

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_107
