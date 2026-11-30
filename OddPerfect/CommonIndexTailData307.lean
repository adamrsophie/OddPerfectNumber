import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 307: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `307` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors.

The certificate `rows307` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 307, p ^ i` and a witness (21 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `307`, and coprime to
all shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q
≡ 1 mod 307`; `q = 5`; otherwise; `q = 307` is impossible because `307` is `3` modulo `4`), with
the tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows
were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `307`: odd primes `p ≤ 600`, shared part, witness. -/
def rows307 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 1, 2), (7, 8597, 2), (11, 1, 2), (13, 1, 2), (17, 1, 2), (19, 7369, 2),
  (23, 1, 2), (29, 1, 2), (31, 1229, 2), (37, 1, 2), (41, 1, 2), (43, 1, 2), (47, 1229, 2),
  (53, 10565713, 2), (59, 7369, 2), (61, 21884803, 2), (67, 1229, 2), (71, 23333, 2), (73, 1, 2),
  (79, 1229, 0), (83, 1, 0), (89, 10565713, 0), (97, 7369, 0), (101, 1229, 0), (103, 14737, 0),
  (107, 1, 0), (109, 1, 0), (113, 8597, 0), (127, 1, 0), (131, 1, 0), (137, 1229, 0),
  (139, 28676257, 0), (149, 26412439, 0), (151, 1229, 0), (157, 1, 0), (163, 122247401, 0),
  (167, 1, 0), (173, 1, 0), (179, 58105891, 0), (181, 1, 0), (191, 1, 0), (193, 1, 0),
  (197, 1, 0), (199, 116047, 0), (211, 1, 0), (223, 1, 0), (227, 1, 0), (229, 1, 0), (233, 1, 0),
  (239, 1229, 0), (241, 5527, 0), (251, 8597, 0), (257, 1, 0), (263, 1, 0), (269, 1, 0),
  (271, 1, 0), (277, 1, 0), (281, 1, 0), (283, 1, 0), (293, 1, 0), (307, 1229, 2),
  (311, 8597, 0), (313, 5527, 0), (317, 1229, 0), (331, 5527, 0), (337, 1, 0), (347, 1, 0),
  (349, 1, 0), (353, 1, 0), (359, 1, 0), (367, 2707724651, 0), (373, 28859, 0), (379, 17807, 0),
  (383, 1, 0), (389, 1229, 0), (397, 1, 0), (401, 3200677995769, 0), (409, 1229, 0), (419, 1, 0),
  (421, 1, 0), (431, 1, 0), (433, 1, 0), (439, 34654895257019, 0), (443, 1, 0),
  (449, 26412439, 0), (457, 732987061, 0), (461, 1, 0), (463, 1229, 0), (467, 1, 0),
  (479, 1229, 0), (487, 1, 0), (491, 1, 0), (499, 1, 0), (503, 6792683, 0), (509, 200593801, 0),
  (521, 1, 0), (523, 1229, 0), (541, 1229, 0), (547, 1229, 0), (557, 522687657007, 0),
  (563, 29473, 0), (569, 1, 0), (571, 1, 0), (577, 1229, 0), (587, 1229, 0), (593, 1, 0),
  (599, 1, 0)]

/-- The walk accepts `rows307`. -/
theorem walk_307 : walk 307 1 1 rows307 = true := by decide +kernel

/-- `rows307` covers every odd prime up to `600`. -/
theorem cover_307 : coverOK 600 rows307 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `307`. -/
theorem capE_307 :
    capOKT 600 7 2 rows307 [307] (((2 * 307 + 1 : ℕ) : ℚ) / ((2 * 307 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_307 : capOKT 600 (7 - 1) 1 rows307 [3, 307] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `307` and not `307`. -/
theorem capG_307 : capOKT 600 (7 - 1) 1 rows307 [307] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `307` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_307
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 307 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 11) (tE := 2) (DF := 24) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_307 PrivParts.cover_307 PrivParts.capE_307 PrivParts.capF_307
    PrivParts.capG_307

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_307
