import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 311: the Euler index has at least eight prime factors

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `311` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors.

The certificate `rows311` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 311, p ^ i` and a witness (21 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `311`, and coprime to
all shared parts; the cap test bounds the abundancy in the three roles of the special prime (`q
≡ 1 mod 311`; `q = 5`; otherwise; `q = 311` is impossible because `311` is `3` modulo `4`), with
the tail above `600` bounded by shell capacity. All tests are evaluated by the kernel. The rows
were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `311`: odd primes `p ≤ 600`, shared part, witness. -/
def rows311 : List (ℕ × ℕ × ℕ) := [
  (3, 3733, 2), (5, 1, 2), (7, 397053079, 2), (11, 1, 2), (13, 1, 2), (17, 49139, 2), (19, 1, 2),
  (23, 1, 2), (29, 1, 2), (31, 1, 2), (37, 1, 2), (41, 1, 2), (43, 1, 2), (47, 1, 2), (53, 1, 2),
  (59, 1, 2), (61, 1, 2), (67, 1867, 2), (71, 1, 2), (73, 18661, 2), (79, 1, 0), (83, 1, 0),
  (89, 1867, 0), (97, 1867, 0), (101, 1, 0), (103, 106363, 0), (107, 1, 0), (109, 1, 0),
  (113, 394661489, 0), (127, 1, 0), (131, 1, 0), (137, 1, 0), (139, 1867, 0), (149, 33589, 0),
  (151, 1, 0), (157, 3733, 0), (163, 1, 0), (167, 171031963, 0), (173, 1867, 0), (179, 1, 0),
  (181, 1, 0), (191, 6221, 0), (193, 1867, 0), (197, 3733, 0), (199, 3733, 0), (211, 11197, 0),
  (223, 11197, 0), (227, 6969511, 0), (229, 1, 0), (233, 1, 0), (239, 1867, 0), (241, 13063, 0),
  (251, 1, 0), (257, 1, 0), (263, 1, 0), (269, 1867, 0), (271, 1, 0), (277, 1, 0),
  (281, 3733, 0), (283, 1, 0), (293, 1, 0), (307, 1, 0), (311, 1, 2), (313, 1, 0), (317, 1, 0),
  (331, 21149, 0), (337, 1, 0), (347, 21149, 0), (349, 1, 0), (353, 8087, 0), (359, 1, 0),
  (367, 1, 0), (373, 6221, 0), (379, 3733, 0), (383, 1, 0), (389, 1867, 0), (397, 1867, 0),
  (401, 1867, 0), (409, 11197, 0), (419, 33589, 0), (421, 49139, 0), (431, 13063, 0),
  (433, 1, 0), (439, 1, 0), (443, 1, 0), (449, 1, 0), (457, 1, 0), (461, 1867, 0), (463, 1, 0),
  (467, 8087, 0), (479, 20904799, 0), (487, 1, 0), (491, 43541, 0), (499, 1, 0),
  (503, 8646359632061, 0), (509, 1, 0), (521, 1, 0), (523, 1, 0), (541, 8087, 0), (547, 1, 0),
  (557, 33589, 0), (563, 1, 0), (569, 1, 0), (571, 1, 0), (577, 1867, 0), (587, 1, 0),
  (593, 1, 0), (599, 1, 0)]

/-- The walk accepts `rows311`. -/
theorem walk_311 : walk 311 1 1 rows311 = true := by decide +kernel

/-- `rows311` covers every odd prime up to `600`. -/
theorem cover_311 : coverOK 600 rows311 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `311`. -/
theorem capE_311 :
    capOKT 600 7 2 rows311 [311] (((2 * 311 + 1 : ℕ) : ℚ) / ((2 * 311 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_311 : capOKT 600 (7 - 1) 1 rows311 [3, 311] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `311` and not `311`. -/
theorem capG_311 : capOKT 600 (7 - 1) 1 rows311 [311] (13 / 12) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `311` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_311
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 311 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 11) (tE := 2) (DF := 24) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num))
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_311 PrivParts.cover_311 PrivParts.capE_311 PrivParts.capF_311
    PrivParts.capG_311

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_311
