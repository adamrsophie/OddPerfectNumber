import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 233: at least eight prime factors of the Euler index when `233` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `233` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors when `q ≠ 233`, at least seven when `q = 233`, hence at least seven in both cases.

The certificate `rows233` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 233, p ^ i` and a witness (31 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `233`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 233`; `q = 5`; `q = 233`, where the odd prime factors of `233 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `233`: odd primes `p ≤ 600`, shared part, witness. -/
def rows233 : List (ℕ × ℕ × ℕ) := [
  (3, 467, 2), (5, 1, 2), (7, 467, 2), (11, 3913003, 2), (13, 467, 2), (17, 467, 2), (19, 1, 2),
  (23, 467, 2), (29, 1, 2), (31, 62566093, 2), (37, 1, 2), (41, 467, 2), (43, 467, 2),
  (47, 467, 2), (53, 467, 2), (59, 653333, 2), (61, 1, 2), (67, 8389, 2), (71, 467, 2),
  (73, 1, 2), (79, 1, 2), (83, 653333, 2), (89, 467, 2), (97, 467, 2), (101, 19553827, 2),
  (103, 1, 2), (107, 1, 2), (109, 5876261, 0), (113, 4788151, 2), (127, 26115107, 2),
  (131, 10253, 2), (137, 4788151, 0), (139, 5876261, 0), (149, 26115107, 0), (151, 467, 0),
  (157, 10446323, 0), (163, 1306199, 0), (167, 1, 0), (173, 3917663, 0), (179, 467, 0),
  (181, 1, 0), (191, 1, 0), (193, 467, 0), (197, 1, 0), (199, 467, 0), (211, 1399, 0),
  (223, 210607608163, 0), (227, 29597059, 0), (229, 467, 0), (233, 1827372401, 2), (239, 467, 0),
  (241, 26115107, 0), (251, 467, 0), (257, 2797, 0), (263, 1399, 0), (269, 1, 0), (271, 1, 0),
  (277, 467, 0), (281, 1, 0), (283, 3482419, 0), (293, 1, 0), (307, 6991, 0), (311, 1399, 0),
  (313, 63377, 0), (317, 467, 0), (331, 1306199, 0), (337, 1, 0), (347, 12583, 0),
  (349, 653333, 0), (353, 1, 0), (359, 1, 0), (367, 13049, 0), (373, 467, 0), (379, 1, 0),
  (383, 1399, 0), (389, 467, 0), (397, 1, 0), (401, 1, 0), (409, 1, 0), (419, 1, 0),
  (421, 467, 0), (431, 1, 0), (433, 467, 0), (439, 1, 0), (443, 4788151, 0), (449, 75297679, 0),
  (457, 6991, 0), (461, 653333, 0), (463, 1, 0), (467, 1, 0), (479, 3264797, 0), (487, 1, 0),
  (491, 1, 0), (499, 1, 0), (503, 467, 0), (509, 1, 0), (521, 1, 0), (523, 7457, 0),
  (541, 467, 0), (547, 2797, 0), (557, 4871904181, 0), (563, 1, 0), (569, 1, 0), (571, 2797, 0),
  (577, 1, 0), (587, 467, 0), (593, 1, 0), (599, 13049, 0)]

/-- The walk accepts `rows233`. -/
theorem walk_233 : walk 233 1 1 rows233 = true := by decide +kernel

/-- `rows233` covers every odd prime up to `600`. -/
theorem cover_233 : coverOK 600 rows233 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `233`. -/
theorem capE_233 :
    capOKT 600 7 2 rows233 [233] (((2 * 233 + 1 : ℕ) : ℚ) / ((2 * 233 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_233 : capOKT 600 (7 - 1) 2 rows233 [3, 233] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `233` and not `233`. -/
theorem capG_233 : capOKT 600 (7 - 1) 2 rows233 [233] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `233`. -/
theorem capS_233 :
    capOKT 600 6 2 rows233 [3, 13] (((233 : ℕ) : ℚ) / (((233 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `233` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `233` is not the special prime, then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 233 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 233 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 10) (tE := 2) (DF := 10) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_233 PrivParts.cover_233 PrivParts.capE_233 PrivParts.capF_233
    PrivParts.capG_233

/-- If the prime `233` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 233 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 233 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 10) (t := 2) (mand := [3, 13]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_233 PrivParts.cover_233 PrivParts.capS_233

/-- If the prime `233` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_233
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 233 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 233 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq h hq hN hqm hlq hdiv
    omega
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_233
