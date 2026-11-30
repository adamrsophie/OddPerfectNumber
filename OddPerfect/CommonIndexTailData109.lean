import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 109: at least eight prime factors of the Euler index when `109` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `109` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors when `q ≠ 109`, at least seven when `q = 109`, hence at least seven in both cases.

The certificate `rows109` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 109, p ^ i` and a witness (92 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `109`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 109`; `q = 5`; `q = 109`, where the odd prime factors of `109 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `109`: odd primes `p ≤ 600`, shared part, witness. -/
def rows109 : List (ℕ × ℕ × ℕ) := [
  (3, 1091, 2), (5, 1091, 2), (7, 1, 2), (11, 1, 2), (13, 2855147, 2), (17, 2399, 2), (19, 1, 2),
  (23, 1, 2), (29, 1, 2), (31, 1, 2), (37, 1, 2), (41, 1, 2), (43, 1, 2), (47, 1091, 2),
  (53, 1, 2), (59, 1, 2), (61, 1, 2), (67, 1, 2), (71, 1, 2), (73, 1, 2), (79, 1, 0), (83, 1, 2),
  (89, 1, 0), (97, 1091, 2), (101, 1, 2), (103, 1, 2), (107, 1, 2), (109, 2617, 2), (113, 1, 0),
  (127, 1, 2), (131, 6977, 2), (137, 1, 2), (139, 1, 2), (149, 1, 2), (151, 1, 2), (157, 1, 2),
  (163, 1, 2), (167, 91997, 2), (173, 5669, 2), (179, 6323, 2), (181, 1, 2), (191, 2617, 2),
  (193, 1, 0), (197, 1, 0), (199, 1091, 2), (211, 71069, 2), (223, 1, 0), (227, 1091, 2),
  (229, 1, 2), (233, 1, 2), (239, 1, 0), (241, 1, 2), (251, 1, 2), (257, 1, 2), (263, 1, 2),
  (269, 1, 2), (271, 91997, 2), (277, 1, 0), (281, 1, 2), (283, 1, 0), (293, 1, 2), (307, 1, 2),
  (311, 1, 2), (313, 1, 0), (317, 1, 2), (331, 1, 2), (337, 6977, 2), (347, 1, 2), (349, 1, 2),
  (353, 1091, 2), (359, 1, 0), (367, 1, 2), (373, 1091, 0), (379, 1, 0), (383, 1, 2),
  (389, 1, 2), (397, 1, 2), (401, 5669, 2), (409, 1, 2), (419, 1, 2), (421, 1, 0), (431, 1, 2),
  (433, 1, 2), (439, 28541651, 2), (443, 1, 0), (449, 1, 2), (457, 1, 2), (461, 5669, 2),
  (463, 1, 2), (467, 1, 2), (479, 5669, 2), (487, 6323, 2), (491, 1, 2), (499, 1, 2),
  (503, 1, 2), (509, 1, 2), (521, 1091, 2), (523, 402890161, 2), (541, 1, 2), (547, 62760239, 2),
  (557, 1, 2), (563, 1, 2), (569, 1, 2), (571, 1, 2), (577, 1, 0), (587, 1, 2), (593, 1, 2),
  (599, 2617, 2)]

/-- The walk accepts `rows109`. -/
theorem walk_109 : walk 109 1 1 rows109 = true := by decide +kernel

/-- `rows109` covers every odd prime up to `600`. -/
theorem cover_109 : coverOK 600 rows109 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `109`. -/
theorem capE_109 :
    capOKT 600 7 2 rows109 [109] (((2 * 109 + 1 : ℕ) : ℚ) / ((2 * 109 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_109 : capOKT 600 (7 - 1) 2 rows109 [3, 109] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `109` and not `109`. -/
theorem capG_109 : capOKT 600 (7 - 1) 2 rows109 [109] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `109`. -/
theorem capS_109 :
    capOKT 600 6 2 rows109 [5, 11] (((109 : ℕ) : ℚ) / (((109 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `109` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `109` is not the special prime, then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_109_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 109 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 109 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 7) (tE := 2) (DF := 7) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_109 PrivParts.cover_109 PrivParts.capE_109 PrivParts.capF_109
    PrivParts.capG_109

/-- If the prime `109` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_109_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 109 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 109 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 7) (t := 2) (mand := [5, 11]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_109 PrivParts.cover_109 PrivParts.capS_109

/-- If the prime `109` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_109
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 109 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 109 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_109_of_eq h hq hN hqm hlq hdiv
    omega
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_109_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_109_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_109_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_109
