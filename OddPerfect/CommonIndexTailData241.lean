import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 241: at least eight prime factors of the Euler index when `241` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `241` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors when `q ≠ 241`, at least seven when `q = 241`, hence at least seven in both cases.

The certificate `rows241` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 241, p ^ i` and a witness (29 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `241`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 241`; `q = 5`; `q = 241`, where the odd prime factors of `241 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `241`: odd primes `p ≤ 600`, shared part, witness. -/
def rows241 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 79531, 2), (7, 1447, 2), (11, 1, 2), (13, 1447, 2), (17, 1, 2), (19, 1447, 2),
  (23, 1447, 2), (29, 1, 2), (31, 4339, 2), (37, 6278533, 2), (41, 2411, 2), (43, 1, 2),
  (47, 28921, 2), (53, 1, 2), (59, 1, 2), (61, 1, 2), (67, 1, 2), (71, 1, 2), (73, 545859217, 2),
  (79, 1, 2), (83, 1, 2), (89, 1, 2), (97, 1, 2), (101, 1, 2), (103, 1, 2), (107, 1, 2),
  (109, 1, 2), (113, 1, 0), (127, 1, 0), (131, 16871, 0), (137, 182036941, 0), (139, 1, 0),
  (149, 1, 0), (151, 1, 0), (157, 28921, 0), (163, 1, 0), (167, 2411, 0), (173, 1, 0),
  (179, 1, 0), (181, 1447, 0), (191, 1, 0), (193, 2411, 0), (197, 1, 0), (199, 1, 0),
  (211, 1447, 0), (223, 1, 0), (227, 1, 0), (229, 1, 0), (233, 1447, 0), (239, 3488717, 0),
  (241, 1447, 2), (251, 1, 0), (257, 1447, 0), (263, 1, 0), (269, 1, 0), (271, 2411, 0),
  (277, 1, 0), (281, 1, 0), (283, 2411, 0), (293, 1, 0), (307, 1, 0), (311, 1, 0), (313, 1, 0),
  (317, 6278533, 0), (331, 1, 0), (337, 16871, 0), (347, 1225727, 0), (349, 1, 0), (353, 1, 0),
  (359, 1, 0), (367, 1, 0), (373, 1, 0), (379, 1, 0), (383, 1, 0), (389, 1, 0), (397, 1447, 0),
  (401, 1, 0), (409, 1, 0), (419, 1, 0), (421, 1, 0), (431, 1447, 0), (433, 1447, 0),
  (439, 2411, 0), (443, 1, 0), (449, 1447, 0), (457, 1447, 0), (461, 1, 0), (463, 5303, 0),
  (467, 2411, 0), (479, 5303, 0), (487, 1, 0), (491, 1, 0), (499, 2411, 0), (503, 16871, 0),
  (509, 97483294037, 0), (521, 28921, 0), (523, 1, 0), (541, 1, 0), (547, 1, 0), (557, 1, 0),
  (563, 2411, 0), (569, 1447, 0), (571, 1, 0), (577, 1, 0), (587, 4339, 0), (593, 2411, 0),
  (599, 1, 0)]

/-- The walk accepts `rows241`. -/
theorem walk_241 : walk 241 1 1 rows241 = true := by decide +kernel

/-- `rows241` covers every odd prime up to `600`. -/
theorem cover_241 : coverOK 600 rows241 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `241`. -/
theorem capE_241 :
    capOKT 600 7 2 rows241 [241] (((2 * 241 + 1 : ℕ) : ℚ) / ((2 * 241 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_241 : capOKT 600 (7 - 1) 2 rows241 [3, 241] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `241` and not `241`. -/
theorem capG_241 : capOKT 600 (7 - 1) 2 rows241 [241] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `241`. -/
theorem capS_241 :
    capOKT 600 6 2 rows241 [11] (((241 : ℕ) : ℚ) / (((241 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `241` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `241` is not the special prime, then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_241_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 241 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 241 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 10) (tE := 2) (DF := 10) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_241 PrivParts.cover_241 PrivParts.capE_241 PrivParts.capF_241
    PrivParts.capG_241

/-- If the prime `241` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_241_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 241 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 241 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 10) (t := 2) (mand := [11]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_241 PrivParts.cover_241 PrivParts.capS_241

/-- If the prime `241` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_241
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 241 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 241 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_241_of_eq h hq hN hqm hlq hdiv
    omega
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_241_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_241_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_241_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_241
