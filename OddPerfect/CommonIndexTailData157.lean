import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 157: at least seven prime factors of the Euler index when `157` is not the
special prime, at least eight when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `157` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 157`, at least eight when `q = 157`, hence at least seven in both cases.

The certificate `rows157` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 157, p ^ i` and a witness (53 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `157`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 157`; `q = 5`; `q = 157`, where the odd prime factors of `157 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `157`: odd primes `p ≤ 600`, shared part, witness. -/
def rows157 : List (ℕ × ℕ × ℕ) := [
  (3, 9421, 2), (5, 32029, 2), (7, 24856241, 2), (11, 1, 2), (13, 1, 0), (17, 1, 2), (19, 1, 2),
  (23, 1571, 2), (29, 9421, 2), (31, 1, 2), (37, 1, 2), (41, 251284153, 2), (43, 1, 2),
  (47, 1, 2), (53, 1, 2), (59, 1, 0), (61, 1, 2), (67, 1, 2), (71, 1, 0), (73, 1, 2),
  (79, 1571, 2), (83, 1, 0), (89, 1, 2), (97, 1, 2), (101, 1571, 2), (103, 3769, 2),
  (107, 414201797, 2), (109, 15073, 2), (113, 1571, 2), (127, 1, 2), (131, 32029, 2),
  (137, 1, 2), (139, 19469, 2), (149, 32029, 2), (151, 4397, 2), (157, 1, 2), (163, 1, 2),
  (167, 1, 2), (173, 1571, 2), (179, 1, 0), (181, 1, 0), (191, 1, 2), (193, 1, 2),
  (197, 5653, 2), (199, 1, 2), (211, 1571, 2), (223, 14800391, 2), (227, 1, 0), (229, 1, 2),
  (233, 6907687, 2), (239, 1, 2), (241, 3769, 2), (251, 1, 2), (257, 1, 0), (263, 1, 2),
  (269, 6907687, 2), (271, 11933, 2), (277, 57149, 2), (281, 1, 2), (283, 63143203, 2),
  (293, 1, 2), (307, 5653, 0), (311, 1, 0), (313, 11933, 0), (317, 1, 0), (331, 1, 0),
  (337, 1, 0), (347, 1, 0), (349, 19469, 0), (353, 1571, 0), (359, 1, 0), (367, 1, 0),
  (373, 3769, 0), (379, 1, 0), (383, 1, 0), (389, 1, 0), (397, 1, 0), (401, 5653, 0),
  (409, 1, 0), (419, 1571, 0), (421, 1, 0), (431, 1, 0), (433, 14800391, 0), (439, 414201797, 0),
  (443, 1, 0), (449, 1, 0), (457, 1, 0), (461, 1, 0), (463, 1, 0), (467, 1, 0), (479, 40193, 0),
  (487, 1, 0), (491, 1, 0), (499, 1, 0), (503, 6907687, 0), (509, 1, 0), (521, 1, 0),
  (523, 1, 0), (541, 1, 0), (547, 1, 0), (557, 18746743, 0), (563, 15073, 0), (569, 1, 0),
  (571, 1, 0), (577, 1, 0), (587, 1, 0), (593, 1, 0), (599, 1, 0)]

/-- The walk accepts `rows157`. -/
theorem walk_157 : walk 157 1 1 rows157 = true := by decide +kernel

/-- `rows157` covers every odd prime up to `600`. -/
theorem cover_157 : coverOK 600 rows157 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `157`. -/
theorem capE_157 :
    capOKT 600 6 2 rows157 [157] (((2 * 157 + 1 : ℕ) : ℚ) / ((2 * 157 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_157 : capOKT 600 (6 - 1) 2 rows157 [3, 157] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `157` and not `157`. -/
theorem capG_157 : capOKT 600 (6 - 1) 2 rows157 [157] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `157`. -/
theorem capS_157 :
    capOKT 600 7 2 rows157 [79] (((157 : ℕ) : ℚ) / (((157 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `157` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `157` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_157_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 157 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 157 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 8) (tE := 2) (DF := 8) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_157 PrivParts.cover_157 PrivParts.capE_157 PrivParts.capF_157
    PrivParts.capG_157

/-- If the prime `157` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_157_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 157 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 157 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 7) (B := 600)
    (D := 8) (t := 2) (mand := [79]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_157 PrivParts.cover_157 PrivParts.capS_157

/-- If the prime `157` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_157
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 157 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 157 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_157_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_157_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_157_of_ne
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_157_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_157
