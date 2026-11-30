import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 317: at least seven prime factors of the Euler index when `317` is not the
special prime, at least eight when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `317` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 317`, at least eight when `q = 317`, hence at least seven in both cases.

The certificate `rows317` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 317, p ^ i` and a witness (21 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `317`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 317`; `q = 5`; `q = 317`, where the odd prime factors of `317 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `317`: odd primes `p ≤ 600`, shared part, witness. -/
def rows317 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 34871, 2), (7, 1, 2), (11, 1, 2), (13, 32969, 2), (17, 1, 2), (19, 1, 2),
  (23, 1, 2), (29, 1, 2), (31, 1, 2), (37, 1, 2), (41, 32969, 2), (43, 1, 2), (47, 1, 2),
  (53, 1, 2), (59, 1, 2), (61, 1, 2), (67, 1, 2), (71, 1, 2), (73, 1, 2), (79, 1, 0), (83, 1, 0),
  (89, 1, 0), (97, 1, 0), (101, 1, 0), (103, 1, 0), (107, 1, 0), (109, 1, 0), (113, 1, 0),
  (127, 1, 0), (131, 2243159839, 0), (137, 1, 0), (139, 1, 0), (149, 1, 0), (151, 1, 0),
  (157, 1, 0), (163, 1, 0), (167, 1, 0), (173, 1, 0), (179, 1, 0), (181, 1, 0), (191, 1, 0),
  (193, 1, 0), (197, 1, 0), (199, 1, 0), (211, 1, 0), (223, 15217, 0), (227, 1, 0), (229, 1, 0),
  (233, 1, 0), (239, 1, 0), (241, 1, 0), (251, 1, 0), (257, 1, 0), (263, 1, 0), (269, 9511, 0),
  (271, 1, 0), (277, 1, 0), (281, 1, 0), (283, 1, 0), (293, 1, 0), (307, 8243, 0),
  (311, 32969, 0), (313, 1, 0), (317, 1, 2), (331, 1, 0), (337, 1, 0), (347, 15217, 0),
  (349, 34871, 0), (353, 1, 0), (359, 1, 0), (367, 1, 0), (373, 1, 0), (379, 1, 0), (383, 1, 0),
  (389, 1, 0), (397, 1, 0), (401, 1, 0), (409, 1, 0), (419, 1, 0), (421, 1, 0), (431, 1, 0),
  (433, 1, 0), (439, 1, 0), (443, 15217, 0), (449, 1, 0), (457, 1, 0), (461, 1, 0),
  (463, 8243, 0), (467, 9511, 0), (479, 1, 0), (487, 3588914233, 0), (491, 1, 0), (499, 1, 0),
  (503, 1, 0), (509, 1, 0), (521, 1, 0), (523, 1, 0), (541, 1, 0), (547, 1, 0), (557, 34871, 0),
  (563, 1, 0), (569, 1, 0), (571, 8243, 0), (577, 1, 0), (587, 1, 0), (593, 15217, 0),
  (599, 1, 0)]

/-- The walk accepts `rows317`. -/
theorem walk_317 : walk 317 1 1 rows317 = true := by decide +kernel

/-- `rows317` covers every odd prime up to `600`. -/
theorem cover_317 : coverOK 600 rows317 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `317`. -/
theorem capE_317 :
    capOKT 600 6 1 rows317 [317] (((2 * 317 + 1 : ℕ) : ℚ) / ((2 * 317 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_317 : capOKT 600 (6 - 1) 1 rows317 [3, 317] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `317` and not `317`. -/
theorem capG_317 : capOKT 600 (6 - 1) 1 rows317 [317] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `317`. -/
theorem capS_317 :
    capOKT 600 7 2 rows317 [3, 53] (((317 : ℕ) : ℚ) / (((317 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `317` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `317` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_317_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 317 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 317 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 24) (tE := 1) (DF := 24) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_317 PrivParts.cover_317 PrivParts.capE_317 PrivParts.capF_317
    PrivParts.capG_317

/-- If the prime `317` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_317_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 317 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 317 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 7) (B := 600)
    (D := 11) (t := 2) (mand := [3, 53]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_317 PrivParts.cover_317 PrivParts.capS_317

/-- If the prime `317` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_317
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 317 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 317 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_317_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_317_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_317_of_ne
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_317_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_317
