import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 281: at least eight prime factors of the Euler index when `281` is not the
special prime, at least nine when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `281` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors when `q ≠ 281`, at least nine when `q = 281`, hence at least eight in both cases.

The certificate `rows281` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 281, p ^ i` and a witness (24 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `281`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 281`; `q = 5`; `q = 281`, where the odd prime factors of `281 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `281`: odd primes `p ≤ 600`, shared part, witness. -/
def rows281 : List (ℕ × ℕ × ℕ) := [
  (3, 1898999, 2), (5, 1, 2), (7, 4746653, 2), (11, 19301329, 2), (13, 563, 2), (17, 563, 2),
  (19, 563, 2), (23, 2848217, 2), (29, 113740933, 2), (31, 1, 2), (37, 5059, 2), (41, 1, 2),
  (43, 1, 2), (47, 563, 2), (53, 1, 2), (59, 2848217, 2), (61, 563, 2), (67, 19301329, 2),
  (71, 563, 2), (73, 14051, 2), (79, 1, 2), (83, 1, 2), (89, 1, 2), (97, 7307, 0), (101, 563, 0),
  (103, 563, 0), (107, 563, 0), (109, 1, 0), (113, 4746653, 0), (127, 563, 0), (131, 1, 0),
  (137, 563, 0), (139, 1, 0), (149, 1898999, 0), (151, 1, 0), (157, 1, 0), (163, 1, 0),
  (167, 1, 0), (173, 1, 0), (179, 563, 0), (181, 563, 0), (191, 563, 0), (193, 563, 0),
  (197, 563, 0), (199, 15737, 0), (211, 9607035941, 0), (223, 563, 0), (227, 15737, 0),
  (229, 1, 0), (233, 1, 0), (239, 1, 0), (241, 1898999, 0), (251, 563, 0), (257, 563, 0),
  (263, 1, 0), (269, 563, 0), (271, 563, 0), (277, 563, 0), (281, 1898999, 2), (283, 1, 0),
  (293, 3373, 0), (307, 1, 0), (311, 1, 0), (313, 1, 0), (317, 102670657, 0), (331, 1, 0),
  (337, 563, 0), (347, 1898999, 0), (349, 563, 0), (353, 1, 0), (359, 1, 0), (367, 1, 0),
  (373, 8431, 0), (379, 563, 0), (383, 563, 0), (389, 1, 0), (397, 1, 0), (401, 563, 0),
  (409, 563, 0), (419, 5059, 0), (421, 563, 0), (431, 1, 0), (433, 1, 0), (439, 563, 0),
  (443, 1, 0), (449, 563, 0), (457, 115636559, 0), (461, 563, 0), (463, 1, 0), (467, 563, 0),
  (479, 1, 0), (487, 1, 0), (491, 4113841, 0), (499, 1, 0), (503, 2848217, 0),
  (509, 18984923, 0), (521, 563, 0), (523, 5059, 0), (541, 563, 0), (547, 1, 0), (557, 563, 0),
  (563, 1, 0), (569, 1, 0), (571, 1, 0), (577, 1, 0), (587, 1, 0), (593, 563, 0),
  (599, 2848217, 0)]

/-- The walk accepts `rows281`. -/
theorem walk_281 : walk 281 1 1 rows281 = true := by decide +kernel

/-- `rows281` covers every odd prime up to `600`. -/
theorem cover_281 : coverOK 600 rows281 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `281`. -/
theorem capE_281 :
    capOKT 600 7 2 rows281 [281] (((2 * 281 + 1 : ℕ) : ℚ) / ((2 * 281 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_281 : capOKT 600 (7 - 1) 1 rows281 [3, 281] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `281` and not `281`. -/
theorem capG_281 : capOKT 600 (7 - 1) 1 rows281 [281] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `281`. -/
theorem capS_281 :
    capOKT 600 8 2 rows281 [3, 47] (((281 : ℕ) : ℚ) / (((281 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `281` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `281` is not the special prime, then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 281 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 281 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 10) (tE := 2) (DF := 23) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_281 PrivParts.cover_281 PrivParts.capE_281 PrivParts.capF_281
    PrivParts.capG_281

/-- If the prime `281` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least nine prime factors. Nothing is proved for an Euler index with
9 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 281 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 281 ∣ N.factorization p + 1) :
    9 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 8) (B := 600)
    (D := 10) (t := 2) (mand := [3, 47]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_281 PrivParts.cover_281 PrivParts.capS_281

/-- If the prime `281` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_281
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 281 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 281 = q
  · have := nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_eq h hq hN hqm hlq hdiv
    omega
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne
#print axioms OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_eq
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_281
