import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 293: at least seven prime factors of the Euler index when `293` is not the
special prime, at least six when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `293` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 293`, at least six when `q = 293`, hence at least six in both cases.

The certificate `rows293` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 293, p ^ i` and a witness (22 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `293`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 293`; `q = 5`; `q = 293`, where the odd prime factors of `293 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 6 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `293`: odd primes `p ≤ 600`, shared part, witness. -/
def rows293 : List (ℕ × ℕ × ℕ) := [
  (3, 587, 2), (5, 1759, 2), (7, 9288101, 0), (11, 1, 2), (13, 1, 2), (17, 587, 2), (19, 1, 2),
  (23, 1, 2), (29, 587, 2), (31, 1032533, 2), (37, 1, 2), (41, 1759, 2), (43, 587, 2),
  (47, 587, 2), (53, 51253236310467263, 2), (59, 587, 2), (61, 1, 2), (67, 587, 2), (71, 1, 2),
  (73, 587, 2), (79, 587, 2), (83, 587, 2), (89, 1032533, 0), (97, 1, 0), (101, 587, 0),
  (103, 45344681, 0), (107, 1, 0), (109, 7838780349151, 0), (113, 21283744186021, 0),
  (127, 1759, 0), (131, 1759, 0), (137, 1032533, 0), (139, 156636629, 0), (149, 587, 0),
  (151, 31302949, 0), (157, 1, 0), (163, 587, 0), (167, 3440407, 0), (173, 10309499, 0),
  (179, 587, 0), (181, 587, 0), (191, 7568191, 0), (193, 587, 0), (197, 587, 0), (199, 587, 0),
  (211, 587, 0), (223, 1032533, 0), (227, 1759, 0), (229, 587, 0), (233, 587, 0), (239, 1, 0),
  (241, 1, 0), (251, 1, 0), (257, 168551767, 0), (263, 1, 0), (269, 587, 0), (271, 1, 0),
  (277, 399067, 0), (281, 3440407, 0), (283, 587, 0), (293, 587, 2), (307, 117787, 0),
  (311, 3631418561, 0), (313, 587, 0), (317, 44537, 0), (331, 1, 0), (337, 15823, 0),
  (347, 1032533, 0), (349, 1032533, 0), (353, 1, 0), (359, 587, 0), (367, 1, 0),
  (373, 117787, 0), (379, 587, 0), (383, 1, 0), (389, 1, 0), (397, 587, 0), (401, 587, 0),
  (409, 2064479, 0), (419, 1032533, 0), (421, 587, 0), (431, 22388413039, 0),
  (433, 1403518639, 0), (439, 587, 0), (443, 1759, 0), (449, 1, 0), (457, 587, 0),
  (461, 2064479, 0), (463, 1, 0), (467, 1759, 0), (479, 1, 0), (487, 1759, 0), (491, 587, 0),
  (499, 1, 0), (503, 1, 0), (509, 1, 0), (521, 6186403, 0), (523, 1, 0), (541, 53327, 0),
  (547, 1, 0), (557, 1, 0), (563, 587, 0), (569, 12727921, 0), (571, 22678787, 0), (577, 1, 0),
  (587, 3517, 0), (593, 1, 0), (599, 587, 0)]

/-- The walk accepts `rows293`. -/
theorem walk_293 : walk 293 1 1 rows293 = true := by decide +kernel

/-- `rows293` covers every odd prime up to `600`. -/
theorem cover_293 : coverOK 600 rows293 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `293`. -/
theorem capE_293 :
    capOKT 600 6 1 rows293 [293] (((2 * 293 + 1 : ℕ) : ℚ) / ((2 * 293 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_293 : capOKT 600 (6 - 1) 1 rows293 [3, 293] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `293` and not `293`. -/
theorem capG_293 : capOKT 600 (6 - 1) 1 rows293 [293] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `293`. -/
theorem capS_293 :
    capOKT 600 5 1 rows293 [3, 7] (((293 : ℕ) : ℚ) / (((293 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `293` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `293` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 293 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 293 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 23) (tE := 1) (DF := 23) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_293 PrivParts.cover_293 PrivParts.capE_293 PrivParts.capF_293
    PrivParts.capG_293

/-- If the prime `293` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least six prime factors. Nothing is proved for an Euler index with
6 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 293 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 293 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 5) (B := 600)
    (D := 23) (t := 1) (mand := [3, 7]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_293 PrivParts.cover_293 PrivParts.capS_293

/-- If the prime `293` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least six prime factors. Nothing is proved for an Euler index with 6 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_293
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 293 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 293 = q
  · have := six_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_293
