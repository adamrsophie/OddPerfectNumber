import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 197: at least eight prime factors of the Euler index when `197` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `197` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors when `q ≠ 197`, at least seven when `q = 197`, hence at least seven in both cases.

The certificate `rows197` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 197, p ^ i` and a witness (39 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `197`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 197`; `q = 5`; `q = 197`, where the odd prime factors of `197 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `197`: odd primes `p ≤ 600`, shared part, witness. -/
def rows197 : List (ℕ × ℕ × ℕ) := [
  (3, 9851, 2), (5, 1, 2), (7, 3547, 2), (11, 1, 2), (13, 1, 2), (17, 1, 2), (19, 1, 2),
  (23, 1, 2), (29, 1, 2), (31, 8669, 2), (37, 1, 2), (41, 1, 2), (43, 1, 2), (47, 1, 2),
  (53, 1, 2), (59, 11821, 2), (61, 22853, 2), (67, 1, 2), (71, 13397, 2), (73, 13397, 2),
  (79, 1, 2), (83, 9851, 2), (89, 1, 2), (97, 1, 2), (101, 1, 2), (103, 8669, 2), (107, 1, 2),
  (109, 1, 2), (113, 1, 2), (127, 1, 2), (131, 1, 2), (137, 1, 2), (139, 204940283, 2),
  (149, 15761, 2), (151, 1, 2), (157, 1, 2), (163, 1, 2), (167, 1, 2), (173, 1, 0), (179, 1, 0),
  (181, 1, 0), (191, 1, 0), (193, 204940283, 0), (197, 1, 2), (199, 1, 0), (211, 9851, 0),
  (223, 1, 0), (227, 1, 0), (229, 9851, 0), (233, 1, 0), (239, 1, 0), (241, 1, 0), (251, 1, 0),
  (257, 1, 0), (263, 1, 0), (269, 1, 0), (271, 1, 0), (277, 1, 0), (281, 1, 0), (283, 1, 0),
  (293, 1, 0), (307, 1, 0), (311, 1, 0), (313, 1, 0), (317, 3547, 0), (331, 1, 0), (337, 1, 0),
  (347, 1, 0), (349, 22853, 0), (353, 220309829, 0), (359, 1, 0), (367, 1, 0), (373, 1, 0),
  (379, 1, 0), (383, 1, 0), (389, 13397, 0), (397, 1, 0), (401, 1, 0), (409, 11821, 0),
  (419, 1, 0), (421, 1, 0), (431, 11821, 0), (433, 116138593, 0), (439, 1, 0), (443, 1, 0),
  (449, 1, 0), (457, 1, 0), (461, 13003, 0), (463, 1, 0), (467, 9851, 0), (479, 1, 0),
  (487, 1, 0), (491, 1, 0), (499, 8669, 0), (503, 1, 0), (509, 1, 0), (521, 16943, 0),
  (523, 1, 0), (541, 1, 0), (547, 1, 0), (557, 1, 0), (563, 1, 0), (569, 1, 0), (571, 1, 0),
  (577, 1, 0), (587, 1, 0), (593, 1, 0), (599, 1, 0)]

/-- The walk accepts `rows197`. -/
theorem walk_197 : walk 197 1 1 rows197 = true := by decide +kernel

/-- `rows197` covers every odd prime up to `600`. -/
theorem cover_197 : coverOK 600 rows197 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `197`. -/
theorem capE_197 :
    capOKT 600 7 2 rows197 [197] (((2 * 197 + 1 : ℕ) : ℚ) / ((2 * 197 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_197 : capOKT 600 (7 - 1) 2 rows197 [3, 197] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `197` and not `197`. -/
theorem capG_197 : capOKT 600 (7 - 1) 2 rows197 [197] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `197`. -/
theorem capS_197 :
    capOKT 600 6 2 rows197 [3, 11] (((197 : ℕ) : ℚ) / (((197 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `197` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `197` is not the special prime, then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_197_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 197 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 197 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 9) (tE := 2) (DF := 9) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_197 PrivParts.cover_197 PrivParts.capE_197 PrivParts.capF_197
    PrivParts.capG_197

/-- If the prime `197` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_197_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 197 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 197 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 9) (t := 2) (mand := [3, 11]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_197 PrivParts.cover_197 PrivParts.capS_197

/-- If the prime `197` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_197
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 197 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 197 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_197_of_eq h hq hN hqm hlq hdiv
    omega
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_197_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_197_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_197_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_197
