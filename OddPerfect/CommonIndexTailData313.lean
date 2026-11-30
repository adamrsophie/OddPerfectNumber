import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 313: at least seven prime factors of the Euler index when `313` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `313` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 313`, at least seven when `q = 313`, hence at least seven in both cases.

The certificate `rows313` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 313, p ^ i` and a witness (21 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `313`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 313`; `q = 5`; `q = 313`, where the odd prime factors of `313 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `313`: odd primes `p ≤ 600`, shared part, witness. -/
def rows313 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 1, 2), (17, 1, 2), (19, 1, 2), (23, 1, 2),
  (29, 1, 2), (31, 5009, 2), (37, 1, 2), (41, 1, 0), (43, 1879, 2), (47, 1, 2), (53, 1, 2),
  (59, 1, 2), (61, 1, 2), (67, 1, 2), (71, 1879, 2), (73, 1879, 2), (79, 5009, 2), (83, 1, 0),
  (89, 743689, 0), (97, 9411911, 0), (101, 1, 0), (103, 1, 0), (107, 1879, 0), (109, 5009, 0),
  (113, 1, 0), (127, 1879, 0), (131, 1, 0), (137, 1, 0), (139, 1, 0), (149, 9391, 0),
  (151, 1879, 0), (157, 1, 2), (163, 5009, 0), (167, 1, 0), (173, 1, 0), (179, 1, 0),
  (181, 1, 0), (191, 1, 0), (193, 1, 0), (197, 9391, 0), (199, 21911, 0), (211, 1, 0),
  (223, 1, 0), (227, 116437, 0), (229, 1, 0), (233, 1, 0), (239, 1, 0), (241, 13147, 0),
  (251, 1, 0), (257, 1, 0), (263, 1, 0), (269, 1879, 0), (271, 1, 0), (277, 1, 0),
  (281, 5009, 0), (283, 1, 0), (293, 1879, 0), (307, 5009, 0), (311, 1, 0), (313, 5009, 2),
  (317, 1879, 0), (331, 1, 0), (337, 1, 0), (347, 13147, 0), (349, 21911, 0), (353, 1, 0),
  (359, 1, 0), (367, 1, 0), (373, 89519, 0), (379, 1, 0), (383, 1397391631, 0), (389, 1, 0),
  (397, 1, 0), (401, 5009, 0), (409, 9391, 0), (419, 5009, 0), (421, 1, 0), (431, 1, 0),
  (433, 1, 0), (439, 1, 0), (443, 1, 0), (449, 5009, 0), (457, 1, 0), (461, 1, 0), (463, 1, 0),
  (467, 1879, 0), (479, 89519, 0), (487, 1, 0), (491, 1, 0), (499, 1, 0), (503, 1093459867, 0),
  (509, 1, 0), (521, 1, 0), (523, 1, 0), (541, 9391, 0), (547, 1, 0), (557, 1, 0), (563, 1, 0),
  (569, 1, 0), (571, 9411911, 0), (577, 1, 0), (587, 1, 0), (593, 1879, 0), (599, 1, 0)]

/-- The walk accepts `rows313`. -/
theorem walk_313 : walk 313 1 1 rows313 = true := by decide +kernel

/-- `rows313` covers every odd prime up to `600`. -/
theorem cover_313 : coverOK 600 rows313 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `313`. -/
theorem capE_313 :
    capOKT 600 6 1 rows313 [313] (((2 * 313 + 1 : ℕ) : ℚ) / ((2 * 313 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_313 : capOKT 600 (6 - 1) 1 rows313 [3, 313] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `313` and not `313`. -/
theorem capG_313 : capOKT 600 (6 - 1) 1 rows313 [313] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `313`. -/
theorem capS_313 :
    capOKT 600 6 1 rows313 [157] (((313 : ℕ) : ℚ) / (((313 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `313` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `313` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 313 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 313 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 24) (tE := 1) (DF := 24) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_313 PrivParts.cover_313 PrivParts.capE_313 PrivParts.capF_313
    PrivParts.capG_313

/-- If the prime `313` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 313 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 313 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 24) (t := 1) (mand := [157]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_313 PrivParts.cover_313 PrivParts.capS_313

/-- If the prime `313` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_313
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 313 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 313 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_313
