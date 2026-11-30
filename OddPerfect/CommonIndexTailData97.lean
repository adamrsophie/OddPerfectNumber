import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 97: at least seven prime factors of the Euler index when `97` is not the
special prime, at least six when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `97` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 97`, at least six when `q = 97`, hence at least six in both cases.

The certificate `rows97` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 97, p ^ i` and a witness (98 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `97`, and coprime to all
shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1 mod
97`; `q = 5`; `q = 97`, where the odd prime factors of `97 + 1` are mandatory ordinary primes;
otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated by the
kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 6 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `97`: odd primes `p ≤ 600`, shared part, witness. -/
def rows97 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 389, 2), (7, 377719, 0), (11, 389, 2), (13, 377719, 2), (17, 389, 2),
  (19, 1, 2), (23, 1, 0), (29, 1, 2), (31, 67764007, 2), (37, 1, 2), (41, 1, 0), (43, 4657, 2),
  (47, 1, 2), (53, 971, 2), (59, 1, 2), (61, 1747, 2), (67, 389, 2), (71, 1, 2), (73, 389, 2),
  (79, 389, 2), (83, 1, 0), (89, 1, 2), (97, 389, 2), (101, 1747, 2), (103, 1747, 2),
  (107, 1, 2), (109, 1, 2), (113, 389, 2), (127, 1747, 2), (131, 1, 2), (137, 20759, 2),
  (139, 1, 2), (149, 1, 2), (151, 1, 2), (157, 604117, 2), (163, 1, 2), (167, 1507963, 2),
  (173, 29101, 2), (179, 1, 2), (181, 1, 2), (191, 1, 2), (193, 389, 2), (197, 6791, 2),
  (199, 1, 2), (211, 1, 2), (223, 377719, 0), (227, 2382256369, 2), (229, 971, 2), (233, 1, 2),
  (239, 1, 2), (241, 1, 2), (251, 1, 2), (257, 1, 2), (263, 1, 2), (269, 2641699, 2),
  (271, 1, 0), (277, 1, 0), (281, 1, 0), (283, 5660339, 2), (293, 4657, 2), (307, 1, 2),
  (311, 1363627, 2), (313, 1, 2), (317, 3881, 2), (331, 1, 2), (337, 389, 2), (347, 1, 2),
  (349, 1, 2), (353, 29101, 2), (359, 1, 2), (367, 1, 2), (373, 1, 2), (379, 1, 2),
  (383, 20759, 2), (389, 1, 2), (397, 1, 2), (401, 971, 2), (409, 1, 2), (419, 389, 2),
  (421, 1, 0), (431, 1509709, 2), (433, 1, 2), (439, 1, 2), (443, 1553, 2), (449, 1747, 2),
  (457, 1, 2), (461, 971, 2), (463, 389, 2), (467, 389, 2), (479, 971, 2), (487, 1, 2),
  (491, 604117, 2), (499, 1553, 2), (503, 1, 2), (509, 1, 2), (521, 1553, 2), (523, 1, 2),
  (541, 1, 2), (547, 971, 2), (557, 1, 2), (563, 4657, 2), (569, 389, 2), (571, 1553, 2),
  (577, 1, 2), (587, 1, 2), (593, 1, 0), (599, 389, 2)]

/-- The walk accepts `rows97`. -/
theorem walk_97 : walk 97 1 1 rows97 = true := by decide +kernel

/-- `rows97` covers every odd prime up to `600`. -/
theorem cover_97 : coverOK 600 rows97 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `97`. -/
theorem capE_97 :
    capOKT 600 6 2 rows97 [97] (((2 * 97 + 1 : ℕ) : ℚ) / ((2 * 97 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_97 : capOKT 600 (6 - 1) 2 rows97 [3, 97] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `97` and not `97`. -/
theorem capG_97 : capOKT 600 (6 - 1) 2 rows97 [97] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `97`. -/
theorem capS_97 :
    capOKT 600 5 2 rows97 [7] (((97 : ℕ) : ℚ) / (((97 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `97` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `97` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_97_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 97 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 97 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 7) (tE := 2) (DF := 7) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_97 PrivParts.cover_97 PrivParts.capE_97 PrivParts.capF_97
    PrivParts.capG_97

/-- If the prime `97` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least six prime factors. Nothing is proved for an Euler index with
6 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 97 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 97 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 5) (B := 600)
    (D := 7) (t := 2) (mand := [7]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_97 PrivParts.cover_97 PrivParts.capS_97

/-- If the prime `97` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least six prime factors. Nothing is proved for an Euler index with 6 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_97
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 97 ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 97 = q
  · have := six_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_97_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_97_of_ne
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_97
