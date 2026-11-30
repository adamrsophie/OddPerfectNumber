import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 137: at least seven prime factors of the Euler index when `137` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `137` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 137`, at least seven when `q = 137`, hence at least seven in both cases.

The certificate `rows137` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 137, p ^ i` and a witness (68 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `137`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 137`; `q = 5`; `q = 137`, where the odd prime factors of `137 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `137`: odd primes `p ≤ 600`, shared part, witness. -/
def rows137 : List (ℕ × ℕ × ℕ) := [
  (3, 4933, 2), (5, 1, 2), (7, 2741, 2), (11, 8221, 2), (13, 1, 0), (17, 1, 2), (19, 1, 2),
  (23, 1, 2), (29, 1, 2), (31, 1, 2), (37, 6577, 2), (41, 1, 2), (43, 1, 2), (47, 1, 2),
  (53, 6762047, 0), (59, 8221, 2), (61, 1, 2), (67, 1, 2), (71, 823, 2), (73, 1, 2),
  (79, 823, 2), (83, 2030341, 2), (89, 1, 2), (97, 1, 2), (101, 1, 2), (103, 16690080349, 2),
  (107, 1097, 2), (109, 1097, 2), (113, 1, 2), (127, 1, 2), (131, 210643529, 2), (137, 1097, 2),
  (139, 1097, 2), (149, 67631147, 2), (151, 1097, 2), (157, 1, 2), (163, 902831, 2),
  (167, 823, 2), (173, 1, 2), (179, 2741, 2), (181, 25257047, 2), (191, 2467, 2), (193, 1, 2),
  (197, 6577, 2), (199, 1, 2), (211, 7442389, 2), (223, 10139, 2), (227, 823, 2), (229, 1, 2),
  (233, 22871992177, 2), (239, 1, 2), (241, 56209183, 2), (251, 6029, 2), (257, 823, 2),
  (263, 1, 2), (269, 2474659771, 2), (271, 1, 0), (277, 1, 2), (281, 1, 2), (283, 10139, 2),
  (293, 50738773, 2), (307, 1, 2), (311, 1, 2), (313, 1, 2), (317, 1, 2), (331, 1, 2),
  (337, 823, 0), (347, 1, 2), (349, 30689, 2), (353, 2706299, 2), (359, 1, 2), (367, 2467, 2),
  (373, 1, 0), (379, 1, 0), (383, 9043, 0), (389, 1, 0), (397, 1, 0), (401, 1, 0), (409, 1, 0),
  (419, 823, 0), (421, 1, 0), (431, 7673, 0), (433, 1, 0), (439, 1, 0), (443, 1, 0),
  (449, 7673, 0), (457, 1, 0), (461, 1, 0), (463, 1, 0), (467, 6613813, 0), (479, 1097, 0),
  (487, 1, 0), (491, 1, 0), (499, 1, 0), (503, 823, 0), (509, 1, 0), (521, 1, 0), (523, 823, 0),
  (541, 1, 0), (547, 1, 0), (557, 1, 0), (563, 9043, 0), (569, 1097, 0), (571, 1, 0),
  (577, 2741, 0), (587, 1, 0), (593, 1, 0), (599, 902831, 0)]

/-- The walk accepts `rows137`. -/
theorem walk_137 : walk 137 1 1 rows137 = true := by decide +kernel

/-- `rows137` covers every odd prime up to `600`. -/
theorem cover_137 : coverOK 600 rows137 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `137`. -/
theorem capE_137 :
    capOKT 600 6 2 rows137 [137] (((2 * 137 + 1 : ℕ) : ℚ) / ((2 * 137 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_137 : capOKT 600 (6 - 1) 2 rows137 [3, 137] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `137` and not `137`. -/
theorem capG_137 : capOKT 600 (6 - 1) 2 rows137 [137] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `137`. -/
theorem capS_137 :
    capOKT 600 6 2 rows137 [3, 23] (((137 : ℕ) : ℚ) / (((137 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `137` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `137` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 137 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 137 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 8) (tE := 2) (DF := 8) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_137 PrivParts.cover_137 PrivParts.capE_137 PrivParts.capF_137
    PrivParts.capG_137

/-- If the prime `137` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 137 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 137 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 8) (t := 2) (mand := [3, 23]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_137 PrivParts.cover_137 PrivParts.capS_137

/-- If the prime `137` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_137
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 137 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 137 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_137
