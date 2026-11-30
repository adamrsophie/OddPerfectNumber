import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 113: at least seven prime factors of the Euler index when `113` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `113` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 113`, at least seven when `q = 113`, hence at least seven in both cases.

The certificate `rows113` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 113, p ^ i` and a witness (96 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `113`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 113`; `q = 5`; `q = 113`, where the odd prime factors of `113 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `113`: odd primes `p ≤ 600`, shared part, witness. -/
def rows113 : List (ℕ × ℕ × ℕ) := [
  (3, 359341, 2), (5, 18600931, 2), (7, 227, 0), (11, 227, 2), (13, 8945533, 2), (17, 1, 2),
  (19, 5567601079, 2), (23, 227, 2), (29, 227, 2), (31, 11527, 2), (37, 1, 2), (41, 1, 0),
  (43, 227, 2), (47, 227, 2), (53, 769757, 2), (59, 1128871, 2), (61, 19211, 2),
  (67, 4294679, 2), (71, 227, 2), (73, 227, 2), (79, 359341, 2), (83, 6329, 2), (89, 227, 2),
  (97, 1539287, 2), (101, 227, 2), (103, 227, 2), (107, 1, 2), (109, 6546719683913, 2),
  (113, 6437477791, 2), (127, 1, 2), (131, 227, 2), (137, 1, 2), (139, 227, 2), (149, 1, 2),
  (151, 1, 2), (157, 1, 2), (163, 1, 2), (167, 1898401, 2), (173, 9464347093, 2), (179, 1, 2),
  (181, 227, 2), (191, 116240389, 2), (193, 1, 2), (197, 1, 2), (199, 1, 2), (211, 65144501, 2),
  (223, 1, 2), (227, 2939, 2), (229, 1583, 2), (233, 1, 0), (239, 227, 2), (241, 1, 2),
  (251, 3617, 2), (257, 227, 2), (263, 227, 2), (269, 1, 2), (271, 227, 2), (277, 2939, 2),
  (281, 1, 2), (283, 1, 2), (293, 11527, 0), (307, 1, 2), (311, 1539287, 2), (313, 1, 2),
  (317, 227, 2), (331, 5233031, 2), (337, 227, 2), (347, 227, 2), (349, 227, 2), (353, 1, 2),
  (359, 227, 2), (367, 1, 2), (373, 1, 2), (379, 1, 2), (383, 3391, 2), (389, 1, 2), (397, 1, 2),
  (401, 1, 0), (409, 227, 2), (419, 615851, 2), (421, 4973, 2), (431, 1, 0), (433, 3617, 2),
  (439, 227, 2), (443, 1, 2), (449, 40901162981213, 2), (457, 227, 2), (461, 8978077, 2),
  (463, 227, 2), (467, 1, 2), (479, 8978077, 2), (487, 769757, 2), (491, 1, 2), (499, 1, 2),
  (503, 227, 2), (509, 2939, 2), (521, 1583, 2), (523, 227, 2), (541, 227, 2), (547, 1, 2),
  (557, 227, 2), (563, 227, 2), (569, 23053, 0), (571, 9041, 0), (577, 1, 0), (587, 1898401, 0),
  (593, 1282777, 0), (599, 1, 0)]

/-- The walk accepts `rows113`. -/
theorem walk_113 : walk 113 1 1 rows113 = true := by decide +kernel

/-- `rows113` covers every odd prime up to `600`. -/
theorem cover_113 : coverOK 600 rows113 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `113`. -/
theorem capE_113 :
    capOKT 600 6 2 rows113 [113] (((2 * 113 + 1 : ℕ) : ℚ) / ((2 * 113 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_113 : capOKT 600 (6 - 1) 2 rows113 [3, 113] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `113` and not `113`. -/
theorem capG_113 : capOKT 600 (6 - 1) 2 rows113 [113] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `113`. -/
theorem capS_113 :
    capOKT 600 6 2 rows113 [3, 19] (((113 : ℕ) : ℚ) / (((113 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `113` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `113` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 113 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 113 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 7) (tE := 2) (DF := 7) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_113 PrivParts.cover_113 PrivParts.capE_113 PrivParts.capF_113
    PrivParts.capG_113

/-- If the prime `113` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 113 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 113 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 7) (t := 2) (mand := [3, 19]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_113 PrivParts.cover_113 PrivParts.capS_113

/-- If the prime `113` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_113
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 113 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 113 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_113
