import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 37: at least seven prime factors of the Euler index when `37` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `37` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 37`, at least seven when `q = 37`, hence at least seven in both cases.

The certificate `rows37` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 37, p ^ i` and a witness (96 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `37`, and coprime to all
shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1 mod
37`; `q = 5`; `q = 37`, where the odd prime factors of `37 + 1` are mandatory ordinary primes;
otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated by the
kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `37`: odd primes `p ≤ 600`, shared part, witness. -/
def rows37 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 149, 2), (7, 223, 2), (11, 2591, 2), (13, 1481, 2), (17, 33227, 2),
  (19, 149, 2), (23, 1, 2), (29, 149, 2), (31, 628631, 2), (37, 297851, 2), (41, 330263, 2),
  (43, 1, 2), (47, 1, 2), (53, 1, 2), (59, 4219, 0), (61, 1, 0), (67, 149, 2), (71, 5107, 2),
  (73, 149, 2), (79, 593, 2), (83, 1, 2), (89, 1481, 2), (97, 1, 0), (101, 1999, 2),
  (103, 9103, 2), (107, 149, 0), (109, 10164493, 2), (113, 1, 0), (127, 149, 2), (131, 1, 2),
  (137, 1, 0), (139, 1, 2), (149, 1, 2), (151, 1, 2), (157, 1, 2), (163, 1, 2), (167, 1259, 0),
  (173, 1, 2), (179, 149, 2), (181, 1, 2), (191, 1259, 2), (193, 1259, 2), (197, 223, 2),
  (199, 1, 2), (211, 1, 2), (223, 1, 2), (227, 223, 2), (229, 149, 2), (233, 1, 2),
  (239, 223, 2), (241, 1259, 2), (251, 33227, 2), (257, 223, 2), (263, 149, 2), (269, 2591, 0),
  (271, 1, 2), (277, 593, 2), (281, 593, 2), (283, 223, 2), (293, 1, 2), (307, 1, 2),
  (311, 593, 2), (313, 1, 2), (317, 149, 2), (331, 149, 2), (337, 1422503, 2), (347, 149, 2),
  (349, 1, 2), (353, 593, 2), (359, 223, 2), (367, 5398079, 2), (373, 1, 2), (379, 149, 2),
  (383, 149, 2), (389, 1, 2), (397, 1, 2), (401, 1, 2), (409, 2591, 2), (419, 223, 2),
  (421, 760943, 2), (431, 1, 2), (433, 223, 2), (439, 37452881, 2), (443, 149, 2), (449, 1, 2),
  (457, 4439779, 2), (461, 223, 2), (463, 213640073851, 0), (467, 1, 2), (479, 280757, 2),
  (487, 223, 2), (491, 3923, 2), (499, 1, 2), (503, 1, 0), (509, 1, 2), (521, 15319, 2),
  (523, 1, 0), (541, 1, 2), (547, 1, 2), (557, 1, 2), (563, 1, 0), (569, 1, 2), (571, 2221, 2),
  (577, 15319, 2), (587, 149, 2), (593, 1, 2), (599, 1, 2)]

/-- The walk accepts `rows37`. -/
theorem walk_37 : walk 37 1 1 rows37 = true := by decide +kernel

/-- `rows37` covers every odd prime up to `600`. -/
theorem cover_37 : coverOK 600 rows37 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `37`. -/
theorem capE_37 :
    capOKT 600 6 7 rows37 [37] (((2 * 37 + 1 : ℕ) : ℚ) / ((2 * 37 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_37 : capOKT 600 (6 - 1) 4 rows37 [3, 37] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `37` and not `37`. -/
theorem capG_37 : capOKT 600 (6 - 1) 4 rows37 [37] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `37`. -/
theorem capS_37 :
    capOKT 600 6 7 rows37 [19] (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `37` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `37` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 37 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 37 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 2) (tE := 7) (DF := 3) (tF := 4) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_37 PrivParts.cover_37 PrivParts.capE_37 PrivParts.capF_37
    PrivParts.capG_37

/-- If the prime `37` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 37 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 37 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 2) (t := 7) (mand := [19]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_37 PrivParts.cover_37 PrivParts.capS_37

/-- If the prime `37` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_37
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 37 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 37 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_37
