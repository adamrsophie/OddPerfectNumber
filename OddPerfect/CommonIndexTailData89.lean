import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 89: at least eight prime factors of the Euler index when `89` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `89` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors when `q ≠ 89`, at least seven when `q = 89`, hence at least seven in both cases.

The certificate `rows89` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 89, p ^ i` and a witness (103 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `89`, and coprime to all
shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1 mod
89`; `q = 5`; `q = 89`, where the odd prime factors of `89 + 1` are mandatory ordinary primes;
otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated by the
kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `89`: odd primes `p ≤ 600`, shared part, witness. -/
def rows89 : List (ℕ × ℕ × ℕ) := [
  (3, 179, 2), (5, 179, 2), (7, 1, 2), (11, 1, 2), (13, 179, 2), (17, 179, 2), (19, 179, 2),
  (23, 11393, 2), (29, 5347686397, 2), (31, 179, 2), (37, 11393, 2), (41, 1, 2), (43, 179, 2),
  (47, 179, 2), (53, 1, 2), (59, 179, 2), (61, 179, 0), (67, 179, 2), (71, 1, 2), (73, 1, 2),
  (79, 1, 2), (83, 179, 2), (89, 179, 2), (97, 1, 2), (101, 179, 2), (103, 1, 2), (107, 179, 0),
  (109, 1, 2), (113, 1, 2), (127, 3917, 2), (131, 1, 2), (137, 11927, 2), (139, 701143, 2),
  (149, 851703301, 2), (151, 179, 2), (157, 1, 2), (163, 1, 2), (167, 1, 2), (173, 179, 2),
  (179, 1, 2), (181, 1, 2), (191, 179, 2), (193, 796729, 2), (197, 1, 0), (199, 4397147351, 2),
  (211, 1, 2), (223, 1, 2), (227, 179, 2), (229, 1, 2), (233, 1, 2), (239, 179, 2),
  (241, 5519, 2), (251, 1, 0), (257, 1, 2), (263, 1, 0), (269, 1, 2), (271, 1, 2), (277, 1, 2),
  (281, 1, 2), (283, 1, 2), (293, 1, 2), (307, 1, 2), (311, 1, 2), (313, 1, 2), (317, 179, 2),
  (331, 4451, 2), (337, 179, 2), (347, 179, 2), (349, 1, 2), (353, 1, 2), (359, 1, 2),
  (367, 42184141147, 2), (373, 179, 2), (379, 4273, 2), (383, 179, 2), (389, 179, 2),
  (397, 179, 2), (401, 764867, 2), (409, 179, 2), (419, 179, 2), (421, 1, 2), (431, 1, 2),
  (433, 179, 2), (439, 179, 2), (443, 179, 2), (449, 4451, 2), (457, 9613, 2), (461, 3917, 2),
  (463, 1069, 2), (467, 1, 2), (479, 1720727, 2), (487, 179, 2), (491, 1, 2), (499, 179, 2),
  (503, 179, 2), (509, 179, 2), (521, 4451, 2), (523, 1, 2), (541, 179, 2), (547, 1, 2),
  (557, 179, 2), (563, 1, 2), (569, 1069, 2), (571, 1069, 2), (577, 27947, 2), (587, 1, 2),
  (593, 179, 2), (599, 21122371, 2)]

/-- The walk accepts `rows89`. -/
theorem walk_89 : walk 89 1 1 rows89 = true := by decide +kernel

/-- `rows89` covers every odd prime up to `600`. -/
theorem cover_89 : coverOK 600 rows89 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `89`. -/
theorem capE_89 :
    capOKT 600 7 3 rows89 [89] (((2 * 89 + 1 : ℕ) : ℚ) / ((2 * 89 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_89 : capOKT 600 (7 - 1) 2 rows89 [3, 89] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `89` and not `89`. -/
theorem capG_89 : capOKT 600 (7 - 1) 2 rows89 [89] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `89`. -/
theorem capS_89 :
    capOKT 600 6 2 rows89 [3, 5] (((89 : ℕ) : ℚ) / (((89 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `89` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `89` is not the special prime, then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 89 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 89 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 5) (tE := 3) (DF := 7) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_89 PrivParts.cover_89 PrivParts.capE_89 PrivParts.capF_89
    PrivParts.capG_89

/-- If the prime `89` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 89 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 89 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 7) (t := 2) (mand := [3, 5]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_89 PrivParts.cover_89 PrivParts.capS_89

/-- If the prime `89` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_89
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 89 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 89 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq h hq hN hqm hlq hdiv
    omega
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_89
