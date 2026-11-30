import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 193: at least seven prime factors of the Euler index when `193` is not the
special prime, at least eight when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `193` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 193`, at least eight when `q = 193`, hence at least seven in both cases.

The certificate `rows193` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 193, p ^ i` and a witness (39 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `193`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 193`; `q = 5`; `q = 193`, where the odd prime factors of `193 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `193`: odd primes `p ≤ 600`, shared part, witness. -/
def rows193 : List (ℕ × ℕ × ℕ) := [
  (3, 195072049, 2), (5, 1, 2), (7, 14669, 2), (11, 1931, 0), (13, 1, 2), (17, 773, 2),
  (19, 1, 2), (23, 31267, 2), (29, 148997, 2), (31, 1, 2), (37, 773, 2), (41, 1, 2),
  (43, 5964859, 2), (47, 5073199, 2), (53, 1, 2), (59, 1931, 2), (61, 1, 0), (67, 773, 2),
  (71, 1, 0), (73, 3089, 2), (79, 97570379, 2), (83, 773, 2), (89, 1, 2), (97, 31267, 2),
  (101, 1, 2), (103, 1, 2), (107, 1931, 2), (109, 1, 2), (113, 1, 2), (127, 1, 2), (131, 1, 0),
  (137, 4476443, 2), (139, 2387797, 2), (149, 40241659, 2), (151, 1, 2), (157, 773, 2),
  (163, 773, 2), (167, 1, 2), (173, 678016563671, 2), (179, 773, 2), (181, 5964859, 2),
  (191, 1, 2), (193, 222402309011, 2), (197, 1, 0), (199, 1, 0), (211, 1, 0), (223, 1931, 0),
  (227, 773, 0), (229, 1931, 0), (233, 1, 0), (239, 1, 0), (241, 773, 0), (251, 1, 0),
  (257, 5791, 0), (263, 1, 0), (269, 773, 0), (271, 1, 0), (277, 1, 0), (281, 5073199, 0),
  (283, 773, 0), (293, 1, 0), (307, 17888399, 0), (311, 1, 0), (313, 773, 0), (317, 126223, 0),
  (331, 1, 0), (337, 5964859, 0), (347, 929349041, 0), (349, 5073199, 0), (353, 3089, 0),
  (359, 1, 0), (367, 1931, 0), (373, 5371577, 0), (379, 1, 0), (383, 1, 0), (389, 1, 0),
  (397, 1, 0), (401, 773, 0), (409, 773, 0), (419, 6563, 0), (421, 3089, 0), (431, 773, 0),
  (433, 1, 0), (439, 773, 0), (443, 1, 0), (449, 773, 0), (457, 773, 0), (461, 1, 0),
  (463, 5791, 0), (467, 1, 0), (479, 1, 0), (487, 773, 0), (491, 773, 0), (499, 14669, 0),
  (503, 1, 0), (509, 773, 0), (521, 1, 0), (523, 773, 0), (541, 1, 0), (547, 6563, 0),
  (557, 1492663, 0), (563, 773, 0), (569, 1, 0), (571, 773, 0), (577, 3089, 0), (587, 1, 0),
  (593, 5964859, 0), (599, 1, 0)]

/-- The walk accepts `rows193`. -/
theorem walk_193 : walk 193 1 1 rows193 = true := by decide +kernel

/-- `rows193` covers every odd prime up to `600`. -/
theorem cover_193 : coverOK 600 rows193 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `193`. -/
theorem capE_193 :
    capOKT 600 6 2 rows193 [193] (((2 * 193 + 1 : ℕ) : ℚ) / ((2 * 193 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_193 : capOKT 600 (6 - 1) 1 rows193 [3, 193] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `193` and not `193`. -/
theorem capG_193 : capOKT 600 (6 - 1) 1 rows193 [193] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `193`. -/
theorem capS_193 :
    capOKT 600 7 2 rows193 [97] (((193 : ℕ) : ℚ) / (((193 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `193` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `193` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_193_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 193 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 193 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 9) (tE := 2) (DF := 19) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_193 PrivParts.cover_193 PrivParts.capE_193 PrivParts.capF_193
    PrivParts.capG_193

/-- If the prime `193` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_193_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 193 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 193 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 7) (B := 600)
    (D := 9) (t := 2) (mand := [97]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_193 PrivParts.cover_193 PrivParts.capS_193

/-- If the prime `193` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_193
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 193 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 193 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_193_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_193_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_193_of_ne
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_193_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_193
