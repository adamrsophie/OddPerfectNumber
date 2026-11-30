import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 257: at least seven prime factors of the Euler index when `257` is not the
special prime, at least eight when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `257` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least seven prime
factors when `q ≠ 257`, at least eight when `q = 257`, hence at least seven in both cases.

The certificate `rows257` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 257, p ^ i` and a witness (27 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `257`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 257`; `q = 5`; `q = 257`, where the odd prime factors of `257 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `257`: odd primes `p ≤ 600`, shared part, witness. -/
def rows257 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 1, 2), (7, 1543, 2), (11, 1, 2), (13, 1, 2), (17, 1543, 2), (19, 1, 2),
  (23, 1, 2), (29, 1543, 2), (31, 1543, 2), (37, 1, 2), (41, 1, 2), (43, 1, 2), (47, 1543, 2),
  (53, 1, 2), (59, 1, 2), (61, 1, 2), (67, 1543, 2), (71, 1, 2), (73, 1, 2), (79, 1, 2),
  (83, 1, 2), (89, 1, 2), (97, 1, 2), (101, 17477, 2), (103, 1543, 2), (107, 1543, 0),
  (109, 1, 0), (113, 1, 0), (127, 1, 0), (131, 1, 0), (137, 1, 0), (139, 1, 0), (149, 1, 0),
  (151, 1, 0), (157, 1, 0), (163, 1, 0), (167, 1, 0), (173, 1, 0), (179, 1, 0), (181, 1, 0),
  (191, 1, 0), (193, 1543, 0), (197, 1543, 0), (199, 1543, 0), (211, 1, 0), (223, 82241, 0),
  (227, 1, 0), (229, 1543, 0), (233, 1, 0), (239, 9767, 0), (241, 1, 0), (251, 1, 0),
  (257, 1, 2), (263, 1543, 0), (269, 1, 0), (271, 1, 0), (277, 16963, 0), (281, 1, 0),
  (283, 1543, 0), (293, 1, 0), (307, 1, 0), (311, 1, 0), (313, 1543, 0), (317, 949344637, 0),
  (331, 1, 0), (337, 1, 0), (347, 1, 0), (349, 1, 0), (353, 1, 0), (359, 1, 0), (367, 1543, 0),
  (373, 1, 0), (379, 1, 0), (383, 17477, 0), (389, 1543, 0), (397, 1, 0), (401, 171163, 0),
  (409, 1, 0), (419, 1, 0), (421, 1, 0), (431, 1, 0), (433, 1, 0), (439, 489329, 0), (443, 1, 0),
  (449, 1, 0), (457, 82241, 0), (461, 1, 0), (463, 1, 0), (467, 1, 0), (479, 1, 0), (487, 1, 0),
  (491, 77101, 0), (499, 1, 0), (503, 1, 0), (509, 1, 0), (521, 264104509, 0), (523, 1, 0),
  (541, 6791397191, 0), (547, 1, 0), (557, 235429477, 0), (563, 1543, 0), (569, 1543, 0),
  (571, 77101, 0), (577, 615259, 0), (587, 15070481, 0), (593, 1, 0), (599, 9767, 0)]

/-- The walk accepts `rows257`. -/
theorem walk_257 : walk 257 1 1 rows257 = true := by decide +kernel

/-- `rows257` covers every odd prime up to `600`. -/
theorem cover_257 : coverOK 600 rows257 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `257`. -/
theorem capE_257 :
    capOKT 600 6 2 rows257 [257] (((2 * 257 + 1 : ℕ) : ℚ) / ((2 * 257 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_257 : capOKT 600 (6 - 1) 1 rows257 [3, 257] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `257` and not `257`. -/
theorem capG_257 : capOKT 600 (6 - 1) 1 rows257 [257] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `257`. -/
theorem capS_257 :
    capOKT 600 7 2 rows257 [3, 43] (((257 : ℕ) : ℚ) / (((257 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `257` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `257` is not the special prime, then the
Euler index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_257_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 257 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 257 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 6) (B := 600)
    (DE := 10) (tE := 2) (DF := 22) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_257 PrivParts.cover_257 PrivParts.capE_257 PrivParts.capF_257
    PrivParts.capG_257

/-- If the prime `257` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_257_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 257 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 257 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 7) (B := 600)
    (D := 10) (t := 2) (mand := [3, 43]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_257 PrivParts.cover_257 PrivParts.capS_257

/-- If the prime `257` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_257
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 257 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 257 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_257_of_eq h hq hN hqm hlq hdiv
    omega
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_257_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_257_of_ne
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_257_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_257
