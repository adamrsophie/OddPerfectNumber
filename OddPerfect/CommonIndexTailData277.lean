import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 277: at least eight prime factors of the Euler index when `277` is not the
special prime, at least nine when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `277` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors when `q ≠ 277`, at least nine when `q = 277`, hence at least eight in both cases.

The certificate `rows277` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 277, p ^ i` and a witness (25 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `277`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 277`; `q = 5`; `q = 277`, where the odd prime factors of `277 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `277`: odd primes `p ≤ 600`, shared part, witness. -/
def rows277 : List (ℕ × ℕ × ℕ) := [
  (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 2), (13, 9216899, 2), (17, 1, 2), (19, 1109, 2),
  (23, 4987, 2), (29, 5530583, 2), (31, 1, 2), (37, 1, 2), (41, 1663, 2), (43, 23269, 2),
  (47, 7757, 2), (53, 1109, 2), (59, 1, 2), (61, 1, 2), (67, 1109, 2), (71, 1, 2),
  (73, 12899891, 2), (79, 1, 2), (83, 1109, 2), (89, 9973, 2), (97, 1, 0), (101, 98847451, 0),
  (103, 274033359917, 0), (107, 1, 0), (109, 1663, 0), (113, 8293381, 0), (127, 8311, 0),
  (131, 1109, 0), (137, 1, 0), (139, 1109, 2), (149, 12899891, 0), (151, 1, 0),
  (157, 125244443, 0), (163, 1, 0), (167, 1109, 0), (173, 1, 0), (179, 100829, 0), (181, 1, 0),
  (191, 1, 0), (193, 1, 0), (197, 1, 0), (199, 1109, 0), (211, 1, 0), (223, 1, 0), (227, 1, 0),
  (229, 4987, 0), (233, 1109, 0), (239, 1109, 0), (241, 1, 0), (251, 1844267, 0),
  (257, 35762181397, 0), (263, 13297, 0), (269, 1, 0), (271, 1109, 0), (277, 1109, 2),
  (281, 1, 0), (283, 1, 0), (293, 8293381, 0), (307, 1663, 0), (311, 9973, 0), (313, 1844267, 0),
  (317, 4987, 0), (331, 1, 0), (337, 1, 0), (347, 1, 0), (349, 1, 0), (353, 1109, 0),
  (359, 1844267, 0), (367, 9973, 0), (373, 1109, 0), (379, 1, 0), (383, 1663, 0), (389, 1, 0),
  (397, 1109, 0), (401, 1109, 0), (409, 1, 0), (419, 1663, 0), (421, 13297, 0), (431, 1, 0),
  (433, 1109, 0), (439, 1, 0), (443, 1, 0), (449, 1, 0), (457, 1, 0), (461, 167678627, 0),
  (463, 1, 0), (467, 9216899, 0), (479, 1663, 0), (487, 1109, 0), (491, 1, 0), (499, 9973, 0),
  (503, 1, 0), (509, 200171874997, 0), (521, 1663, 0), (523, 93935687, 0), (541, 1, 0),
  (547, 8311, 0), (557, 1, 0), (563, 1, 0), (569, 4987, 0), (571, 1109, 0), (577, 9419, 0),
  (587, 1, 0), (593, 1109, 0), (599, 1, 0)]

/-- The walk accepts `rows277`. -/
theorem walk_277 : walk 277 1 1 rows277 = true := by decide +kernel

/-- `rows277` covers every odd prime up to `600`. -/
theorem cover_277 : coverOK 600 rows277 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `277`. -/
theorem capE_277 :
    capOKT 600 7 2 rows277 [277] (((2 * 277 + 1 : ℕ) : ℚ) / ((2 * 277 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_277 : capOKT 600 (7 - 1) 2 rows277 [3, 277] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `277` and not `277`. -/
theorem capG_277 : capOKT 600 (7 - 1) 2 rows277 [277] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `277`. -/
theorem capS_277 :
    capOKT 600 8 2 rows277 [139] (((277 : ℕ) : ℚ) / (((277 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `277` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `277` is not the special prime, then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_277_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 277 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 277 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 10) (tE := 2) (DF := 10) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_277 PrivParts.cover_277 PrivParts.capE_277 PrivParts.capF_277
    PrivParts.capG_277

/-- If the prime `277` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least nine prime factors. Nothing is proved for an Euler index with
9 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem nine_le_card_primeFactors_eulerIndex_of_common_index_277_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 277 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 277 ∣ N.factorization p + 1) :
    9 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 8) (B := 600)
    (D := 10) (t := 2) (mand := [139]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_277 PrivParts.cover_277 PrivParts.capS_277

/-- If the prime `277` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_277
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 277 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 277 = q
  · have := nine_le_card_primeFactors_eulerIndex_of_common_index_277_of_eq h hq hN hqm hlq hdiv
    omega
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_277_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_277_of_ne
#print axioms OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_277_of_eq
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_277
