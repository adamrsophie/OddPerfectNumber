import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 173: at least eight prime factors of the Euler index when `173` is not the
special prime, at least eight when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `173` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors when `q ≠ 173`, at least eight when `q = 173`, hence at least eight in both cases.

The certificate `rows173` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 173, p ^ i` and a witness (48 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `173`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 173`; `q = 5`; `q = 173`, where the odd prime factors of `173 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 8 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `173`: odd primes `p ≤ 600`, shared part, witness. -/
def rows173 : List (ℕ × ℕ × ℕ) := [
  (3, 347, 2), (5, 3595979, 2), (7, 1, 2), (11, 347, 2), (13, 347, 2), (17, 1, 2), (19, 1, 2),
  (23, 9689, 2), (29, 20170763, 2), (31, 347, 2), (37, 1039, 2), (41, 30103, 2),
  (43, 20170763, 2), (47, 1, 2), (53, 840781, 2), (59, 347, 2), (61, 347, 2), (67, 347, 2),
  (71, 5042951, 2), (73, 1441091, 2), (79, 6229, 2), (83, 347, 2), (89, 840781, 2), (97, 1, 2),
  (101, 1, 2), (103, 1, 2), (107, 1441091, 2), (109, 347, 2), (113, 1497293549, 2),
  (127, 873571459, 2), (131, 3242021, 2), (137, 347, 2), (139, 1, 0), (149, 360533, 2),
  (151, 3461, 2), (157, 5042951, 2), (163, 1, 2), (167, 10445741, 2), (173, 347, 2), (179, 1, 2),
  (181, 347, 2), (191, 1, 2), (193, 1, 2), (197, 347, 2), (199, 360533, 2), (211, 4153, 2),
  (223, 1039, 2), (227, 1, 2), (229, 347, 2), (233, 6229, 0), (239, 1, 0), (241, 14960445919, 0),
  (251, 5163013, 0), (257, 1, 0), (263, 360533, 0), (269, 347, 0), (271, 360533, 0),
  (277, 840781, 0), (281, 3242021, 0), (283, 1, 0), (293, 347, 0), (307, 1, 0), (311, 9689, 0),
  (313, 1, 0), (317, 1, 0), (331, 9343, 0), (337, 3595979, 0), (347, 1, 0), (349, 1, 0),
  (353, 1, 0), (359, 347, 0), (367, 1, 0), (373, 1, 0), (379, 1, 0), (383, 347, 0),
  (389, 347, 0), (397, 14879, 0), (401, 1, 0), (409, 1, 0), (419, 1, 0), (421, 347, 0),
  (431, 1, 0), (433, 1, 0), (439, 1, 0), (443, 1, 0), (449, 840781, 0), (457, 347, 0),
  (461, 347, 0), (463, 347, 0), (467, 347, 0), (479, 5042951, 0), (487, 347, 0), (491, 347, 0),
  (499, 1200967, 0), (503, 347, 0), (509, 1, 0), (521, 1, 0), (523, 347, 0),
  (541, 5182132973089, 0), (547, 12457, 0), (557, 1, 0), (563, 6229, 0), (569, 347, 0),
  (571, 347, 0), (577, 1, 0), (587, 6229, 0), (593, 1200967, 0), (599, 1, 0)]

/-- The walk accepts `rows173`. -/
theorem walk_173 : walk 173 1 1 rows173 = true := by decide +kernel

/-- `rows173` covers every odd prime up to `600`. -/
theorem cover_173 : coverOK 600 rows173 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `173`. -/
theorem capE_173 :
    capOKT 600 7 2 rows173 [173] (((2 * 173 + 1 : ℕ) : ℚ) / ((2 * 173 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_173 : capOKT 600 (7 - 1) 2 rows173 [3, 173] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `173` and not `173`. -/
theorem capG_173 : capOKT 600 (7 - 1) 2 rows173 [173] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `173`. -/
theorem capS_173 :
    capOKT 600 7 2 rows173 [3, 29] (((173 : ℕ) : ℚ) / (((173 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `173` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `173` is not the special prime, then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 173 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 173 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 9) (tE := 2) (DF := 9) (tF := 2) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_173 PrivParts.cover_173 PrivParts.capE_173 PrivParts.capF_173
    PrivParts.capG_173

/-- If the prime `173` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 173 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 173 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 7) (B := 600)
    (D := 9) (t := 2) (mand := [3, 29]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_173 PrivParts.cover_173 PrivParts.capS_173

/-- If the prime `173` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least eight prime factors. Nothing is proved for an Euler index with 8 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_173
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 173 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 173 = q
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_eq h hq hN hqm hlq hdiv
    omega
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_eq
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_173
