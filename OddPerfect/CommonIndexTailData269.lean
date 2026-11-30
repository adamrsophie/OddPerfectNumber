import OddPerfect.CommonIndexClosureTail

/-!
# Common index prime 269: at least eight prime factors of the Euler index when `269` is not the
special prime, at least seven when it is

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and the
prime `269` divides `e + 1` for every ordinary exponent `e` (the exponents may differ; the
special exponent is free). Then the Euler index `J = σ(m ^ 2) / q ^ a` has at least eight prime
factors when `q ≠ 269`, at least seven when `q = 269`, hence at least seven in both cases.

The certificate `rows269` lists every odd prime `p ≤ 600` with a shared part `b` of its row `∑ i
< 269, p ^ i` and a witness (24 rows carry the witness `2`, the others none). The walk of
`PrivParts` checks that the private parts are pairwise coprime, free of `269`, and coprime to
all shared parts; the cap test bounds the abundancy in the roles of the special prime (`q ≡ 1
mod 269`; `q = 5`; `q = 269`, where the odd prime factors of `269 + 1` are mandatory ordinary
primes; otherwise), with the tail above `600` bounded by shell capacity. All tests are evaluated
by the kernel. The rows were found by an own search; only the kernel checks are trusted.

The family is not excluded: nothing is proved once the Euler index has 7 or more prime factors,
and no odd perfect number is known to have a common index prime.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

/-- The rows `(p, b, w)` for the index prime `269`: odd primes `p ≤ 600`, shared part, witness. -/
def rows269 : List (ℕ × ℕ × ℕ) := [
  (3, 10223, 2), (5, 3229, 2), (7, 2153, 2), (11, 11299, 2), (13, 1, 2), (17, 1, 2), (19, 1, 2),
  (23, 3229, 2), (29, 2153, 2), (31, 3229, 2), (37, 1, 2), (41, 1, 0), (43, 1, 2), (47, 1, 2),
  (53, 36484471, 2), (59, 5381, 0), (61, 1, 2), (67, 155833776143, 2), (71, 1, 2), (73, 1, 2),
  (79, 35509, 2), (83, 1, 2), (89, 65099, 2), (97, 1, 2), (101, 1, 2), (103, 1, 0),
  (107, 10223, 0), (109, 35509, 0), (113, 1, 0), (127, 1, 0), (131, 1, 0), (137, 1, 0),
  (139, 1, 0), (149, 3229, 0), (151, 3229, 0), (157, 1, 0), (163, 2153, 0), (167, 3229, 0),
  (173, 1, 0), (179, 13451, 0), (181, 5381, 0), (191, 1, 0), (193, 3767, 0), (197, 3767, 0),
  (199, 13451, 0), (211, 11299, 0), (223, 5381, 0), (227, 2617141742203, 0), (229, 1, 0),
  (233, 1, 0), (239, 2153, 0), (241, 1, 0), (251, 1, 0), (257, 1, 0), (263, 1, 0), (269, 1, 2),
  (271, 1, 0), (277, 2153, 0), (281, 3229, 0), (283, 3767, 0), (293, 3229, 0), (307, 2153, 0),
  (311, 1, 0), (313, 3229, 0), (317, 1, 0), (331, 5381, 0), (337, 22010119, 0), (347, 2153, 0),
  (349, 1, 0), (353, 1, 0), (359, 1, 0), (367, 13451, 0), (373, 1, 0), (379, 3229, 0),
  (383, 1, 0), (389, 1, 0), (397, 1, 0), (401, 1, 0), (409, 65099, 0), (419, 3767, 0),
  (421, 6952037, 0), (431, 10223, 0), (433, 2153, 0), (439, 1, 0), (443, 1, 0), (449, 1, 0),
  (457, 1, 0), (461, 1, 0), (463, 1, 0), (467, 13451, 0), (479, 1, 0), (487, 3767, 0),
  (491, 1, 0), (499, 1, 0), (503, 108139, 0), (509, 10223, 0), (521, 8609, 0), (523, 1, 0),
  (541, 1, 0), (547, 1, 0), (557, 1, 0), (563, 108139, 0), (569, 1, 0), (571, 1, 0), (577, 1, 0),
  (587, 1, 0), (593, 80701, 0), (599, 1, 0)]

/-- The walk accepts `rows269`. -/
theorem walk_269 : walk 269 1 1 rows269 = true := by decide +kernel

/-- `rows269` covers every odd prime up to `600`. -/
theorem cover_269 : coverOK 600 rows269 = true := by decide +kernel

/-- Cap test, special prime `1` modulo `269`. -/
theorem capE_269 :
    capOKT 600 7 2 rows269 [269] (((2 * 269 + 1 : ℕ) : ℚ) / ((2 * 269 : ℕ) : ℚ)) = true := by
  decide +kernel

/-- Cap test, special prime `5`. -/
theorem capF_269 : capOKT 600 (7 - 1) 1 rows269 [3, 269] (5 / 4) = true := by
  decide +kernel

/-- Cap test, special prime at least `13`, not `1` modulo `269` and not `269`. -/
theorem capG_269 : capOKT 600 (7 - 1) 1 rows269 [269] (13 / 12) = true := by
  decide +kernel

/-- Cap test, special prime `269`. -/
theorem capS_269 :
    capOKT 600 6 1 rows269 [3, 5] (((269 : ℕ) : ℚ) / (((269 : ℕ) : ℚ) - 1)) = true := by
  decide +kernel

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the prime `269` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special exponent free) and `269` is not the special prime, then the
Euler index has at least eight prime factors. Nothing is proved for an Euler index with
8 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_269_of_ne
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 269 ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 269 ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne (k := 7) (B := 600)
    (DE := 10) (tE := 2) (DF := 22) (tF := 1) h hq hN hqm
    (by norm_num) (by norm_num)
    hlq
    hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    PrivParts.walk_269 PrivParts.cover_269 PrivParts.capE_269 PrivParts.capF_269
    PrivParts.capG_269

/-- If the prime `269` is the special prime of an odd perfect number and divides `e + 1` for
every ordinary exponent `e` (exponents may differ, special exponent free), then the Euler
index has at least seven prime factors. Nothing is proved for an Euler index with
7 or more prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_269_of_eq
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hlq : 269 = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 269 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card :=
  succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq (k := 6) (B := 600)
    (D := 22) (t := 1) (mand := [3, 5]) h hq hN hqm
    (by norm_num) hlq hdiv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide)
    PrivParts.walk_269 PrivParts.cover_269 PrivParts.capS_269

/-- If the prime `269` divides `e + 1` for every ordinary exponent `e` of an odd perfect number
(exponents may differ, special prime and special exponent free), then the Euler index has at
least seven prime factors. Nothing is proved for an Euler index with 7 or more
prime factors; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_269
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 269 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hlq : 269 = q
  · have := seven_le_card_primeFactors_eulerIndex_of_common_index_269_of_eq h hq hN hqm hlq hdiv
    omega
  · have := eight_le_card_primeFactors_eulerIndex_of_common_index_269_of_ne h hq hN hqm hlq hdiv
    omega

end OddPerfect

#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_269_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_269_of_eq
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_269
