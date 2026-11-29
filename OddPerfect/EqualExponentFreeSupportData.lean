import OddPerfect.EqualExponentFreeSupport

/-!
# Equal exponents: row pieces free of the special prime and of the index prime (data)

Instances of `FreeSupport.freeCheck_sound` and `FreeSupport.satCheck_sound` for the index
primes `l = 179, 223, 263, 271`. Write `R_l(x) = ∑ i < l, x ^ i = (x ^ l - 1) / (x - 1)`; the
data are written as kernel expressions (`FreeSupport.rowE`), cofactors as quotients, and only
the kernel check below is trusted.

* Seeds: `R_l(l)` is not a prime power for `l = 179, 223, 263` (witness base `2`).
* `l = 271`: `4337` is prime and divides `R_271(271)`; the pieces `4337`, `R_271(271) / 4337`
  and `R_271(4337) / 271` give the count `1 + 2 + 2 = 5`.
* `l = 179`, source `3`: the pieces `359`, `56207`, `100957` and the cofactor of `R_179(3)`.
* `l = 179`, source `7`: `R_179(179)`, `41887` and the cofactor of `R_179(7)`.
* `l = 263`, source `3`: `R_263(263)`, `53653` and `R_263(3) / (53653 * 78901)`.
* Saturation for `(l, s) = (223, 3), (223, 7), (263, 7)`: `R_l(l)` and `R_l(s)` count `4`, and
  every other prime `p < 2000` would add `R_l(p)` (or `R_l(p) / l`).

Every statement is conditional: on the size of `q`, on `ω(J) ≤ 5`, on `¬ l ∣ a + 1`, and where
stated on a small prime dividing `N`. None of them excludes the family. Restricted to the
family where every ordinary exponent equals `l - 1`; the special exponent and the number of
prime factors of the Euler index stay unbounded in general; the family is not excluded.
Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect

open OddPerfect.EqCount (weight witnessOK weight_le)
open OddPerfect.EqSupport (Good)
open OddPerfect.FreeSupport

/-! ## Seeds -/

/-- `R_179(179)` is not a prime power. -/
theorem two_le_card_primeFactors_seed_179 :
    2 ≤ (∑ i ∈ Finset.range 179, 179 ^ i).primeFactors.card := by
  rw [Nat.geomSum_eq (m := 179) (by norm_num) 179]
  have h1 : 1 < (179 ^ 179 - 1) / (179 - 1) := by decide +kernel
  have hw : witnessOK ((179 ^ 179 - 1) / (179 - 1)) 2 = true := by decide +kernel
  calc 2 = weight 2 := rfl
    _ ≤ _ := weight_le h1 hw

/-- `R_223(223)` is not a prime power. -/
theorem two_le_card_primeFactors_seed_223 :
    2 ≤ (∑ i ∈ Finset.range 223, 223 ^ i).primeFactors.card := by
  rw [Nat.geomSum_eq (m := 223) (by norm_num) 223]
  have h1 : 1 < (223 ^ 223 - 1) / (223 - 1) := by decide +kernel
  have hw : witnessOK ((223 ^ 223 - 1) / (223 - 1)) 2 = true := by decide +kernel
  calc 2 = weight 2 := rfl
    _ ≤ _ := weight_le h1 hw

/-- `R_263(263)` is not a prime power. -/
theorem two_le_card_primeFactors_seed_263 :
    2 ≤ (∑ i ∈ Finset.range 263, 263 ^ i).primeFactors.card := by
  rw [Nat.geomSum_eq (m := 263) (by norm_num) 263]
  have h1 : 1 < (263 ^ 263 - 1) / (263 - 1) := by decide +kernel
  have hw : witnessOK ((263 ^ 263 - 1) / (263 - 1)) 2 = true := by decide +kernel
  calc 2 = weight 2 := rfl
    _ ≤ _ := weight_le h1 hw

/-! ## Certificates -/

/-- Pieces for `l = 271`. -/
def pieces271 : List (ℕ × ℕ × ℕ) :=
  [(271, 4337, 0), (271, rowE 271 271 / 4337, 2), (4337, rowE 271 4337 / 271, 2)]

/-- The kernel accepts the pieces `pieces271`. -/
theorem check271 : freeCheck 271 (10 ^ 1000) pieces271 = true := by decide +kernel

/-- Pieces for `l = 179` and the source `3`. -/
def pieces179_3 : List (ℕ × ℕ × ℕ) :=
  [(3, 359, 0), (3, 56207, 0), (3, 100957, 0),
   (3, rowE 179 3 / (359 * 56207 * 100957), 2)]

/-- The kernel accepts the pieces `pieces179_3`. -/
theorem check179_3 : freeCheck 179 (10 ^ 500) pieces179_3 = true := by decide +kernel

/-- Pieces for `l = 179` and the source `7`. -/
def pieces179_7 : List (ℕ × ℕ × ℕ) :=
  [(179, rowE 179 179, 2), (7, 41887, 0), (7, rowE 179 7 / 41887, 2)]

/-- The kernel accepts the pieces `pieces179_7`. -/
theorem check179_7 : freeCheck 179 (10 ^ 500) pieces179_7 = true := by decide +kernel

/-- Pieces for `l = 263` and the source `3`. -/
def pieces263_3 : List (ℕ × ℕ × ℕ) :=
  [(263, rowE 263 263, 2), (3, 53653, 0), (3, rowE 263 3 / (53653 * 78901), 2)]

/-- The kernel accepts the pieces `pieces263_3`. -/
theorem check263_3 : freeCheck 263 (10 ^ 900) pieces263_3 = true := by decide +kernel

/-- Saturation prefix for `l = 223` and the source `3`. -/
def pre223_3 : List (ℕ × ℕ × ℕ) := [(223, rowE 223 223, 2), (3, rowE 223 3, 2)]

/-- The kernel accepts the saturation certificate with prefix `pre223_3`. -/
theorem sat223_3 : satCheck 223 3 (10 ^ 900) 2000 pre223_3 = true := by decide +kernel

/-- Saturation prefix for `l = 223` and the source `7`. -/
def pre223_7 : List (ℕ × ℕ × ℕ) := [(223, rowE 223 223, 2), (7, rowE 223 7, 2)]

/-- The kernel accepts the saturation certificate with prefix `pre223_7`. -/
theorem sat223_7 : satCheck 223 7 (10 ^ 900) 2000 pre223_7 = true := by decide +kernel

/-- Saturation prefix for `l = 263` and the source `7`. -/
def pre263_7 : List (ℕ × ℕ × ℕ) := [(263, rowE 263 263, 2), (7, rowE 263 7, 2)]

/-- The kernel accepts the saturation certificate with prefix `pre263_7`. -/
theorem sat263_7 : satCheck 263 7 (10 ^ 900) 2000 pre263_7 = true := by decide +kernel

/-! ## The index prime 271 -/

/-- In the family where every ordinary exponent equals `271 - 1`, with `271 ∤ a + 1`, at most
five prime factors of the Euler index and `q > 10 ^ 1000`: a contradiction. Conditional on
the size of `q`, on `ω(J) ≤ 5` and on `¬ 271 ∣ a + 1`; the family is not excluded. The special
exponent and the number of prime factors of the Euler index stay unbounded in general.
Restricted result; no published source was checked; novelty not verified. -/
theorem false_of_index_271 {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : (271 : ℕ).Prime) (hl2 : (271 : ℕ) ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 271 - 1)
    (hla : ¬ 271 ∣ a + 1) (hJ : (eulerIndex q a m).primeFactors.card ≤ 5)
    (hB : 10 ^ 1000 < q) : False := by
  have hl' : Good N q 271 :=
    good_index h hq hN hqm hl hl2 hexp (lt_trans (by decide +kernel) hB)
  have h4337 : Good N q 4337 :=
    good_of_row (p := 271) (t := 4337) h hl hexp hl' (by norm_num) (by norm_num)
      (lt_trans (by decide +kernel) hB) (by decide +kernel)
  refine freeCheck_sound h hq hN hqm hl hl2 hexp hla hJ hB ?_ check271
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hl'
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hl'
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h4337
  · simp at hx

/-! ## Small primes for the index prime 179 -/

/-- In the family where every ordinary exponent equals `179 - 1`, with `179 ∤ a + 1`, at most
five prime factors of the Euler index and `q > 10 ^ 500`: `3 ∤ N`. Conditional on the size of
`q`, on `ω(J) ≤ 5` and on `¬ 179 ∣ a + 1`; the family is not excluded. The special exponent
and the number of prime factors of the Euler index stay unbounded in general. Restricted
result; no published source was checked; novelty not verified. -/
theorem not_three_dvd_of_index_179 {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : (179 : ℕ).Prime) (hl2 : (179 : ℕ) ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 179 - 1)
    (hla : ¬ 179 ∣ a + 1) (hJ : (eulerIndex q a m).primeFactors.card ≤ 5)
    (hB : 10 ^ 500 < q) : ¬ 3 ∣ N := by
  intro h3
  have hq3 : 3 < q := lt_trans (by decide +kernel) hB
  have hs : Good N q 3 := ⟨Nat.prime_three, h3, hq3.ne⟩
  refine freeCheck_sound h hq hN hqm hl hl2 hexp hla hJ hB ?_ check179_3
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  · simp at hx

/-- In the family where every ordinary exponent equals `179 - 1`, with `179 ∤ a + 1`, at most
five prime factors of the Euler index and `q > 10 ^ 500`: `7 ∤ N`. Conditional on the size of
`q`, on `ω(J) ≤ 5` and on `¬ 179 ∣ a + 1`; the family is not excluded. The special exponent
and the number of prime factors of the Euler index stay unbounded in general. Restricted
result; no published source was checked; novelty not verified. -/
theorem not_seven_dvd_of_index_179 {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : (179 : ℕ).Prime) (hl2 : (179 : ℕ) ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 179 - 1)
    (hla : ¬ 179 ∣ a + 1) (hJ : (eulerIndex q a m).primeFactors.card ≤ 5)
    (hB : 10 ^ 500 < q) : ¬ 7 ∣ N := by
  intro h7
  have hl' : Good N q 179 :=
    good_index h hq hN hqm hl hl2 hexp (lt_trans (by decide +kernel) hB)
  have hq7 : 7 < q := lt_trans (by decide +kernel) hB
  have hs : Good N q 7 := ⟨by norm_num, h7, hq7.ne⟩
  refine freeCheck_sound h hq hN hqm hl hl2 hexp hla hJ hB ?_ check179_7
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hl'
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  · simp at hx

/-! ## The index prime 263 -/

/-- In the family where every ordinary exponent equals `263 - 1`, with `263 ∤ a + 1`, at most
five prime factors of the Euler index and `q > 10 ^ 900`: `3 ∤ N`. Conditional on the size of
`q`, on `ω(J) ≤ 5` and on `¬ 263 ∣ a + 1`; the family is not excluded. The special exponent
and the number of prime factors of the Euler index stay unbounded in general. Restricted
result; no published source was checked; novelty not verified. -/
theorem not_three_dvd_of_index_263 {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : (263 : ℕ).Prime) (hl2 : (263 : ℕ) ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 263 - 1)
    (hla : ¬ 263 ∣ a + 1) (hJ : (eulerIndex q a m).primeFactors.card ≤ 5)
    (hB : 10 ^ 900 < q) : ¬ 3 ∣ N := by
  intro h3
  have hl' : Good N q 263 :=
    good_index h hq hN hqm hl hl2 hexp (lt_trans (by decide +kernel) hB)
  have hq3 : 3 < q := lt_trans (by decide +kernel) hB
  have hs : Good N q 3 := ⟨Nat.prime_three, h3, hq3.ne⟩
  refine freeCheck_sound h hq hN hqm hl hl2 hexp hla hJ hB ?_ check263_3
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hl'
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  · simp at hx

/-! ## Saturation -/

/-- In the family where every ordinary exponent equals `223 - 1`, with `223 ∤ a + 1`, at most
five prime factors of the Euler index, `q > 10 ^ 900` and `3 ∣ N`: every prime factor of `N`
other than `q` is `3`, `223` or at least `2000`. Conditional on the size of `q`, on
`ω(J) ≤ 5`, on `¬ 223 ∣ a + 1` and on `3 ∣ N`; the family is not excluded. The special
exponent and the number of prime factors of the Euler index stay unbounded in general.
Restricted result; no published source was checked; novelty not verified. -/
theorem ordinary_small_of_index_223_three {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : (223 : ℕ).Prime) (hl2 : (223 : ℕ) ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 223 - 1)
    (hla : ¬ 223 ∣ a + 1) (hJ : (eulerIndex q a m).primeFactors.card ≤ 5)
    (hB : 10 ^ 900 < q) (h3 : 3 ∣ N) :
    ∀ p ∈ N.primeFactors, p ≠ q → p = 3 ∨ p = 223 ∨ 2000 ≤ p := by
  have hl' : Good N q 223 :=
    good_index h hq hN hqm hl hl2 hexp (lt_trans (by decide +kernel) hB)
  have hq3 : 3 < q := lt_trans (by decide +kernel) hB
  have hs : Good N q 3 := ⟨Nat.prime_three, h3, hq3.ne⟩
  refine satCheck_sound h hq hN hqm hl hl2 hexp hla hJ hB ?_ sat223_3
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hl'
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  · simp at hx

/-- In the family where every ordinary exponent equals `223 - 1`, with `223 ∤ a + 1`, at most
five prime factors of the Euler index, `q > 10 ^ 900` and `7 ∣ N`: every prime factor of `N`
other than `q` is `7`, `223` or at least `2000`. Conditional on the size of `q`, on
`ω(J) ≤ 5`, on `¬ 223 ∣ a + 1` and on `7 ∣ N`; the family is not excluded. The special
exponent and the number of prime factors of the Euler index stay unbounded in general.
Restricted result; no published source was checked; novelty not verified. -/
theorem ordinary_small_of_index_223_seven {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : (223 : ℕ).Prime) (hl2 : (223 : ℕ) ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 223 - 1)
    (hla : ¬ 223 ∣ a + 1) (hJ : (eulerIndex q a m).primeFactors.card ≤ 5)
    (hB : 10 ^ 900 < q) (h7 : 7 ∣ N) :
    ∀ p ∈ N.primeFactors, p ≠ q → p = 7 ∨ p = 223 ∨ 2000 ≤ p := by
  have hl' : Good N q 223 :=
    good_index h hq hN hqm hl hl2 hexp (lt_trans (by decide +kernel) hB)
  have hq7 : 7 < q := lt_trans (by decide +kernel) hB
  have hs : Good N q 7 := ⟨by norm_num, h7, hq7.ne⟩
  refine satCheck_sound h hq hN hqm hl hl2 hexp hla hJ hB ?_ sat223_7
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hl'
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  · simp at hx

/-- In the family where every ordinary exponent equals `263 - 1`, with `263 ∤ a + 1`, at most
five prime factors of the Euler index, `q > 10 ^ 900` and `7 ∣ N`: every prime factor of `N`
other than `q` is `7`, `263` or at least `2000`. Conditional on the size of `q`, on
`ω(J) ≤ 5`, on `¬ 263 ∣ a + 1` and on `7 ∣ N`; the family is not excluded. The special
exponent and the number of prime factors of the Euler index stay unbounded in general.
Restricted result; no published source was checked; novelty not verified. -/
theorem ordinary_small_of_index_263_seven {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : (263 : ℕ).Prime) (hl2 : (263 : ℕ) ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 263 - 1)
    (hla : ¬ 263 ∣ a + 1) (hJ : (eulerIndex q a m).primeFactors.card ≤ 5)
    (hB : 10 ^ 900 < q) (h7 : 7 ∣ N) :
    ∀ p ∈ N.primeFactors, p ≠ q → p = 7 ∨ p = 263 ∨ 2000 ≤ p := by
  have hl' : Good N q 263 :=
    good_index h hq hN hqm hl hl2 hexp (lt_trans (by decide +kernel) hB)
  have hq7 : 7 < q := lt_trans (by decide +kernel) hB
  have hs : Good N q 7 := ⟨by norm_num, h7, hq7.ne⟩
  refine satCheck_sound h hq hN hqm hl hl2 hexp hla hJ hB ?_ sat263_7
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hl'
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  · simp at hx

end OddPerfect

#print axioms OddPerfect.two_le_card_primeFactors_seed_179
#print axioms OddPerfect.two_le_card_primeFactors_seed_223
#print axioms OddPerfect.two_le_card_primeFactors_seed_263
#print axioms OddPerfect.check271
#print axioms OddPerfect.check179_3
#print axioms OddPerfect.check179_7
#print axioms OddPerfect.check263_3
#print axioms OddPerfect.sat223_3
#print axioms OddPerfect.sat223_7
#print axioms OddPerfect.sat263_7
#print axioms OddPerfect.false_of_index_271
#print axioms OddPerfect.not_three_dvd_of_index_179
#print axioms OddPerfect.not_seven_dvd_of_index_179
#print axioms OddPerfect.not_three_dvd_of_index_263
#print axioms OddPerfect.ordinary_small_of_index_223_three
#print axioms OddPerfect.ordinary_small_of_index_223_seven
#print axioms OddPerfect.ordinary_small_of_index_263_seven
