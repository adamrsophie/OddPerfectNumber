import OddPerfect.ReceiverSqueeze
import OddPerfect.DefectRules
import OddPerfect.RadicalDefect
import OddPerfect.Euler

/-!
# Two rows of different lengths at 13 and 131 force the special component 5

A fixture for rows of two different lengths; no common index divisor is assumed. Let `N` be an
odd perfect number with `3 ∣ v_13(N) + 1` and `5 ∣ v_131(N) + 1`. Then
`1 + 13 + 13 ^ 2 = 3 * 61` and `1 + 131 + ... + 131 ^ 4 = 5 * 61 * 973001` divide `σ(N) = 2N`,
so `3`, `5`, `61` divide `N`. With `v_3(N) ≥ 2` and `v_13(N) ≥ 2`, the exponent `v_5(N) ≥ 4`
gives the divisor `3^2 * 5^4 * 13^2 * 61 * 131` of abundancy above 2, the exponent
`v_5(N) = 2` forces `31 ∣ N` and the divisor `3^2 * 5^2 * 13^2 * 31 * 61 * 131` of abundancy
above 2, and `v_5(N) = 3` is odd but not `1` mod `4`. So `v_5(N) = 1`
(`factorization_five_eq_one_of_rows_thirteen`) and `5` is the special prime
(`even_factorization_of_rows_thirteen`). The case `5 ‖ N` is not excluded.

Restricted result; no published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- An odd divisor of a full row `1 + p + ... + p ^ (l - 1)` with `l ∣ v_p(N) + 1` divides `N`. -/
private theorem mrt_dvd_of_row {N p l r : ℕ} (h : OddPerfect N) (hl : l.Prime) (hp : p.Prime)
    (hle : l ∣ N.factorization p + 1) (hr : r ∣ ∑ i ∈ Finset.range l, p ^ i)
    (hr2 : Nat.Coprime r 2) : r ∣ N := by
  have h1 := (hr.trans (Squeeze.R_dvd_sigma hl hp hle)).trans
    (Squeeze.sigma_component_dvd h.ne_zero hp)
  rw [h.sigma_eq] at h1
  exact Nat.Coprime.dvd_of_dvd_mul_left hr2 h1

private theorem mrt_one_le {N p : ℕ} (h : OddPerfect N) (hp : p.Prime) (hd : p ∣ N) :
    1 ≤ N.factorization p :=
  (hp.dvd_iff_one_le_factorization h.ne_zero).mp hd

/-- An odd perfect number with `3 ∣ v_13(N) + 1` and `5 ∣ v_131(N) + 1` has `v_5(N) = 1`.
A fixture for rows of two different lengths (no common index divisor is assumed); the case
`5 ‖ N` is not excluded. Restricted result; no published source was checked; novelty not
verified. -/
theorem factorization_five_eq_one_of_rows_thirteen {N : ℕ} (h : OddPerfect N)
    (h13 : 3 ∣ N.factorization 13 + 1) (h131 : 5 ∣ N.factorization 131 + 1) :
    N.factorization 5 = 1 := by
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p31 : Nat.Prime 31 := by norm_num
  have p61 : Nat.Prime 61 := by norm_num
  have p131 : Nat.Prime 131 := by norm_num
  have d3 : 3 ∣ N := mrt_dvd_of_row h p3 p13 h13
    (by norm_num [Finset.sum_range_succ]) (by norm_num)
  have d61 : 61 ∣ N := mrt_dvd_of_row h p3 p13 h13
    (by norm_num [Finset.sum_range_succ]) (by norm_num)
  have d5 : 5 ∣ N := mrt_dvd_of_row h p5 p131 h131
    (by norm_num [Finset.sum_range_succ]) (by norm_num)
  have e61 := mrt_one_le h p61 d61
  have e5 := mrt_one_le h p5 d5
  have e13 : 2 ≤ N.factorization 13 := by omega
  have e131 : 4 ≤ N.factorization 131 := by omega
  have e3 : 2 ≤ N.factorization 3 := by
    have hm : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨p3, d3, h.ne_zero⟩
    rcases exponent_even_or_special h hm with ⟨_, h2⟩ | ⟨h4, _⟩
    · exact h2
    · norm_num at h4
  have hcase : N.factorization 5 = 1 ∨ N.factorization 5 = 2 ∨ 4 ≤ N.factorization 5 := by
    have hm : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨p5, d5, h.ne_zero⟩
    rcases exponent_even_or_special h hm with ⟨⟨k, hk⟩, h2⟩ | ⟨_, h4⟩ <;> omega
  rcases hcase with h1 | h2 | h4
  · exact h1
  · exfalso
    have d31 : 31 ∣ N := mrt_dvd_of_row h p3 p5 (by omega)
      (by norm_num [Finset.sum_range_succ]) (by norm_num)
    have e31 := mrt_one_le h p31 d31
    have hle := prod_geom_sum_le_two_mul_prod h (S := {3, 5, 13, 31, 61, 131})
      (f := fun p => if p = 3 then 2 else if p = 5 then 2 else if p = 13 then 2 else 1)
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption)
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> split_ifs <;> omega)
    norm_num [Finset.prod_insert, Finset.sum_range_succ] at hle
  · exfalso
    have hle := prod_geom_sum_le_two_mul_prod h (S := {3, 5, 13, 61, 131})
      (f := fun p => if p = 3 then 2 else if p = 5 then 4 else if p = 13 then 2 else 1)
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro p (rfl | rfl | rfl | rfl | rfl) <;> assumption)
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro p (rfl | rfl | rfl | rfl | rfl) <;> split_ifs <;> omega)
    norm_num [Finset.prod_insert, Finset.sum_range_succ] at hle

/-- Under the hypotheses of `factorization_five_eq_one_of_rows_thirteen`, `5` is the special
prime: every prime `p ≠ 5` has an even exponent in `N`. Restricted result; no published source
was checked; novelty not verified. -/
theorem even_factorization_of_rows_thirteen {N : ℕ} (h : OddPerfect N)
    (h13 : 3 ∣ N.factorization 13 + 1) (h131 : 5 ∣ N.factorization 131 + 1) :
    ∀ p : ℕ, p.Prime → p ≠ 5 → Even (N.factorization p) := by
  have h5 := factorization_five_eq_one_of_rows_thirteen h h13 h131
  obtain ⟨q, _, _, _, _, hev⟩ := exists_special_prime h
  by_cases hq5 : q = 5
  · subst hq5
    exact hev
  · have h5e := hev 5 (by norm_num) (Ne.symm hq5)
    rw [h5] at h5e
    exact absurd h5e Nat.not_even_one

end OddPerfect

#print axioms OddPerfect.factorization_five_eq_one_of_rows_thirteen
#print axioms OddPerfect.even_factorization_of_rows_thirteen
