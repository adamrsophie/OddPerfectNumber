import OddPerfect.EulerPart

/-!
# Coprime cuts of the ordinary part for special component five

A statement about a hypothetical odd perfect number
with special component 5 to the power 1; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma ordinary_cut_five_lt_sigma {n : ℕ} (hn : 1 < n) : n < σ 1 n := by
  have hn0 : n ≠ 0 := by omega
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩
  have hnn : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩
  have hmem : n ∈ n.divisors.erase 1 := Finset.mem_erase.mpr ⟨hn.ne', hnn⟩
  have hsum : n ≤ ∑ d ∈ n.divisors.erase 1, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) hmem
  rw [sigma_one_apply, ← Finset.sum_erase_add _ _ h1]
  omega

/-- For special component `5 ^ 1`, across a coprime cut of the ordinary part a prime
of `U` divides the divisor sum of `V`.
Restricted result; no published source was checked; novelty not verified. -/
theorem not_coprime_sigma_of_special_five_one {N m U V : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ 1 * m ^ 2) (hm : ¬ 5 ∣ m) (hUV : m ^ 2 = U * V) (hcop : Nat.Coprime U V)
    (hU : 1 < U) (hV : 1 < V) : ¬ Nat.Coprime U (σ 1 V) := by
  have hform : N = 5 ^ 1 * (U * V) := by rw [hN, hUV]
  have hcopFive : Nat.Coprime (5 ^ 1) (U * V) := by
    rw [← hUV]
    exact (Nat.prime_five.coprime_iff_not_dvd.mpr hm).pow 1 2
  have hfive : σ 1 ((5 : ℕ) ^ 1) = 6 := calc
    _ = ∑ i ∈ Finset.range (1 + 1), (5 : ℕ) ^ i := by
      rw [sigma_one_apply_prime_pow Nat.prime_five]
    _ = 6 := by decide
  have hscaled : 6 * (σ 1 U * σ 1 V) = 10 * (U * V) := calc
    _ = σ 1 ((5 : ℕ) ^ 1) * (σ 1 U * σ 1 V) := by rw [hfive]
    _ = 2 * N := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime hcop,
        ← isMultiplicative_sigma.map_mul_of_coprime hcopFive, ← hform, h.sigma_eq]
    _ = _ := by
      rw [hform]
      ring
  have hprod : 3 * (σ 1 U * σ 1 V) = 5 * (U * V) := by omega
  intro hcross
  have hd : U ∣ (3 * σ 1 U) * σ 1 V := by
    rw [mul_assoc, hprod]
    refine ⟨5 * V, ?_⟩
    ring
  obtain ⟨k, hk⟩ := hcross.dvd_of_dvd_mul_right hd
  have hcancel : k * σ 1 V = 5 * V := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < U)
    calc
      U * (k * σ 1 V) = (3 * σ 1 U) * σ 1 V := by rw [hk, mul_assoc]
      _ = 5 * (U * V) := by rw [mul_assoc, hprod]
      _ = U * (5 * V) := by ring
  have hk_gt : 3 < k := by
    apply Nat.lt_of_mul_lt_mul_right (a := U)
    calc
      3 * U < 3 * σ 1 U :=
        Nat.mul_lt_mul_of_pos_left (ordinary_cut_five_lt_sigma hU) (by decide)
      _ = k * U := hk.trans (mul_comm U k)
  have hk_lt : k < 5 := by
    by_contra hlt
    have hle := Nat.mul_le_mul_right (σ 1 V) (show 5 ≤ k by omega)
    rw [hcancel] at hle
    have hstrict := Nat.mul_lt_mul_of_pos_left (ordinary_cut_five_lt_sigma hV)
      (show 0 < (5 : ℕ) by decide)
    exact (not_lt_of_ge hle) hstrict
  have hk4 : k = 4 := by omega
  rw [hk4] at hcancel
  have htwo : 2 ∣ V := ⟨2 * σ 1 V - 2 * V, by omega⟩
  have hVN : V ∣ N := by
    rw [hform]
    refine ⟨5 * U, ?_⟩
    ring
  exact h.not_two_dvd (htwo.trans hVN)

end OddPerfect

#print axioms OddPerfect.not_coprime_sigma_of_special_five_one
