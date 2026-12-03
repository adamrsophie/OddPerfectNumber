import OddPerfect.OrdinaryCutResidual

/-!
# Special component 29: every cut of the ordinary part has a crossing divisor

If N = 29 m^2 is odd perfect with 29 not dividing m and m^2 = U V with U, V coprime and both
greater than 1, then U and σ(V) have a common prime factor. Proof: otherwise the residual cut
gives an odd t with 15 < t < 29, 15 σ(U) = t U and t σ(V) = 29 V; each of
t = 17, 19, 21, 23, 25, 27 forces a small square into U or V whose abundancy is already too
large. The statement concerns one special component; it does not exclude it, and the
ordinary rows may still form cycles.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma oc29_sigma_prime_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]

private lemma oc29_sigma_225 : σ 1 225 = 403 := calc
  _ = σ 1 ((3 : ℕ) ^ 2 * 5 ^ 2) := rfl
  _ = σ 1 ((3 : ℕ) ^ 2) * σ 1 ((5 : ℕ) ^ 2) :=
    isMultiplicative_sigma.map_mul_of_coprime (by decide)
  _ = _ := by
    rw [oc29_sigma_prime_sq Nat.prime_three, oc29_sigma_prime_sq Nat.prime_five]
    norm_num

/-- Cross multiplied abundancy monotonicity along divisibility. -/
private lemma oc29_le_of_dvd {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    σ 1 d * n ≤ σ 1 n * d := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have h := abundancy_le_of_dvd hn hd
  rw [abundancy, abundancy, div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd0)
    (by exact_mod_cast Nat.pos_of_ne_zero hn)] at h
  exact_mod_cast h

/-- A prime dividing one side of a coprime cut of a square divides it squared. -/
private lemma oc29_sq_dvd {m U V p : ℕ} (hp : p.Prime) (hUV : m ^ 2 = U * V)
    (hcop : Nat.Coprime U V) (hpU : p ∣ U) : p ^ 2 ∣ U := by
  have hpm : p ∣ m := hp.dvd_of_dvd_pow (hUV ▸ hpU.mul_right V)
  have hpV : Nat.Coprime (p ^ 2) V := by
    refine Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr fun hV => ?_)
    have hd := Nat.dvd_gcd hpU hV
    rw [show Nat.gcd U V = 1 from hcop] at hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hd)
  exact hpV.dvd_of_dvd_mul_right (hUV ▸ pow_dvd_pow_of_dvd hpm 2)

private lemma oc29_special_cut {N m U V : ℕ} (hN : N = 29 ^ 1 * m ^ 2) (hm : ¬ 29 ∣ m)
    (hUV : m ^ 2 = U * V) : N = 29 * U * V ∧ Nat.Coprime 29 U ∧ Nat.Coprime 29 V := by
  have hp : Nat.Prime 29 := by decide
  have hm2 : ¬ 29 ∣ m ^ 2 := fun hd => hm (hp.dvd_of_dvd_pow hd)
  refine ⟨by rw [hN, pow_one, hUV, mul_assoc], hp.coprime_iff_not_dvd.mpr ?_,
    hp.coprime_iff_not_dvd.mpr ?_⟩
  · exact fun hd => hm2 (hUV ▸ hd.mul_right V)
  · exact fun hd => hm2 (hUV ▸ hd.mul_left U)

private lemma oc29_sigma_29 : σ 1 29 = 2 * 15 := calc
  _ = σ 1 ((29 : ℕ) ^ 1) := by rw [pow_one]
  _ = ∑ i ∈ Finset.range (1 + 1), (29 : ℕ) ^ i := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 29)]
  _ = _ := by decide

/-- The left cases: `15 σ(U) = t U` with `t` prime to 15 forces `225 ∣ U`. -/
private lemma oc29_left_case {m U V t : ℕ} (hUV : m ^ 2 = U * V) (hcop : Nat.Coprime U V)
    (hU : 1 < U) (htu : 15 * σ 1 U = t * U) (h3 : Nat.Coprime 3 t) (h5 : Nat.Coprime 5 t)
    (ht : t ≤ 23) : False := by
  have h3U : 3 ∣ U := h3.dvd_of_dvd_mul_right ⟨5 * σ 1 U, by rw [mul_comm U t, ← htu]; ring⟩
  have h5U : 5 ∣ U := h5.dvd_of_dvd_mul_right ⟨3 * σ 1 U, by rw [mul_comm U t, ← htu]; ring⟩
  have h225 : 225 ∣ U := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
    (oc29_sq_dvd Nat.prime_three hUV hcop h3U) (oc29_sq_dvd Nat.prime_five hUV hcop h5U)
  have hle := oc29_le_of_dvd (by omega) h225
  rw [oc29_sigma_225] at hle
  have htU := Nat.mul_le_mul_right U ht
  omega

/-- If `N = 29 m ^ 2` is odd perfect with `29` not dividing `m`, and `m ^ 2 = U V` is a cut
into coprime factors both greater than one, then `U` and `σ(V)` are not coprime.
No published source was checked; novelty not verified. -/
theorem not_coprime_sigma_of_special_twenty_nine_one {N m U V : ℕ} (h : OddPerfect N)
    (hN : N = 29 ^ 1 * m ^ 2) (hm : ¬ 29 ∣ m) (hUV : m ^ 2 = U * V) (hcop : Nat.Coprime U V)
    (hU : 1 < U) (hV : 1 < V) : ¬ Nat.Coprime U (σ 1 V) := by
  intro hcross
  obtain ⟨hform, hAU, hAV⟩ := oc29_special_cut hN hm hUV
  obtain ⟨t, hlo, hhi, htu, htv, -⟩ := exists_residual_cut_of_coprime
    (g := 2) (H := 15) (Q := 29) h hform hAU hAV hcop hU hV oc29_sigma_29 (by decide) hcross
  have hVodd : Odd V := h.odd.of_dvd_nat ⟨29 * U, hform.trans (mul_comm _ _)⟩
  have ht : t % 2 = 1 := by
    have hprod := Nat.odd_mul.mpr ⟨(by decide : Odd 29), hVodd⟩
    rw [← htv] at hprod
    exact Nat.odd_iff.mp (Nat.odd_mul.mp hprod).1
  have hVU : m ^ 2 = V * U := by rw [hUV, mul_comm]
  have hcases : t = 17 ∨ t = 19 ∨ t = 23 ∨ t = 21 ∨ t = 27 ∨ t = 25 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact oc29_left_case hUV hcop hU htu (by decide) (by decide) (by decide)
  · exact oc29_left_case hUV hcop hU htu (by decide) (by decide) (by decide)
  · exact oc29_left_case hUV hcop hU htu (by decide) (by decide) (by decide)
  · have h3 : 3 ∣ V :=
      (by decide : Nat.Coprime 3 29).dvd_of_dvd_mul_right ⟨7 * σ 1 V, by omega⟩
    have hle := oc29_le_of_dvd (by omega) (oc29_sq_dvd Nat.prime_three hVU hcop.symm h3)
    rw [oc29_sigma_prime_sq Nat.prime_three] at hle
    norm_num at hle
    omega
  · have h3 : 3 ∣ V :=
      (by decide : Nat.Coprime 3 29).dvd_of_dvd_mul_right ⟨9 * σ 1 V, by omega⟩
    have hle := oc29_le_of_dvd (by omega) (oc29_sq_dvd Nat.prime_three hVU hcop.symm h3)
    rw [oc29_sigma_prime_sq Nat.prime_three] at hle
    norm_num at hle
    omega
  · have h5 : 5 ∣ V :=
      (by decide : Nat.Coprime 5 29).dvd_of_dvd_mul_right ⟨5 * σ 1 V, by omega⟩
    have hle := oc29_le_of_dvd (by omega) (oc29_sq_dvd Nat.prime_five hVU hcop.symm h5)
    rw [oc29_sigma_prime_sq Nat.prime_five] at hle
    norm_num at hle
    omega

end OddPerfect

#print axioms OddPerfect.not_coprime_sigma_of_special_twenty_nine_one
