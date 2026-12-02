import OddPerfect.OrdinaryCutFive

/-!
# Residuals across coprime cuts of an odd perfect number

These results concern a hypothetical odd perfect number and its coprime factors.
They give conditional restrictions on a cut and leave existence open.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma residual_core_ne_zero {N A U V : ℕ} (h : OddPerfect N)
    (hN : N = A * U * V) : A ≠ 0 := by
  intro hA
  apply h.ne_zero
  rw [hN, hA, zero_mul, zero_mul]

private lemma residual_right_odd {N A U V : ℕ} (h : OddPerfect N)
    (hN : N = A * U * V) : Odd V := by
  apply h.odd.of_dvd_nat
  exact ⟨A * U, hN.trans (mul_comm _ _)⟩

private lemma residual_lt_sigma {n : ℕ} (hn : 1 < n) : n < σ 1 n := by
  have hn0 : n ≠ 0 := by omega
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩
  have hnn : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
  have hmem : n ∈ n.divisors.erase 1 := Finset.mem_erase.mpr ⟨hn.ne', hnn⟩
  have hsum : n ≤ ∑ d ∈ n.divisors.erase 1, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) hmem
  rw [sigma_one_apply, ← Finset.sum_erase_add _ _ h1]
  omega

private lemma residual_balance {N A U V g H Q : ℕ} (h : OddPerfect N)
    (hN : N = A * U * V) (hAU : Nat.Coprime A U) (hAV : Nat.Coprime A V)
    (hUV : Nat.Coprime U V) (hH : σ 1 A = g * H) (hQ : 2 * A = g * Q) :
    H * σ 1 U * σ 1 V = Q * U * V := by
  have hA := residual_core_ne_zero h hN
  have hg : 0 < g := by
    by_contra! hle
    have hg0 : g = 0 := by omega
    rw [hg0, zero_mul] at hQ
    omega
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    g * (H * σ 1 U * σ 1 V) = σ 1 A * (σ 1 U * σ 1 V) := by rw [hH]; ring
    _ = 2 * N := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime hUV,
        ← isMultiplicative_sigma.map_mul_of_coprime (hAU.mul_right hAV),
        ← mul_assoc A U V, ← hN, h.sigma_eq]
    _ = (2 * A) * U * V := by rw [hN]; ring
    _ = g * (Q * U * V) := by rw [hQ]; ring

private lemma residual_dvd_mul_gcd {U X Y : ℕ} (hd : U ∣ X * Y) :
    U ∣ X * Nat.gcd U Y := by
  have hg := Nat.dvd_gcd (dvd_mul_left U X) hd
  rwa [Nat.gcd_mul_left] at hg

/-- A multiple of the cross gcd gives an integral residual strictly between the scaled
core coefficients for a coprime cut of a hypothetical odd perfect number.
Restricted result; no published source was checked; novelty not verified. -/
theorem exists_residual_cut_scaled {N A U V g H Q b : ℕ} (h : OddPerfect N)
    (hN : N = A * U * V) (hAU : Nat.Coprime A U) (hAV : Nat.Coprime A V)
    (hUV : Nat.Coprime U V) (hU : 1 < U) (hV : 1 < V) (hH : σ 1 A = g * H)
    (hQ : 2 * A = g * Q) (hb0 : 0 < b) (hb : Nat.gcd U (σ 1 V) ∣ b) :
    ∃ t, b * H < t ∧ t < b * Q ∧ b * H * σ 1 U = t * U ∧ t * σ 1 V = b * Q * V := by
  have hbalance := residual_balance h hN hAU hAV hUV hH hQ
  have hH0 : 0 < H := by
    by_contra! hle
    have hzero : H = 0 := by omega
    rw [hzero, mul_zero] at hH
    exact (sigma_pos 1 A (residual_core_ne_zero h hN)).ne' hH
  have hd : U ∣ (H * σ 1 U) * σ 1 V := by
    rw [hbalance]
    exact ⟨Q * V, by ring⟩
  have hscaled : U ∣ b * H * σ 1 U := by
    rw [show b * H * σ 1 U = (H * σ 1 U) * b by ring]
    obtain ⟨k, hk⟩ := hb
    refine (residual_dvd_mul_gcd hd).trans ⟨k, ?_⟩
    exact (congrArg ((H * σ 1 U) * ·) hk).trans (mul_assoc _ _ _).symm
  obtain ⟨t, ht⟩ := hscaled
  have htu : b * H * σ 1 U = t * U := ht.trans (mul_comm U t)
  have htv : t * σ 1 V = b * Q * V := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < U)
    calc
      U * (t * σ 1 V) = (b * H * σ 1 U) * σ 1 V := by rw [ht, mul_assoc]
      _ = b * (H * σ 1 U * σ 1 V) := by ring
      _ = b * (Q * U * V) := by rw [hbalance]
      _ = U * (b * Q * V) := by ring
  have hlo : b * H < t := by
    apply Nat.lt_of_mul_lt_mul_right (a := U)
    rw [← htu]
    exact Nat.mul_lt_mul_of_pos_left (residual_lt_sigma hU) (Nat.mul_pos hb0 hH0)
  have hhi : t < b * Q := by
    apply Nat.lt_of_mul_lt_mul_right (a := V)
    rw [← htv]
    exact Nat.mul_lt_mul_of_pos_left (residual_lt_sigma hV) (by omega)
  exact ⟨t, hlo, hhi, htu, htv⟩

/-- When the cross gcd is one, the residual lies strictly between the core coefficients,
and its gcd with every power of twice the core divides the upper coefficient.
Restricted result; no published source was checked; novelty not verified. -/
theorem exists_residual_cut_of_coprime {N A U V g H Q : ℕ} (h : OddPerfect N)
    (hN : N = A * U * V) (hAU : Nat.Coprime A U) (hAV : Nat.Coprime A V)
    (hUV : Nat.Coprime U V) (hU : 1 < U) (hV : 1 < V) (hH : σ 1 A = g * H)
    (hQ : 2 * A = g * Q) (hcop : Nat.Coprime U (σ 1 V)) :
    ∃ t, H < t ∧ t < Q ∧ H * σ 1 U = t * U ∧ t * σ 1 V = Q * V ∧
      ∀ n, Nat.gcd t ((2 * A) ^ n) ∣ Q := by
  have hgcd : Nat.gcd U (σ 1 V) = 1 := hcop
  obtain ⟨t, hlo, hhi, htu, htv⟩ := exists_residual_cut_scaled (b := 1)
    h hN hAU hAV hUV hU hV hH hQ (by decide) (by simp only [hgcd, one_dvd])
  simp only [one_mul] at hlo hhi htu htv
  refine ⟨t, hlo, hhi, htu, htv, ?_⟩
  intro n
  have htwo : Nat.Coprime 2 V :=
    (Nat.coprime_two_right.mpr (residual_right_odd h hN)).symm
  have hpower : Nat.Coprime ((2 * A) ^ n) V := (htwo.mul_left hAV).pow_left n
  have hd := Nat.gcd_dvd_right t ((2 * A) ^ n)
  have hcopV : Nat.Coprime (Nat.gcd t ((2 * A) ^ n)) V := by
    change Nat.gcd (Nat.gcd t ((2 * A) ^ n)) V = 1
    apply Nat.dvd_one.mp
    rw [← show Nat.gcd ((2 * A) ^ n) V = 1 from hpower]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hd) (Nat.gcd_dvd_right _ _)
  have hdprod := (Nat.gcd_dvd_left t ((2 * A) ^ n)).mul_right (σ 1 V)
  rw [htv] at hdprod
  exact hcopV.dvd_of_dvd_mul_right hdprod

private lemma residual_odd {t s c V : ℕ} (heq : t * s = c * V)
    (hc : Odd c) (hV : Odd V) : t % 2 = 1 := by
  have hprod := Nat.odd_mul.mpr ⟨hc, hV⟩
  rw [← heq] at hprod
  exact Nat.odd_iff.mp (Nat.odd_mul.mp hprod).1

private lemma residual_sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := calc
  _ = σ 1 (p ^ 1) := by rw [pow_one]
  _ = ∑ i ∈ Finset.range (1 + 1), p ^ i := by rw [sigma_one_apply_prime_pow hp]
  _ = _ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      pow_zero, pow_one, zero_add, add_comm]

private lemma residual_sigma_nine : σ 1 9 = 13 := calc
  _ = σ 1 ((3 : ℕ) ^ 2) := rfl
  _ = ∑ i ∈ Finset.range (2 + 1), (3 : ℕ) ^ i := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]
  _ = _ := by decide

private lemma residual_sigma_core_45 : σ 1 45 = 78 := calc
  _ = σ 1 (5 * 9) := rfl
  _ = σ 1 5 * σ 1 9 := isMultiplicative_sigma.map_mul_of_coprime (by decide)
  _ = _ := by rw [residual_sigma_prime Nat.prime_five, residual_sigma_nine]

private lemma residual_sigma_core_7605 : σ 1 7605 = 14274 := by
  have h13 : Nat.Prime 13 := by decide
  have h169 : σ 1 ((13 : ℕ) ^ 2) = 183 := calc
    _ = ∑ i ∈ Finset.range (2 + 1), (13 : ℕ) ^ i := by rw [sigma_one_apply_prime_pow h13]
    _ = _ := by decide
  calc
    _ = σ 1 (45 * 13 ^ 2) := rfl
    _ = σ 1 45 * σ 1 (13 ^ 2) := isMultiplicative_sigma.map_mul_of_coprime (by decide)
    _ = _ := by rw [residual_sigma_core_45, h169]

/-- With core 45, the left factor and the divisor sum of the right factor share a
prime in any coprime cut of the remaining factors.
Restricted result; no published source was checked; novelty not verified. -/
theorem not_coprime_sigma_of_exact_core_45 {N U V : ℕ} (h : OddPerfect N)
    (hN : N = 45 * U * V) (hAU : Nat.Coprime 45 U) (hAV : Nat.Coprime 45 V)
    (hUV : Nat.Coprime U V) (hU : 1 < U) (hV : 1 < V) : ¬ Nat.Coprime U (σ 1 V) := by
  intro hcross
  obtain ⟨t, hlo, hhi, -, htv, -⟩ := exists_residual_cut_of_coprime
    (g := 6) (H := 13) (Q := 15) h hN hAU hAV hUV hU hV
    residual_sigma_core_45 (by decide) hcross
  have ht := residual_odd htv (Nat.odd_iff.mpr (by decide)) (residual_right_odd h hN)
  omega

/-- With core 7605, the left factor and the divisor sum of the right factor share a
prime in any coprime cut of the remaining factors.
Restricted result; no published source was checked; novelty not verified. -/
theorem not_coprime_sigma_of_exact_core_7605 {N U V : ℕ} (h : OddPerfect N)
    (hN : N = 7605 * U * V) (hAU : Nat.Coprime 7605 U) (hAV : Nat.Coprime 7605 V)
    (hUV : Nat.Coprime U V) (hU : 1 < U) (hV : 1 < V) : ¬ Nat.Coprime U (σ 1 V) := by
  intro hcross
  obtain ⟨t, hlo, hhi, -, htv, hd⟩ := exists_residual_cut_of_coprime
    (g := 234) (H := 61) (Q := 65) h hN hAU hAV hUV hU hV
    residual_sigma_core_7605 (by decide) hcross
  have ht := residual_odd htv (Nat.odd_iff.mpr (by decide)) (residual_right_odd h hN)
  have ht63 : t = 63 := by omega
  have hd1 := hd 1
  rw [ht63] at hd1
  exact (by decide : ¬ Nat.gcd 63 ((2 * 7605) ^ 1) ∣ 65) hd1

private lemma residual_special_cut {N p m U V : ℕ} (hp : p.Prime)
    (hN : N = p ^ 1 * m ^ 2) (hm : ¬ p ∣ m) (hUV : m ^ 2 = U * V) :
    N = p * U * V ∧ Nat.Coprime p U ∧ Nat.Coprime p V := by
  have hform : N = p * U * V := by rw [hN, pow_one, hUV, mul_assoc]
  have hm2 : ¬ p ∣ m ^ 2 := fun hd => hm (hp.dvd_of_dvd_pow hd)
  refine ⟨hform, hp.coprime_iff_not_dvd.mpr ?_, hp.coprime_iff_not_dvd.mpr ?_⟩
  · intro hd
    apply hm2
    rw [hUV]
    exact hd.mul_right V
  · intro hd
    apply hm2
    rw [hUV]
    exact hd.mul_left U

private lemma residual_nine_of_scaled_sigma {U t : ℕ} (hU : 1 < U)
    (heq : 9 * σ 1 U = t * U) (ht : t ≤ 13) (hcop : Nat.Coprime 9 t) : U = 9 := by
  have hd : 9 ∣ t * U := ⟨σ 1 U, heq.symm⟩
  obtain ⟨z, rfl⟩ := hcop.dvd_of_dvd_mul_left hd
  have hsig : σ 1 (9 * z) = t * z := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (9 : ℕ))
    calc
      _ = t * (9 * z) := heq
      _ = _ := by ring
  by_contra hne
  have hz : 1 < z := by omega
  have hn0 : 9 * z ≠ 0 := by omega
  have hsub : ({1, z, 3 * z, 9 * z} : Finset ℕ) ⊆ (9 * z).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | hd | hd | hd
    · rw [hd]
      exact Nat.mem_divisors.mpr ⟨one_dvd _, hn0⟩
    · rw [hd]
      exact Nat.mem_divisors.mpr ⟨dvd_mul_left z 9, hn0⟩
    · rw [hd]
      exact Nat.mem_divisors.mpr ⟨⟨3, by omega⟩, hn0⟩
    · rw [hd]
      exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
  have hnot1 : 1 ∉ ({z, 3 * z, 9 * z} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hnotz : z ∉ ({3 * z, 9 * z} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hnot3z : 3 * z ∉ ({9 * z} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hsum : (∑ d ∈ ({1, z, 3 * z, 9 * z} : Finset ℕ), d) ≤ ∑ d ∈ (9 * z).divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hnot1, Finset.sum_insert hnotz, Finset.sum_insert hnot3z,
    Finset.sum_singleton, ← sigma_one_apply, hsig] at hsum
  have hbound := Nat.mul_le_mul_right z ht
  omega

private lemma residual_not_both_three {U V : ℕ} (hcop : Nat.Coprime U V)
    (hU : 3 ∣ U) (hV : 3 ∣ V) : False := by
  have hd := Nat.dvd_gcd hU hV
  rw [show Nat.gcd U V = 1 from hcop] at hd
  exact (by decide : ¬ (3 : ℕ) ∣ 1) hd

private lemma residual_divisor_nine {d : ℕ} (hd : d ∣ 9) : d = 1 ∨ d = 3 ∨ d = 9 := by
  have hle : d ≤ 9 := Nat.le_of_dvd (by decide) hd
  revert hd
  interval_cases d <;> decide

/-- For special component `5 ^ 1`, the gcd of the left factor and the right factor's
divisor sum equals three exactly when the left factor is nine.
Restricted result; no published source was checked; novelty not verified. -/
theorem gcd_sigma_eq_three_iff_of_special_five_one {N m U V : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ 1 * m ^ 2) (hm : ¬ 5 ∣ m) (hUV : m ^ 2 = U * V) (hcop : Nat.Coprime U V)
    (hU : 1 < U) (hV : 1 < V) : Nat.gcd U (σ 1 V) = 3 ↔ U = 9 := by
  obtain ⟨hform, hAU, hAV⟩ := residual_special_cut Nat.prime_five hN hm hUV
  have hfive : σ 1 5 = 2 * 3 := residual_sigma_prime Nat.prime_five
  constructor
  · intro hg
    obtain ⟨t, hlo, hhi, htu, htv⟩ := exists_residual_cut_scaled
      (g := 2) (H := 3) (Q := 5) (b := 3) h hform hAU hAV hcop hU hV
      hfive (by decide) (by decide) (by simpa only [hg] using (dvd_refl (3 : ℕ)))
    have ht := residual_odd htv (Nat.odd_iff.mpr (by decide)) (residual_right_odd h hform)
    have hct : Nat.Coprime 9 t := by
      have hcases : t = 11 ∨ t = 13 := by omega
      rcases hcases with rfl | rfl
      · decide
      · decide
    exact residual_nine_of_scaled_sigma hU htu (by omega) hct
  · rintro rfl
    have heq := residual_balance (g := 2) (H := 3) (Q := 5)
      h hform hAU hAV hcop hfive (by decide)
    rw [residual_sigma_nine] at heq
    have h3 : 3 ∣ σ 1 V :=
      (by decide : Nat.Coprime 3 13).dvd_of_dvd_mul_left ⟨5 * V, by omega⟩
    have h9 : ¬ 9 ∣ σ 1 V := by
      rintro ⟨k, hk⟩
      have hV3 : 3 ∣ V :=
        (by decide : Nat.Coprime 3 5).dvd_of_dvd_mul_left ⟨13 * k, by omega⟩
      exact residual_not_both_three hcop (by decide) hV3
    have hd3 : 3 ∣ Nat.gcd 9 (σ 1 V) := Nat.dvd_gcd (by decide) h3
    have hds := Nat.gcd_dvd_right 9 (σ 1 V)
    rcases residual_divisor_nine (Nat.gcd_dvd_left 9 (σ 1 V)) with hg | hg | hg
    · rw [hg] at hd3
      exact ((by decide : ¬ (3 : ℕ) ∣ 1) hd3).elim
    · exact hg
    · exact (h9 (hg ▸ hds)).elim

/-- For special component `17 ^ 1`, the left factor is coprime to the right factor's
divisor sum exactly when the left factor is nine. The statement does not say that
`3 ^ 2` is an exact component of `N`.
Restricted result; no published source was checked; novelty not verified. -/
theorem coprime_sigma_iff_of_special_seventeen_one {N m U V : ℕ} (h : OddPerfect N)
    (hN : N = 17 ^ 1 * m ^ 2) (hm : ¬ 17 ∣ m) (hUV : m ^ 2 = U * V) (hcop : Nat.Coprime U V)
    (hU : 1 < U) (hV : 1 < V) : Nat.Coprime U (σ 1 V) ↔ U = 9 := by
  have hp : Nat.Prime 17 := by decide
  obtain ⟨hform, hAU, hAV⟩ := residual_special_cut hp hN hm hUV
  have hseventeen : σ 1 17 = 2 * 9 := residual_sigma_prime hp
  constructor
  · intro hcross
    obtain ⟨t, hlo, hhi, htu, htv, -⟩ := exists_residual_cut_of_coprime
      (g := 2) (H := 9) (Q := 17) h hform hAU hAV hcop hU hV hseventeen (by decide) hcross
    have ht := residual_odd htv (Nat.odd_iff.mpr (by decide)) (residual_right_odd h hform)
    by_cases ht15 : t = 15
    · rw [ht15] at htu htv
      have hU3 : 3 ∣ U :=
        (by decide : Nat.Coprime 3 5).dvd_of_dvd_mul_left ⟨σ 1 U, by omega⟩
      have hV3 : 3 ∣ V :=
        (by decide : Nat.Coprime 3 17).dvd_of_dvd_mul_left ⟨5 * σ 1 V, by omega⟩
      exact (residual_not_both_three hcop hU3 hV3).elim
    · have hct : Nat.Coprime 9 t := by
        have hcases : t = 11 ∨ t = 13 := by omega
        rcases hcases with rfl | rfl
        · decide
        · decide
      exact residual_nine_of_scaled_sigma hU htu (by omega) hct
  · rintro rfl
    have heq := residual_balance (g := 2) (H := 9) (Q := 17)
      h hform hAU hAV hcop hseventeen (by decide)
    rw [residual_sigma_nine] at heq
    have h3 : ¬ 3 ∣ σ 1 V := by
      rintro ⟨k, hk⟩
      have hV3 : 3 ∣ V :=
        (by decide : Nat.Coprime 3 17).dvd_of_dvd_mul_left ⟨13 * k, by omega⟩
      exact residual_not_both_three hcop (by decide) hV3
    change Nat.gcd 9 (σ 1 V) = 1
    have hds := Nat.gcd_dvd_right 9 (σ 1 V)
    rcases residual_divisor_nine (Nat.gcd_dvd_left 9 (σ 1 V)) with hg | hg | hg
    · exact hg
    · exact (h3 (hg ▸ hds)).elim
    · exact (h3 ((show (3 : ℕ) ∣ 9 by decide).trans (hg ▸ hds))).elim

end OddPerfect

#print axioms OddPerfect.exists_residual_cut_scaled
#print axioms OddPerfect.exists_residual_cut_of_coprime
#print axioms OddPerfect.not_coprime_sigma_of_exact_core_45
#print axioms OddPerfect.not_coprime_sigma_of_exact_core_7605
#print axioms OddPerfect.gcd_sigma_eq_three_iff_of_special_five_one
#print axioms OddPerfect.coprime_sigma_iff_of_special_seventeen_one
