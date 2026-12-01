import OddPerfect.CommonIndexUniformSix

/-!
# Six Euler index prime factors for the special primes five and seventeen

Setting: N = q^a m^2 odd perfect and a prime l that
divides e + 1 for every ordinary exponent e. A common index prime is not known to exist for
an odd perfect number; the number of prime factors of the Euler index stays unbounded above
and the family is not excluded. Removes the exceptions q = 5 and q = 17 of
`CommonIndexUniformSix`. Not covered by the bound six: special primes with
q ^ 78 > 79 ^ (l - 6) (bound three or four of `CommonIndexUniform`), and l below 337 (see
the certificate range 23 to 331).
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- Every index at least `337` admits a shell parameter with the stated width constraint.

Restricted result; no published source was checked; novelty not verified. -/
theorem exists_shell_parameter_six {l : ℕ} (hl : 337 ≤ l) :
    ∃ D : ℕ, 1 ≤ D ∧ 12 * D ≤ l - 2 ∧ l < (1 + 1 + D).choose D := by
  let D := Nat.sqrt (2 * l)
  have hlow : D * D ≤ 2 * l := Nat.sqrt_le (2 * l)
  have hhigh : 2 * l < (D + 1) * (D + 1) := Nat.lt_succ_sqrt (2 * l)
  have hD1 : 1 ≤ D := by
    by_contra hD
    have hzero : D = 0 := by omega
    rw [hzero] at hhigh
    omega
  have hsmall : 288 * l ≤ (l - 2) * (l - 2) := by
    have hmul := Nat.mul_le_mul_right (l - 2) (show 290 ≤ l - 2 by omega)
    omega
  have hsq : (12 * D) ^ 2 ≤ (l - 2) ^ 2 := calc
    (12 * D) ^ 2 = 144 * (D * D) := by ring
    _ ≤ 144 * (2 * l) := Nat.mul_le_mul_left _ hlow
    _ = 288 * l := by ring
    _ ≤ (l - 2) ^ 2 := by simpa only [pow_two] using hsmall
  have hD : 12 * D ≤ l - 2 := by
    by_contra! hlt
    exact (not_lt_of_ge hsq) (Nat.pow_lt_pow_left hlt two_ne_zero)
  have hsym : (D + 2).choose D = (D + 2).choose 2 := by
    apply Nat.choose_symm_add
  have hstep : (D + 2) * (D + 1) = (D + 1) * (D + 1) + (D + 1) := by ring
  have hprod : 2 * l + 2 ≤ (D + 2) * (D + 1) := by omega
  have hchoose : l < (D + 2).choose D := by
    have he : D + 2 - 1 = D + 1 := by omega
    rw [hsym, Nat.choose_two_right, he]
    omega
  refine ⟨D, hD1, hD, ?_⟩
  change l < (2 + D).choose D
  rwa [Nat.add_comm 2 D]

private def sp_H (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem sp_H_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ sp_H p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

private theorem sp_H_le {b p : ℕ} (hb : 2 ≤ b) (hp : b ≤ p) : sp_H p ≤ sp_H b := by
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hpq : (b : ℚ) ≤ p := by exact_mod_cast hp
  unfold sp_H
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hpq]

private theorem sp_three_le_of_mem {N p : ℕ} (h : OddPerfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra hlt
  have he : p = 2 := by omega
  exact h.not_two_dvd (he ▸ Nat.dvd_of_mem_primeFactors hp)

private def sp_supported (N q l : ℕ) (R : Finset ℕ) : Prop :=
  ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
    s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R

private def sp_wide_head (N q : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun p => p ≠ q ∧ p ≤ 729)

private theorem sp_wide_head_card {N q l D : ℕ} (h : OddPerfect N) (hl : l.Prime)
    (hl2 : l ≠ 2) (R : Finset ℕ) (hR : ∀ s ∈ R, s.Prime ∧ s ≠ l) (hRw : R.card ≤ 2)
    (hD1 : 1 ≤ D) (hD : 12 * D ≤ l - 2) (ht : l < (1 + 1 + D).choose D)
    (hsupp : sp_supported N q l R) : (sp_wide_head N q).card ≤ 2 := by
  have hpow : 729 ^ (D * 2) ≤ 3 ^ (l - 2) := calc
    729 ^ (D * 2) = (3 ^ 6) ^ (D * 2) := rfl
    _ = 3 ^ (12 * D) := by rw [← pow_mul, show 6 * (D * 2) = 12 * D by omega]
    _ ≤ 3 ^ (l - 2) := Nat.pow_le_pow_right (by decide) hD
  have hc := card_head_le (t := 1) (B := 729) hl hl2 R (sp_wide_head N q) hR hRw
    (by decide) hD1 hpow ht (by
      intro p hp
      have hp' : p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ 729 := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hp'.1, sp_three_le_of_mem h hp'.1,
        hp'.2.2, hsupp p hp'.1 hp'.2.1⟩)
  simpa only [Nat.mul_one] using hc

private theorem sp_two_lt_special_mul_wide_head_mul_tail {N q a m l D : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl2 : l ≠ 2) (R : Finset ℕ) (hR : ∀ s ∈ R, s.Prime ∧ s ≠ l)
    (hRw : R.card ≤ 2) (hD1 : 1 ≤ D) (hD : 12 * D ≤ l - 2)
    (ht : l < (1 + 1 + D).choose D) (hsupp : sp_supported N q l R) :
    (2 : ℚ) < sp_H q * (∏ p ∈ sp_wide_head N q, sp_H p) * (728 / 726) := by
  let Hw := sp_wide_head N q
  let Tw := N.primeFactors.filter (fun p => p ≠ q ∧ 729 < p)
  obtain ⟨-, -, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have ha : a ≠ 0 := by
    obtain ⟨k, hk⟩ := hao
    omega
  have hqin : q ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, h.ne_zero⟩
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self q ha) _
  have hHw {p : ℕ} (hp : p ∈ Hw) : p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ 729 :=
    Finset.mem_filter.mp hp
  have hTw {p : ℕ} (hp : p ∈ Tw) : p ∈ N.primeFactors ∧ p ≠ q ∧ 729 < p :=
    Finset.mem_filter.mp hp
  have htail : (∏ p ∈ Tw, sp_H p) ≤ 1 / (1 - ((2 * 1 : ℕ) : ℚ) / ((729 : ℚ) - 1)) :=
    prod_div_pred_le_of_supported_general (w := 2) (t := 1) (B := 729) hl hl2 R Tw hR hRw
      (by decide) hD1 (by omega) ht (by decide) (fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors (hTw hp).1, (hTw hp).2.2,
          hsupp p (hTw hp).1 (hTw hp).2.1⟩) (by decide)
  have htail' : (∏ p ∈ Tw, sp_H p) ≤ 728 / 726 := htail.trans_eq (by norm_num)
  have he : Hw ∪ Tw = N.primeFactors.erase q := by
    ext p
    simp only [Hw, sp_wide_head, Tw, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hp, hne, _⟩ | ⟨hp, hne, _⟩)
      · exact ⟨hne, hp⟩
      · exact ⟨hne, hp⟩
    · rintro ⟨hne, hp⟩
      rcases le_or_gt p 729 with hle | hlt
      · exact Or.inl ⟨hp, hne, hle⟩
      · exact Or.inr ⟨hp, hne, hlt⟩
  have hdis : Disjoint Hw Tw := by
    apply Finset.disjoint_left.mpr
    intro p hp hpt
    exact (not_lt_of_ge (hHw hp).2.2) (hTw hpt).2.2
  have hordinary : ∏ p ∈ N.primeFactors.erase q, sp_H p =
      (∏ p ∈ Hw, sp_H p) * ∏ p ∈ Tw, sp_H p := by
    rw [← he, Finset.prod_union hdis]
  have hab : (2 : ℚ) < ∏ p ∈ N.primeFactors, sp_H p := two_lt_prod_primeFactors_div h
  rw [← Finset.mul_prod_erase N.primeFactors sp_H hqin, hordinary, ← mul_assoc] at hab
  have hhead0 : 0 ≤ ∏ p ∈ Hw, sp_H p :=
    Finset.prod_nonneg fun p hp => sp_H_nonneg (Nat.prime_of_mem_primeFactors (hHw hp).1).two_le
  exact hab.trans_le (mul_le_mul_of_nonneg_left htail' (mul_nonneg (sp_H_nonneg hq.two_le) hhead0))

private theorem sp_not_of_abundant_dvd {N d : ℕ} (h : OddPerfect N) (hd : d ∣ N)
    (hσ : 2 * d < σ 1 d) : False := by
  rw [sigma_one_apply] at hσ
  have hab := (Nat.abundant_iff_sum_divisors.mpr hσ).of_dvd hd h.ne_zero
  exact ((Nat.perfect_iff_not_abundant_and_not_deficient h.pos.ne).mp h.perfect).1 hab

private theorem sp_not_of_abundant_three {N p : ℕ} (h : OddPerfect N)
    (h5 : 5 ^ 5 ∣ N) (h3 : 3 ^ 6 ∣ N) (hp : p ∈ N.primeFactors)
    (hp2 : 2 ≤ N.factorization p) (hcases : p = 7 ∨ p = 11 ∨ p = 13) : False := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpdvd := (hpp.pow_dvd_iff_le_factorization h.ne_zero).mpr hp2
  have hc53 : Nat.Coprime (5 ^ 5) (3 ^ 6) := by decide
  have hd53 := hc53.mul_dvd_of_dvd_of_dvd h5 h3
  have hc : Nat.Coprime (5 ^ 5 * 3 ^ 6) (p ^ 2) := by
    rcases hcases with rfl | rfl | rfl <;> decide
  apply sp_not_of_abundant_dvd h (hc.mul_dvd_of_dvd_of_dvd hd53 hpdvd)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, isMultiplicative_sigma.map_mul_of_coprime hc53,
    sigma_one_apply_prime_pow Nat.prime_five, sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow hpp]
  rcases hcases with rfl | rfl | rfl <;> norm_num [Finset.sum_range_succ]

private theorem sp_index_le_exponent {N p l : ℕ} (hl : l.Prime)
    (hd : l ∣ N.factorization p + 1) : l - 1 ≤ N.factorization p := by
  apply Nat.le_of_succ_le_succ
  change l - 1 + 1 ≤ N.factorization p + 1
  rw [Nat.sub_add_cancel hl.one_lt.le]
  exact Nat.le_of_dvd (Nat.succ_pos _) hd

private theorem sp_seventeen_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hne3 : p ≠ 3) (hne5 : p ≠ 5) (hne7 : p ≠ 7) (hne11 : p ≠ 11) (hne13 : p ≠ 13) :
    17 ≤ p := by
  by_contra! hlt
  interval_cases p <;> contradiction

private theorem sp_five_wide_head_bound {N a m l : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ a * m ^ 2) (hqm : ¬ 5 ∣ m) (hl : l.Prime) (hl337 : 337 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ 5 → l ∣ N.factorization p + 1)
    (hk : (eulerIndex 5 a m).primeFactors.card ≤ 5) (hc : (sp_wide_head N 5).card ≤ 2) :
    (∏ p ∈ sp_wide_head N 5, sp_H p) ≤ 51 / 32 := by
  let Hw := sp_wide_head N 5
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h Nat.prime_five hN hqm
  have hodd : Odd (N.factorization 5) := hqa ▸ hao
  have ha1 : a ≠ 1 := by
    intro he
    rw [he] at hN hk
    have hcard := six_le_card_primeFactors_eulerIndex_of_special_five_one h hN hqm
    omega
  have ha4 : N.factorization 5 % 4 = 1 := (special_mod_four h Nat.prime_five hodd).2
  have h5 : 5 ^ 5 ∣ N := (Nat.prime_five.pow_dvd_iff_le_factorization h.ne_zero).mpr (by omega)
  obtain ⟨h3N, h3q⟩ :=
    mem_primeFactors_of_dvd_special_succ h Nat.prime_five hodd (by decide) (by decide)
      (by decide : 3 ∣ 5 + 1)
  have h3mem : 3 ∈ Hw := Finset.mem_filter.mpr ⟨h3N, h3q, by decide⟩
  have h3e := sp_index_le_exponent hl (hdiv 3 h3N h3q)
  have h3 : 3 ^ 6 ∣ N := (Nat.prime_three.pow_dvd_iff_le_factorization h.ne_zero).mpr (by omega)
  have hrest (p : ℕ) (hp : p ∈ Hw.erase 3) : 17 ≤ p := by
    obtain ⟨hp3, hpHw⟩ := Finset.mem_erase.mp hp
    have hp' : p ∈ N.primeFactors ∧ p ≠ 5 ∧ p ≤ 729 := Finset.mem_filter.mp hpHw
    have hpe := sp_index_le_exponent hl (hdiv p hp'.1 hp'.2.1)
    have hexcl (hcases : p = 7 ∨ p = 11 ∨ p = 13) : False :=
      sp_not_of_abundant_three h h5 h3 hp'.1 (by omega) hcases
    exact sp_seventeen_le (Nat.prime_of_mem_primeFactors hp'.1) (sp_three_le_of_mem h hp'.1)
      hp3 hp'.2.1 (fun he => hexcl (Or.inl he)) (fun he => hexcl (Or.inr (Or.inl he)))
      (fun he => hexcl (Or.inr (Or.inr he)))
  have hec := Finset.card_erase_add_one h3mem
  have hc' : Hw.card ≤ 2 := hc
  have hrest_bound : (∏ p ∈ Hw.erase 3, sp_H p) ≤ sp_H 17 := by
    by_cases hzero : (Hw.erase 3).card = 0
    · rw [Finset.card_eq_zero.mp hzero, Finset.prod_empty]
      norm_num [sp_H]
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show (Hw.erase 3).card = 1 by omega)
    have hpmem : p ∈ Hw.erase 3 := by
      rw [hp]
      exact Finset.mem_singleton_self p
    rw [hp, Finset.prod_singleton]
    exact sp_H_le (by decide) (hrest p hpmem)
  change (∏ p ∈ Hw, sp_H p) ≤ 51 / 32
  rw [← Finset.mul_prod_erase Hw sp_H h3mem]
  calc
    _ ≤ sp_H 3 * sp_H 17 := mul_le_mul_of_nonneg_left hrest_bound (sp_H_nonneg (by decide))
    _ = 51 / 32 := by norm_num [sp_H]

private theorem sp_wide_row_false {N q a m l D : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l) (R : Finset ℕ) (hR : ∀ s ∈ R, s.Prime ∧ s ≠ l)
    (hRw : R.card ≤ 2) (hD1 : 1 ≤ D) (hD : 12 * D ≤ l - 2)
    (ht : l < (1 + 1 + D).choose D) (hsupp : sp_supported N q l R)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 5) (hcases : q = 5 ∨ q = 17) : False := by
  have hl2 : l ≠ 2 := by omega
  have hc := sp_wide_head_card h hl hl2 R hR hRw hD1 hD ht hsupp
  have hab := sp_two_lt_special_mul_wide_head_mul_tail
    h hq hN hqm hl hl2 R hR hRw hD1 hD ht hsupp
  have hclose {b : ℚ} (hb : (∏ p ∈ sp_wide_head N q, sp_H p) ≤ b)
      (hnum : sp_H q * b * (728 / 726) ≤ 2) : False := by
    have hmul := mul_le_mul_of_nonneg_left hb (sp_H_nonneg hq.two_le)
    have hbound := mul_le_mul_of_nonneg_right hmul (by norm_num : (0 : ℚ) ≤ 728 / 726)
    exact (not_lt_of_ge (hbound.trans hnum)) hab
  rcases hcases with rfl | rfl
  · exact hclose (sp_five_wide_head_bound h hN hqm hl hl337 hdiv hk hc) (by norm_num [sp_H])
  · have hP (p : ℕ) (hp : p ∈ sp_wide_head N 17) : p.Prime ∧ 3 ≤ p := by
      have hp' : p ∈ N.primeFactors ∧ p ≠ 17 ∧ p ≤ 729 := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hp'.1, sp_three_le_of_mem h hp'.1⟩
    exact hclose (prod_div_pred_le_of_card_le_two hP hc) (by norm_num [sp_H])

set_option maxHeartbeats 1600000 in
private theorem sp_false_of_small_index_card {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 5) (hcases : q = 5 ∨ q = 17) : False := by
  let J := eulerIndex q a m
  let Hd := N.primeFactors.filter (fun p => p ≠ q ∧ p ≤ 81)
  let RJ := J.primeFactors.filter (fun s => s % l = 1)
  change J.primeFactors.card ≤ 5 at hk
  have hq_bounds : 5 ≤ q ∧ q ≤ 17 := by
    rcases hcases with h5 | h17 <;> omega
  have hql : q < l := lt_of_le_of_lt hq_bounds.2 (by omega)
  have hqmod : q % l ≠ 1 := by
    rw [Nat.mod_eq_of_lt hql]
    have := hq.two_le
    omega
  have hsmall := (Nat.pow_le_pow_left hql.le 78).trans (pow_le_pow_of_ge_337 hl337)
  have hJ3 : 3 ≤ J := three_le_eulerIndex h hq hN hqm
  have hJ0 : J ≠ 0 := by omega
  have hl2 : l ≠ 2 := by omega
  have hHd {p : ℕ} (hp : p ∈ Hd) : p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ 81 :=
    Finset.mem_filter.mp hp
  have hHdpr : ∀ p ∈ Hd, p.Prime ∧ 3 ≤ p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (hHd hp).1, sp_three_le_of_mem h (hHd hp).1⟩
  have hHdsub : Hd ⊆ J.primeFactors := by
    intro p hp
    obtain ⟨hpN, hpq, hp81⟩ := hHd hp
    have hpJ := dvd_eulerIndex_of_common_index_of_le_81
      h hq hN hqm hl hl337 hdiv hk hsmall hpN hpq hp81
    exact Nat.mem_primeFactors.mpr ⟨(hHdpr p hp).1, hpJ, hJ0⟩
  have hRJ : ∀ s ∈ RJ, s.Prime ∧ s ≠ l := by
    intro s hs
    obtain ⟨hsJ, hsmod⟩ := Finset.mem_filter.mp hs
    refine ⟨Nat.prime_of_mem_primeFactors hsJ, ?_⟩
    intro he
    rw [he, Nat.mod_self] at hsmod
    exact (by decide : (0 : ℕ) ≠ 1) hsmod
  have hdis : Disjoint Hd RJ := by
    apply Finset.disjoint_left.mpr
    intro p hp hr
    have hpl : p < l := by
      have hp81 := (hHd hp).2.2
      omega
    have hmod := (Finset.mem_filter.mp hr).2
    rw [Nat.mod_eq_of_lt hpl] at hmod
    have hp3 := (hHdpr p hp).2
    omega
  have hUcard : (Hd ∪ RJ).card = Hd.card + RJ.card := Finset.card_union_of_disjoint hdis
  have hlJ := dvd_eulerIndex_of_common_index h hq hN hqm hl (by omega) (ne_of_gt hql) hdiv
  have hlmem : l ∈ J.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlJ, hJ0⟩
  have hlU : l ∉ Hd ∪ RJ := by
    intro hu
    rcases Finset.mem_union.mp hu with hlHd | hlRJ
    · have hl81 := (hHd hlHd).2.2
      omega
    · exact (hRJ l hlRJ).2 rfl
  have hUerase : Hd ∪ RJ ⊆ J.primeFactors.erase l := by
    intro p hp
    refine Finset.mem_erase.mpr ⟨fun he => hlU (he ▸ hp), ?_⟩
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hHdsub hp
    · exact (Finset.mem_filter.mp hp).1
  have hcount : Hd.card + RJ.card + 1 ≤ J.primeFactors.card := by
    have hsub := Finset.card_le_card hUerase
    have herase := Finset.card_erase_add_one hlmem
    omega

  have hsupp : sp_supported N q l RJ := by
    intro p hp hpq s hs hd
    by_cases hsl : s = l
    · exact Or.inl hsl
    have hg : EqSupport.Good N q p :=
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpq⟩
    have hσ : s ∣ σ 1 (p ^ (l - 1)) := by
      rwa [sigma_one_apply_prime_pow hg.1, Nat.sub_add_cancel hl.one_lt.le]
    have hmod := (prime_dvd_sigma_prime_pow_of_prime_length hg.1 hs hl hσ).resolve_left hsl
    have hdivrow := EqSupport.row_dvd_common h hq hN hqm hl hdiv hg
    rcases (Nat.Prime.dvd_mul hs).mp (hσ.trans hdivrow) with hsq | hsJ
    · have he := (Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hsq)
      exact (hqmod (he ▸ hmod)).elim
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hs, hsJ, hJ0⟩, hmod⟩)

  obtain ⟨D, hD1, hD, ht⟩ := exists_shell_parameter_six hl337
  have hg : sp_H q ≤ 5 / 4 := calc
    sp_H q ≤ sp_H 5 := sp_H_le (by decide) hq_bounds.1
    _ = 5 / 4 := by norm_num [sp_H]
  have hhead0 : 0 ≤ ∏ p ∈ Hd, sp_H p :=
    Finset.prod_nonneg fun p hp => sp_H_nonneg (hHdpr p hp).1.two_le
  have hzero (hc : Hd.card = 0) : (∏ p ∈ Hd, sp_H p) ≤ 1 :=
    le_of_eq (by rw [Finset.card_eq_zero.mp hc, Finset.prod_empty])
  have hclose {w : ℕ} {b : ℚ} (hRw : RJ.card ≤ w) (hw1 : 1 ≤ w) (hw5 : w ≤ 5)
      (hb : (∏ p ∈ Hd, sp_H p) ≤ b)
      (hnum : (5 / 4 : ℚ) * b * (80 / (80 - (w : ℚ))) ≤ 2) : False := by
    have hmul := Nat.mul_le_mul_left (2 * D) hw5
    have hsize : 2 * D * w ≤ l - 2 := by omega
    have hab : (2 : ℚ) < sp_H q * (∏ p ∈ Hd, sp_H p) * (80 / (80 - (w : ℚ))) :=
      two_lt_special_mul_head_mul_tail h hq hN hqm hl hl2 RJ hRJ hRw hw1 hw5 hD1 hsize ht hsupp
    have hwq : (w : ℚ) ≤ 5 := by exact_mod_cast hw5
    have htail0 : (0 : ℚ) ≤ 80 / (80 - (w : ℚ)) := div_nonneg (by norm_num) (by linarith)
    have hprod := mul_le_mul hg hb hhead0 (by norm_num : (0 : ℚ) ≤ 5 / 4)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hprod htail0).trans hnum)) hab

  by_cases hR1 : RJ.card ≤ 1
  · have hsize : 4 * D * 1 ≤ l - 2 := by omega
    have hc : Hd.card ≤ 1 :=
      card_head_le_of_receivers (q := q) h hl hl2 RJ hRJ hR1 (by decide) hD1 hsize ht hsupp
    exact hclose hR1 (by decide) (by decide) (prod_div_pred_le_of_card_le_one hHdpr hc)
      (by norm_num)
  rcases (show RJ.card = 2 ∨ RJ.card = 3 ∨ RJ.card = 4 by omega) with hw | hw | hw
  · exact sp_wide_row_false h hq hN hqm hl hl337 RJ hRJ hw.le hD1 hD ht hsupp hdiv hk hcases
  · exact hclose hw.le (by decide) (by decide) (prod_div_pred_le_of_card_le_one hHdpr (by omega))
      (by norm_num)
  · exact hclose hw.le (by decide) (by decide) (hzero (by omega)) (by norm_num)

/-- A common index at least `337` gives six Euler index prime factors for special prime `5`.

Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_special_five {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l) (hq5 : q = 5)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hcard
  exact sp_false_of_small_index_card h hq hN hqm hl hl337 hdiv (by omega) (Or.inl hq5)

/-- A common index at least `337` gives six Euler index prime factors for special prime `17`.

Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_special_seventeen
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl337 : 337 ≤ l) (hq17 : q = 17)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hcard
  exact sp_false_of_small_index_card h hq hN hqm hl hl337 hdiv (by omega) (Or.inr hq17)

/-- The special power bound gives six Euler index prime factors for a common index at least
`337`.

Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_small {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l) (hsmall : q ^ 78 ≤ 79 ^ (l - 6))
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hq5 : q = 5
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_of_special_five
      h hq hN hqm hl hl337 hq5 hdiv
  by_cases hq17 : q = 17
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_of_special_seventeen
      h hq hN hqm hl hl337 hq17 hdiv
  exact six_le_card_primeFactors_eulerIndex_of_common_index_of_special_small
    h hq hN hqm hl hl337 hsmall hq5 hq17 hdiv

/-- A common index at least `337` above the special prime gives six Euler index prime factors.

Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_lt {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l) (hql : q < l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  have hsmall := (Nat.pow_le_pow_left hql.le 78).trans (pow_le_pow_of_ge_337 hl337)
  exact six_le_card_primeFactors_eulerIndex_of_common_index_of_small
    h hq hN hqm hl hl337 hsmall hdiv

/-- At most five Euler index prime factors force the special prime above the power bound.

Restricted result; no published source was checked; novelty not verified. -/
theorem pow_lt_special_pow_of_common_index_of_card_le_five {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 5) :
    79 ^ (l - 6) < q ^ 78 := by
  apply lt_of_not_ge
  intro hsmall
  have hcard := six_le_card_primeFactors_eulerIndex_of_common_index_of_small
    h hq hN hqm hl hl337 hsmall hdiv
  omega

end OddPerfect

#print axioms OddPerfect.exists_shell_parameter_six
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_five
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_seventeen
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_small
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_lt
#print axioms OddPerfect.pow_lt_special_pow_of_common_index_of_card_le_five
