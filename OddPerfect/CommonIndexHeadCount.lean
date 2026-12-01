import OddPerfect.CommonIndexUniformFour

/-!
# Head counts for a common index prime

Setting: N = q^a m^2 odd perfect and a prime l that
divides e + 1 for every ordinary exponent e. A common index prime is not known to exist for
an odd perfect number; the family is not excluded. Tools for the bounds of
`CommonIndexUniformSix`: the abundancy split into the special prime, the ordinary primes up
to 81 and the ordinary primes above 81.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- Every index at least `337` admits a tail shell parameter at width five.

Restricted result; no published source was checked; novelty not verified. -/
theorem exists_shell_parameter_five {l : ℕ} (hl : 337 ≤ l) :
    ∃ D : ℕ, 1 ≤ D ∧ 10 * D ≤ l - 2 ∧ l < (1 + 1 + D).choose D := by
  let D := Nat.sqrt (2 * l)
  have hlow : D * D ≤ 2 * l := Nat.sqrt_le (2 * l)
  have hhigh : 2 * l < (D + 1) * (D + 1) := Nat.lt_succ_sqrt (2 * l)
  have hD1 : 1 ≤ D := by
    by_contra hD
    have hzero : D = 0 := by omega
    rw [hzero] at hhigh
    omega
  have hsmall : 200 * l ≤ (l - 2) * (l - 2) := by
    have hmul := Nat.mul_le_mul_right (l - 2) (show 202 ≤ l - 2 by omega)
    omega
  have hsq : (10 * D) ^ 2 ≤ (l - 2) ^ 2 := calc
    (10 * D) ^ 2 = 100 * (D * D) := by ring
    _ ≤ 100 * (2 * l) := Nat.mul_le_mul_left _ hlow
    _ = 200 * l := by ring
    _ ≤ (l - 2) ^ 2 := by simpa only [pow_two] using hsmall
  have hD : 10 * D ≤ l - 2 := by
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

private def hc_H (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem hc_H_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hc_H p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

private theorem hc_H_le {b p : ℕ} (hb : 2 ≤ b) (hp : b ≤ p) : hc_H p ≤ hc_H b := by
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hpq : (b : ℚ) ≤ p := by exact_mod_cast hp
  unfold hc_H
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hpq]

private theorem hc_three_le_of_mem {N p : ℕ} (h : OddPerfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra hlt
  have he : p = 2 := by omega
  exact h.not_two_dvd (he ▸ Nat.dvd_of_mem_primeFactors hp)

/-- Bound the abundancy contribution above `81` using the receiver width.

Restricted result; no published source was checked; novelty not verified. -/
theorem two_lt_special_mul_head_mul_tail {N q a m l w D : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hRw : R.card ≤ w) (hw1 : 1 ≤ w)
    (hw5 : w ≤ 5) (hD1 : 1 ≤ D) (hD : 2 * D * w ≤ l - 2) (ht : l < (1 + 1 + D).choose D)
    (hsupp : ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    (2 : ℚ) < (q : ℚ) / ((q : ℚ) - 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => p ≠ q ∧ p ≤ 81),
        (p : ℚ) / ((p : ℚ) - 1)) *
      (80 / (80 - (w : ℚ))) := by
  let Hd := N.primeFactors.filter (fun p => p ≠ q ∧ p ≤ 81)
  let Tl := N.primeFactors.filter (fun p => p ≠ q ∧ 81 < p)
  obtain ⟨-, -, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have ha : a ≠ 0 := by
    obtain ⟨k, hk⟩ := hao
    omega
  have hqin : q ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, h.ne_zero⟩
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self q ha) _
  have hHd {p : ℕ} (hp : p ∈ Hd) : p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ 81 :=
    Finset.mem_filter.mp hp
  have hTl {p : ℕ} (hp : p ∈ Tl) : p ∈ N.primeFactors ∧ p ≠ q ∧ 81 < p :=
    Finset.mem_filter.mp hp
  have htail : (∏ p ∈ Tl, hc_H p) ≤ 1 / (1 - ((w * 1 : ℕ) : ℚ) / ((81 : ℚ) - 1)) :=
    prod_div_pred_le_of_supported_general (t := 1) (B := 81) hl hl2 R Tl hR hRw hw1
      hD1 hD ht (by decide) (fun p hp => ⟨Nat.prime_of_mem_primeFactors (hTl hp).1,
        (hTl hp).2.2, hsupp p (hTl hp).1 (hTl hp).2.1⟩) (by omega)
  have he : Hd ∪ Tl = N.primeFactors.erase q := by
    ext p
    simp only [Hd, Tl, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hp, hne, _⟩ | ⟨hp, hne, _⟩)
      · exact ⟨hne, hp⟩
      · exact ⟨hne, hp⟩
    · rintro ⟨hne, hp⟩
      rcases le_or_gt p 81 with hle | hlt
      · exact Or.inl ⟨hp, hne, hle⟩
      · exact Or.inr ⟨hp, hne, hlt⟩
  have hdis : Disjoint Hd Tl := by
    apply Finset.disjoint_left.mpr
    intro p hp hpt
    exact (not_lt_of_ge (hHd hp).2.2) (hTl hpt).2.2
  have hordinary : ∏ p ∈ N.primeFactors.erase q, hc_H p =
      (∏ p ∈ Hd, hc_H p) * ∏ p ∈ Tl, hc_H p := by
    rw [← he, Finset.prod_union hdis]
  have hab : (2 : ℚ) < ∏ p ∈ N.primeFactors, hc_H p := two_lt_prod_primeFactors_div h
  rw [← Finset.mul_prod_erase N.primeFactors hc_H hqin, hordinary, ← mul_assoc] at hab
  have hhead0 : 0 ≤ ∏ p ∈ Hd, hc_H p :=
    Finset.prod_nonneg fun p hp => hc_H_nonneg (Nat.prime_of_mem_primeFactors (hHd hp).1).two_le
  have htail' : (∏ p ∈ Tl, hc_H p) ≤ 80 / (80 - (w : ℚ)) := by
    interval_cases w
    all_goals exact htail.trans_eq (by norm_num)
  exact hab.trans_le (mul_le_mul_of_nonneg_left htail' (mul_nonneg (hc_H_nonneg hq.two_le) hhead0))

/-- Count ordinary primes at most `81` whose geometric sums use the specified receivers.

Restricted result; no published source was checked; novelty not verified. -/
theorem card_head_le_of_receivers {N q l w D : ℕ} (h : OddPerfect N) (hl : l.Prime)
    (hl2 : l ≠ 2) (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hRw : R.card ≤ w)
    (hw1 : 1 ≤ w) (hD1 : 1 ≤ D) (hD : 4 * D * w ≤ l - 2) (ht : l < (1 + 1 + D).choose D)
    (hsupp : ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    (N.primeFactors.filter (fun p => p ≠ q ∧ p ≤ 81)).card ≤ w := by
  let Hd := N.primeFactors.filter (fun p => p ≠ q ∧ p ≤ 81)
  have hpow : 81 ^ (D * w) ≤ 3 ^ (l - 2) := calc
    81 ^ (D * w) = (3 ^ 4) ^ (D * w) := rfl
    _ = 3 ^ (4 * D * w) := by rw [← pow_mul, Nat.mul_assoc]
    _ ≤ 3 ^ (l - 2) := Nat.pow_le_pow_right (by decide) hD
  have hc := card_head_le (t := 1) (B := 81) hl hl2 R Hd hR hRw hw1 hD1 hpow ht (by
    intro p hp
    have hp' : p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ 81 := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp'.1, hc_three_le_of_mem h hp'.1,
      hp'.2.2, hsupp p hp'.1 hp'.2.1⟩)
  simpa only [Nat.mul_one] using hc

/-- Bound the power `l ^ 78` by a power of `79`.

Restricted result; no published source was checked; novelty not verified. -/
theorem pow_le_pow_of_ge_337 {l : ℕ} (hl : 337 ≤ l) : l ^ 78 ≤ 79 ^ (l - 6) := by
  have hblock (n : ℕ) : 414 + 78 * n ≤ 79 ^ (2 + n) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
        calc
          414 + 78 * (n + 1) ≤ 79 * (414 + 78 * n) := by omega
          _ ≤ 79 * 79 ^ (2 + n) := Nat.mul_le_mul_left 79 ih
          _ = 79 ^ (2 + (n + 1)) := (pow_succ' (79 : ℕ) (2 + n)).symm
  let n := (l - 337) / 78
  have hdecomp : (l - 337) % 78 + 78 * n = l - 337 := Nat.mod_add_div (l - 337) 78
  have hrem : (l - 337) % 78 < 78 := Nat.mod_lt _ (by decide)
  have hle : l ≤ 414 + 78 * n := by omega
  have hexp : (2 + n) * 78 ≤ l - 6 := by omega
  calc
    l ^ 78 ≤ (79 ^ (2 + n)) ^ 78 := Nat.pow_le_pow_left (hle.trans (hblock n)) _
    _ = 79 ^ ((2 + n) * 78) := (pow_mul (79 : ℕ) (2 + n) 78).symm
    _ ≤ 79 ^ (l - 6) := Nat.pow_le_pow_right (by decide) hexp

set_option maxHeartbeats 1600000 in
private theorem hc_pow_pred_le {p : ℕ} (hp3 : 3 ≤ p) (hp79 : p ≤ 79) :
    79 ^ (p - 1) ≤ p ^ 78 := by
  interval_cases p
  all_goals norm_num

/-- Every ordinary prime at most `81` divides the Euler index under the special power bound.

Restricted result; no published source was checked; novelty not verified. -/
theorem dvd_eulerIndex_of_common_index_of_le_81 {N q a m l p : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl337 : 337 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 5) (hsmall : q ^ 78 ≤ 79 ^ (l - 6))
    (hp : p ∈ N.primeFactors) (hpq : p ≠ q) (hp81 : p ≤ 81) :
    p ∣ eulerIndex q a m := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [hN] at hd
    rcases (Nat.Prime.dvd_mul hpp).mp hd with hpqa | hpm2
    · exact (hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp (hpp.dvd_of_dvd_pow hpqa))).elim
    · exact hpp.dvd_of_dvd_pow hpm2
  have hp80 : p ≠ 80 := fun he => (by decide : ¬ Nat.Prime 80) (he ▸ hpp)
  have hpne81 : p ≠ 81 := fun he => (by decide : ¬ Nat.Prime 81) (he ▸ hpp)
  have hp79 : p ≤ 79 := by omega
  have hv : l - 1 ≤ N.factorization p := by
    apply Nat.le_of_succ_le_succ
    change l - 1 + 1 ≤ N.factorization p + 1
    rw [Nat.sub_add_cancel hl.one_lt.le]
    exact Nat.le_of_dvd (Nat.succ_pos _) (hdiv p hp hpq)
  have hnum := hc_pow_pred_le (hc_three_le_of_mem h hp) hp79
  have hpow : (q ^ (p - 1)) ^ 78 ≤ (p ^ (l - 6)) ^ 78 := calc
    (q ^ (p - 1)) ^ 78 = (q ^ 78) ^ (p - 1) := by
      rw [← pow_mul q (p - 1) 78, ← pow_mul q 78 (p - 1), Nat.mul_comm (p - 1) 78]
    _ ≤ (79 ^ (l - 6)) ^ (p - 1) := Nat.pow_le_pow_left hsmall _
    _ = (79 ^ (p - 1)) ^ (l - 6) := by
      rw [← pow_mul 79 (l - 6) (p - 1), ← pow_mul 79 (p - 1) (l - 6),
        Nat.mul_comm (l - 6) (p - 1)]
    _ ≤ (p ^ 78) ^ (l - 6) := Nat.pow_le_pow_left hnum _
    _ = (p ^ (l - 6)) ^ 78 := by
      rw [← pow_mul p 78 (l - 6), ← pow_mul p (l - 6) 78, Nat.mul_comm 78 (l - 6)]
  have hcomp : q ^ (p - 1) ≤ p ^ (l - 6) := by
    by_contra! hlt
    exact (not_lt_of_ge hpow) (Nat.pow_lt_pow_left hlt (by decide))
  have hexp : l - 6 + 5 = l - 1 := by omega
  have hle : q ^ (p - 1) ≤ p ^ (N.factorization p - 5) :=
    hcomp.trans (Nat.pow_le_pow_right hpp.one_lt.le (Nat.le_sub_of_add_le (hexp.le.trans hv)))
  exact dvd_eulerIndex_of_special_pow_pred_le h hq hN hqm hpp hpm hk hle

/-- At most one odd prime contributes a product bounded by `3 / 2`.

Restricted result; no published source was checked; novelty not verified. -/
theorem prod_div_pred_le_of_card_le_one {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    (hc : P.card ≤ 1) : ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) ≤ 3 / 2 := by
  change (∏ p ∈ P, hc_H p) ≤ 3 / 2
  by_cases hzero : P.card = 0
  · rw [Finset.card_eq_zero.mp hzero, Finset.prod_empty]
    norm_num
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp (show P.card = 1 by omega)
    rw [Finset.prod_singleton]
    calc
      hc_H p ≤ hc_H 3 := hc_H_le (by decide) (hP p (Finset.mem_singleton_self p)).2
      _ = 3 / 2 := by norm_num [hc_H]

/-- At most two distinct odd primes contribute a product bounded by `15 / 8`.

Restricted result; no published source was checked; novelty not verified. -/
theorem prod_div_pred_le_of_card_le_two {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    (hc : P.card ≤ 2) : ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) ≤ 15 / 8 := by
  change (∏ p ∈ P, hc_H p) ≤ 15 / 8
  by_cases hone : P.card ≤ 1
  · exact (prod_div_pred_le_of_card_le_one hP hone).trans (by norm_num)
  obtain ⟨p, r, hpr, rfl⟩ := Finset.card_eq_two.mp (show P.card = 2 by omega)
  obtain ⟨hpp, hp3⟩ := hP p (by simp)
  obtain ⟨hrp, hr3⟩ := hP r (by simp)
  have hp4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hpp)
  have hr4 : r ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hrp)
  rw [Finset.prod_insert (show p ∉ ({r} : Finset ℕ) by simpa using hpr), Finset.prod_singleton]
  by_cases hp5 : 5 ≤ p
  · calc
      hc_H p * hc_H r ≤ hc_H 5 * hc_H 3 :=
        mul_le_mul (hc_H_le (by decide) hp5) (hc_H_le (by decide) hr3)
          (hc_H_nonneg (by omega)) (hc_H_nonneg (by decide))
      _ = 15 / 8 := by norm_num [hc_H]
  · have hr5 : 5 ≤ r := by omega
    calc
      hc_H p * hc_H r ≤ hc_H 3 * hc_H 5 :=
        mul_le_mul (hc_H_le (by decide) hp3) (hc_H_le (by decide) hr5)
          (hc_H_nonneg (by omega)) (hc_H_nonneg (by decide))
      _ = 15 / 8 := by norm_num [hc_H]

/-- At most two odd primes including `7` contribute a product bounded by `7 / 4`.

Restricted result; no published source was checked; novelty not verified. -/
theorem prod_div_pred_le_of_card_le_two_of_seven_mem {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) (hc : P.card ≤ 2) (h7 : 7 ∈ P) :
    ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) ≤ 7 / 4 := by
  change (∏ p ∈ P, hc_H p) ≤ 7 / 4
  rw [← Finset.mul_prod_erase P hc_H h7]
  have hc' : (P.erase 7).card ≤ 1 := by
    have he := Finset.card_erase_add_one h7
    omega
  have hb : (∏ p ∈ P.erase 7, hc_H p) ≤ 3 / 2 :=
    prod_div_pred_le_of_card_le_one (fun p hp => hP p (Finset.mem_erase.mp hp).2) hc'
  calc
    hc_H 7 * (∏ p ∈ P.erase 7, hc_H p) ≤ hc_H 7 * (3 / 2) :=
      mul_le_mul_of_nonneg_left hb (hc_H_nonneg (by decide))
    _ = 7 / 4 := by norm_num [hc_H]

end OddPerfect

#print axioms OddPerfect.exists_shell_parameter_five
#print axioms OddPerfect.two_lt_special_mul_head_mul_tail
#print axioms OddPerfect.card_head_le_of_receivers
#print axioms OddPerfect.pow_le_pow_of_ge_337
#print axioms OddPerfect.dvd_eulerIndex_of_common_index_of_le_81
#print axioms OddPerfect.prod_div_pred_le_of_card_le_one
#print axioms OddPerfect.prod_div_pred_le_of_card_le_two
#print axioms OddPerfect.prod_div_pred_le_of_card_le_two_of_seven_mem
