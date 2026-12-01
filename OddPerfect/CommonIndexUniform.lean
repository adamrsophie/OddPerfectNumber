import OddPerfect.ShellCapacityGeneral
import OddPerfect.CommonIndexSpecialIndex

/-!
# Uniform bounds for a common index prime

Setting: N = q^a m^2 odd perfect and a prime l that
divides e + 1 for every ordinary exponent e. A common index prime is not known to exist for
an odd perfect number; the number of prime factors of the Euler index stays unbounded above
and the family is not excluded. The bounds hold for every large l, with no table.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem uni_exists_shell_parameter {l w : ℕ} (hl : 2 ≤ l)
    (hsmall : 32 * (w * w) * l ≤ (l - 2) * (l - 2)) :
    ∃ D : ℕ, 1 ≤ D ∧ 4 * D * w ≤ l - 2 ∧ l < (1 + 1 + D).choose D := by
  let D := Nat.sqrt (2 * l)
  have hlow : D * D ≤ 2 * l := Nat.sqrt_le (2 * l)
  have hhigh : 2 * l < (D + 1) * (D + 1) := Nat.lt_succ_sqrt (2 * l)
  have hD1 : 1 ≤ D := by
    by_contra hD
    have hzero : D = 0 := by omega
    rw [hzero] at hhigh
    omega
  have hsq : (4 * D * w) ^ 2 ≤ (l - 2) ^ 2 := calc
    (4 * D * w) ^ 2 = (16 * (w * w)) * (D * D) := by ring
    _ ≤ (16 * (w * w)) * (2 * l) := Nat.mul_le_mul_left _ hlow
    _ = 32 * (w * w) * l := by ring
    _ ≤ (l - 2) ^ 2 := by simpa only [pow_two] using hsmall
  have hD : 4 * D * w ≤ l - 2 := by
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

/-- At width one, every index at least `37` admits a shell parameter.

Restricted result; no published source was checked; novelty not verified. -/
theorem exists_shell_parameter_one {l : ℕ} (hl : 37 ≤ l) :
    ∃ D : ℕ, 1 ≤ D ∧ 4 * D * 1 ≤ l - 2 ∧ l < (1 + 1 + D).choose D := by
  apply uni_exists_shell_parameter (by omega)
  have hmul := Nat.mul_le_mul_right (l - 2) (show 35 ≤ l - 2 by omega)
  omega

/-- At width two, every index at least `137` admits a shell parameter.

Restricted result; no published source was checked; novelty not verified. -/
theorem exists_shell_parameter_two {l : ℕ} (hl : 137 ≤ l) :
    ∃ D : ℕ, 1 ≤ D ∧ 4 * D * 2 ≤ l - 2 ∧ l < (1 + 1 + D).choose D := by
  apply uni_exists_shell_parameter (by omega)
  have hmul := Nat.mul_le_mul_right (l - 2) (show 135 ≤ l - 2 by omega)
  omega

private def uni_H (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem uni_H_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ uni_H p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

private theorem uni_H_le {b p : ℕ} (hb : 2 ≤ b) (hp : b ≤ p) : uni_H p ≤ uni_H b := by
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hpq : (b : ℚ) ≤ p := by exact_mod_cast hp
  unfold uni_H
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hpq]

private theorem uni_three_le_of_mem {N p : ℕ} (h : OddPerfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hn : Odd N := h.odd
  by_contra hlt
  have he : p = 2 := by omega
  subst p
  obtain ⟨k, hk⟩ := hn
  obtain ⟨j, hj⟩ := Nat.dvd_of_mem_primeFactors hp
  omega

private theorem uni_prod_at_most_one {P : Finset ℕ} {b : ℚ} (hcard : P.card ≤ 1)
    (hb : 1 ≤ b) (hP : ∀ p ∈ P, uni_H p ≤ b) : (∏ p ∈ P, uni_H p) ≤ b := by
  by_cases hzero : P.card = 0
  · rw [Finset.card_eq_zero.mp hzero, Finset.prod_empty]
    exact hb
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp (show P.card = 1 by omega)
    simpa only [Finset.prod_singleton] using hP p (Finset.mem_singleton_self p)

private theorem uni_prod_head_one {P : Finset ℕ} (hcard : P.card ≤ 1)
    (hP : ∀ p ∈ P, 3 ≤ p) : (∏ p ∈ P, uni_H p) ≤ 3 / 2 := by
  refine uni_prod_at_most_one hcard (by norm_num) ?_
  intro p hp
  calc
    uni_H p ≤ uni_H 3 := uni_H_le (by decide) (hP p hp)
    _ = 3 / 2 := by norm_num [uni_H]

private theorem uni_prod_head_two {P : Finset ℕ} (hcard : P.card ≤ 2)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) : (∏ p ∈ P, uni_H p) ≤ 15 / 8 := by
  by_cases hone : P.card ≤ 1
  · exact (uni_prod_head_one hone (fun p hp => (hP p hp).2)).trans (by norm_num)
  obtain ⟨p, r, hpr, rfl⟩ := Finset.card_eq_two.mp (show P.card = 2 by omega)
  obtain ⟨hpp, hp3⟩ := hP p (by simp)
  obtain ⟨hrp, hr3⟩ := hP r (by simp)
  have hp4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hpp)
  have hr4 : r ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hrp)
  rw [Finset.prod_insert (show p ∉ ({r} : Finset ℕ) by simpa using hpr),
    Finset.prod_singleton]
  by_cases hp5 : 5 ≤ p
  · calc
      uni_H p * uni_H r ≤ uni_H 5 * uni_H 3 :=
        mul_le_mul (uni_H_le (by decide) hp5) (uni_H_le (by decide) hr3)
          (uni_H_nonneg (by omega)) (uni_H_nonneg (by decide))
      _ = 15 / 8 := by norm_num [uni_H]
  · have hr5 : 5 ≤ r := by omega
    calc
      uni_H p * uni_H r ≤ uni_H 3 * uni_H 5 :=
        mul_le_mul (uni_H_le (by decide) hp3) (uni_H_le (by decide) hr5)
          (uni_H_nonneg (by omega)) (uni_H_nonneg (by decide))
      _ = 15 / 8 := by norm_num [uni_H]

/-- The supported head and tail force an abundancy product at most `2` at these widths.

Restricted result; no published source was checked; novelty not verified. -/
theorem false_of_receivers_of_head_tail {N q a m l w D : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hRw : R.card ≤ w) (hw1 : 1 ≤ w)
    (hw2 : w ≤ 2) (hD1 : 1 ≤ D) (hD : 4 * D * w ≤ l - 2) (ht : l < (1 + 1 + D).choose D)
    (hsupp : ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hq27 : w = 2 → 27 ≤ q) : False := by
  let Hd := N.primeFactors.filter (fun p => p ≠ q ∧ p ≤ 81)
  let Tl := N.primeFactors.filter (fun p => p ≠ q ∧ 81 < p)
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hq5 : 5 ≤ q := by
    have hq4 := (special_mod_four h hq hodd).1
    have hq2 := hq.two_le
    omega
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
  have hpow : 81 ^ (D * w) ≤ 3 ^ (l - 2) := calc
    81 ^ (D * w) = (3 ^ 4) ^ (D * w) := rfl
    _ = 3 ^ (4 * D * w) := by rw [← pow_mul, Nat.mul_assoc]
    _ ≤ 3 ^ (l - 2) := Nat.pow_le_pow_right (by decide) hD
  have hcard : Hd.card ≤ w := by
    have hc := card_head_le (t := 1) (B := 81) hl hl2 R Hd hR hRw hw1 hD1 hpow ht
      (fun p hp => ⟨Nat.prime_of_mem_primeFactors (hHd hp).1, uni_three_le_of_mem h (hHd hp).1,
        (hHd hp).2.2, hsupp p (hHd hp).1 (hHd hp).2.1⟩)
    simpa only [Nat.mul_one] using hc
  have hDt : 2 * D * w ≤ l - 2 := by
    have he : 4 * D * w = 2 * (2 * D * w) := by ring
    rw [he] at hD
    omega
  have htail : (∏ p ∈ Tl, uni_H p) ≤ 1 / (1 - ((w * 1 : ℕ) : ℚ) / ((81 : ℚ) - 1)) :=
    prod_div_pred_le_of_supported_general (t := 1) (B := 81) hl hl2 R Tl hR hRw hw1
      hD1 hDt ht (by decide) (fun p hp => ⟨Nat.prime_of_mem_primeFactors (hTl hp).1,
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
    intro p hp ht'
    exact (not_lt_of_ge (hHd hp).2.2) (hTl ht').2.2
  have hordinary : ∏ p ∈ N.primeFactors.erase q, uni_H p =
      (∏ p ∈ Hd, uni_H p) * ∏ p ∈ Tl, uni_H p := by
    rw [← he, Finset.prod_union hdis]
  have hab : (2 : ℚ) < ∏ p ∈ N.primeFactors, uni_H p := two_lt_prod_primeFactors_div h
  rw [← Finset.mul_prod_erase N.primeFactors uni_H hqin, hordinary, ← mul_assoc] at hab
  have hhead0 : 0 ≤ ∏ p ∈ Hd, uni_H p :=
    Finset.prod_nonneg fun p hp => uni_H_nonneg (Nat.prime_of_mem_primeFactors (hHd hp).1).two_le
  have htail0 : 0 ≤ ∏ p ∈ Tl, uni_H p :=
    Finset.prod_nonneg fun p hp => uni_H_nonneg (Nat.prime_of_mem_primeFactors (hTl hp).1).two_le
  rcases (show w = 1 ∨ w = 2 by omega) with rfl | rfl
  · have hhead := uni_prod_head_one hcard (fun p hp => uni_three_le_of_mem h (hHd hp).1)
    have hq' : uni_H q ≤ 5 / 4 := calc
      uni_H q ≤ uni_H 5 := uni_H_le (by decide) hq5
      _ = 5 / 4 := by norm_num [uni_H]
    have ht' : (∏ p ∈ Tl, uni_H p) ≤ 80 / 79 := htail.trans_eq (by norm_num)
    have hfirst := mul_le_mul hq' hhead hhead0 (by norm_num : (0 : ℚ) ≤ 5 / 4)
    have htotal := mul_le_mul hfirst ht' htail0 (by norm_num : (0 : ℚ) ≤ 5 / 4 * (3 / 2))
    exact (not_lt_of_ge (htotal.trans (show _ ≤ (2 : ℚ) by norm_num))) hab
  · have hhead := uni_prod_head_two hcard (fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (hHd hp).1, uni_three_le_of_mem h (hHd hp).1⟩)
    have hq' : uni_H q ≤ 27 / 26 := calc
      uni_H q ≤ uni_H 27 := uni_H_le (by decide) (hq27 rfl)
      _ = 27 / 26 := by norm_num [uni_H]
    have ht' : (∏ p ∈ Tl, uni_H p) ≤ 40 / 39 := htail.trans_eq (by norm_num)
    have hfirst := mul_le_mul hq' hhead hhead0 (by norm_num : (0 : ℚ) ≤ 27 / 26)
    have htotal := mul_le_mul hfirst ht' htail0 (by norm_num : (0 : ℚ) ≤ 27 / 26 * (15 / 8))
    exact (not_lt_of_ge (htotal.trans (show _ ≤ (2 : ℚ) by norm_num))) hab

private theorem uni_dvd_row_of_mod_one {p l : ℕ} (hl : l.Prime) (hp : p % l = 1) :
    l ∣ ∑ i ∈ Finset.range l, p ^ i := by
  have hc : (p : ZMod l) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 l).mpr
      (by rw [hp, Nat.mod_eq_of_lt hl.one_lt])
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have hz : (l : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl l)
  simpa only [hc, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hz

/-- A common index prime `l ≥ 37` distinct from the special prime divides the Euler index.

Restricted result; no published source was checked; novelty not verified. -/
theorem dvd_eulerIndex_of_common_index {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl37 : 37 ≤ l) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    l ∣ eulerIndex q a m := by
  by_contra hlJ
  let J := eulerIndex q a m
  have hJm : J ∣ m ^ 2 := eulerIndex_dvd_sq h hq hN hqm
  have hsum (p : ℕ) (hp : p.Prime) : σ 1 (p ^ (l - 1)) = ∑ i ∈ Finset.range l, p ^ i := by
    rw [sigma_one_apply_prime_pow hp, Nat.sub_add_cancel hl.one_lt.le]
  have hrow {p : ℕ} (hp : EqSupport.Good N q p) :
      (∑ i ∈ Finset.range l, p ^ i) ∣ q ^ a * J := by
    rw [← hsum p hp.1]
    exact EqSupport.row_dvd_common h hq hN hqm hl hdiv hp
  have hsplit {s : ℕ} (hs : s.Prime) (hd : s ∣ q ^ a * J) : s = q ∨ s ∣ J := by
    rcases (Nat.Prime.dvd_mul hs).mp hd with hsq | hsJ
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hsq))
    · exact Or.inr hsJ
  obtain ⟨D, hD1, hD, ht⟩ := exists_shell_parameter_one hl37
  have hR : ∀ r ∈ ({q} : Finset ℕ), r.Prime ∧ r ≠ l := by
    intro r hr
    have hrq : r = q := Finset.mem_singleton.mp hr
    subst r
    exact ⟨hq, hlq.symm⟩
  refine false_of_receivers_of_head_tail (w := 1) h hq hN hqm hl (by omega) {q} hR
    (by simp) (by decide) (by decide) hD1 hD ht ?_ (by omega)
  intro p hp hpq s hs hd
  by_cases hsl : s = l
  · exact Or.inl hsl
  right
  apply Finset.mem_singleton.mpr
  have hg : EqSupport.Good N q p :=
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpq⟩
  rcases hsplit hs (hd.trans (hrow hg)) with hsq | hsJ
  · exact hsq
  by_contra hsq
  have hσ : s ∣ σ 1 (p ^ (l - 1)) := by rw [hsum p hg.1]; exact hd
  have hmod := (prime_dvd_sigma_prime_pow_of_prime_length hg.1 hs hl hσ).resolve_left hsl
  have hsg : EqSupport.Good N q s := by
    refine ⟨hs, ?_, hsq⟩
    rw [hN]
    exact (hsJ.trans hJm).mul_left _
  have hld := (uni_dvd_row_of_mod_one hl hmod).trans (hrow hsg)
  exact hlJ ((hsplit hl hld).resolve_left hlq)

private theorem uni_two_mul_add_one_le_special_of_mod_one {N q l : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hodd : Odd (N.factorization q)) (hl : l.Prime) (hl2 : l ≠ 2)
    (hq1 : q % l = 1) : 2 * l + 1 ≤ q := by
  have hq4 := (special_mod_four h hq hodd).1
  have hlodd : l % 2 = 1 := hl.eq_two_or_odd.resolve_left hl2
  have hq2 := hq.two_le
  have hsplit := Nat.mod_add_div q l
  rw [hq1] at hsplit
  have hbound (t : ℕ) (ht : 1 + l * t = q) : 2 ≤ t := by
    by_cases ht0 : t = 0
    · rw [ht0, mul_zero, add_zero] at ht
      omega
    by_cases ht1 : t = 1
    · rw [ht1, mul_one] at ht
      omega
    omega
  calc
    2 * l + 1 = 1 + l * 2 := by ac_rfl
    _ ≤ 1 + l * (q / l) := Nat.add_le_add_left (Nat.mul_le_mul_left l (hbound _ hsplit)) 1
    _ = q := hsplit

private theorem uni_exists_receivers_of_common_index {N q a m l k : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl37 : 37 ≤ l) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ k) :
    ∃ R : Finset ℕ, R.card ≤ k ∧ (∀ r ∈ R, r.Prime ∧ r ≠ l) ∧
      ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R := by
  let J := eulerIndex q a m
  have hJ3 : 3 ≤ J := three_le_eulerIndex h hq hN hqm
  have hJ0 : J ≠ 0 := by omega
  have hlJ : l ∣ J := dvd_eulerIndex_of_common_index h hq hN hqm hl hl37 hlq hdiv
  have hlmem : l ∈ J.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlJ, hJ0⟩
  refine ⟨insert q (J.primeFactors.erase l), ?_, ?_, ?_⟩
  · calc
      (insert q (J.primeFactors.erase l)).card ≤ (J.primeFactors.erase l).card + 1 :=
        Finset.card_insert_le _ _
      _ = J.primeFactors.card := Finset.card_erase_add_one hlmem
      _ ≤ k := hk
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨hq, hlq.symm⟩
    · obtain ⟨hrl, hrJ⟩ := Finset.mem_erase.mp hr
      exact ⟨Nat.prime_of_mem_primeFactors hrJ, hrl⟩
  · intro p hp hpq s hs hd
    by_cases hsl : s = l
    · exact Or.inl hsl
    have hg : EqSupport.Good N q p :=
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpq⟩
    have hrow := EqSupport.row_dvd_common h hq hN hqm hl hdiv hg
    rw [sigma_one_apply_prime_pow hg.1, Nat.sub_add_cancel hl.one_lt.le] at hrow
    right
    rcases (Nat.Prime.dvd_mul hs).mp (hd.trans hrow) with hsq | hsJ
    · exact Finset.mem_insert.mpr
        (Or.inl ((Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hsq)))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hsl, Nat.mem_primeFactors.mpr ⟨hs, hsJ, hJ0⟩⟩)

private theorem uni_exists_receivers_of_common_index_of_special_mod_ne_one {N q a m l k : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl37 : 37 ≤ l) (hlq : l ≠ q) (hq1 : q % l ≠ 1)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ k) :
    ∃ R : Finset ℕ, R.card + 1 ≤ k ∧ (∀ r ∈ R, r.Prime ∧ r ≠ l) ∧
      ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R := by
  let J := eulerIndex q a m
  have hJ3 : 3 ≤ J := three_le_eulerIndex h hq hN hqm
  have hJ0 : J ≠ 0 := by omega
  have hlJ : l ∣ J := dvd_eulerIndex_of_common_index h hq hN hqm hl hl37 hlq hdiv
  have hlmem : l ∈ J.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlJ, hJ0⟩
  refine ⟨J.primeFactors.erase l, ?_, ?_, ?_⟩
  · calc
      (J.primeFactors.erase l).card + 1 = J.primeFactors.card := Finset.card_erase_add_one hlmem
      _ ≤ k := hk
  · intro r hr
    obtain ⟨hrl, hrJ⟩ := Finset.mem_erase.mp hr
    exact ⟨Nat.prime_of_mem_primeFactors hrJ, hrl⟩
  · intro p hp hpq s hs hd
    by_cases hsl : s = l
    · exact Or.inl hsl
    have hg : EqSupport.Good N q p :=
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpq⟩
    have hσ : s ∣ σ 1 (p ^ (l - 1)) := by
      rwa [sigma_one_apply_prime_pow hg.1, Nat.sub_add_cancel hl.one_lt.le]
    have hmod := (prime_dvd_sigma_prime_pow_of_prime_length hg.1 hs hl hσ).resolve_left hsl
    have hsq : s ≠ q := fun heq => hq1 (heq ▸ hmod)
    have hrow := EqSupport.row_dvd_common h hq hN hqm hl hdiv hg
    have hsplit := (Nat.Prime.dvd_mul hs).mp (hσ.trans hrow)
    have hsJ : s ∣ J := hsplit.resolve_left fun hpow =>
      hsq ((Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hpow))
    exact Or.inr (Finset.mem_erase.mpr ⟨hsl, Nat.mem_primeFactors.mpr ⟨hs, hsJ, hJ0⟩⟩)

/-- A common index prime `l ≥ 137` forces at least three prime factors in the Euler index.

Restricted result; no published source was checked; novelty not verified. -/
theorem three_le_card_primeFactors_eulerIndex_of_common_index_of_ge_137 {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl137 : 137 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    3 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hcard
  have hk : (eulerIndex q a m).primeFactors.card ≤ 2 := by omega
  have hl2 : l ≠ 2 := by omega
  obtain ⟨D, hD1, hD, ht⟩ := exists_shell_parameter_two hl137
  by_cases hlq : l = q
  · obtain ⟨R, hRw, hR, hsupp⟩ :=
      exists_receivers_of_common_index_of_special_eq h hq hN hqm hl hlq hdiv hk
    exact false_of_receivers_of_head_tail (w := 2) h hq hN hqm hl hl2 R hR hRw (by decide)
      (by decide) hD1 hD ht hsupp (by omega)
  by_cases hq1 : q % l = 1
  · obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
    have hodd : Odd (N.factorization q) := hqa ▸ hao
    have hqbig := uni_two_mul_add_one_le_special_of_mod_one h hq hodd hl hl2 hq1
    obtain ⟨R, hRw, hR, hsupp⟩ :=
      uni_exists_receivers_of_common_index h hq hN hqm hl (by omega) hlq hdiv hk
    exact false_of_receivers_of_head_tail (w := 2) h hq hN hqm hl hl2 R hR hRw (by decide)
      (by decide) hD1 hD ht hsupp (by omega)
  · obtain ⟨R, hRw, hR, hsupp⟩ :=
      uni_exists_receivers_of_common_index_of_special_mod_ne_one h hq hN hqm hl (by omega)
        hlq hq1 hdiv hk
    have hD' : 4 * D * 1 ≤ l - 2 :=
      (Nat.mul_le_mul_left (4 * D) (show (1 : ℕ) ≤ 2 by decide)).trans hD
    exact false_of_receivers_of_head_tail (w := 1) h hq hN hqm hl hl2 R hR (by omega)
      (by decide) (by decide) hD1 hD' ht hsupp (by omega)

/-- If `q ≥ 29` and `q % l ≠ 1` with `l ≠ q` and `l ≥ 137`, a common index prime forces
at least four prime factors in the Euler index.

Restricted result; no published source was checked; novelty not verified. -/
theorem four_le_card_primeFactors_eulerIndex_of_common_index_of_special_mod_ne_one
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl137 : 137 ≤ l) (hlq : l ≠ q) (hq1 : q % l ≠ 1)
    (hq29 : 29 ≤ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    4 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hcard
  have hk : (eulerIndex q a m).primeFactors.card ≤ 3 := by omega
  have hl2 : l ≠ 2 := by omega
  obtain ⟨D, hD1, hD, ht⟩ := exists_shell_parameter_two hl137
  obtain ⟨R, hRw, hR, hsupp⟩ :=
    uni_exists_receivers_of_common_index_of_special_mod_ne_one h hq hN hqm hl (by omega)
      hlq hq1 hdiv hk
  exact false_of_receivers_of_head_tail (w := 2) h hq hN hqm hl hl2 R hR (by omega)
    (by decide) (by decide) hD1 hD ht hsupp (by omega)

end OddPerfect

#print axioms OddPerfect.exists_shell_parameter_one
#print axioms OddPerfect.exists_shell_parameter_two
#print axioms OddPerfect.false_of_receivers_of_head_tail
#print axioms OddPerfect.dvd_eulerIndex_of_common_index
#print axioms OddPerfect.three_le_card_primeFactors_eulerIndex_of_common_index_of_ge_137
#print axioms OddPerfect.four_le_card_primeFactors_eulerIndex_of_common_index_of_special_mod_ne_one
