import OddPerfect.CommonIndexHeadCount

/-!
# Five and six prime factors in the Euler index

Setting: N = q^a m^2 odd perfect and a prime l that
divides e + 1 for every ordinary exponent e. A common index prime is not known to exist for
an odd perfect number; the number of prime factors of the Euler index stays unbounded above
and the family is not excluded. Not covered by the bound six in this module: q = 5 and
q = 17 (bound five here; both are covered in `CommonIndexUniformSixSpecial`), and special
primes with q ^ 78 > 79 ^ (l - 6) (bound three or four of `CommonIndexUniform`).
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private def us_H (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem us_H_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ us_H p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

private theorem us_H_le {b p : ℕ} (hb : 2 ≤ b) (hp : b ≤ p) : us_H p ≤ us_H b := by
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hpq : (b : ℚ) ≤ p := by exact_mod_cast hp
  unfold us_H
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hpq]

private theorem us_three_le_of_mem {N p : ℕ} (h : OddPerfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra hlt
  have he : p = 2 := by omega
  exact h.not_two_dvd (he ▸ Nat.dvd_of_mem_primeFactors hp)

private theorem us_two_mul_add_one_le_special_of_mod_one {q l : ℕ} (hq2 : 2 ≤ q)
    (hq4 : q % 4 = 1) (hlodd : l % 2 = 1) (hq1 : q % l = 1) : 2 * l + 1 ≤ q := by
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

private def us_supported (N q l : ℕ) (R : Finset ℕ) : Prop :=
  ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
    s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R

set_option maxHeartbeats 1600000 in
private theorem us_false_of_small_index_card {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l) (hsmall : q ^ 78 ≤ 79 ^ (l - 6))
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 5)
    (hcases : (q ≠ 5 ∧ q ≠ 17) ∨ (eulerIndex q a m).primeFactors.card ≤ 4) : False := by
  let J := eulerIndex q a m
  let Hd := N.primeFactors.filter (fun p => p ≠ q ∧ p ≤ 81)
  let RJ := J.primeFactors.filter (fun s => s % l = 1)
  change J.primeFactors.card ≤ 5 at hk
  change (q ≠ 5 ∧ q ≠ 17) ∨ J.primeFactors.card ≤ 4 at hcases
  have hJ3 : 3 ≤ J := three_le_eulerIndex h hq hN hqm
  have hJ0 : J ≠ 0 := by omega
  have hl2 : l ≠ 2 := by omega
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hq4 := (special_mod_four h hq hodd).1
  have hq2 := hq.two_le
  have hq5 : 5 ≤ q := by omega
  have hHd {p : ℕ} (hp : p ∈ Hd) : p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ 81 :=
    Finset.mem_filter.mp hp
  have hHdpr : ∀ p ∈ Hd, p.Prime ∧ 3 ≤ p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (hHd hp).1, us_three_le_of_mem h (hHd hp).1⟩
  have hzero (hc : Hd.card = 0) : (∏ p ∈ Hd, us_H p) ≤ 1 :=
    le_of_eq (by rw [Finset.card_eq_zero.mp hc, Finset.prod_empty])

  -- Count the head and the receivers as disjoint subsets of the Euler index.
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
  have hUsub : Hd ∪ RJ ⊆ J.primeFactors := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hHdsub hp
    · exact (Finset.mem_filter.mp hp).1
  have hUcard : (Hd ∪ RJ).card = Hd.card + RJ.card := Finset.card_union_of_disjoint hdis

  -- A row prime other than the common index has residue one modulo that index.
  have hrow (p : ℕ) (hp : p ∈ N.primeFactors) (hpq : p ≠ q) (s : ℕ) (hs : s.Prime)
      (hd : s ∣ ∑ i ∈ Finset.range l, p ^ i) :
      s = l ∨ (s % l = 1 ∧ s = q) ∨ s ∈ RJ := by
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
      exact Or.inr (Or.inl ⟨hmod, he⟩)
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hs, hsJ, hJ0⟩, hmod⟩))
  have hRJ_support (hqexcluded : q = l ∨ q % l ≠ 1) : us_supported N q l RJ := by
    intro p hp hpq s hs hd
    rcases hrow p hp hpq s hs hd with hsl | ⟨hmod, hsq⟩ | hsRJ
    · exact Or.inl hsl
    · rcases hqexcluded with hql | hqmod
      · exact Or.inl (hsq.trans hql)
      · exact (hqmod (hsq ▸ hmod)).elim
    · exact Or.inr hsRJ

  obtain ⟨D, hD1, hD, ht⟩ := exists_shell_parameter_five hl337
  have hhead_count {R : Finset ℕ} {w : ℕ} (hR : ∀ s ∈ R, s.Prime ∧ s ≠ l)
      (hRw : R.card ≤ w) (hw1 : 1 ≤ w) (hw2 : w ≤ 2) (hsupp : us_supported N q l R) :
      Hd.card ≤ w := by
    have hmul := Nat.mul_le_mul_left (4 * D) hw2
    have hsize : 4 * D * w ≤ l - 2 := by omega
    exact card_head_le_of_receivers (q := q) h hl hl2 R hR hRw hw1 hD1 hsize ht hsupp
  have hhead0 : 0 ≤ ∏ p ∈ Hd, us_H p :=
    Finset.prod_nonneg fun p hp => us_H_nonneg (hHdpr p hp).1.two_le
  have hclose {R : Finset ℕ} {w : ℕ} {g b : ℚ} (hR : ∀ s ∈ R, s.Prime ∧ s ≠ l)
      (hRw : R.card ≤ w) (hw1 : 1 ≤ w) (hw5 : w ≤ 5) (hsupp : us_supported N q l R)
      (hg : us_H q ≤ g) (hb : (∏ p ∈ Hd, us_H p) ≤ b)
      (hnum : g * b * (80 / (80 - (w : ℚ))) ≤ 2) : False := by
    have hmul := Nat.mul_le_mul_left (2 * D) hw5
    have hsize : 2 * D * w ≤ l - 2 := by omega
    have hab : (2 : ℚ) < us_H q * (∏ p ∈ Hd, us_H p) * (80 / (80 - (w : ℚ))) :=
      two_lt_special_mul_head_mul_tail h hq hN hqm hl hl2 R hR hRw hw1 hw5 hD1 hsize ht hsupp
    have hwq : (w : ℚ) ≤ 5 := by exact_mod_cast hw5
    have htail0 : (0 : ℚ) ≤ 80 / (80 - (w : ℚ)) := div_nonneg (by norm_num) (by linarith)
    have hg0 := (us_H_nonneg hq2).trans hg
    have hprod := mul_le_mul hg hb hhead0 hg0
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hprod htail0).trans hnum)) hab

  -- When the special prime is large, the same width bounds apply in both roles.
  have hlarge (hq337 : 337 ≤ q) (R : Finset ℕ) (hR : ∀ s ∈ R, s.Prime ∧ s ≠ l)
      (hsupp : us_supported N q l R) (hcount : Hd.card + R.card ≤ 5) : False := by
    have hg : us_H q ≤ 337 / 336 := calc
      us_H q ≤ us_H 337 := us_H_le (by decide) hq337
      _ = 337 / 336 := by norm_num [us_H]
    by_cases hR1 : R.card ≤ 1
    · have hc := hhead_count hR hR1 (by decide) (by decide) hsupp
      exact hclose hR hR1 (by decide) (by decide) hsupp hg
        (prod_div_pred_le_of_card_le_one hHdpr hc) (by norm_num)
    rcases (show R.card = 2 ∨ R.card = 3 ∨ R.card = 4 ∨ R.card = 5 by omega) with
      hw | hw | hw | hw
    · have hc := hhead_count hR hw.le (by decide) (by decide) hsupp
      exact hclose hR hw.le (by decide) (by decide) hsupp hg
        (prod_div_pred_le_of_card_le_two hHdpr hc) (by norm_num)
    · exact hclose hR hw.le (by decide) (by decide) hsupp hg
        (prod_div_pred_le_of_card_le_two hHdpr (by omega)) (by norm_num)
    · exact hclose hR hw.le (by decide) (by decide) hsupp hg
        (prod_div_pred_le_of_card_le_one hHdpr (by omega)) (by norm_num)
    · exact hclose hR hw.le (by decide) (by decide) hsupp hg (hzero (by omega)) (by norm_num)

  by_cases hlq : l = q
  · have hcount := Finset.card_le_card hUsub
    exact hlarge (hlq ▸ hl337) RJ hRJ (hRJ_support (Or.inl hlq.symm)) (by omega)
  have hlJ := dvd_eulerIndex_of_common_index h hq hN hqm hl (by omega) hlq hdiv
  have hlmem : l ∈ J.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlJ, hJ0⟩
  have hlU : l ∉ Hd ∪ RJ := by
    intro hlU
    rcases Finset.mem_union.mp hlU with hlHd | hlRJ
    · have hl81 := (hHd hlHd).2.2
      omega
    · exact (hRJ l hlRJ).2 rfl
  have hUerase : Hd ∪ RJ ⊆ J.primeFactors.erase l := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨fun he => hlU (he ▸ hp), hUsub hp⟩
  have hcount : Hd.card + RJ.card + 1 ≤ J.primeFactors.card := by
    have hsub := Finset.card_le_card hUerase
    have herase := Finset.card_erase_add_one hlmem
    omega
  by_cases hqmod : q % l = 1
  · have hqbound := us_two_mul_add_one_le_special_of_mod_one
      hq2 hq4 (hl.eq_two_or_odd.resolve_left hl2) hqmod
    have hR : ∀ s ∈ insert q RJ, s.Prime ∧ s ≠ l := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨hq, fun he => hlq he.symm⟩
      · exact hRJ s hs
    have hsupp : us_supported N q l (insert q RJ) := by
      intro p hp hpq s hs hd
      rcases hrow p hp hpq s hs hd with hsl | ⟨_, hsq⟩ | hsRJ
      · exact Or.inl hsl
      · exact Or.inr (Finset.mem_insert.mpr (Or.inl hsq))
      · exact Or.inr (Finset.mem_insert_of_mem hsRJ)
    have hRcard : (insert q RJ).card ≤ RJ.card + 1 := Finset.card_insert_le _ _
    exact hlarge (by omega) (insert q RJ) hR hsupp (by omega)

  have hsupp := hRJ_support (Or.inr hqmod)
  have hg : us_H q ≤ 5 / 4 := calc
    us_H q ≤ us_H 5 := us_H_le (by decide) hq5
    _ = 5 / 4 := by norm_num [us_H]
  by_cases hR1 : RJ.card ≤ 1
  · have hc := hhead_count hRJ hR1 (by decide) (by decide) hsupp
    exact hclose hRJ hR1 (by decide) (by decide) hsupp hg
      (prod_div_pred_le_of_card_le_one hHdpr hc) (by norm_num)
  rcases (show RJ.card = 2 ∨ RJ.card = 3 ∨ RJ.card = 4 by omega) with hw | hw | hw
  · rcases hcases with ⟨hne5, hne17⟩ | hk4
    · have hc : Hd.card ≤ 2 := by omega
      by_cases hq29 : 29 ≤ q
      · have hg29 : us_H q ≤ 29 / 28 := calc
          us_H q ≤ us_H 29 := us_H_le (by decide) hq29
          _ = 29 / 28 := by norm_num [us_H]
        exact hclose hRJ hw.le (by decide) (by decide) hsupp hg29
          (prod_div_pred_le_of_card_le_two hHdpr hc) (by norm_num)
      have hq9 : q ≠ 9 := fun he => (by decide : ¬ Nat.Prime 9) (he ▸ hq)
      have hq21 : q ≠ 21 := fun he => (by decide : ¬ Nat.Prime 21) (he ▸ hq)
      have hq25 : q ≠ 25 := fun he => (by decide : ¬ Nat.Prime 25) (he ▸ hq)
      have hq13 : q = 13 := by omega
      have h7dvd : 7 ∣ q + 1 := by
        rw [hq13]
        decide
      obtain ⟨h7N, h7q⟩ :=
        mem_primeFactors_of_dvd_special_succ h hq hodd (by decide) (by decide) h7dvd
      have h7 : 7 ∈ Hd := Finset.mem_filter.mpr ⟨h7N, h7q, by decide⟩
      have hg13 : us_H q ≤ 13 / 12 := by norm_num [hq13, us_H]
      exact hclose hRJ hw.le (by decide) (by decide) hsupp hg13
        (prod_div_pred_le_of_card_le_two_of_seven_mem hHdpr hc h7) (by norm_num)
    · exact hclose hRJ hw.le (by decide) (by decide) hsupp hg
        (prod_div_pred_le_of_card_le_one hHdpr (by omega)) (by norm_num)
  · by_cases hk4 : J.primeFactors.card ≤ 4
    · exact hclose hRJ hw.le (by decide) (by decide) hsupp hg (hzero (by omega)) (by norm_num)
    · exact hclose hRJ hw.le (by decide) (by decide) hsupp hg
        (prod_div_pred_le_of_card_le_one hHdpr (by omega)) (by norm_num)
  · exact hclose hRJ hw.le (by decide) (by decide) hsupp hg (hzero (by omega)) (by norm_num)

/-- A common index at least `337` gives six Euler index prime factors under the special
power bound when the special prime differs from `5` and `17`.

Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_special_small {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l) (hsmall : q ^ 78 ≤ 79 ^ (l - 6)) (hq5 : q ≠ 5)
    (hq17 : q ≠ 17) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hcard
  exact us_false_of_small_index_card h hq hN hqm hl hl337 hsmall hdiv (by omega)
    (Or.inl ⟨hq5, hq17⟩)

/-- A common index at least `337` gives five Euler index prime factors under the special
power bound.

Restricted result; no published source was checked; novelty not verified. -/
theorem five_le_card_primeFactors_eulerIndex_of_common_index_of_special_small {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l) (hsmall : q ^ 78 ≤ 79 ^ (l - 6))
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    5 ≤ (eulerIndex q a m).primeFactors.card := by
  rcases Classical.em (q ≠ 5 ∧ q ≠ 17) with ⟨hq5, hq17⟩ | -
  · exact (show 5 ≤ 6 by decide).trans
      (six_le_card_primeFactors_eulerIndex_of_common_index_of_special_small
        h hq hN hqm hl hl337 hsmall hq5 hq17 hdiv)
  · by_contra hcard
    have hk4 : (eulerIndex q a m).primeFactors.card ≤ 4 := by omega
    exact us_false_of_small_index_card h hq hN hqm hl hl337 hsmall hdiv
      (hk4.trans (by decide)) (Or.inr hk4)

/-- A common index at least `337` equal to the special prime gives six Euler index prime
factors.

Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_eq_of_ge_337 {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l) (hlq : l = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  subst l
  exact six_le_card_primeFactors_eulerIndex_of_common_index_of_special_small
    h hq hN hqm hl hl337 (pow_le_pow_of_ge_337 hl337) (by omega) (by omega) hdiv

/-- A common index at least `337` above the special prime gives six Euler index prime factors
when the special prime differs from `5` and `17`.

Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337 {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l) (hql : q < l) (hq5 : q ≠ 5) (hq17 : q ≠ 17)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  have hsmall := (Nat.pow_le_pow_left hql.le 78).trans (pow_le_pow_of_ge_337 hl337)
  exact six_le_card_primeFactors_eulerIndex_of_common_index_of_special_small
    h hq hN hqm hl hl337 hsmall hq5 hq17 hdiv

/-- A common index at least `337` above the special prime gives five Euler index prime
factors.

Restricted result; no published source was checked; novelty not verified. -/
theorem five_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337 {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l) (hql : q < l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    5 ≤ (eulerIndex q a m).primeFactors.card := by
  have hsmall := (Nat.pow_le_pow_left hql.le 78).trans (pow_le_pow_of_ge_337 hl337)
  exact five_le_card_primeFactors_eulerIndex_of_common_index_of_special_small
    h hq hN hqm hl hl337 hsmall hdiv

/-- At most five Euler index prime factors force the special prime above the power bound
when it differs from `5` and `17`.

Restricted result; no published source was checked; novelty not verified. -/
theorem pow_lt_special_pow_of_card_le_five {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l) (hq5 : q ≠ 5) (hq17 : q ≠ 17)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 5) :
    79 ^ (l - 6) < q ^ 78 := by
  apply lt_of_not_ge
  intro hsmall
  have hcard := six_le_card_primeFactors_eulerIndex_of_common_index_of_special_small
    h hq hN hqm hl hl337 hsmall hq5 hq17 hdiv
  omega

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_small
#print axioms OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_of_special_small
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_eq_of_ge_337
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337
#print axioms OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337
#print axioms OddPerfect.pow_lt_special_pow_of_card_le_five
