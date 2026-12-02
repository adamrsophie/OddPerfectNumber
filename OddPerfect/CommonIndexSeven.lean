import OddPerfect.CommonIndexSevenBridge
import OddPerfect.CommonIndexSevenGapData
import OddPerfect.CommonIndexSixHead

/-!
# Common index: seven prime factors of the Euler index from 8000

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime
dividing e + 1 for every ordinary exponent e. For l at least 8000, J has at least seven
prime factors, for every special prime and every special exponent. Not covered: l below
8000. The number of prime factors of J and the special exponent stay unbounded. A common
index prime is not known to exist for an odd perfect number; nothing is excluded here.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

open OddPerfect.IntervalSearch

private theorem seven_choose_gt {l D : ℕ} (hD : 85 ≤ D) (hl : l ≤ 42 * D + 43) :
    l < (1 + 1 + D).choose D := by
  have hsym : (D + 2).choose D = (D + 2).choose 2 := by
    apply Nat.choose_symm_add
  have hprod : 2 * (42 * D + 44) ≤ (D + 2) * (D + 1) := by
    have hmul := Nat.mul_le_mul_left D hD
    nlinarith only [hmul, hD]
  change l < (2 + D).choose D
  rw [Nat.add_comm 2 D, hsym, Nat.choose_two_right, show D + 2 - 1 = D + 1 by omega]
  omega

private theorem seven_shell_parameter {l : ℕ} (hl : 8000 ≤ l) :
    ∃ D : ℕ, 1 ≤ D ∧ 2 * D * 6 ≤ l - 2 ∧ l < (1 + 1 + D).choose D := by
  let D := (l - 2) / 12
  have hD : 666 ≤ D := by dsimp [D]; omega
  have hfloor : 12 * D ≤ l - 2 := by dsimp [D]; omega
  have hceil : l ≤ 12 * D + 13 := by dsimp [D]; omega
  exact ⟨D, by omega, by omega, seven_choose_gt (by omega) (by omega)⟩

private theorem seven_head_parameter {l : ℕ} (hl : 8000 ≤ l) :
    ∃ D : ℕ, 1 ≤ D ∧ (3 ^ 14) ^ (D * 3) ≤ 3 ^ (l - 2) ∧ l < (1 + 1 + D).choose D := by
  let D := (l - 2) / 42
  have hD : 190 ≤ D := by dsimp [D]; omega
  have hfloor : 42 * D ≤ l - 2 := by dsimp [D]; omega
  have hceil : l ≤ 42 * D + 43 := by dsimp [D]; omega
  refine ⟨D, by omega, ?_, seven_choose_gt (by omega) hceil⟩
  rw [← pow_mul, show 14 * (D * 3) = 42 * D by omega]
  exact Nat.pow_le_pow_right (by decide) hfloor

private theorem seven_receiver_count {l : ℕ} (hl : 8000 ≤ l) :
    ∃ f : ℕ, f * 6 ≤ l - 2 ∧ l < ∑ j ∈ Finset.range (f / 43 + 1), (f - 43 * j + 1) := by
  let f := (l - 2) / 6
  have hf : 1333 ≤ f := by dsimp [f]; omega
  have hfloor : f * 6 ≤ l - 2 := by dsimp [f]; omega
  have hceil : l ≤ 6 * f + 7 := by dsimp [f]; omega
  have hsum : (∑ j ∈ Finset.range 12, (f - 43 * j + 1)) = 12 * f - 2826 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  have hsubset : Finset.range 12 ⊆ Finset.range (f / 43 + 1) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (by omega)
  refine ⟨f, hfloor, lt_of_lt_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_)⟩
  · rw [hsum]
    omega
  · exact fun _ _ _ => Nat.zero_le _

private def sevenUpperNumerator : ℕ := 2 * 2 ^ 540

private def sevenUpperDenominator : ℕ := (2 ^ 90 - 1) ^ 6

private theorem seven_upper_den_pos : 0 < sevenUpperDenominator := by decide +kernel

private theorem seven_upper_one : 1 * sevenUpperDenominator ≤ sevenUpperNumerator * 1 := by
  decide +kernel

private def sevenSpecial (q a : ℕ) : ℚ :=
  ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ)

private def sevenProduct (T : Finset ℕ) : ℚ :=
  ∏ p ∈ T, (p : ℚ) / ((p : ℚ) - 1)

private theorem seven_special_one_le {q a : ℕ} (hq : q.Prime) : 1 ≤ sevenSpecial q a := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  unfold sevenSpecial
  rw [sigma_one_apply_prime_pow hq]
  push_cast
  rw [le_div_iff₀ (pow_pos hq0 a), one_mul]
  exact Finset.single_le_sum (fun i _ => pow_nonneg hq0.le i)
    (Finset.mem_range.mpr (Nat.lt_succ_self a))

private theorem seven_factor_pos {p : ℕ} (hp : 1 < p) : 0 < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_pos (zero_lt_one.trans hp') (sub_pos.mpr hp')

private theorem seven_product_pos {T : Finset ℕ} (hT : ∀ p ∈ T, 3 ≤ p) :
    0 < sevenProduct T := by
  unfold sevenProduct
  exact Finset.prod_pos (fun p hp => seven_factor_pos ((by decide : 1 < 3).trans_le (hT p hp)))

private theorem seven_ratio_le {b q : ℕ} (hb : 1 < b) (hbq : b ≤ q) :
    (q : ℚ) / ((q : ℚ) - 1) ≤ (b : ℚ) / ((b : ℚ) - 1) := by
  have hb' : (1 : ℚ) < b := by exact_mod_cast hb
  have hbq' : (b : ℚ) ≤ q := by exact_mod_cast hbq
  rw [div_le_div_iff₀ (sub_pos.mpr (hb'.trans_le hbq')) (sub_pos.mpr hb')]
  nlinarith only [hbq']

private theorem seven_scaled_lower {Ln Ld b : ℕ} {I P : ℚ} (hb : 1 < b) (hP : 0 ≤ P)
    (hlo : (Ln : ℚ) / Ld < I * P) (hI : I ≤ (b : ℚ) / ((b : ℚ) - 1)) :
    ((Ln * (b - 1) : ℕ) : ℚ) / ((Ld * b : ℕ) : ℚ) < P := calc
  _ = ((Ln : ℚ) / Ld) / ((b : ℚ) / ((b : ℚ) - 1)) := by
    rw [div_eq_mul_inv ((Ln : ℚ) / Ld), inv_div, div_mul_div_comm,
      Nat.cast_mul Ln (b - 1), Nat.cast_mul Ld b, Nat.cast_sub hb.le, Nat.cast_one]
  _ < P := (div_lt_iff₀ (seven_factor_pos hb)).2 <| by
    rw [mul_comm P]
    exact hlo.trans_le (mul_le_mul_of_nonneg_right hI hP)

private theorem seven_special_mod_four {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    q % 4 = 1 ∧ a % 4 = 1 := by
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  simpa only [hqa] using special_mod_four h hq (hqa ▸ hao)

private theorem seven_head_members {N q B : ℕ}
    (hord : ∀ p ∈ N.primeFactors.erase q, 3 ≤ p) :
    ∀ t ∈ (N.primeFactors.erase q).filter (fun p => p ≤ B),
      t.Prime ∧ 3 ≤ t ∧ t ≤ B ∧ t ≠ q := by
  intro t ht
  obtain ⟨htord, htB⟩ := Finset.mem_filter.mp ht
  obtain ⟨htq, htN⟩ := Finset.mem_erase.mp htord
  exact ⟨Nat.prime_of_mem_primeFactors htN, hord t htord, htB, htq⟩

private theorem seven_admissible {T : Finset ℕ} {B q skip : ℕ}
    (hT : ∀ t ∈ T, t.Prime ∧ 3 ≤ t ∧ t ≤ B ∧ t ≠ q)
    (hskip : skip = 0 ∨ skip = q) :
    ∀ t ∈ T, 3 ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true := by
  intro t ht
  obtain ⟨htp, ht3, htB, htq⟩ := hT t ht
  have hne : t ≠ skip := by
    rcases hskip with rfl | rfl
    · exact htp.ne_zero
    · exact htq
  exact ⟨ht3, htB, htp.odd_of_ne_two (by omega), adm_of_prime htp hne⟩

private theorem seven_excl_unscaled {Ln Ld B slots : ℕ} {T : Finset ℕ}
    (hexcl : Excl Ln Ld sevenUpperNumerator sevenUpperDenominator B 0 slots 3 1 1)
    (hT : ∀ t ∈ T, 3 ≤ t ∧ t ≤ B ∧ Odd t ∧ adm 0 t = true) (hcard : T.card ≤ slots)
    (hlo : (Ln : ℚ) / Ld < sevenProduct T)
    (hhi : sevenProduct T ≤ (sevenUpperNumerator : ℚ) / sevenUpperDenominator) : False := by
  have hno := hexcl T hT hcard
  simp only [Nat.cast_one, div_one, one_mul] at hno
  exact hno ⟨hlo, hhi⟩

private theorem seven_search_head {q a B Ln Ld slots b prev : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 1) (ha4 : a % 4 = 1)
    (hLd : 0 < Ld) (hb : 1 < b) (hprev : b - 1 = prev)
    (hT : ∀ t ∈ T, t.Prime ∧ 3 ≤ t ∧ t ≤ B ∧ t ≠ q)
    (hcard : T.card ≤ slots) (hlo : (Ln : ℚ) / Ld < sevenSpecial q a * sevenProduct T)
    (hhi : sevenSpecial q a * sevenProduct T ≤
      (sevenUpperNumerator : ℚ) / sevenUpperDenominator)
    (hsmall : q < b → 5 ≤ q → SevenData.mixedOK Ln Ld B slots q = true)
    (hlarge : search (Ln * prev) (Ld * b) sevenUpperNumerator sevenUpperDenominator
      B 0 40 true slots 3 1 1 = true) : False := by
  have hP := seven_product_pos (fun t ht => (hT t ht).2.1)
  have hodd : Odd (3 : ℕ) := ⟨1, rfl⟩
  by_cases hbq : b ≤ q
  · have hI := (special_ratio_lt (a := a) hq).le.trans (seven_ratio_le hb hbq)
    have hlo' := seven_scaled_lower hb hP.le hlo hI
    rw [hprev] at hlo'
    have hhi' : sevenProduct T ≤ (sevenUpperNumerator : ℚ) / sevenUpperDenominator := by
      calc
        sevenProduct T = 1 * sevenProduct T := (one_mul _).symm
        _ ≤ sevenSpecial q a * sevenProduct T :=
          mul_le_mul_of_nonneg_right (seven_special_one_le hq) hP.le
        _ ≤ _ := hhi
    have hLd' : 0 < Ld * b := Nat.mul_pos hLd (zero_lt_one.trans hb)
    exact seven_excl_unscaled
      (excl_of_search hLd' seven_upper_den_pos Nat.one_pos Nat.one_pos le_rfl
        hodd seven_upper_one hlarge)
      (seven_admissible hT (Or.inl rfl)) hcard hlo' hhi'
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  have ha9 (ha1 : a ≠ 1) (ha5 : a ≠ 5) : 9 ≤ a := by omega
  have hm := hsmall (lt_of_not_ge hbq) hq5
  simp only [SevenData.mixedOK, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨h1, hs1⟩, h5⟩, hs5⟩, h9⟩, hs9⟩ := hm
  have hadm := seven_admissible hT (Or.inr rfl)
  by_cases ha1 : a = 1
  · subst a
    have hI : sevenSpecial q 1 = ((q + 1 : ℕ) : ℚ) / (q : ℚ) := special_ratio_one hq
    rw [hI] at hlo hhi
    exact excl_of_search hLd seven_upper_den_pos hq.pos (Nat.succ_pos q) le_rfl hodd
      h1 hs1 T hadm hcard ⟨hlo, hhi⟩
  have hqpow {k : ℕ} (hk : 1 ≤ k) : 1 < q ^ k := by
    have hle : q ^ 1 ≤ q ^ k := Nat.pow_le_pow_right hq.one_lt.le hk
    rw [pow_one] at hle
    exact hq.one_lt.trans_le hle
  have hpred : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  by_cases ha5 : a = 5
  · subst a
    have hI : sevenSpecial q 5 = ((q ^ 6 - 1 : ℕ) : ℚ) /
        ((q ^ 5 * (q - 1) : ℕ) : ℚ) := special_ratio_five hq
    rw [hI] at hlo hhi
    exact excl_of_search hLd seven_upper_den_pos (Nat.mul_pos (pow_pos hq.pos 5) hpred)
      (Nat.sub_pos_of_lt (hqpow (by decide : 1 ≤ 6))) le_rfl hodd
      h5 hs5 T hadm hcard ⟨hlo, hhi⟩
  have hcut : 0 < q ^ 10 - 1 := Nat.sub_pos_of_lt (hqpow (by decide : 1 ≤ 10))
  have hcutQ : (0 : ℚ) < ((q ^ 10 - 1 : ℕ) : ℚ) := by exact_mod_cast hcut
  have hpowQ : (0 : ℚ) < ((q ^ 10 : ℕ) : ℚ) := by exact_mod_cast (pow_pos hq.pos 10)
  apply excl_of_search hLd (Nat.mul_pos seven_upper_den_pos hcut) hpred hq.pos le_rfl hodd
    h9 hs9 T hadm hcard
  rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  refine ⟨hlo.trans (mul_lt_mul_of_pos_right (special_ratio_lt hq) hP), ?_⟩
  change _ ≤ ((sevenUpperNumerator * q ^ 10 : ℕ) : ℚ) /
    ((sevenUpperDenominator * (q ^ 10 - 1) : ℕ) : ℚ)
  calc
    _ ≤ ((sevenUpperNumerator : ℚ) / sevenUpperDenominator) /
        (((q ^ 10 - 1 : ℕ) : ℚ) / ((q ^ 10 : ℕ) : ℚ)) := by
      apply (le_div_iff₀ (div_pos hcutQ hpowQ)).2
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (special_ratio_ge_nine hq (ha9 ha1 ha5)) hP.le).trans hhi
    _ = _ := by
      rw [div_eq_mul_inv ((sevenUpperNumerator : ℚ) / sevenUpperDenominator),
        inv_div, div_mul_div_comm, Nat.cast_mul sevenUpperNumerator (q ^ 10),
        Nat.cast_mul sevenUpperDenominator (q ^ 10 - 1)]

private theorem seven_head_lower {N q a m l w B : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl8000 : 8000 ≤ l)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ l < r)
    (hRw : R.card ≤ w) (hw1 : 1 ≤ w) (hw6 : w ≤ 6) (hB : w + 2 ≤ B)
    (hsupp : ∀ p ∈ N.primeFactors.erase q, p.Prime ∧ 3 ≤ p ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    ((2 * (B - (w + 1)) : ℕ) : ℚ) / ((B - 1 : ℕ) : ℚ) <
      sevenSpecial q a * sevenProduct ((N.primeFactors.erase q).filter (fun p => p ≤ B)) := by
  obtain ⟨D, hD1, hD, ht⟩ := seven_shell_parameter hl8000
  rw [show B - (w + 1) = B - 1 - w by omega]
  exact lt_special_mul_prod_head_of_supported h hq hN hqm hl (by omega) R
    (fun r hr => ⟨(hR r hr).1, (hR r hr).2.ne'⟩) hRw hw1 hD1
    ((Nat.mul_le_mul_left (2 * D) hw6).trans hD) ht hB hsupp

private theorem seven_small_head_card {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl8000 : 8000 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 6) (R : Finset ℕ)
    (hcount : ∀ P : Finset ℕ, (∀ p ∈ P, p < l ∧ p ∣ eulerIndex q a m ∧ p.Prime) →
      P.card + R.card ≤ 6)
    (hq20 : q ≤ 10 ^ 20) :
    ((N.primeFactors.erase q).filter (fun p => p ≤ 1100)).card + R.card ≤ 6 := by
  apply hcount
  intro p hp
  obtain ⟨hpord, hpB⟩ := Finset.mem_filter.mp hp
  exact ⟨hpB.trans_lt ((by decide : 1100 < 8000).trans_le hl8000),
    dvd_eulerIndex_of_common_index_of_le_1100 h hq hN hqm hl hl8000 hdiv hk hq20 hpord hpB,
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hpord).2⟩

private theorem false_of_special_gt {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl8000 : 8000 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (R : Finset ℕ) (hR6 : R.card ≤ 6) (hR : ∀ r ∈ R, r.Prime ∧ l < r)
    (hsupp : ∀ p ∈ N.primeFactors.erase q, p.Prime ∧ 3 ≤ p ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hq20 : 10 ^ 20 < q) : False := by
  let T := (N.primeFactors.erase q).filter (fun p => p ≤ 3 ^ 43)
  have hT : ∀ t ∈ T, t.Prime ∧ 3 ≤ t ∧ t ≤ 3 ^ 43 ∧ t ≠ q :=
    seven_head_members (fun p hp => (hsupp p hp).2.1)
  obtain ⟨f, hf, hcount⟩ := seven_receiver_count hl8000
  have hl2 : l ≠ 2 := ((by decide : 2 < 8000).trans_le hl8000).ne'
  have hcard : T.card ≤ 6 := by
    refine le_trans ?_ hR6
    refine card_le_card_of_receiver_powers (G := 43) (B := 3 ^ 43) hl hl2 R T
      (fun r hr => ⟨(hR r hr).1, (hR r hr).2.ne'⟩)
      ((Nat.mul_le_mul_left f hR6).trans hf) hcount le_rfl ?_
    intro p hp
    obtain ⟨hpord, hpB⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hp3, hrow⟩ := hsupp p hpord
    exact ⟨hpp, hp3, hpB, hrow⟩
  have hlo := seven_head_lower h hq hN hqm hl hl8000 R hR hR6
    (by decide) (by decide) (by decide +kernel : 6 + 2 ≤ (3 ^ 43 : ℕ)) hsupp
  have hb : 1 < (10 ^ 20 : ℕ) := by decide +kernel
  have hI := (special_ratio_lt (a := a) hq).le.trans (seven_ratio_le hb hq20.le)
  have hlo' := seven_scaled_lower hb (seven_product_pos (fun p hp => (hT p hp).2.1)).le hlo hI
  have hhi : sevenProduct T ≤ (sevenUpperNumerator : ℚ) / sevenUpperDenominator :=
    prod_div_pred_le_of_common_index_of_card_le_six h hq hN hqm hl
      ((by decide : 337 ≤ 8000).trans hl8000) hdiv T (Finset.filter_subset _ _) hcard
  exact seven_excl_unscaled SevenData.excl_six_slots
    (seven_admissible hT (Or.inl rfl)) hcard hlo' hhi

private theorem false_of_card_le_three {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl8000 : 8000 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (R : Finset ℕ) (hR3 : R.card ≤ 3) (hR : ∀ r ∈ R, r.Prime ∧ l < r)
    (hsupp : ∀ p ∈ N.primeFactors.erase q, p.Prime ∧ 3 ≤ p ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) : False := by
  let T := (N.primeFactors.erase q).filter (fun p => p ≤ 3 ^ 14)
  have hT : ∀ t ∈ T, t.Prime ∧ 3 ≤ t ∧ t ≤ 3 ^ 14 ∧ t ≠ q :=
    seven_head_members (fun p hp => (hsupp p hp).2.1)
  obtain ⟨D, hD1, hpow, ht⟩ := seven_head_parameter hl8000
  have hcard : T.card ≤ 3 := by
    have hc := card_head_le (t := 1) hl (by omega) R T
      (fun r hr => ⟨(hR r hr).1, (hR r hr).2.ne'⟩) hR3 (by decide) hD1 hpow ht (by
        intro p hp
        obtain ⟨hpord, hpB⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpp, hp3, hrow⟩ := hsupp p hpord
        exact ⟨hpp, hp3, hpB, hrow⟩)
    exact hc
  have hlo : ((2 * (3 ^ 14 - 4) : ℕ) : ℚ) / ((3 ^ 14 - 1 : ℕ) : ℚ) <
      sevenSpecial q a * sevenProduct T :=
    seven_head_lower (B := 3 ^ 14) h hq hN hqm hl hl8000 R hR hR3
      (by decide) (by decide) (by decide) hsupp
  have hhi : sevenSpecial q a * sevenProduct T ≤ (sevenUpperNumerator : ℚ) /
      sevenUpperDenominator :=
    special_mul_prod_div_pred_le_of_common_index h hq hN hqm hl
      ((by decide : 337 ≤ 8000).trans hl8000) hdiv T (Finset.filter_subset _ _)
      (hcard.trans (by decide))
  obtain ⟨hq4, ha4⟩ := seven_special_mod_four h hq hN hqm
  exact seven_search_head (B := 3 ^ 14) (Ln := 2 * (3 ^ 14 - 4)) (Ld := 3 ^ 14 - 1)
    (slots := 3) (b := 257) (prev := 256) hq hq4 ha4 (by decide) (by decide) (by decide)
    hT hcard hlo hhi (fun hq' hq5 => SevenData.mixedOK_three q hq' hq5 hq4)
    SevenData.search_three_large

private theorem false_of_card_eq_four {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl8000 : 8000 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 6)
    (R : Finset ℕ) (hR4 : R.card = 4) (hR : ∀ r ∈ R, r.Prime ∧ l < r)
    (hsupp : ∀ p ∈ N.primeFactors.erase q, p.Prime ∧ 3 ≤ p ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hcount : ∀ P : Finset ℕ, (∀ p ∈ P, p < l ∧ p ∣ eulerIndex q a m ∧ p.Prime) →
      P.card + R.card ≤ 6)
    (hq20 : q ≤ 10 ^ 20) : False := by
  let T := (N.primeFactors.erase q).filter (fun p => p ≤ 1100)
  have hT : ∀ t ∈ T, t.Prime ∧ 3 ≤ t ∧ t ≤ 1100 ∧ t ≠ q :=
    seven_head_members (fun p hp => (hsupp p hp).2.1)
  have hsum : T.card + R.card ≤ 6 :=
    seven_small_head_card h hq hN hqm hl hl8000 hdiv hk R hcount hq20
  have hcard : T.card ≤ 2 := by
    rw [hR4] at hsum
    exact Nat.le_of_add_le_add_right (show T.card + 4 ≤ 2 + 4 from hsum)
  have hlo : ((2 * 1095 : ℕ) : ℚ) / ((1099 : ℕ) : ℚ) <
      sevenSpecial q a * sevenProduct T := by
    have hlo' := seven_head_lower (w := 4) (B := 1100) h hq hN hqm hl hl8000 R hR hR4.le
      (by decide) (by decide) (by decide) hsupp
    simpa only [show (1100 : ℕ) - (4 + 1) = 1095 by decide,
      show (1100 : ℕ) - 1 = 1099 by decide] using hlo'
  have hhi : sevenSpecial q a * sevenProduct T ≤ (sevenUpperNumerator : ℚ) /
      sevenUpperDenominator :=
    special_mul_prod_div_pred_le_of_common_index h hq hN hqm hl
      ((by decide : 337 ≤ 8000).trans hl8000) hdiv T (Finset.filter_subset _ _)
      (hcard.trans (by decide))
  obtain ⟨hq4, ha4⟩ := seven_special_mod_four h hq hN hqm
  exact seven_search_head (B := 1100) (Ln := 2 * 1095) (Ld := 1099)
    (slots := 2) (b := 17) (prev := 16) hq hq4 ha4 (by decide) (by decide) (by decide)
    hT hcard hlo hhi (fun hq' hq5 => SevenData.mixedOK_two q hq' hq5 hq4)
    SevenData.search_two_large

private theorem false_of_five_le_card {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl8000 : 8000 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 6)
    (R : Finset ℕ) (hR5 : 5 ≤ R.card) (hR6 : R.card ≤ 6) (hR : ∀ r ∈ R, r.Prime ∧ l < r)
    (hsupp : ∀ p ∈ N.primeFactors.erase q, p.Prime ∧ 3 ≤ p ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hcount : ∀ P : Finset ℕ, (∀ p ∈ P, p < l ∧ p ∣ eulerIndex q a m ∧ p.Prime) →
      P.card + R.card ≤ 6)
    (hq20 : q ≤ 10 ^ 20) : False := by
  let T := (N.primeFactors.erase q).filter (fun p => p ≤ 1100)
  have hT : ∀ t ∈ T, t.Prime ∧ 3 ≤ t :=
    fun p hp => by
      obtain ⟨hpord, _⟩ := Finset.mem_filter.mp hp
      exact ⟨(hsupp p hpord).1, (hsupp p hpord).2.1⟩
  have hsum : T.card + R.card ≤ 6 :=
    seven_small_head_card h hq hN hqm hl hl8000 hdiv hk R hcount hq20
  clear hq20
  have hcard : T.card ≤ 1 := by omega
  have hP : sevenProduct T ≤ 3 / 2 := prod_div_pred_le_of_card_le_one hT hcard
  have hq4 := (seven_special_mod_four h hq hN hqm).1
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  have hI : sevenSpecial q a < 5 / 4 := by
    refine (special_ratio_lt hq).trans_le ((seven_ratio_le (by decide) hq5).trans_eq ?_)
    norm_num
  have hlo := seven_head_lower (B := 1100) h hq hN hqm hl hl8000 R hR hR6
    (by decide) (by decide) (by decide) hsupp
  have hhi : sevenSpecial q a * sevenProduct T < 15 / 8 := calc
    _ < (5 / 4) * sevenProduct T :=
      mul_lt_mul_of_pos_right hI (seven_product_pos (fun p hp => (hT p hp).2))
    _ ≤ (5 / 4) * (3 / 2) := mul_le_mul_of_nonneg_left hP (by norm_num)
    _ = _ := by norm_num
  have hbound : (15 : ℚ) / 8 ≤ ((2 * (1100 - (6 + 1)) : ℕ) : ℚ) /
      ((1100 - 1 : ℕ) : ℚ) := by norm_num
  exact (not_lt_of_ge hbound) (hlo.trans hhi)

/-- If a prime `l ≥ 8000` divides `e + 1` for every ordinary exponent `e` of an odd perfect
number `N = q ^ a * m ^ 2`, the Euler index has at least seven prime factors, for every
special prime and every special exponent. Not covered: `l < 8000`.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_8000
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl8000 : 8000 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hnot
  have hk : (eulerIndex q a m).primeFactors.card ≤ 6 := by omega
  obtain ⟨R, hR6, hR, hsupp, hcount⟩ :=
    exists_receivers_of_common_index_of_card_le_six h hq hN hqm hl
      ((by decide : 37 ≤ 8000).trans hl8000) hdiv hk
  by_cases hq20 : 10 ^ 20 < q
  · exact false_of_special_gt h hq hN hqm hl hl8000 hdiv R hR6 hR hsupp hq20
  have hq20' : q ≤ 10 ^ 20 := le_of_not_gt hq20
  by_cases hR3 : R.card ≤ 3
  · exact false_of_card_le_three h hq hN hqm hl hl8000 hdiv R hR3 hR hsupp
  by_cases hR4 : R.card = 4
  · exact false_of_card_eq_four h hq hN hqm hl hl8000 hdiv hk R hR4 hR hsupp hcount hq20'
  have hR5 : 5 ≤ R.card := by
    clear hq20 hq20'
    omega
  exact false_of_five_le_card h hq hN hqm hl hl8000 hdiv hk R hR5 hR6 hR hsupp hcount hq20'

end OddPerfect

#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_8000
