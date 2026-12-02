import OddPerfect.CommonIndexUniformSixSpecial
import OddPerfect.ShellCapacityGeneral

/-!
# Common index bounds for later checkers

Setting: N = q^a m^2 odd perfect, J the Euler index, l a
prime at least 337 dividing e + 1 for every ordinary exponent e, and J has at most five
prime factors. The statements are consequences of that assumption, prepared for later
checkers. A common index prime is not known to exist for an odd perfect number; nothing is
excluded here.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- Construct a receiver set for the ordinary rows and show closure below the special prime.

Restricted result; no published source was checked; novelty not verified. -/
theorem exists_receivers_of_common_index_of_card_le_five {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 5) :
    ∃ R : Finset ℕ, R.card ≤ 5 ∧ (∀ r ∈ R, r.Prime ∧ r ≠ l) ∧
      l ∈ N.primeFactors.erase q ∧ 2 ∉ N.primeFactors.erase q ∧
      (∀ p ∈ N.primeFactors.erase q, p.Prime ∧ ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) ∧
      (∀ p ∈ N.primeFactors.erase q, ∀ r : ℕ, r.Prime → r ≠ l → r < q →
        r ∣ ∑ i ∈ Finset.range l, p ^ i → r ∈ N.primeFactors.erase q) := by
  have hpow := pow_lt_special_pow_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk
  have hlq : l < q := lt_of_not_ge fun hle =>
    (not_lt_of_ge ((Nat.pow_le_pow_left hle 78).trans (pow_le_pow_of_ge_337 hl337))) hpow
  let J := eulerIndex q a m
  let R := insert q (J.primeFactors.erase l)
  have hJ0 : J ≠ 0 := by
    have hJ3 : 3 ≤ J := three_le_eulerIndex h hq hN hqm
    omega
  have hlJ : l ∣ J := dvd_eulerIndex_of_common_index h hq hN hqm hl (by omega) hlq.ne hdiv
  have hlmem : l ∈ J.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlJ, hJ0⟩
  have hord {r : ℕ} (hr : r.Prime) (hrq : r ≠ q) (hrJ : r ∣ J) :
      r ∈ N.primeFactors.erase q := by
    refine Finset.mem_erase.mpr ⟨hrq, Nat.mem_primeFactors.mpr ⟨hr, ?_, h.ne_zero⟩⟩
    rw [hN]
    exact (hrJ.trans (eulerIndex_dvd_sq h hq hN hqm)).mul_left _
  have hsupp : ∀ p ∈ N.primeFactors.erase q, p.Prime ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R := by
    intro p hp
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpN
    refine ⟨hpp, fun s hs hd => ?_⟩
    by_cases hsl : s = l
    · exact Or.inl hsl
    have hg : EqSupport.Good N q p := ⟨hpp, Nat.dvd_of_mem_primeFactors hpN, hpq⟩
    have hrow := EqSupport.row_dvd_common h hq hN hqm hl hdiv hg
    rw [sigma_one_apply_prime_pow hpp, Nat.sub_add_cancel hl.one_lt.le] at hrow
    right
    rcases (Nat.Prime.dvd_mul hs).mp (hd.trans hrow) with hsq | hsJ
    · exact Finset.mem_insert.mpr
        (Or.inl ((Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hsq)))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hsl, Nat.mem_primeFactors.mpr ⟨hs, hsJ, hJ0⟩⟩)
  refine ⟨R, ?_, ?_, hord hl hlq.ne hlJ, ?_, hsupp, ?_⟩
  · calc
      R.card ≤ (J.primeFactors.erase l).card + 1 := Finset.card_insert_le _ _
      _ = J.primeFactors.card := Finset.card_erase_add_one hlmem
      _ ≤ 5 := hk
  · intro r hr
    have hr' : r = q ∨ r ∈ J.primeFactors.erase l := Finset.mem_insert.mp hr
    rcases hr' with rfl | hr'
    · exact ⟨hq, hlq.ne.symm⟩
    · obtain ⟨hrl, hrJ⟩ := Finset.mem_erase.mp hr'
      exact ⟨Nat.prime_of_mem_primeFactors hrJ, hrl⟩
  · intro htwo
    exact h.not_two_dvd (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp htwo).2)
  · intro p hp r hr hrl hrq hd
    have hrR := ((hsupp p hp).2 r hr hd).resolve_left hrl
    have hrJ := (Finset.mem_insert.mp hrR).resolve_left hrq.ne
    exact hord hr hrq.ne (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hrJ).2)

private def bridgeRatio (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem bridgeRatio_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ bridgeRatio p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

private theorem bridgeRatio_le {b p : ℕ} (hb : 2 ≤ b) (hp : b ≤ p) :
    bridgeRatio p ≤ bridgeRatio b := by
  have hbq : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hpq : (b : ℚ) ≤ p := by exact_mod_cast hp
  unfold bridgeRatio
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hpq]

/-- Give a lower bound on the abundancy ratio product over ordinary primes at most `B`.

Restricted result; no published source was checked; novelty not verified. -/
theorem lt_prod_head_of_common_index_of_card_le_five {N q a m l B D Qb : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 5)
    (hB : 7 ≤ B) (hD1 : 1 ≤ D) (hD : 10 * D ≤ l - 2) (ht : l < (D + 2).choose D)
    (hQ2 : 2 ≤ Qb) (hQb : Qb ^ 78 ≤ 79 ^ (l - 6)) :
    ((2 * (B - 6) * (Qb - 1) : ℕ) : ℚ) / (((B - 1) * Qb : ℕ) : ℚ) <
      ∏ p ∈ (N.primeFactors.erase q).filter (fun p => p ≤ B),
        ((p : ℚ) / ((p : ℚ) - 1)) := by
  obtain ⟨R, hRw, hR, -, -, hsupp, -⟩ :=
    exists_receivers_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk
  let Hd := (N.primeFactors.erase q).filter (fun p => p ≤ B)
  let Tl := (N.primeFactors.erase q).filter (fun p => B < p)
  have hHd {p : ℕ} (hp : p ∈ Hd) : p ∈ N.primeFactors.erase q ∧ p ≤ B :=
    Finset.mem_filter.mp hp
  have hTl {p : ℕ} (hp : p ∈ Tl) : p ∈ N.primeFactors.erase q ∧ B < p :=
    Finset.mem_filter.mp hp
  have ht' : l < (1 + 1 + D).choose D := by
    change l < (2 + D).choose D
    rwa [Nat.add_comm 2 D]
  have hD' : 2 * D * 5 ≤ l - 2 := calc
    2 * D * 5 = 10 * D := by ring
    _ ≤ l - 2 := hD
  have htail := prod_div_pred_le_of_supported_general (w := 5) (t := 1) (B := B)
    hl (by omega) R Tl hR hRw (by decide) hD1 hD' ht' (by omega) (by
      intro p hp
      obtain ⟨hpp, hrow⟩ := hsupp p (hTl hp).1
      exact ⟨hpp, (hTl hp).2, hrow⟩) (by omega)
  change (∏ p ∈ Tl, bridgeRatio p) ≤ 1 / (1 - 5 / ((B : ℚ) - 1)) at htail
  have hBq : (7 : ℚ) ≤ B := by exact_mod_cast hB
  have hB1 : 0 < (B : ℚ) - 1 := by linarith only [hBq]
  have hB6 : 0 < (B : ℚ) - 6 := by linarith only [hBq]
  have htail_eq : 1 - (5 : ℚ) / ((B : ℚ) - 1) = ((B : ℚ) - 6) / ((B : ℚ) - 1) := by
    calc
      _ = ((B : ℚ) - 1) / ((B : ℚ) - 1) - 5 / ((B : ℚ) - 1) := by
        rw [div_self hB1.ne']
      _ = _ := by rw [← sub_div]; ring
  rw [htail_eq, one_div_div] at htail
  have hpow := pow_lt_special_pow_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk
  have hQq : Qb < q := lt_of_not_ge fun hle =>
    (not_lt_of_ge (Nat.pow_le_pow_left hle 78)) (hQb.trans_lt hpow)
  obtain ⟨-, -, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have ha : a ≠ 0 := by
    obtain ⟨k, hkodd⟩ := hao
    omega
  have hqin : q ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, h.ne_zero⟩
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self q ha) _
  have he : Hd ∪ Tl = N.primeFactors.erase q := by
    ext p
    simp only [Hd, Tl, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases le_or_gt p B with hle | hlt
      · exact Or.inl ⟨hp, hle⟩
      · exact Or.inr ⟨hp, hlt⟩
  have hdis : Disjoint Hd Tl := by
    apply Finset.disjoint_left.mpr
    intro p hp hpt
    exact (not_lt_of_ge (hHd hp).2) (hTl hpt).2
  have hordinary : (∏ p ∈ N.primeFactors.erase q, bridgeRatio p) =
      (∏ p ∈ Hd, bridgeRatio p) * ∏ p ∈ Tl, bridgeRatio p := by
    rw [← he, Finset.prod_union hdis]
  have hab : (2 : ℚ) < ∏ p ∈ N.primeFactors, bridgeRatio p := two_lt_prod_primeFactors_div h
  rw [← Finset.mul_prod_erase N.primeFactors bridgeRatio hqin, hordinary, ← mul_assoc] at hab
  have hhead0 : 0 ≤ ∏ p ∈ Hd, bridgeRatio p :=
    Finset.prod_nonneg fun p hp => bridgeRatio_nonneg (hsupp p (hHd hp).1).1.two_le
  have hQbound := bridgeRatio_le hQ2 hQq.le
  have htail0 := div_nonneg hB1.le hB6.le
  have hbound : (2 : ℚ) < (bridgeRatio Qb * ∏ p ∈ Hd, bridgeRatio p) *
      (((B : ℚ) - 1) / ((B : ℚ) - 6)) := by
    refine hab.trans_le ((mul_le_mul_of_nonneg_left htail ?_).trans ?_)
    · exact mul_nonneg (bridgeRatio_nonneg hq.two_le) hhead0
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQbound hhead0) htail0
  have hQq' : (2 : ℚ) ≤ Qb := by exact_mod_cast hQ2
  have hQ0 : (0 : ℚ) < Qb := by linarith only [hQq']
  have hQ1 : 0 < (Qb : ℚ) - 1 := by linarith only [hQq']
  have hden : 0 < bridgeRatio Qb * (((B : ℚ) - 1) / ((B : ℚ) - 6)) :=
    mul_pos (div_pos hQ0 hQ1) (div_pos hB1 hB6)
  change _ < ∏ p ∈ Hd, bridgeRatio p
  calc
    _ = 2 / (bridgeRatio Qb * (((B : ℚ) - 1) / ((B : ℚ) - 6))) := by
      push_cast [Nat.cast_sub (show 6 ≤ B by omega), Nat.cast_sub (show 1 ≤ B by omega),
        Nat.cast_sub (show 1 ≤ Qb by omega)]
      unfold bridgeRatio
      rw [div_mul_div_comm, div_div_eq_mul_div]
      congr 1 <;> ring
    _ < ∏ p ∈ Hd, bridgeRatio p := (div_lt_iff₀ hden).mpr (by
      rw [mul_left_comm, ← mul_assoc]
      exact hbound)

private theorem bridge_not_dvd_prod {p : ℕ} (hp : p.Prime) (e : ℕ → ℕ) (S : Finset ℕ) :
    (∀ r ∈ S, r.Prime) → p ∉ S → ¬ p ∣ ∏ r ∈ S, r ^ e r := by
  induction S using Finset.induction_on with
  | empty =>
      intro _ _
      rw [Finset.prod_empty]
      exact fun hd => hp.one_lt.ne' (Nat.dvd_one.mp hd)
  | @insert r S hr ih =>
      intro hS hpS
      rw [Finset.prod_insert hr]
      intro hd
      rcases (Nat.Prime.dvd_mul hp).mp hd with hpPow | hpRest
      · have hrp := hS r (Finset.mem_insert_self r S)
        have hpr := (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow hpPow)
        subst r
        exact hpS (Finset.mem_insert_self p S)
      · exact ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))
          (fun hs => hpS (Finset.mem_insert_of_mem hs)) hpRest

private theorem bridge_abundancy_prod (e : ℕ → ℕ) (S : Finset ℕ) :
    (∀ p ∈ S, p.Prime) →
      abundancy (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, abundancy (p ^ e p) := by
  induction S using Finset.induction_on with
  | empty =>
      intro _
      simp [abundancy]
  | @insert p S hpS ih =>
      intro hS
      have hpp := hS p (Finset.mem_insert_self p S)
      have hSpr : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
      have hcop := (hpp.coprime_iff_not_dvd.mpr (bridge_not_dvd_prod hpp e S hSpr hpS)).pow_left
        (e p)
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS, abundancy_mul_of_coprime hcop, ih hSpr]

private theorem bridge_one_le_abundancy_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    1 ≤ abundancy (p ^ e) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  unfold abundancy
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [le_div_iff₀ (pow_pos hp0 e), one_mul]
  exact Finset.single_le_sum (fun i _ => pow_nonneg hp0.le i)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private theorem bridge_abundancy_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) = bridgeRatio p * (1 - 1 / (p : ℚ) ^ (e + 1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hpden : (p : ℚ) - 1 ≠ 0 := by linarith
  unfold abundancy bridgeRatio
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  have hgeom : (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) =
      ((p : ℚ) ^ (e + 1) - 1) / ((p : ℚ) - 1) :=
    (eq_div_iff hpden).mpr (geom_sum_mul (p : ℚ) (e + 1))
  have hcorr : 1 - 1 / ((p : ℚ) ^ e * p) =
      ((p : ℚ) ^ e * p - 1) / ((p : ℚ) ^ e * p) := by
    rw [sub_div, div_self (mul_ne_zero (pow_ne_zero e hp0) hp0)]
  rw [hgeom, div_div, pow_succ, hcorr, div_mul_div_comm, ← mul_assoc,
    mul_comm (p : ℚ) ((p : ℚ) ^ e * p - 1), mul_div_mul_right _ _ hp0]

/-- Bound the abundancy ratio product for a subset of at most six ordinary primes.

Restricted result; no published source was checked; novelty not verified. -/
theorem prod_div_pred_le_of_common_index_of_card_le_six {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (T : Finset ℕ) (hT : T ⊆ N.primeFactors.erase q) (hcard : T.card ≤ 6) :
    ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((2 * 2 ^ 540 : ℕ) : ℚ) / (((2 ^ 90 - 1) ^ 6 : ℕ) : ℚ) := by
  let x : ℕ := 2 ^ 90
  let c : ℚ := 1 - 1 / (x : ℚ)
  have hxNat : 2 ≤ x := calc
    2 = (2 : ℕ) ^ 1 := (pow_one _).symm
    _ ≤ x := Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 90)
  have hx : (1 : ℚ) < (x : ℚ) := by
    exact_mod_cast (show 1 < x from hxNat)
  have hx0 : (0 : ℚ) < (x : ℚ) := zero_lt_one.trans hx
  have hcorrection (y : ℚ) (hy : y ≠ 0) : 1 - 1 / y = (y - 1) / y := by
    field_simp [hy]
  have hc : c = ((x : ℚ) - 1) / (x : ℚ) := hcorrection _ hx0.ne'
  have hc0 : 0 < c := by
    rw [hc]
    exact div_pos (sub_pos.mpr hx) hx0
  have hc1 : c ≤ 1 := sub_le_self _ (div_nonneg zero_le_one hx0.le)
  have hsub : T ⊆ N.primeFactors := fun _ hp => (Finset.mem_erase.mp (hT hp)).2
  obtain ⟨hm, -, -, hfm⟩ := EqSupport.euler_frame h hq hN hqm
  have hm2 := pow_ne_zero 2 hm
  have hsubm : T ⊆ (m ^ 2).primeFactors := by
    intro p hp
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp (hT hp)
    have hpp := Nat.prime_of_mem_primeFactors hpN
    have hd := Nat.dvd_of_mem_primeFactors hpN
    rw [hN] at hd
    rcases (Nat.Prime.dvd_mul hpp).mp hd with hpqa | hpm
    · exact (hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp (hpp.dvd_of_dvd_pow hpqa))).elim
    · exact Nat.mem_primeFactors.mpr ⟨hpp, hpm, hm2⟩
  have hfac := Nat.prod_factorization_pow_eq_self hm2
  change (∏ p ∈ (m ^ 2).factorization.support, p ^ (m ^ 2).factorization p) = m ^ 2 at hfac
  rw [Nat.support_factorization] at hfac
  have hab : (∏ p ∈ (m ^ 2).primeFactors, abundancy (p ^ (m ^ 2).factorization p)) ≤ 2 := by
    rw [← bridge_abundancy_prod (fun p => (m ^ 2).factorization p) (m ^ 2).primeFactors
      (fun _ hp => Nat.prime_of_mem_primeFactors hp), hfac]
    exact (abundancy_sq_bounds h hq hN hqm).2.le
  have hTprod : (∏ p ∈ T, abundancy (p ^ N.factorization p)) ≤ 2 := by
    have he : (∏ p ∈ T, abundancy (p ^ N.factorization p)) =
        ∏ p ∈ T, abundancy (p ^ (m ^ 2).factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hfm p (Finset.mem_erase.mp (hT hp)).1]
    rw [he]
    refine (Finset.prod_le_prod_of_subset_of_one_le₀ hsubm ?_ ?_).trans hab
    · intro p hp
      exact zero_le_one.trans (bridge_one_le_abundancy_pow
        (Nat.prime_of_mem_primeFactors (hsubm hp)) _)
    · intro p hp _
      exact bridge_one_le_abundancy_pow (Nat.prime_of_mem_primeFactors hp) _
  have hlocal : ∀ p ∈ T, bridgeRatio p * c ≤ abundancy (p ^ N.factorization p) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (hsub hp)
    have he := Nat.le_of_dvd (Nat.succ_pos _) (hdiv p (hsub hp) (Finset.mem_erase.mp (hT hp)).1)
    have h90 : 90 ≤ N.factorization p + 1 := calc
      90 ≤ l - 1 + 1 := by omega
      _ = l := Nat.sub_add_cancel hl.one_lt.le
      _ ≤ _ := he
    have hpow : (x : ℚ) ≤ (p : ℚ) ^ (N.factorization p + 1) := by
      rw [← Nat.cast_pow]
      exact Nat.cast_le.mpr ((Nat.pow_le_pow_left hpp.two_le 90).trans
        (Nat.pow_le_pow_right hpp.one_lt.le h90))
    have hinv := one_div_le_one_div_of_le hx0 hpow
    rw [bridge_abundancy_pow hpp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hinv 1) (bridgeRatio_nonneg hpp.two_le)
  have hscaled : (∏ p ∈ T, bridgeRatio p) * c ^ T.card ≤ 2 := by
    have hle : (∏ p ∈ T, bridgeRatio p * c) ≤
        ∏ p ∈ T, abundancy (p ^ N.factorization p) :=
      Finset.prod_le_prod₀ (fun p hp =>
        mul_nonneg (bridgeRatio_nonneg (Nat.prime_of_mem_primeFactors (hsub hp)).two_le) hc0.le)
        hlocal
    simpa only [Finset.prod_mul_distrib, Finset.prod_const] using hle.trans hTprod
  have hcPow : c ^ 6 ≤ c ^ T.card := by
    calc
      c ^ 6 = c ^ T.card * c ^ (6 - T.card) := by
        rw [← pow_add, show T.card + (6 - T.card) = 6 by omega]
      _ ≤ c ^ T.card * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hc0.le hc1) (pow_nonneg hc0.le _)
      _ = c ^ T.card := mul_one _
  have hratio0 : 0 ≤ ∏ p ∈ T, bridgeRatio p := Finset.prod_nonneg fun p hp =>
    bridgeRatio_nonneg (Nat.prime_of_mem_primeFactors (hsub hp)).two_le
  change (∏ p ∈ T, bridgeRatio p) ≤ _
  calc
    _ ≤ 2 / c ^ 6 := (le_div_iff₀ (pow_pos hc0 6)).mpr
      ((mul_le_mul_of_nonneg_left hcPow hratio0).trans hscaled)
    _ = 2 * (x : ℚ) ^ 6 / ((x : ℚ) - 1) ^ 6 := by
      rw [hc, div_pow, div_div_eq_mul_div]
    _ = ((2 * x ^ 6 : ℕ) : ℚ) / (((x - 1) ^ 6 : ℕ) : ℚ) := by
      have hcast (n : ℕ) (hn : 1 ≤ n) :
          ((2 * n ^ 6 : ℕ) : ℚ) / (((n - 1) ^ 6 : ℕ) : ℚ) =
            2 * (n : ℚ) ^ 6 / ((n : ℚ) - 1) ^ 6 := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_ofNat, Nat.cast_one]
      exact (hcast x ((by decide : 1 ≤ 2).trans hxNat)).symm
    _ = _ := by
      have hexp : (540 : ℕ) = 90 * 6 := rfl
      have hpow (b : ℕ) : b ^ 540 = (b ^ 90) ^ 6 :=
        (congrArg (fun k : ℕ => b ^ k) hexp).trans (pow_mul b 90 6)
      exact congrArg (fun n : ℕ => ((2 * n : ℕ) : ℚ) / (((x - 1) ^ 6 : ℕ) : ℚ)) (hpow 2).symm

/-- At most five ordinary primes at most `B` satisfy the specified head capacity condition.

Restricted result; no published source was checked; novelty not verified. -/
theorem card_head_le_five_of_common_index_of_card_le_five {N q a m l B D : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 5)
    (hD1 : 1 ≤ D) (hB : B ^ (5 * D) ≤ 3 ^ (l - 2)) (ht : l < (D + 2).choose D) :
    ((N.primeFactors.erase q).filter (fun p => p ≤ B)).card ≤ 5 := by
  obtain ⟨R, hRw, hR, -, htwo, hsupp, -⟩ :=
    exists_receivers_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk
  have ht' : l < (1 + 1 + D).choose D := by
    change l < (2 + D).choose D
    rwa [Nat.add_comm 2 D]
  have hB' : B ^ (D * 5) ≤ 3 ^ (l - 2) := by rwa [Nat.mul_comm D 5]
  have hc := card_head_le (t := 1) (B := B) hl (by omega) R
    ((N.primeFactors.erase q).filter (fun p => p ≤ B)) hR hRw (by decide) hD1 hB' ht' (by
      intro p hp
      obtain ⟨hpord, hpB⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpp, hrow⟩ := hsupp p hpord
      have hp2 := hpp.two_le
      have hpne : p ≠ 2 := fun he => htwo (he ▸ hpord)
      exact ⟨hpp, by omega, hpB, hrow⟩)
  simpa only [Nat.mul_one] using hc

end OddPerfect

#print axioms OddPerfect.exists_receivers_of_common_index_of_card_le_five
#print axioms OddPerfect.lt_prod_head_of_common_index_of_card_le_five
#print axioms OddPerfect.prod_div_pred_le_of_common_index_of_card_le_six
#print axioms OddPerfect.card_head_le_five_of_common_index_of_card_le_five
