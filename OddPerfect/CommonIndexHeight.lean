import OddPerfect.CommonIndexSevenBridge
import OddPerfect.EulerProductGap

/-!
# A common index is bounded by the height of a gap

Setting: N = q^a m^2 odd perfect, J the Euler index, k an upper bound for the number of
prime factors of J, and l ≥ 37 a prime dividing every ordinary exponent plus one. If the
special ratio times every product of p/(p − 1) over at most k ordinary primes stays at
distance at least δ from 2, and 8k < δ (3^g − 1), then l < 4 k² g + 2. With the explicit gap
of EulerProductGap this gives l < 4 k² g + 2 whenever
16 k (12 (k + 2))^(2^(k+2) − 1) < 3^g − 1, so the number of prime factors of J grows at
least like log₂ l minus lower order terms. The landed bound l ≤ 16 (k + 1)² 4^(k + 1) of
ReceiverSqueeze has 4^k where this one has 2^k. Restricted to the family with a common
index; nothing is excluded. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem cih_three_le_of_mem {N p : ℕ} (h : OddPerfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra hlt
  have he : p = 2 := by omega
  exact h.not_two_dvd (he ▸ Nat.dvd_of_mem_primeFactors hp)

private def cih_H (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem cih_H_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ cih_H p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

private theorem cih_one_le_abundancy_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    1 ≤ abundancy (p ^ e) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  unfold abundancy
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [le_div_iff₀ (pow_pos hp0 e), one_mul]
  exact Finset.single_le_sum (fun i _ => pow_nonneg hp0.le i)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private theorem cih_not_dvd_prod {p : ℕ} (hp : p.Prime) (e : ℕ → ℕ) (S : Finset ℕ) :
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

private theorem cih_abundancy_prod (e : ℕ → ℕ) (S : Finset ℕ) :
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
      have hcop := (hpp.coprime_iff_not_dvd.mpr (cih_not_dvd_prod hpp e S hSpr hpS)).pow_left
        (e p)
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS, abundancy_mul_of_coprime hcop, ih hSpr]

private theorem cih_abundancy_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) = ((p : ℚ) ^ (e + 1) - 1) / ((p : ℚ) ^ e * ((p : ℚ) - 1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  unfold abundancy
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  have hgeom : (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) =
      ((p : ℚ) ^ (e + 1) - 1) / ((p : ℚ) - 1) :=
    (eq_div_iff (sub_ne_zero.mpr hp1.ne')).mpr (geom_sum_mul (p : ℚ) (e + 1))
  rw [hgeom, div_div, mul_comm ((p : ℚ) - 1)]

private theorem cih_abundancy_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) = cih_H p * (1 - 1 / (p : ℚ) ^ (e + 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcorr : 1 - 1 / ((p : ℚ) ^ e * p) =
      ((p : ℚ) ^ e * p - 1) / ((p : ℚ) ^ e * p) := by
    rw [sub_div, div_self (mul_ne_zero (pow_ne_zero e hp0) hp0)]
  unfold cih_H
  rw [cih_abundancy_geom hp, pow_succ, hcorr, div_mul_div_comm, ← mul_assoc,
    mul_comm (p : ℚ) ((p : ℚ) ^ e * p - 1), mul_div_mul_right _ _ hp0,
    mul_comm ((p : ℚ) - 1)]

private theorem cih_abundancy_split {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    abundancy (q ^ a) * (∏ p ∈ N.primeFactors.erase q, abundancy (p ^ N.factorization p)) =
      2 := by
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have ha : a ≠ 0 := by
    obtain ⟨k, hk⟩ := hao
    omega
  have hqin : q ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, h.ne_zero⟩
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self q ha) _
  let A (p : ℕ) := abundancy (p ^ N.factorization p)
  have hprod : (∏ p ∈ N.primeFactors, A p) = 2 := by
    have hfac := Nat.prod_factorization_pow_eq_self h.ne_zero
    change (∏ p ∈ N.factorization.support, p ^ N.factorization p) = N at hfac
    rw [Nat.support_factorization] at hfac
    change (∏ p ∈ N.primeFactors, abundancy (p ^ N.factorization p)) = 2
    rw [← cih_abundancy_prod _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp), hfac]
    exact (perfect_iff_abundancy_eq_two h.pos).mp h.perfect
  rw [← Finset.mul_prod_erase N.primeFactors A hqin] at hprod
  change abundancy (q ^ N.factorization q) *
    (∏ p ∈ N.primeFactors.erase q, abundancy (p ^ N.factorization p)) = 2 at hprod
  rw [hqa] at hprod
  exact hprod

/-- Receivers: at most `k` primes other than `l` that hold every prime factor of a row. -/
private theorem cih_receivers {N q a m l k : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl37 : 37 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ k) :
    ∃ R : Finset ℕ, R.card ≤ k ∧ (∀ r ∈ R, r.Prime ∧ r ≠ l) ∧
      ∀ p ∈ N.primeFactors.erase q, p.Prime ∧ 3 ≤ p ∧ ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R := by
  let J := eulerIndex q a m
  have hJ0 : J ≠ 0 := by
    have hJ3 : 3 ≤ J := three_le_eulerIndex h hq hN hqm
    omega
  refine ⟨(insert q J.primeFactors).erase l, ?_, ?_, ?_⟩
  · by_cases hlq : l = q
    · rw [hlq, Finset.erase_insert_eq_erase]
      exact Finset.card_erase_le.trans hk
    · have hlJ : l ∣ J := dvd_eulerIndex_of_common_index h hq hN hqm hl hl37 hlq hdiv
      have hlmem : l ∈ J.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlJ, hJ0⟩
      have hsub : (insert q J.primeFactors).erase l ⊆ insert q (J.primeFactors.erase l) := by
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_insert] at hx ⊢
        tauto
      calc
        ((insert q J.primeFactors).erase l).card ≤ (insert q (J.primeFactors.erase l)).card :=
          Finset.card_le_card hsub
        _ ≤ (J.primeFactors.erase l).card + 1 := Finset.card_insert_le _ _
        _ = J.primeFactors.card := Finset.card_erase_add_one hlmem
        _ ≤ k := hk
  · intro r hr
    obtain ⟨hrl, hr'⟩ := Finset.mem_erase.mp hr
    rcases Finset.mem_insert.mp hr' with rfl | hrJ
    · exact ⟨hq, hrl⟩
    · exact ⟨Nat.prime_of_mem_primeFactors hrJ, hrl⟩
  · intro p hp
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpN
    refine ⟨hpp, cih_three_le_of_mem h hpN, fun s hs hd => ?_⟩
    by_cases hsl : s = l
    · exact Or.inl hsl
    right
    refine Finset.mem_erase.mpr ⟨hsl, ?_⟩
    have hg : EqSupport.Good N q p := ⟨hpp, Nat.dvd_of_mem_primeFactors hpN, hpq⟩
    have hrow := EqSupport.row_dvd_common h hq hN hqm hl hdiv hg
    rw [sigma_one_apply_prime_pow hpp, Nat.sub_add_cancel hl.one_lt.le] at hrow
    rcases (Nat.Prime.dvd_mul hs).mp (hd.trans hrow) with hsq | hsJ
    · exact Finset.mem_insert.mpr
        (Or.inl ((Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hsq)))
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hs, hsJ, hJ0⟩)

/-- The shell parameter `D = (l − 2) / (2 k)`. -/
private theorem cih_shell {l L k g : ℕ} (hk1 : 1 ≤ k) (hg : 2 ≤ g) (hlL : l = L + 2)
    (hL : 4 * k ^ 2 * g ≤ L) :
    1 ≤ L / (2 * k) ∧ 2 * (L / (2 * k)) * k ≤ l - 2 ∧
      l < (1 + 1 + L / (2 * k)).choose (L / (2 * k)) := by
  have hpos : 0 < 2 * k := by omega
  obtain ⟨D, hD⟩ : ∃ D, D = L / (2 * k) := ⟨_, rfl⟩
  rw [← hD]
  have hDlow : 2 * k * g ≤ D := by
    rw [hD]
    apply (Nat.le_div_iff_mul_le hpos).mpr
    have he : 2 * k * g * (2 * k) = 4 * k ^ 2 * g := by ring
    omega
  have hDmul : 2 * k * D ≤ L := hD ▸ Nat.mul_div_le L (2 * k)
  have hDup : L < 2 * k * (D + 1) := hD ▸ Nat.lt_mul_div_succ L hpos
  have hD4 : 4 * k ≤ D := by
    have := Nat.mul_le_mul_left (2 * k) hg
    have he : 2 * k * 2 = 4 * k := by ring
    omega
  refine ⟨by omega, ?_, ?_⟩
  · have he : 2 * D * k = 2 * k * D := by ring
    omega
  · have hmul : 4 * k * (D + 1) ≤ D * (D + 1) := Nat.mul_le_mul_right _ hD4
    have hring : (D + 2) * (D + 1) = D * (D + 1) + 2 * (D + 1) := by ring
    have hup' : 2 * k * (D + 1) * 2 = 4 * k * (D + 1) := by ring
    have h2 : 2 * l + 2 ≤ (D + 2) * (D + 1) := by omega
    have hsym : (D + 2).choose D = (D + 2).choose 2 := Nat.choose_symm_add
    have he : D + 2 - 1 = D + 1 := by omega
    rw [show 1 + 1 + D = D + 2 by ring, hsym, Nat.choose_two_right, he]
    omega

/-- The receiver count for `f = (l − 2) / k`. -/
private theorem cih_count {l L k g : ℕ} (hk1 : 1 ≤ k) (hg : 2 ≤ g) (hlL : l = L + 2)
    (hL : 4 * k ^ 2 * g ≤ L) :
    l < ∑ j ∈ Finset.range (L / k / g + 1), (L / k - g * j + 1) := by
  have hk0 : 0 < k := by omega
  have hg0 : 0 < g := by omega
  obtain ⟨f, hf⟩ : ∃ f, f = L / k := ⟨_, rfl⟩
  rw [← hf]
  have hf4 : 4 * (k * g) ≤ f := by
    rw [hf]
    apply (Nat.le_div_iff_mul_le hk0).mpr
    have he : 4 * (k * g) * k = 4 * k ^ 2 * g := by ring
    omega
  have hfup : L < k * (f + 1) := hf ▸ Nat.lt_mul_div_succ L hk0
  have hfg : 2 * k ≤ f / g := by
    apply (Nat.le_div_iff_mul_le hg0).mpr
    have he : 2 * k * g = 2 * (k * g) := by ring
    omega
  have hsub : ∑ j ∈ Finset.range (2 * k + 1), (f - g * j + 1) ≤
      ∑ j ∈ Finset.range (f / g + 1), (f - g * j + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  have hterm : ∀ j ∈ Finset.range (2 * k + 1), f - 2 * (k * g) + 1 ≤ f - g * j + 1 := by
    intro j hj
    have hj' : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hgj := Nat.mul_le_mul_left g hj'
    have he : g * (2 * k) = 2 * (k * g) := by ring
    omega
  have hsum := Finset.card_nsmul_le_sum _ _ _ hterm
  rw [Finset.card_range, smul_eq_mul] at hsum
  obtain ⟨f', hf'⟩ : ∃ f', f' = f - 2 * (k * g) := ⟨_, rfl⟩
  rw [← hf'] at hsum
  have hff : f = f' + 2 * (k * g) := by omega
  have hf'2 : 2 * (k * g) ≤ f' := by omega
  have hkf := Nat.mul_le_mul_left k hf'2
  have hl' : l ≤ k * (f' + 2 * (k * g)) + k + 1 := by
    rw [← hff]
    have he : k * (f + 1) = k * f + k := by ring
    omega
  have hmain : l < (2 * k + 1) * (f' + 1) := by nlinarith
  omega

/-- Upper bound: the special ratio times a head product, scaled by `(1 − 1/3^l)^|T|`. -/
private theorem cih_upper {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (T : Finset ℕ) (hT : T ⊆ N.primeFactors.erase q) :
    (abundancy (q ^ a) * ∏ p ∈ T, cih_H p) * (1 - 1 / (3 : ℚ) ^ l) ^ T.card ≤ 2 := by
  let c : ℚ := 1 - 1 / (3 : ℚ) ^ l
  have h3 : (1 : ℚ) ≤ (3 : ℚ) ^ l := one_le_pow₀ (by norm_num)
  have h30 : (0 : ℚ) < (3 : ℚ) ^ l := zero_lt_one.trans_le h3
  have hc0 : 0 ≤ c := by
    have : 1 / (3 : ℚ) ^ l ≤ 1 := (div_le_one h30).mpr h3
    change 0 ≤ 1 - 1 / (3 : ℚ) ^ l
    linarith
  have hprime {p : ℕ} (hp : p ∈ N.primeFactors.erase q) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hq0 : 0 ≤ abundancy (q ^ a) := zero_le_one.trans (cih_one_le_abundancy_pow hq a)
  have hTprod : abundancy (q ^ a) * (∏ p ∈ T, abundancy (p ^ N.factorization p)) ≤ 2 := by
    have hle : (∏ p ∈ T, abundancy (p ^ N.factorization p)) ≤
        ∏ p ∈ N.primeFactors.erase q, abundancy (p ^ N.factorization p) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hT
      (fun p hp => zero_le_one.trans (cih_one_le_abundancy_pow (hprime (hT hp)) _))
      (fun p hp _ => cih_one_le_abundancy_pow (hprime hp) _)
    exact (mul_le_mul_of_nonneg_left hle hq0).trans_eq (cih_abundancy_split h hq hN hqm)
  have hlocal : ∀ p ∈ T, cih_H p * c ≤ abundancy (p ^ N.factorization p) := by
    intro p hp
    have hpp := hprime (hT hp)
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp (hT hp)
    have he := Nat.le_of_dvd (Nat.succ_pos _) (hdiv p hpN hpq)
    have hp3 := cih_three_le_of_mem h hpN
    have hn : 3 ^ l ≤ p ^ (N.factorization p + 1) :=
      (Nat.pow_le_pow_left hp3 l).trans (Nat.pow_le_pow_right hpp.one_lt.le he)
    have hpow : (3 : ℚ) ^ l ≤ (p : ℚ) ^ (N.factorization p + 1) := by exact_mod_cast hn
    have hinv := one_div_le_one_div_of_le h30 hpow
    rw [cih_abundancy_pow hpp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hinv 1) (cih_H_nonneg hpp.two_le)
  have hle : (∏ p ∈ T, cih_H p * c) ≤ ∏ p ∈ T, abundancy (p ^ N.factorization p) :=
    Finset.prod_le_prod₀ (fun p hp =>
      mul_nonneg (cih_H_nonneg (hprime (hT hp)).two_le) hc0) hlocal
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hle
  change (abundancy (q ^ a) * ∏ p ∈ T, cih_H p) * c ^ T.card ≤ 2
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hle hq0).trans hTprod

/-- If the special ratio times every product of `p/(p − 1)` over at most `k` ordinary primes
stays at distance at least `δ` from `2`, the Euler index has at most `k` prime factors, and
`8 k < δ (3^g − 1)`, then a common index prime `l ≥ 37` satisfies `l < 4 k² g + 2`.

No published source was checked; novelty not verified. -/
theorem index_lt_of_common_index_of_gap {N q a m l k g : ℕ} {δ : ℚ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl37 : 37 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ k) (hk1 : 1 ≤ k) (hg : 2 ≤ g)
    (hgap : ∀ T : Finset ℕ, T ⊆ N.primeFactors.erase q → T.card ≤ k →
      δ ≤ |2 - ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
        ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1))|)
    (hh : 8 * (k : ℚ) < δ * (3 ^ g - 1)) : l < 4 * k ^ 2 * g + 2 := by
  by_contra hcon
  push Not at hcon
  have hl2 : l ≠ 2 := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = l - 2 := ⟨_, rfl⟩
  have hlL : l = L + 2 := by omega
  have hkL : 4 * k ^ 2 * g ≤ L := by omega
  obtain ⟨R, hRk, hR, hsupp⟩ := cih_receivers h hq hN hqm hl hl37 hdiv hk
  -- the special ratio is at most 2, so δ ≤ 1 and k + 2 ≤ 3 ^ g
  have hX0 : 1 ≤ abundancy (q ^ a) := cih_one_le_abundancy_pow hq a
  have hX2 : abundancy (q ^ a) ≤ 2 := by
    have hs := cih_abundancy_split h hq hN hqm
    have hle : 1 ≤ ∏ p ∈ N.primeFactors.erase q, abundancy (p ^ N.factorization p) :=
      Finset.one_le_prod₀ (fun p hp =>
        cih_one_le_abundancy_pow (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2) _)
    nlinarith
  have hδ1 : δ ≤ 1 := by
    have h0 := hgap ∅ (Finset.empty_subset _) (by simp)
    rw [Finset.prod_empty, mul_one] at h0
    change δ ≤ |2 - abundancy (q ^ a)| at h0
    rw [abs_of_nonneg (by linarith)] at h0
    linarith
  have hb1 : (1 : ℚ) ≤ (3 : ℚ) ^ g := one_le_pow₀ (by norm_num)
  have hδ0 : 0 < δ := by
    by_contra hneg
    push Not at hneg
    have := mul_le_mul_of_nonneg_right hneg (sub_nonneg.mpr hb1)
    have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
    linarith
  have hB : k + 2 ≤ 3 ^ g := by
    have hm := mul_le_mul_of_nonneg_right hδ1 (sub_nonneg.mpr hb1)
    have hq' : ((8 * k + 1 : ℕ) : ℚ) < ((3 ^ g : ℕ) : ℚ) := by
      push_cast
      linarith
    have := Nat.cast_lt.mp hq'
    omega
  -- shell parameter and head count
  obtain ⟨hD1, hD, ht⟩ := cih_shell hk1 hg hlL hkL
  have hf : L / k * R.card ≤ l - 2 :=
    (Nat.mul_le_mul_left _ hRk).trans ((Nat.div_mul_le_self L k).trans hL.le)
  have hcount := cih_count hk1 hg hlL hkL
  let P := (N.primeFactors.erase q).filter (fun p => p ≤ 3 ^ g)
  have hPsub : P ⊆ N.primeFactors.erase q := Finset.filter_subset _ _
  have hPcard : P.card ≤ k := by
    refine (card_le_card_of_receiver_powers (G := g) (B := 3 ^ g) hl hl2 R P hR hf hcount
      le_rfl ?_).trans hRk
    intro p hp
    obtain ⟨hpN, hpB⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hp3, hrow⟩ := hsupp p hpN
    exact ⟨hpp, hp3, hpB, hrow⟩
  -- lower bound
  have hlow := lt_special_mul_prod_head_of_supported (w := k) (D := L / (2 * k)) (B := 3 ^ g)
    h hq hN hqm hl hl2 R hR hRk hk1 hD1 hD ht hB hsupp
  have hupper := cih_upper h hq hN hqm hdiv P hPsub
  have hgP := hgap P hPsub hPcard
  obtain ⟨X, hXdef⟩ : ∃ X : ℚ, X = ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
      ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) := ⟨_, rfl⟩
  change X = abundancy (q ^ a) * ∏ p ∈ P, cih_H p at hXdef
  rw [← hXdef] at hupper
  change ((2 * (3 ^ g - 1 - k) : ℕ) : ℚ) / ((3 ^ g - 1 : ℕ) : ℚ) < abundancy (q ^ a) *
    ∏ p ∈ P, cih_H p at hlow
  rw [← hXdef] at hlow
  change δ ≤ |2 - abundancy (q ^ a) * ∏ p ∈ P, cih_H p| at hgP
  rw [← hXdef] at hgP
  have hXnn : 0 ≤ X := by
    rw [hXdef]
    exact mul_nonneg (zero_le_one.trans hX0) (Finset.prod_nonneg fun p hp =>
      cih_H_nonneg (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (hPsub hp)).2).two_le)
  -- rewrite the lower bound
  push_cast [Nat.cast_sub (show k ≤ 3 ^ g - 1 by omega), Nat.cast_sub (show 1 ≤ 3 ^ g by omega)]
    at hlow
  have hbpos : (0 : ℚ) < (3 : ℚ) ^ g - 1 := by
    have : ((k + 2 : ℕ) : ℚ) ≤ ((3 ^ g : ℕ) : ℚ) := Nat.cast_le.mpr hB
    push_cast at this
    have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
    linarith
  rw [div_lt_iff₀ hbpos] at hlow
  -- Bernoulli
  obtain ⟨e, he⟩ : ∃ e : ℚ, e = 1 / (3 : ℚ) ^ l := ⟨_, rfl⟩
  rw [← he] at hupper
  have h3l : (1 : ℚ) ≤ (3 : ℚ) ^ l := one_le_pow₀ (by norm_num)
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he1 : e ≤ 1 := by rw [he]; exact (div_le_one (by positivity)).mpr h3l
  have hce : (3 : ℚ) ^ l * e = 1 := by
    rw [he]
    field_simp
  have hbern := one_add_mul_le_pow (a := -e) (by linarith) P.card
  rw [← sub_eq_add_neg] at hbern
  have hPq : (P.card : ℚ) ≤ k := by exact_mod_cast hPcard
  have hup2 : X * (1 - k * e) ≤ 2 := by
    have h1 : 1 - k * e ≤ 1 + (P.card : ℚ) * -e := by
      nlinarith [mul_le_mul_of_nonneg_right hPq he0]
    exact (mul_le_mul_of_nonneg_left (h1.trans hbern) hXnn).trans hupper
  -- 3 ^ l ≥ 9 * 3 ^ g
  have h9 : 9 * (3 : ℚ) ^ g ≤ (3 : ℚ) ^ l := by
    have hn : 3 ^ g * 9 ≤ 3 ^ l := by
      have := Nat.pow_le_pow_right (show 1 ≤ 3 by norm_num) (show g + 2 ≤ l by
        have := Nat.le_mul_of_pos_left g (show 0 < 4 * k ^ 2 by positivity)
        omega)
      rw [pow_add] at this
      exact this
    have := Nat.cast_le (α := ℚ) |>.mpr hn
    push_cast at this
    linarith
  -- t = k e is below δ / 72
  have ht72 : 72 * ((k : ℚ) * e) < δ := by
    by_contra hge
    push Not at hge
    have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hge (show (0 : ℚ) ≤ (3 : ℚ) ^ g by positivity)
    have h2 := mul_le_mul_of_nonneg_left h9 (mul_nonneg hk0 he0)
    have hk3 : (k : ℚ) * e * (3 : ℚ) ^ l = k := by rw [mul_assoc, mul_comm e, hce, mul_one]
    nlinarith
  apply not_lt_of_ge hgP
  rw [abs_sub_lt_iff]
  constructor
  · by_contra hge
    push Not at hge
    have := mul_le_mul_of_nonneg_right hge hbpos.le
    nlinarith
  · by_contra hge
    push Not at hge
    have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
    have ht0 : 0 ≤ (k : ℚ) * e := mul_nonneg hk0 he0
    have h1 := mul_le_mul_of_nonneg_right hge (show 0 ≤ 1 - (k : ℚ) * e by linarith)
    have h2 := mul_le_mul_of_nonneg_right hδ1 ht0
    nlinarith

private theorem cih_special_facts {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 ∧ a % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := special_mod_four h hq (hqa ▸ ha)
  rwa [hqa] at h4

/-- If the Euler index has at most `k ≥ 1` prime factors and
`16 k (12 (k + 2))^(2^(k+2) − 1) < 3^g − 1`, then a common index prime `l ≥ 37` satisfies
`l < 4 k² g + 2`: the explicit gap of EulerProductGap fed into the height bound.

No published source was checked; novelty not verified. -/
theorem index_lt_of_common_index_eulerIndex_height {N q a m l k g : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl37 : 37 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ k) (hk1 : 1 ≤ k)
    (hg : 16 * k * (12 * (k + 2)) ^ (2 ^ (k + 2) - 1) < 3 ^ g - 1) :
    l < 4 * k ^ 2 * g + 2 := by
  obtain ⟨hq4, ha4⟩ := cih_special_facts h hq hN hqm
  have hX : 0 < (12 * (k + 2)) ^ (2 ^ (k + 2) - 1) := by positivity
  have hg2 : 2 ≤ g := by
    by_contra hlt
    have h3 : 3 ^ g ≤ 3 := by interval_cases g <;> norm_num
    have hkX : 0 < k * (12 * (k + 2)) ^ (2 ^ (k + 2) - 1) := Nat.mul_pos (by omega) hX
    have he : 16 * k * (12 * (k + 2)) ^ (2 ^ (k + 2) - 1) =
        16 * (k * (12 * (k + 2)) ^ (2 ^ (k + 2) - 1)) := by ring
    omega
  refine index_lt_of_common_index_of_gap
    (δ := 1 / (2 * (12 * ((k + 2 : ℕ) : ℚ)) ^ (2 ^ (k + 2) - 1)))
    h hq hN hqm hl hl37 hdiv hk hk1 hg2 ?_ ?_
  · intro T hT hTk
    refine inv_le_abs_two_sub_special_mul_prod hq hq4 ha4 T ?_ (by omega)
    intro t ht
    obtain ⟨htq, htN⟩ := Finset.mem_erase.mp (hT ht)
    have ht3 := cih_three_le_of_mem h htN
    exact ⟨ht3, (Nat.prime_of_mem_primeFactors htN).eq_two_or_odd'.resolve_left (by omega)⟩
  · have h1 : 1 ≤ 3 ^ g := Nat.one_le_pow _ _ (by norm_num)
    have hgq : ((16 * k * (12 * (k + 2)) ^ (2 ^ (k + 2) - 1) : ℕ) : ℚ) <
        ((3 ^ g - 1 : ℕ) : ℚ) := Nat.cast_lt.mpr hg
    push_cast [Nat.cast_sub h1] at hgq
    rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
    push_cast
    linarith

end OddPerfect

#print axioms OddPerfect.index_lt_of_common_index_of_gap
#print axioms OddPerfect.index_lt_of_common_index_eulerIndex_height
