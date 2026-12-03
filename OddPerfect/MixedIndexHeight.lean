import OddPerfect.CommonIndexHeight

/-!
# Mixed indices: reciprocal mass outside the labelled primes

Setting: N = q^a m^2 odd perfect, T a set of ordinary primes, each with a prime index
sel p dividing its exponent plus one, and X a set that contains every prime factor of the
rows other than the index. Let W bound the total number of pairs (used index l, member of X
that is 1 modulo l), b the number of such members for one index, and
16 W (12 (W + 2))^(2^(W + 2) − 1) < 3^g − 1. If every used index is at least 4 b² g + 2, then
the ordinary primes outside T have Σ 1/(p − 1) > 1/(16 (12 (W + 2))^(2^(W + 2) − 1)). With T
the set of all ordinary primes and at most s indices, some index is below 4 b² g + 2, where
b = ω(J) + 1 and W = s b: the landed bound 16 b² 4^(s b) of MixedIndexSqueeze has 4^(s b)
where this one has 2^(s b). A necessary condition; the number of indices and ω(J) are not
bounded, and nothing is excluded. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem mih_three_le_of_mem {N p : ℕ} (h : OddPerfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra hlt
  have he : p = 2 := by omega
  exact h.not_two_dvd (he ▸ Nat.dvd_of_mem_primeFactors hp)

private def mih_H (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem mih_H_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ mih_H p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

private theorem mih_one_le_abundancy_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    1 ≤ abundancy (p ^ e) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  unfold abundancy
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [le_div_iff₀ (pow_pos hp0 e), one_mul]
  exact Finset.single_le_sum (fun i _ => pow_nonneg hp0.le i)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private theorem mih_not_dvd_prod {p : ℕ} (hp : p.Prime) (e : ℕ → ℕ) (S : Finset ℕ) :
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

private theorem mih_abundancy_prod (e : ℕ → ℕ) (S : Finset ℕ) :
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
      have hcop := (hpp.coprime_iff_not_dvd.mpr (mih_not_dvd_prod hpp e S hSpr hpS)).pow_left
        (e p)
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS, abundancy_mul_of_coprime hcop, ih hSpr]

private theorem mih_abundancy_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) = ((p : ℚ) ^ (e + 1) - 1) / ((p : ℚ) ^ e * ((p : ℚ) - 1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  unfold abundancy
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  have hgeom : (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) =
      ((p : ℚ) ^ (e + 1) - 1) / ((p : ℚ) - 1) :=
    (eq_div_iff (sub_ne_zero.mpr hp1.ne')).mpr (geom_sum_mul (p : ℚ) (e + 1))
  rw [hgeom, div_div, mul_comm ((p : ℚ) - 1)]

private theorem mih_abundancy_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) = mih_H p * (1 - 1 / (p : ℚ) ^ (e + 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcorr : 1 - 1 / ((p : ℚ) ^ e * p) =
      ((p : ℚ) ^ e * p - 1) / ((p : ℚ) ^ e * p) := by
    rw [sub_div, div_self (mul_ne_zero (pow_ne_zero e hp0) hp0)]
  unfold mih_H
  rw [mih_abundancy_geom hp, pow_succ, hcorr, div_mul_div_comm, ← mul_assoc,
    mul_comm (p : ℚ) ((p : ℚ) ^ e * p - 1), mul_div_mul_right _ _ hp0,
    mul_comm ((p : ℚ) - 1)]

private theorem mih_abundancy_split {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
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
    rw [← mih_abundancy_prod _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp), hfac]
    exact (perfect_iff_abundancy_eq_two h.pos).mp h.perfect
  rw [← Finset.mul_prod_erase N.primeFactors A hqin] at hprod
  change abundancy (q ^ N.factorization q) *
    (∏ p ∈ N.primeFactors.erase q, abundancy (p ^ N.factorization p)) = 2 at hprod
  rw [hqa] at hprod
  exact hprod

/-- The shell parameter `D = (l − 2) / (2 k)`. -/
private theorem mih_shell {l L k g : ℕ} (hk1 : 1 ≤ k) (hg : 2 ≤ g) (hlL : l = L + 2)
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
private theorem mih_count {l L k g : ℕ} (hk1 : 1 ≤ k) (hg : 2 ≤ g) (hlL : l = L + 2)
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
private theorem mih_upper {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (T : Finset ℕ) (hT : T ⊆ N.primeFactors.erase q)
    (hdiv : ∀ p ∈ T, l ≤ N.factorization p + 1) :
    (abundancy (q ^ a) * ∏ p ∈ T, mih_H p) * (1 - 1 / (3 : ℚ) ^ l) ^ T.card ≤ 2 := by
  let c : ℚ := 1 - 1 / (3 : ℚ) ^ l
  have h3 : (1 : ℚ) ≤ (3 : ℚ) ^ l := one_le_pow₀ (by norm_num)
  have h30 : (0 : ℚ) < (3 : ℚ) ^ l := zero_lt_one.trans_le h3
  have hc0 : 0 ≤ c := by
    have : 1 / (3 : ℚ) ^ l ≤ 1 := (div_le_one h30).mpr h3
    change 0 ≤ 1 - 1 / (3 : ℚ) ^ l
    linarith
  have hprime {p : ℕ} (hp : p ∈ N.primeFactors.erase q) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hq0 : 0 ≤ abundancy (q ^ a) := zero_le_one.trans (mih_one_le_abundancy_pow hq a)
  have hTprod : abundancy (q ^ a) * (∏ p ∈ T, abundancy (p ^ N.factorization p)) ≤ 2 := by
    have hle : (∏ p ∈ T, abundancy (p ^ N.factorization p)) ≤
        ∏ p ∈ N.primeFactors.erase q, abundancy (p ^ N.factorization p) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hT
      (fun p hp => zero_le_one.trans (mih_one_le_abundancy_pow (hprime (hT hp)) _))
      (fun p hp _ => mih_one_le_abundancy_pow (hprime hp) _)
    exact (mul_le_mul_of_nonneg_left hle hq0).trans_eq (mih_abundancy_split h hq hN hqm)
  have hlocal : ∀ p ∈ T, mih_H p * c ≤ abundancy (p ^ N.factorization p) := by
    intro p hp
    have hpp := hprime (hT hp)
    obtain ⟨-, hpN⟩ := Finset.mem_erase.mp (hT hp)
    have he := hdiv p hp
    have hp3 := mih_three_le_of_mem h hpN
    have hn : 3 ^ l ≤ p ^ (N.factorization p + 1) :=
      (Nat.pow_le_pow_left hp3 l).trans (Nat.pow_le_pow_right hpp.one_lt.le he)
    have hpow : (3 : ℚ) ^ l ≤ (p : ℚ) ^ (N.factorization p + 1) := by exact_mod_cast hn
    have hinv := one_div_le_one_div_of_le h30 hpow
    rw [mih_abundancy_pow hpp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hinv 1) (mih_H_nonneg hpp.two_le)
  have hle : (∏ p ∈ T, mih_H p * c) ≤ ∏ p ∈ T, abundancy (p ^ N.factorization p) :=
    Finset.prod_le_prod₀ (fun p hp =>
      mul_nonneg (mih_H_nonneg (hprime (hT hp)).two_le) hc0) hlocal
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hle
  change (abundancy (q ^ a) * ∏ p ∈ T, mih_H p) * c ^ T.card ≤ 2
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hle hq0).trans hTprod

private theorem mih_special_facts {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 ∧ a % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := special_mod_four h hq (hqa ▸ ha)
  rwa [hqa] at h4

private theorem mih_abundancy_le_H {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) ≤ mih_H p := by
  rw [mih_abundancy_pow hp]
  have h0 : 0 ≤ 1 / (p : ℚ) ^ (e + 1) := by positivity
  have := mih_H_nonneg hp.two_le
  nlinarith

/-- A prime length row has a prime factor other than its length. -/
private theorem mih_row_other {l p : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hp : p.Prime) :
    ∃ s, s.Prime ∧ s ∣ ∑ i ∈ Finset.range l, p ^ i ∧ s ≠ l := by
  by_contra hno
  push Not at hno
  have hlt : p ^ (l - 1) < ∑ i ∈ Finset.range l, p ^ i :=
    OddPerfect.ExcUniform.pow_lt_R hl.two_le hp.one_lt.le
  have hn0 : ∑ i ∈ Finset.range l, p ^ i ≠ 0 := by omega
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hn0 (fun hd hdn => hno _ hd hdn)
  have hpp : p ≤ p ^ (l - 1) := Nat.le_self_pow (by have := hl.two_le; omega) p
  rcases (show (∑ i ∈ Finset.range l, p ^ i).primeFactorsList.length = 0 ∨
      (∑ i ∈ Finset.range l, p ^ i).primeFactorsList.length = 1 ∨
      2 ≤ (∑ i ∈ Finset.range l, p ^ i).primeFactorsList.length by omega) with hk | hk | hk
  · rw [hk, pow_zero] at hpow
    have := hp.two_le
    omega
  · rw [hk, pow_one] at hpow
    have hdl : l ∣ ∑ i ∈ Finset.range l, p ^ i := ⟨1, by rw [mul_one]; exact hpow⟩
    have := le_of_prime_dvd_row hl hp hdl
    omega
  · have h2 : l ^ 2 ∣ ∑ i ∈ Finset.range l, p ^ i := by
      rw [hpow]
      exact pow_dvd_pow l hk
    rw [OddPerfect.TwoExcGen.R_eq_sigma hl.one_lt.le hp] at h2
    exact not_sq_dvd_sigma_pow_pred hl hl2 hp h2

/-- Head count and tail mass of one class of primes with a common index `l`. -/
private theorem mih_class {l b g : ℕ} (hl : l.Prime) (hb : 1 ≤ b) (hg : 2 ≤ g)
    (hlb : 4 * b ^ 2 * g + 2 ≤ l) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hRb : R.card ≤ b) :
    (∀ C : Finset ℕ, (∀ p ∈ C, p.Prime ∧ 3 ≤ p ∧ p ≤ 3 ^ g ∧ ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) → C.card ≤ R.card) ∧
    (∀ C : Finset ℕ, (∀ p ∈ C, p.Prime ∧ 3 ^ g < p ∧ ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) →
      ∑ p ∈ C, 1 / ((p : ℚ) - 1) ≤ (R.card : ℚ) / ((3 : ℚ) ^ g - 1)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = l - 2 := ⟨_, rfl⟩
  have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb
  have hg4 : 8 ≤ 4 * b ^ 2 * g := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hb2) hg
    omega
  have hl2 : l ≠ 2 := by omega
  have hlL : l = L + 2 := by omega
  have hkL : 4 * b ^ 2 * g ≤ L := by omega
  refine ⟨fun C hC => ?_, fun C hC => ?_⟩
  · have hf : L / b * R.card ≤ l - 2 :=
      (Nat.mul_le_mul_left _ hRb).trans ((Nat.div_mul_le_self L b).trans hL.le)
    exact card_le_card_of_receiver_powers (G := g) (B := 3 ^ g) hl hl2 R C hR hf
      (mih_count hb hg hlL hkL) le_rfl hC
  · rcases Nat.eq_zero_or_pos R.card with h0 | hpos
    · have hC0 : C = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨hpp, -, hsupp⟩ := hC p hp
        obtain ⟨s, hs, hsd, hsl⟩ := mih_row_other hl hl2 hpp
        rcases hsupp s hs hsd with e | e
        · exact hsl e
        · rw [Finset.card_eq_zero.mp h0] at e
          exact Finset.notMem_empty s e
      rw [hC0, h0]
      simp
    · obtain ⟨hD1, hD, ht⟩ := mih_shell hb hg hlL hkL
      have hD' : 2 * (L / (2 * b)) * R.card ≤ l - 2 :=
        (Nat.mul_le_mul_left _ hRb).trans hD
      have hB : 2 ≤ 3 ^ g := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hg)
      have key := sum_inv_pred_le_of_supported_general (t := 1) hl hl2 R C hR le_rfl hpos hD1
        hD' ht hB hC
      push_cast [mul_one] at key
      exact key

/-- `∏ p/(p − 1)` times `1 − ∑ 1/(p − 1)` is at most `1`. -/
private theorem mih_prod_H_mul_le (S : Finset ℕ) :
    (∀ p ∈ S, 2 ≤ p) → ∑ p ∈ S, 1 / ((p : ℚ) - 1) ≤ 1 →
      (∏ p ∈ S, mih_H p) * (1 - ∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty =>
      intro _ _
      simp
  | @insert p S hpS ih =>
      intro hS hx
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hS p (Finset.mem_insert_self p S)
      have hS' : ∀ r ∈ S, 2 ≤ r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
      rw [Finset.sum_insert hpS] at hx
      rw [Finset.prod_insert hpS, Finset.sum_insert hpS]
      have hu : 0 ≤ 1 / ((p : ℚ) - 1) := div_nonneg zero_le_one (by linarith)
      have ih' := ih hS' (by linarith)
      have hne : (p : ℚ) - 1 ≠ 0 := by
        intro e
        linarith
      have hH : mih_H p = 1 + 1 / ((p : ℚ) - 1) := by
        unfold mih_H
        rw [one_add_div hne, sub_add_cancel]
      have hprod0 : 0 ≤ ∏ r ∈ S, mih_H r :=
        Finset.prod_nonneg fun r hr => mih_H_nonneg (hS' r hr)
      have hsS : 0 ≤ ∑ r ∈ S, 1 / ((r : ℚ) - 1) := Finset.sum_nonneg fun r hr => by
        have : (2 : ℚ) ≤ r := by exact_mod_cast hS' r hr
        exact div_nonneg zero_le_one (by linarith)
      rw [hH]
      generalize 1 / ((p : ℚ) - 1) = u at hu hx ⊢
      generalize ∑ r ∈ S, 1 / ((r : ℚ) - 1) = s at hx ih' hsS ⊢
      generalize ∏ r ∈ S, mih_H r = Y at hprod0 ih' ⊢
      have key : (1 + u) * (1 - (u + s)) ≤ 1 - s := by
        nlinarith [mul_nonneg hu hsS, sq_nonneg u]
      calc (1 + u) * Y * (1 - (u + s)) = Y * ((1 + u) * (1 - (u + s))) := by ring
        _ ≤ Y * (1 - s) := mul_le_mul_of_nonneg_left key hprod0
        _ ≤ 1 := ih'

/-- The final inequality between rationals. -/
private theorem mih_real {X0 YQ YE xQ xE δ t : ℚ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hX0 : 0 ≤ X0) (hYE : 0 ≤ YE) (hlow : 2 ≤ X0 * YQ * YE)
    (hQ1 : YQ * (1 - xQ) ≤ 1) (hE1 : YE * (1 - xE) ≤ 1) (hxQ : xQ < δ / 8)
    (hxE : xE ≤ δ / 8) (ht0 : 0 ≤ t) (ht : 72 * t < δ) (hup : X0 * (1 - t) ≤ 2) :
    |2 - X0| < δ := by
  have hq1 : 0 ≤ 1 - xQ := by linarith
  have he1 : 0 ≤ 1 - xE := by linarith
  have h1 : 2 * ((1 - xQ) * (1 - xE)) ≤ X0 * YQ * YE * ((1 - xQ) * (1 - xE)) :=
    mul_le_mul_of_nonneg_right hlow (mul_nonneg hq1 he1)
  have h2 : X0 * YQ * YE * ((1 - xQ) * (1 - xE)) =
      X0 * ((YQ * (1 - xQ)) * (YE * (1 - xE))) := by ring
  have h3 : (YQ * (1 - xQ)) * (YE * (1 - xE)) ≤ 1 :=
    (mul_le_mul hQ1 hE1 (mul_nonneg hYE he1) zero_le_one).trans_eq (one_mul 1)
  have h4 : X0 * ((YQ * (1 - xQ)) * (YE * (1 - xE))) ≤ X0 := mul_le_of_le_one_right hX0 h3
  have h5 : (1 - δ / 8) * (1 - δ / 8) ≤ (1 - xQ) * (1 - xE) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hq1
  rw [abs_sub_lt_iff]
  constructor
  · nlinarith
  · by_contra hge
    push Not at hge
    have h6 := mul_le_mul_of_nonneg_right hge (show 0 ≤ 1 - t by linarith)
    have h7 := mul_le_mul_of_nonneg_right hδ1 ht0
    nlinarith

/-- Let `N = q^a m^2` be an odd perfect number with special prime `q`, `T` a set of ordinary
primes, `sel p` a prime index dividing `e_p + 1` for `p ∈ T`, and `X` a set holding every prime
factor of the row `∑ i < sel p, p^i` other than `sel p`. If at most `b` members of `X` are `1`
modulo any used index, at most `W` such pairs occur in all,
`16 W (12 (W + 2))^(2^(W + 2) − 1) < 3^g − 1` and every used index is at least `4 b² g + 2`,
then the ordinary primes outside `T` have `∑ 1/(p − 1) > 1/(16 (12 (W + 2))^(2^(W + 2) − 1))`.

No published source was checked; novelty not verified. -/
theorem lt_sum_inv_pred_sdiff_of_selected_indices {N q a m b W g : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hb : 1 ≤ b) (hW1 : 1 ≤ W)
    (X T : Finset ℕ) (sel : ℕ → ℕ) (hT : T ⊆ N.primeFactors.erase q)
    (hsel : ∀ p ∈ T, (sel p).Prime ∧ sel p ∣ N.factorization p + 1)
    (hrec : ∀ p ∈ T, ∀ r, r.Prime → r ∣ ∑ i ∈ Finset.range (sel p), p ^ i →
      r = sel p ∨ r ∈ X)
    (hXb : ∀ l ∈ T.image sel, (X.filter (fun r => r % l = 1)).card ≤ b)
    (hXW : ∑ l ∈ T.image sel, (X.filter (fun r => r % l = 1)).card ≤ W)
    (hg : 16 * W * (12 * (W + 2)) ^ (2 ^ (W + 2) - 1) < 3 ^ g - 1)
    (hl : ∀ p ∈ T, 4 * b ^ 2 * g + 2 ≤ sel p) :
    1 / (16 * (12 * ((W : ℚ) + 2)) ^ (2 ^ (W + 2) - 1)) <
      ∑ p ∈ (N.primeFactors.erase q) \ T, 1 / ((p : ℚ) - 1) := by
  classical
  obtain ⟨hq4, ha4⟩ := mih_special_facts h hq hN hqm
  -- numbers
  have h31 : 1 ≤ 3 ^ g := Nat.one_le_pow _ _ (by norm_num)
  have hg2 : 2 ≤ g := by
    by_contra hlt
    have h3 : 3 ^ g ≤ 3 := by interval_cases g <;> norm_num
    have hK1 : 1 ≤ (12 * (W + 2)) ^ (2 ^ (W + 2) - 1) :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h16 : 16 * 1 * 1 ≤ 16 * W * (12 * (W + 2)) ^ (2 ^ (W + 2) - 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hW1) hK1
    generalize 16 * W * (12 * (W + 2)) ^ (2 ^ (W + 2) - 1) = Z at hg h16
    omega
  have hgq : ((16 * W * (12 * (W + 2)) ^ (2 ^ (W + 2) - 1) : ℕ) : ℚ) <
      ((3 ^ g - 1 : ℕ) : ℚ) := Nat.cast_lt.mpr hg
  push_cast [Nat.cast_sub h31] at hgq
  obtain ⟨K, hK⟩ : ∃ K : ℚ, K = (12 * ((W : ℚ) + 2)) ^ (2 ^ (W + 2) - 1) := ⟨_, rfl⟩
  rw [← hK] at hgq ⊢
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_pow₀ (by have : (0 : ℚ) ≤ W := Nat.cast_nonneg W; linarith)
  have hBq : (2 : ℚ) ≤ (3 : ℚ) ^ g := by
    have : ((2 : ℕ) : ℚ) ≤ ((3 ^ g : ℕ) : ℚ) :=
      Nat.cast_le.mpr (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hg2))
    push_cast at this
    exact this
  have hBpos : (0 : ℚ) < (3 : ℚ) ^ g - 1 := by linarith
  have hW0 : (0 : ℚ) ≤ W := Nat.cast_nonneg W
  obtain ⟨δ, hδ⟩ : ∃ δ : ℚ, δ = 1 / (2 * K) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos one_pos (by linarith)
  have hδK : 2 * K * δ = 1 := by
    rw [hδ, mul_one_div_cancel (ne_of_gt (by linarith))]
  have hδ1 : δ ≤ 1 / 2 := by nlinarith
  have h8W : 8 * (W : ℚ) = δ * (16 * W * K) := by linear_combination (-8 * (W : ℚ)) * hδK
  have hmulg : δ * (16 * W * K) < δ * ((3 : ℚ) ^ g - 1) := mul_lt_mul_of_pos_left hgq hδ0
  -- ordinary primes
  have hO : ∀ p ∈ N.primeFactors.erase q, p.Prime ∧ 3 ≤ p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2,
      mih_three_le_of_mem h (Finset.mem_erase.mp hp).2⟩
  -- receivers
  have hRcard : ∀ l, (X.filter (fun r => r.Prime ∧ r % l = 1)).card ≤
      (X.filter (fun r => r % l = 1)).card := fun l =>
    Finset.card_le_card fun r hr => by
      obtain ⟨hrX, -, hr1⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hrX, hr1⟩
  have hRl : ∀ l, ∀ r ∈ X.filter (fun r => r.Prime ∧ r % l = 1), r.Prime ∧ r ≠ l := by
    intro l r hr
    obtain ⟨-, hrp, hr1⟩ := Finset.mem_filter.mp hr
    refine ⟨hrp, fun e => ?_⟩
    rw [e, Nat.mod_self] at hr1
    exact zero_ne_one hr1
  have hsupp : ∀ p ∈ T, ∀ s : ℕ, s.Prime → s ∣ ∑ i ∈ Finset.range (sel p), p ^ i →
      s = sel p ∨ s ∈ X.filter (fun r => r.Prime ∧ r % sel p = 1) := by
    intro p hp s hs hd
    by_cases hsl : s = sel p
    · exact Or.inl hsl
    right
    have hpp := (hO p (hT hp)).1
    have hsX := (hrec p hp s hs hd).resolve_left hsl
    rw [OddPerfect.TwoExcGen.R_eq_sigma (hsel p hp).1.one_lt.le hpp] at hd
    exact Finset.mem_filter.mpr ⟨hsX, hs,
      (prime_dvd_sigma_prime_pow_of_prime_length hpp hs (hsel p hp).1 hd).resolve_left hsl⟩
  have hcls : ∀ l ∈ T.image sel,
      (∀ C : Finset ℕ, (∀ p ∈ C, p.Prime ∧ 3 ≤ p ∧ p ≤ 3 ^ g ∧ ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i →
          s = l ∨ s ∈ X.filter (fun r => r.Prime ∧ r % l = 1)) →
          C.card ≤ (X.filter (fun r => r.Prime ∧ r % l = 1)).card) ∧
      (∀ C : Finset ℕ, (∀ p ∈ C, p.Prime ∧ 3 ^ g < p ∧ ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i →
          s = l ∨ s ∈ X.filter (fun r => r.Prime ∧ r % l = 1)) →
        ∑ p ∈ C, 1 / ((p : ℚ) - 1) ≤
          ((X.filter (fun r => r.Prime ∧ r % l = 1)).card : ℚ) / ((3 : ℚ) ^ g - 1)) :=
    fun l hlu => by
    obtain ⟨p0, hp0, hsl0⟩ := Finset.mem_image.mp hlu
    have hlP : l.Prime := hsl0 ▸ (hsel p0 hp0).1
    have hlb : 4 * b ^ 2 * g + 2 ≤ l := hsl0 ▸ hl p0 hp0
    exact mih_class hlP hb hg2 hlb _ (hRl l) ((hRcard l).trans (hXb l hlu))
  -- head and tail
  have hmaps : ∀ S ⊆ T, ∀ p ∈ S, sel p ∈ T.image sel := fun S hS p hp =>
    Finset.mem_image_of_mem sel (hS hp)
  have hPsubT : T.filter (fun p => p ≤ 3 ^ g) ⊆ T := Finset.filter_subset _ _
  have hQsubT : T.filter (fun p => ¬ p ≤ 3 ^ g) ⊆ T := Finset.filter_subset _ _
  have hPcard : (T.filter (fun p => p ≤ 3 ^ g)).card ≤ W := by
    rw [Finset.card_eq_sum_card_fiberwise (f := sel) (t := T.image sel)
      (fun p hp => hmaps _ hPsubT p hp)]
    refine (Finset.sum_le_sum fun l hlu => ?_).trans hXW
    refine ((hcls l hlu).1 _ fun p hp => ?_).trans (hRcard l)
    obtain ⟨hpP, hsl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpT, hpB⟩ := Finset.mem_filter.mp hpP
    obtain ⟨hpp, hp3⟩ := hO p (hT hpT)
    refine ⟨hpp, hp3, hpB, fun s hs hd => ?_⟩
    rw [← hsl] at hd ⊢
    exact hsupp p hpT s hs hd
  have hQsum : ∑ p ∈ T.filter (fun p => ¬ p ≤ 3 ^ g), 1 / ((p : ℚ) - 1) ≤
      (W : ℚ) / ((3 : ℚ) ^ g - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := sel) (t := T.image sel)
      (fun p hp => hmaps _ hQsubT p hp)]
    have hW : (∑ l ∈ T.image sel, ((X.filter (fun r => r % l = 1)).card : ℚ)) ≤ W := by
      exact_mod_cast hXW
    calc _ ≤ ∑ l ∈ T.image sel,
          ((X.filter (fun r => r.Prime ∧ r % l = 1)).card : ℚ) / ((3 : ℚ) ^ g - 1) :=
          Finset.sum_le_sum fun l hlu => (hcls l hlu).2 _ fun p hp => by
            obtain ⟨hpP, hsl⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpT, hpB⟩ := Finset.mem_filter.mp hpP
            refine ⟨(hO p (hT hpT)).1, not_le.mp hpB, fun s hs hd => ?_⟩
            rw [← hsl] at hd ⊢
            exact hsupp p hpT s hs hd
      _ ≤ ∑ l ∈ T.image sel,
          ((X.filter (fun r => r % l = 1)).card : ℚ) / ((3 : ℚ) ^ g - 1) :=
          Finset.sum_le_sum fun l _ =>
            div_le_div_of_nonneg_right (by exact_mod_cast hRcard l) hBpos.le
      _ = (∑ l ∈ T.image sel, ((X.filter (fun r => r % l = 1)).card : ℚ)) /
          ((3 : ℚ) ^ g - 1) := (Finset.sum_div _ _ _).symm
      _ ≤ (W : ℚ) / ((3 : ℚ) ^ g - 1) := div_le_div_of_nonneg_right hW hBpos.le
  -- the products
  have hsum0 : ∀ S ⊆ N.primeFactors.erase q, 0 ≤ ∑ p ∈ S, 1 / ((p : ℚ) - 1) :=
    fun S hS => Finset.sum_nonneg fun p hp => by
      have : (3 : ℚ) ≤ p := by exact_mod_cast (hO p (hS hp)).2
      exact div_nonneg zero_le_one (by linarith)
  have hprod0 : ∀ S ⊆ N.primeFactors.erase q, 0 ≤ ∏ p ∈ S, mih_H p :=
    fun S hS => Finset.prod_nonneg fun p hp => mih_H_nonneg (hO p (hS hp)).1.two_le
  have hEsub : (N.primeFactors.erase q) \ T ⊆ N.primeFactors.erase q := Finset.sdiff_subset
  have hQsub : T.filter (fun p => ¬ p ≤ 3 ^ g) ⊆ N.primeFactors.erase q := hQsubT.trans hT
  have hPsub : T.filter (fun p => p ≤ 3 ^ g) ⊆ N.primeFactors.erase q := hPsubT.trans hT
  have hAH : ∏ p ∈ N.primeFactors.erase q, abundancy (p ^ N.factorization p) ≤
      ∏ p ∈ N.primeFactors.erase q, mih_H p :=
    Finset.prod_le_prod₀ (fun p hp => zero_le_one.trans (mih_one_le_abundancy_pow (hO p hp).1 _))
      (fun p hp => mih_abundancy_le_H (hO p hp).1 _)
  have hsplitO : ∏ p ∈ N.primeFactors.erase q, mih_H p =
      (∏ p ∈ (N.primeFactors.erase q) \ T, mih_H p) *
        ((∏ p ∈ T.filter (fun p => p ≤ 3 ^ g), mih_H p) *
          ∏ p ∈ T.filter (fun p => ¬ p ≤ 3 ^ g), mih_H p) := by
    rw [Finset.prod_filter_mul_prod_filter_not, Finset.prod_sdiff hT]
  have hAq1 := mih_one_le_abundancy_pow hq a
  have hlow : 2 ≤ (abundancy (q ^ a) * ∏ p ∈ T.filter (fun p => p ≤ 3 ^ g), mih_H p) *
      (∏ p ∈ T.filter (fun p => ¬ p ≤ 3 ^ g), mih_H p) *
      ∏ p ∈ (N.primeFactors.erase q) \ T, mih_H p := by
    rw [← mih_abundancy_split h hq hN hqm]
    calc _ ≤ abundancy (q ^ a) * ∏ p ∈ N.primeFactors.erase q, mih_H p :=
          mul_le_mul_of_nonneg_left hAH (by linarith)
      _ = _ := by rw [hsplitO]; ring
  -- the upper bound
  have hup := mih_upper (l := g + 2) h hq hN hqm _ hPsub (fun p hp => by
    obtain ⟨hpT, -⟩ := Finset.mem_filter.mp hp
    have he := Nat.le_of_dvd (Nat.succ_pos _) (hsel p hpT).2
    have := hl p hpT
    have : g ≤ 4 * b ^ 2 * g := Nat.le_mul_of_pos_left g (by positivity)
    omega)
  obtain ⟨e, he⟩ : ∃ e : ℚ, e = 1 / (3 : ℚ) ^ (g + 2) := ⟨_, rfl⟩
  rw [← he] at hup
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he9 : e * (9 * (3 : ℚ) ^ g) = 1 := by
    rw [he, pow_add, div_mul_eq_mul_div, one_mul, div_eq_one_iff_eq (by positivity)]
    ring
  have hbern := one_add_mul_le_pow (a := -e) (by nlinarith)
    (T.filter (fun p => p ≤ 3 ^ g)).card
  rw [← sub_eq_add_neg] at hbern
  have hPq : ((T.filter (fun p => p ≤ 3 ^ g)).card : ℚ) ≤ W := by exact_mod_cast hPcard
  have hX0 : 0 ≤ abundancy (q ^ a) * ∏ p ∈ T.filter (fun p => p ≤ 3 ^ g), mih_H p :=
    mul_nonneg (by linarith) (hprod0 _ hPsub)
  have hup2 : (abundancy (q ^ a) * ∏ p ∈ T.filter (fun p => p ≤ 3 ^ g), mih_H p) *
      (1 - W * e) ≤ 2 := by
    have h1 : 1 - W * e ≤ 1 + ((T.filter (fun p => p ≤ 3 ^ g)).card : ℚ) * -e := by
      nlinarith [mul_le_mul_of_nonneg_right hPq he0]
    exact (mul_le_mul_of_nonneg_left (h1.trans hbern) hX0).trans hup
  have h72 : 72 * ((W : ℚ) * e) < δ := by
    by_contra hge
    push Not at hge
    have h1 := mul_le_mul_of_nonneg_right hge (show (0 : ℚ) ≤ (3 : ℚ) ^ g by positivity)
    have h2 : 72 * ((W : ℚ) * e) * (3 : ℚ) ^ g = 8 * W := by
      linear_combination (8 * (W : ℚ)) * he9
    nlinarith
  -- the gap
  have hgap := inv_le_abs_two_sub_special_mul_prod (n := W + 2) hq hq4 ha4
    (T.filter (fun p => p ≤ 3 ^ g)) (fun t ht => by
      obtain ⟨htp, ht3⟩ := hO t (hPsub ht)
      exact ⟨ht3, htp.eq_two_or_odd'.resolve_left (by omega)⟩) (by omega)
  change 1 / (2 * (12 * ((W + 2 : ℕ) : ℚ)) ^ (2 ^ (W + 2) - 1)) ≤
    |2 - abundancy (q ^ a) * ∏ p ∈ T.filter (fun p => p ≤ 3 ^ g), mih_H p| at hgap
  push_cast at hgap
  rw [← hK, ← hδ] at hgap
  by_contra hcon
  push Not at hcon
  have hcon' : ∑ p ∈ (N.primeFactors.erase q) \ T, 1 / ((p : ℚ) - 1) ≤ δ / 8 := by
    have : 1 / (16 * K) = δ / 8 := by
      rw [hδ]
      ring
    linarith
  have hxQ : ∑ p ∈ T.filter (fun p => ¬ p ≤ 3 ^ g), 1 / ((p : ℚ) - 1) < δ / 8 := by
    refine lt_of_le_of_lt hQsum ?_
    rw [div_lt_iff₀ hBpos]
    linarith
  have hQ1 := mih_prod_H_mul_le _ (fun p hp => (hO p (hQsub hp)).1.two_le) (by linarith)
  have hE1 := mih_prod_H_mul_le _ (fun p hp => (hO p (hEsub hp)).1.two_le) (by linarith)
  exact absurd hgap (not_le.mpr (mih_real hδ0 hδ1 hX0 (hprod0 _ hEsub) hlow
    hQ1 hE1 hxQ hcon' (mul_nonneg hW0 he0) h72 hup2))

/-- Let `N = q^a m^2` be an odd perfect number with special prime `q`, `q ∤ m`, and `sel p` a
prime dividing `e_p + 1` for every prime factor `p ≠ q`. If at most `s ≥ 1` different indices
occur, `b` is at least one more than the number of prime factors of the Euler index `J`, and
`16 s b (12 (s b + 2))^(2^(s b + 2) − 1) < 3^g − 1`, then some prime factor `p ≠ q` has
`sel p < 4 b² g + 2`. This bounds one used index, not the largest one.

No published source was checked; novelty not verified. -/
theorem exists_selected_index_lt_of_eulerIndex_height {N q a m s b g : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hs : 1 ≤ s) (sel : ℕ → ℕ)
    (hsel : ∀ p ∈ N.primeFactors, p ≠ q → (sel p).Prime ∧ sel p ∣ N.factorization p + 1)
    (hcard : ((N.primeFactors.erase q).image sel).card ≤ s)
    (hb : (eulerIndex q a m).primeFactors.card + 1 ≤ b)
    (hg : 16 * (s * b) * (12 * (s * b + 2)) ^ (2 ^ (s * b + 2) - 1) < 3 ^ g - 1) :
    ∃ p ∈ N.primeFactors, p ≠ q ∧ sel p < 4 * b ^ 2 * g + 2 := by
  classical
  by_contra hno
  push Not at hno
  set J := eulerIndex q a m with hJdef
  have hb1 : 1 ≤ b := by omega
  have hX : (insert q J.primeFactors).card ≤ b := (Finset.card_insert_le _ _).trans hb
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact h.ne_zero (by rw [hN]; simp)
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm0
  have hsig : σ 1 (m ^ 2) = q ^ a * J := sigma_sq_eq_mul_eulerIndex h hq hN hqm
  have hJ0 : J ≠ 0 := by
    intro e
    rw [e, mul_zero] at hsig
    exact (sigma_pos 1 _ hm2).ne' hsig
  have hTe : ∀ p ∈ N.primeFactors.erase q, p ∈ N.primeFactors ∧ p ≠ q := fun p hp =>
    ⟨Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp⟩
  have hselT : ∀ p ∈ N.primeFactors.erase q,
      (sel p).Prime ∧ sel p ∣ N.factorization p + 1 := fun p hp =>
    hsel p (hTe p hp).1 (hTe p hp).2
  have hrec : ∀ p ∈ N.primeFactors.erase q, ∀ r, r.Prime →
      r ∣ ∑ i ∈ Finset.range (sel p), p ^ i → r = sel p ∨ r ∈ insert q J.primeFactors := by
    intro p hp r hr hrR
    right
    have hpq := (hTe p hp).2
    have hpP := Nat.prime_of_mem_primeFactors (hTe p hp).1
    have hfac : N.factorization p = (m ^ 2).factorization p := by
      rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm2, Finsupp.add_apply,
        Nat.factorization_pow, hq.factorization]
      simp [Ne.symm hpq]
    have hdv := Squeeze.R_dvd_sigma (hselT p hp).1 hpP (hselT p hp).2
    rw [hfac] at hdv
    have hrs : r ∣ q ^ a * J := by
      rw [← hsig]
      exact hrR.trans (hdv.trans (Squeeze.sigma_component_dvd hm2 hpP))
    rcases (Nat.Prime.dvd_mul hr).mp hrs with e | e
    · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow e)]
      exact Finset.mem_insert_self q _
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hr, e, hJ0⟩)
  have hXb : ∀ l ∈ (N.primeFactors.erase q).image sel,
      ((insert q J.primeFactors).filter (fun r => r % l = 1)).card ≤ b := fun _ _ =>
    (Finset.card_filter_le _ _).trans hX
  have hXW : ∑ l ∈ (N.primeFactors.erase q).image sel,
      ((insert q J.primeFactors).filter (fun r => r % l = 1)).card ≤ s * b :=
    calc _ ≤ ∑ _l ∈ (N.primeFactors.erase q).image sel, b := Finset.sum_le_sum hXb
      _ = ((N.primeFactors.erase q).image sel).card * b := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ s * b := Nat.mul_le_mul_right _ hcard
  have hW1 : 1 ≤ s * b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have key := lt_sum_inv_pred_sdiff_of_selected_indices h hq hN hqm hb1 hW1
    (insert q J.primeFactors) (N.primeFactors.erase q) sel (Finset.Subset.refl _) hselT hrec
    hXb hXW hg (fun p hp => hno p (hTe p hp).1 (hTe p hp).2)
  rw [Finset.sdiff_self, Finset.sum_empty] at key
  exact lt_asymm key (by positivity)

end OddPerfect

#print axioms OddPerfect.lt_sum_inv_pred_sdiff_of_selected_indices
#print axioms OddPerfect.exists_selected_index_lt_of_eulerIndex_height
