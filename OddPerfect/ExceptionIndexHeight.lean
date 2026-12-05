import OddPerfect.MixedIndexHeight

/-!
# An index prime is bounded by a gap, with exceptional rows kept exact

Setting: N = q^a m^2 odd perfect with special prime q, l an odd prime. An ordinary prime p
(a prime factor of N other than q) is covered when l divides e_p + 1, e_p its exponent in N,
and exceptional otherwise; w bounds the number of prime factors of N that are 1 modulo l.
Suppose that for every set T of at most w covered primes the number
σ(q^a)/q^a · ∏_{p exceptional} σ(p^(e_p))/p^(e_p) · ∏_{p ∈ T} p/(p − 1)
stays at distance at least δ from 2, and 8 w < δ (3^g − 1). Then l < 4 w^2 g + 2.
This is the height bound of `CommonIndexHeight` without the assumption that every ordinary
exponent has the index l: the exceptional components enter with their exact values. The
numbers of exceptional primes and of primes 1 modulo l are not bounded; a necessary
condition only, nothing is excluded. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem eih_three_le_of_mem {N p : ℕ} (h : OddPerfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra hlt
  have he : p = 2 := by omega
  exact h.not_two_dvd (he ▸ Nat.dvd_of_mem_primeFactors hp)

private def eih_H (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem eih_H_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ eih_H p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

private theorem eih_one_le_abundancy_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    1 ≤ abundancy (p ^ e) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  unfold abundancy
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [le_div_iff₀ (pow_pos hp0 e), one_mul]
  exact Finset.single_le_sum (fun i _ => pow_nonneg hp0.le i)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private theorem eih_abundancy_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) = ((p : ℚ) ^ (e + 1) - 1) / ((p : ℚ) ^ e * ((p : ℚ) - 1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  unfold abundancy
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  have hgeom : (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) =
      ((p : ℚ) ^ (e + 1) - 1) / ((p : ℚ) - 1) :=
    (eq_div_iff (sub_ne_zero.mpr hp1.ne')).mpr (geom_sum_mul (p : ℚ) (e + 1))
  rw [hgeom, div_div, mul_comm ((p : ℚ) - 1)]

private theorem eih_abundancy_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) = eih_H p * (1 - 1 / (p : ℚ) ^ (e + 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcorr : 1 - 1 / ((p : ℚ) ^ e * p) =
      ((p : ℚ) ^ e * p - 1) / ((p : ℚ) ^ e * p) := by
    rw [sub_div, div_self (mul_ne_zero (pow_ne_zero e hp0) hp0)]
  unfold eih_H
  rw [eih_abundancy_geom hp, pow_succ, hcorr, div_mul_div_comm, ← mul_assoc,
    mul_comm (p : ℚ) ((p : ℚ) ^ e * p - 1), mul_div_mul_right _ _ hp0,
    mul_comm ((p : ℚ) - 1)]

private theorem eih_abundancy_split {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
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
  have hprod : (∏ p ∈ N.primeFactors, A p) = 2 :=
    (abundancy_eq_prod_primeFactors h.ne_zero).symm.trans
      ((perfect_iff_abundancy_eq_two h.pos).mp h.perfect)
  rw [← Finset.mul_prod_erase N.primeFactors A hqin] at hprod
  change abundancy (q ^ N.factorization q) *
    (∏ p ∈ N.primeFactors.erase q, abundancy (p ^ N.factorization p)) = 2 at hprod
  rw [hqa] at hprod
  exact hprod

private theorem eih_shell {l L k g : ℕ} (hk1 : 1 ≤ k) (hg : 2 ≤ g) (hlL : l = L + 2)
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

private theorem eih_count {l L k g : ℕ} (hk1 : 1 ≤ k) (hg : 2 ≤ g) (hlL : l = L + 2)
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

private theorem eih_head_factor_le {p e l : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hl : l ∣ e + 1) :
    eih_H p * (1 - 1 / (3 : ℚ) ^ l) ≤ abundancy (p ^ e) := by
  have he := Nat.le_of_dvd (Nat.succ_pos _) hl
  have hn : 3 ^ l ≤ p ^ (e + 1) :=
    (Nat.pow_le_pow_left hp3 l).trans (Nat.pow_le_pow_right hp.one_lt.le he)
  have hpow : (3 : ℚ) ^ l ≤ (p : ℚ) ^ (e + 1) := by exact_mod_cast hn
  have hinv := one_div_le_one_div_of_le (by positivity) hpow
  rw [eih_abundancy_pow hp]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hinv 1) (eih_H_nonneg hp.two_le)

private theorem eih_gap_arithmetic {l w g n : ℕ} {δ X : ℚ}
    (hgl : g + 2 ≤ l) (hn : n ≤ w) (hX : 0 ≤ X) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hbpos : (0 : ℚ) < (3 : ℚ) ^ g - 1) (hh : 8 * (w : ℚ) < δ * (3 ^ g - 1))
    (hlow : 2 * ((3 : ℚ) ^ g - 1 - w) ≤ X * ((3 : ℚ) ^ g - 1))
    (hupper : X * (1 - 1 / (3 : ℚ) ^ l) ^ n ≤ 2) : |2 - X| < δ := by
  obtain ⟨e, he⟩ : ∃ e : ℚ, e = 1 / (3 : ℚ) ^ l := ⟨_, rfl⟩
  rw [← he] at hupper
  have h3l : (1 : ℚ) ≤ (3 : ℚ) ^ l := one_le_pow₀ (by norm_num)
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he1 : e ≤ 1 := by rw [he]; exact (div_le_one (by positivity)).mpr h3l
  have hce : (3 : ℚ) ^ l * e = 1 := by
    rw [he]
    field_simp
  have hbern := one_add_mul_le_pow (a := -e) (by linarith) n
  rw [← sub_eq_add_neg] at hbern
  have hnq : (n : ℚ) ≤ w := by exact_mod_cast hn
  have hup2 : X * (1 - w * e) ≤ 2 := by
    have h1 : 1 - w * e ≤ 1 + (n : ℚ) * -e := by
      nlinarith [mul_le_mul_of_nonneg_right hnq he0]
    exact (mul_le_mul_of_nonneg_left (h1.trans hbern) hX).trans hupper
  have h9 : 9 * (3 : ℚ) ^ g ≤ (3 : ℚ) ^ l := by
    have hn' : 3 ^ g * 9 ≤ 3 ^ l := by
      have hp := Nat.pow_le_pow_right (show 1 ≤ 3 by norm_num) hgl
      rw [pow_add] at hp
      exact hp
    have hcast := Nat.cast_le (α := ℚ) |>.mpr hn'
    push_cast at hcast
    linarith only [hcast]
  have hw0 : (0 : ℚ) ≤ w := Nat.cast_nonneg _
  have ht0 : 0 ≤ (w : ℚ) * e := mul_nonneg hw0 he0
  have ht72 : 72 * ((w : ℚ) * e) < δ := by
    by_contra hge
    push Not at hge
    have h1 := mul_le_mul_of_nonneg_right hge (show (0 : ℚ) ≤ (3 : ℚ) ^ g by positivity)
    have h2 := mul_le_mul_of_nonneg_left h9 ht0
    have hw3 : (w : ℚ) * e * (3 : ℚ) ^ l = w := by rw [mul_assoc, mul_comm e, hce, mul_one]
    nlinarith only [h1, h2, hw3, hh, hδ0]
  rw [abs_sub_lt_iff]
  constructor
  · by_contra hge
    push Not at hge
    have hmul := mul_le_mul_of_nonneg_right hge hbpos.le
    nlinarith only [hmul, hlow, hh, hw0]
  · by_contra hge
    push Not at hge
    have h1 := mul_le_mul_of_nonneg_right hge
      (show 0 ≤ 1 - (w : ℚ) * e by linarith only [ht72, hδ1])
    have h2 := mul_le_mul_of_nonneg_right hδ1 ht0
    nlinarith only [h1, h2, ht72, hup2, ht0]

/-- Suppose at most `w` prime factors are one modulo the index prime `l`, with `w ≥ 1` and
`g ≥ 2`. If the product of `p/(p − 1)` over any set of at most `w` covered primes stays at
least `δ` away from two after including the exact special and exceptional factors, then
`8 w < δ (3^g − 1)` implies `l < 4 w² g + 2`.

No published source was checked; novelty not verified. -/
theorem index_lt_of_exceptions_of_gap {N q a m l w g : ℕ} {δ : ℚ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hw : (N.primeFactors.filter (fun s => s % l = 1)).card ≤ w) (hw1 : 1 ≤ w) (hg : 2 ≤ g)
    (hgap : ∀ T : Finset ℕ,
      T ⊆ (N.primeFactors.erase q).filter (fun p => l ∣ N.factorization p + 1) → T.card ≤ w →
      δ ≤ |2 - ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
        (∏ p ∈ (N.primeFactors.erase q).filter (fun p => ¬ l ∣ N.factorization p + 1),
          (((σ 1 (p ^ N.factorization p) : ℕ) : ℚ) / ((p ^ N.factorization p : ℕ) : ℚ))) *
        ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1))|)
    (hh : 8 * (w : ℚ) < δ * (3 ^ g - 1)) : l < 4 * w ^ 2 * g + 2 := by
  by_contra hcon
  push Not at hcon
  have hl3 : 3 ≤ l := by
    have := hl.two_le
    omega
  obtain ⟨L, hL⟩ : ∃ L, L = l - 2 := ⟨_, rfl⟩
  have hlL : l = L + 2 := by omega
  have hwL : 4 * w ^ 2 * g ≤ L := by omega
  let O := N.primeFactors.erase q
  let C := O.filter (fun p => l ∣ N.factorization p + 1)
  let Ex := O.filter (fun p => ¬ l ∣ N.factorization p + 1)
  let R := N.primeFactors.filter (fun s => s % l = 1)
  let I (p : ℕ) := abundancy (p ^ N.factorization p)
  let A := abundancy (q ^ a) * ∏ p ∈ Ex, I p
  have hR : ∀ r ∈ R, r.Prime ∧ r ≠ l := by
    intro r hr
    obtain ⟨hrN, hrmod⟩ := Finset.mem_filter.mp hr
    refine ⟨Nat.prime_of_mem_primeFactors hrN, fun he => ?_⟩
    rw [he, Nat.mod_self] at hrmod
    exact zero_ne_one hrmod
  have hON {p : ℕ} (hp : p ∈ O) : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
  have hsupp : ∀ p ∈ C, p.Prime ∧ 3 ≤ p ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R := by
    intro p hp
    obtain ⟨hpO, hpdiv⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors (hON hpO)
    refine ⟨hpp, eih_three_le_of_mem h (hON hpO), fun s hs hd => ?_⟩
    by_cases hsl : s = l
    · exact Or.inl hsl
    right
    have hsσ := hd
    rw [TwoExcGen.R_eq_sigma hl.one_lt.le hpp] at hsσ
    have hsmod := (prime_dvd_sigma_prime_pow_of_prime_length hpp hs hl hsσ).resolve_left hsl
    have hs2 : s ≠ 2 := by
      intro he
      rw [he, Nat.mod_eq_of_lt (show 2 < l by omega)] at hsmod
      omega
    have hσ : σ 1 N = 2 * N := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul h.pos).mp h.perfect
    have hsN : s ∣ N := by
      have hsσN := hd.trans ((Squeeze.R_dvd_sigma hl hpp hpdiv).trans
        (Squeeze.sigma_component_dvd h.ne_zero hpp))
      rw [hσ] at hsσN
      refine ((Nat.Prime.dvd_mul hs).mp hsσN).resolve_left (fun hd2 => hs2 ?_)
      exact (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 2)).mp hd2
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hs, hsN, h.ne_zero⟩, hsmod⟩

  have hI1 {p : ℕ} (hp : p ∈ O) : 1 ≤ I p :=
    eih_one_le_abundancy_pow (Nat.prime_of_mem_primeFactors (hON hp)) _
  have hCsub : C ⊆ O := Finset.filter_subset _ _
  have hExsub : Ex ⊆ O := Finset.filter_subset _ _
  have hC1 : 1 ≤ ∏ p ∈ C, I p := Finset.one_le_prod₀ fun _ hp => hI1 (hCsub hp)
  have hEx1 : 1 ≤ ∏ p ∈ Ex, I p := Finset.one_le_prod₀ fun _ hp => hI1 (hExsub hp)
  have hA1 : 1 ≤ A := by
    have hq1 := eih_one_le_abundancy_pow hq a
    simpa only [one_mul] using (mul_le_mul hq1 hEx1 zero_le_one (zero_le_one.trans hq1))
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hpartition : (∏ p ∈ C, I p) * (∏ p ∈ Ex, I p) = ∏ p ∈ O, I p := by
    dsimp only [C, Ex]
    rw [Finset.prod_filter_mul_prod_filter_not]
  have htotal : A * (∏ p ∈ C, I p) = 2 := by
    calc
      _ = abundancy (q ^ a) * ((∏ p ∈ C, I p) * ∏ p ∈ Ex, I p) := by
        dsimp only [A]
        ring
      _ = 2 := by
        rw [hpartition]
        exact eih_abundancy_split h hq hN hqm
  have hA2 : A ≤ 2 := by
    have hle := mul_le_mul_of_nonneg_left hC1 hA0
    rwa [mul_one, htotal] at hle
  have hδ1 : δ ≤ 1 := by
    have h0 := hgap ∅ (Finset.empty_subset _) (by simp)
    rw [Finset.prod_empty, mul_one] at h0
    change δ ≤ |2 - A| at h0
    rw [abs_of_nonneg (sub_nonneg.mpr hA2)] at h0
    linarith only [h0, hA1]
  have hb1 : (1 : ℚ) ≤ (3 : ℚ) ^ g := one_le_pow₀ (by norm_num)
  have hδ0 : 0 < δ := by
    by_contra hneg
    push Not at hneg
    have hmul := mul_le_mul_of_nonneg_right hneg (sub_nonneg.mpr hb1)
    have hw0 : (0 : ℚ) ≤ w := Nat.cast_nonneg _
    linarith only [hmul, hh, hw0]
  have hB : w + 2 ≤ 3 ^ g := by
    have hm := mul_le_mul_of_nonneg_right hδ1 (sub_nonneg.mpr hb1)
    have hq' : ((8 * w + 1 : ℕ) : ℚ) < ((3 ^ g : ℕ) : ℚ) := by
      push_cast
      linarith only [hm, hh]
    have := Nat.cast_lt.mp hq'
    omega
  have hBq : (w : ℚ) + 2 ≤ (3 : ℚ) ^ g := by exact_mod_cast hB
  have hbpos : (0 : ℚ) < (3 : ℚ) ^ g - 1 := by
    have hw0 : (0 : ℚ) ≤ w := Nat.cast_nonneg _
    linarith only [hBq, hw0]
  have hBw : (0 : ℚ) < (3 : ℚ) ^ g - 1 - w := by linarith only [hBq]

  obtain ⟨hD1, hD, ht⟩ := eih_shell hw1 hg hlL hwL
  have hRw : R.card ≤ w := hw
  have hf : L / w * R.card ≤ l - 2 :=
    (Nat.mul_le_mul_left _ hRw).trans ((Nat.div_mul_le_self L w).trans hL.le)
  have hcount := eih_count hw1 hg hlL hwL
  let P := C.filter (fun p => p ≤ 3 ^ g)
  let Tl := C.filter (fun p => ¬ p ≤ 3 ^ g)
  have hPsub : P ⊆ C := Finset.filter_subset _ _
  have hPcard : P.card ≤ w := by
    refine (card_le_card_of_receiver_powers (G := g) (B := 3 ^ g) hl hl2 R P hR hf hcount
      le_rfl ?_).trans hRw
    intro p hp
    obtain ⟨hpC, hpB⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hp3, hrow⟩ := hsupp p hpC
    exact ⟨hpp, hp3, hpB, hrow⟩
  let X := A * ∏ p ∈ P, eih_H p
  have hX0 : 0 ≤ X :=
    mul_nonneg hA0 (Finset.prod_nonneg fun p hp => eih_H_nonneg (hsupp p (hPsub hp)).1.two_le)

  have htail : (∏ p ∈ Tl, eih_H p) ≤ ((3 : ℚ) ^ g - 1) / ((3 : ℚ) ^ g - 1 - w) := by
    have hbound := prod_div_pred_le_of_supported_general (t := 1) (B := 3 ^ g)
      hl hl2 R Tl hR hRw hw1 hD1 hD ht (by omega) (by
        intro p hp
        obtain ⟨hpC, hpB⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpp, -, hrow⟩ := hsupp p hpC
        exact ⟨hpp, not_le.mp hpB, hrow⟩) (by omega)
    change (∏ p ∈ Tl, eih_H p) ≤ _ at hbound
    rw [Nat.mul_one] at hbound
    push_cast at hbound
    have hratio : 1 - (w : ℚ) / ((3 : ℚ) ^ g - 1) =
        ((3 : ℚ) ^ g - 1 - w) / ((3 : ℚ) ^ g - 1) := by
      rw [sub_div, div_self hbpos.ne']
    rwa [hratio, one_div_div] at hbound
  have hsplitH : (∏ p ∈ P, eih_H p) * (∏ p ∈ Tl, eih_H p) = ∏ p ∈ C, eih_H p := by
    dsimp only [P, Tl]
    rw [Finset.prod_filter_mul_prod_filter_not]
  have hIle : (∏ p ∈ C, I p) ≤ ∏ p ∈ C, eih_H p :=
    Finset.prod_le_prod₀ (fun _ hp => zero_le_one.trans (hI1 (hCsub hp)))
      (fun p hp => (abundancy_prime_pow_lt (hsupp p hp).1 _).le)
  have hlow : 2 * ((3 : ℚ) ^ g - 1 - w) ≤ X * ((3 : ℚ) ^ g - 1) := by
    have hle : (2 : ℚ) ≤ X * (((3 : ℚ) ^ g - 1) / ((3 : ℚ) ^ g - 1 - w)) := calc
      _ = A * ∏ p ∈ C, I p := htotal.symm
      _ ≤ A * ∏ p ∈ C, eih_H p := mul_le_mul_of_nonneg_left hIle hA0
      _ = X * ∏ p ∈ Tl, eih_H p := by
        change _ = (A * ∏ p ∈ P, eih_H p) * ∏ p ∈ Tl, eih_H p
        rw [mul_assoc A, hsplitH]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail hX0
    rw [← mul_div_assoc] at hle
    exact (le_div_iff₀ hBw).mp hle

  let c : ℚ := 1 - 1 / (3 : ℚ) ^ l
  have hc : 0 ≤ c := by
    have h3l : (1 : ℚ) ≤ (3 : ℚ) ^ l := one_le_pow₀ (by norm_num)
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h3l)
  have hprodP : (∏ p ∈ P, I p) ≤ ∏ p ∈ C, I p :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hPsub
      (fun _ hp => zero_le_one.trans (hI1 (hCsub (hPsub hp))))
      (fun _ hp _ => hI1 (hCsub hp))
  have hprodUpper : (∏ p ∈ P, eih_H p * c) ≤ ∏ p ∈ P, I p := by
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · exact mul_nonneg (eih_H_nonneg (hsupp p (hPsub hp)).1.two_le) hc
    · have hpC := hPsub hp
      obtain ⟨hpp, hp3, -⟩ := hsupp p hpC
      exact eih_head_factor_le hpp hp3 (Finset.mem_filter.mp hpC).2
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hprodUpper
  have hupper : X * c ^ P.card ≤ 2 := by
    change (A * ∏ p ∈ P, eih_H p) * c ^ P.card ≤ 2
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hprodUpper.trans hprodP) hA0).trans_eq htotal
  have hgapP := hgap P hPsub hPcard
  change δ ≤ |2 - X| at hgapP
  have hgl : g + 2 ≤ l := by
    have := Nat.le_mul_of_pos_left g (show 0 < 4 * w ^ 2 by positivity)
    omega
  exact (not_lt_of_ge hgapP) (eih_gap_arithmetic hgl hPcard hX0 hδ0 hδ1 hbpos hh hlow hupper)

end OddPerfect

#print axioms OddPerfect.index_lt_of_exceptions_of_gap
