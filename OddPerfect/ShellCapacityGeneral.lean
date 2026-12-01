import OddPerfect.ShellCapacity

/-!
# General shell and head capacity

Counting lemmas about ordinary integers; no statement about odd perfect numbers.
The capacity bounds count primes whose prime length geometric sums have prescribed support.
-/

open Finset

namespace OddPerfect

/-- A divisor of a geometric sum gives a root of unity modulo that divisor. -/
private theorem scg_pow_modEq_one {n l x : ℕ} (h : n ∣ ∑ i ∈ range l, x ^ i) :
    x ^ l ≡ 1 [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have h0 : ((∑ i ∈ range l, x ^ i : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0 ⊢
  have h1 := geom_sum_mul (x : ZMod n) l
  rw [h0, zero_mul] at h1
  exact sub_eq_zero.mp h1.symm

/-- A prime dividing the geometric sum of that prime length is at most the base prime.
Restricted result; no published source was checked; novelty not verified. -/
theorem le_of_prime_dvd_row {l p : ℕ} (hl : l.Prime) (hp : p.Prime)
    (hd : l ∣ ∑ i ∈ Finset.range l, p ^ i) : l ≤ p := by
  have : Fact l.Prime := ⟨hl⟩
  have hpow := scg_pow_modEq_one hd
  rw [← ZMod.natCast_eq_natCast_iff] at hpow
  push_cast at hpow
  have hf : (p : ZMod l) ^ l = (p : ZMod l) := by
    apply ZMod.pow_card
  have hmod : 1 ≡ p [MOD l] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hpow.symm.trans hf
  have hdiv : l ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdiv).trans (Nat.sub_le _ _)

/-- For `r ≥ 2`, the powers of `r` exceed their exponents. -/
private theorem scg_lt_pow {r : ℕ} (hr : 2 ≤ r) : ∀ n : ℕ, n < r ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := scg_lt_pow hr n
    nlinarith

/-- A uniform upper bound on the bases gives a capacity bound when its power fits each row. -/
private theorem scg_card_le {l w D t H : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (R P : Finset ℕ)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hw : R.card ≤ w) (hw1 : 1 ≤ w) (hD1 : 1 ≤ D)
    (ht : l < (t + 1 + D).choose D)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ H ∧ H ^ (D * w) ≤ p ^ (l - 2) ∧
      ∀ s, s.Prime → s ∣ ∑ i ∈ range l, p ^ i → s = l ∨ s ∈ R) :
    P.card ≤ w * t := by
  classical
  by_cases hsmall : P.card ≤ t
  · calc P.card ≤ t := hsmall
      _ = 1 * t := (one_mul t).symm
      _ ≤ w * t := Nat.mul_le_mul_right _ hw1
  obtain ⟨p₀, hp₀⟩ := card_pos.mp (show 0 < P.card by omega)
  have hH1 : 1 ≤ H := (hP p₀ hp₀).1.one_lt.le.trans (hP p₀ hp₀).2.1
  set A := H ^ D with hA
  have hA1 : 1 ≤ A :=
    calc 1 ≤ H := hH1
      _ = H ^ 1 := (pow_one H).symm
      _ ≤ A := Nat.pow_le_pow_right hH1 hD1
  have hrecv : ∀ p ∈ P, ∃ r ∈ R, A < r ^ (∑ i ∈ range l, p ^ i).factorization r := by
    intro p hp
    obtain ⟨hpp, -, hbound, hsupp⟩ := hP p hp
    by_contra hno
    push Not at hno
    have hlt : p ^ (l - 1) < ∑ i ∈ range l, p ^ i :=
      OddPerfect.ExcUniform.pow_lt_R hl.two_le hpp.one_lt.le
    set n := ∑ i ∈ range l, p ^ i with hn
    have hn0 : n ≠ 0 := by omega
    have hvl : n.factorization l ≤ 1 := by
      by_contra hv
      push Not at hv
      have h2 : l ^ 2 ∣ n := (hl.pow_dvd_iff_le_factorization hn0).mpr hv
      rw [hn, OddPerfect.TwoExcGen.R_eq_sigma hl.one_lt.le hpp] at h2
      exact not_sq_dvd_sigma_pow_pred hl hl2 hpp h2
    have hsupp' : n.factorization.support ⊆ insert l R := by
      rw [Nat.support_factorization]
      intro s hs
      have hs' := Nat.mem_primeFactors.mp hs
      rcases hsupp s hs'.1 hs'.2.1 with h | h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem h
    have hprod : n = ∏ s ∈ insert l R, s ^ n.factorization s :=
      (Nat.prod_factorization_pow_eq_self hn0).symm.trans
        (Finsupp.prod_of_support_subset _ hsupp' _ (fun _ _ => pow_zero _))
    have hlR : l ∉ R := fun h => (hR l h).2 rfl
    rw [prod_insert hlR] at hprod
    have h1 : l ^ n.factorization l ≤ p := by
      rcases Nat.eq_zero_or_pos (n.factorization l) with h | h
      · rw [h, pow_zero]
        exact hpp.one_lt.le
      · have hv : n.factorization l = 1 := by omega
        have hdiv : l ^ 1 ∣ n := (hl.pow_dvd_iff_le_factorization hn0).mpr h
        rw [pow_one] at hdiv
        rw [hv, pow_one]
        exact le_of_prime_dvd_row hl hpp hdiv
    have h2 : ∏ s ∈ R, s ^ n.factorization s ≤ A ^ R.card := prod_le_pow_card _ _ _ hno
    have h3 : A ^ R.card ≤ p ^ (l - 2) :=
      calc A ^ R.card ≤ A ^ w := Nat.pow_le_pow_right hA1 hw
        _ = H ^ (D * w) := by rw [hA, ← pow_mul]
        _ ≤ p ^ (l - 2) := hbound
    have hl12 : l - 1 = (l - 2) + 1 := by
      have := hl.two_le
      omega
    have hnle : n ≤ p ^ (l - 1) := by
      rw [hprod]
      calc _ ≤ p * p ^ (l - 2) := Nat.mul_le_mul h1 (h2.trans h3)
        _ = p ^ (l - 1) := by rw [hl12, pow_succ']
    exact (not_lt_of_ge hnle) hlt
  have hfib : ∀ r ∈ R,
      (P.filter fun p => A < r ^ (∑ i ∈ range l, p ^ i).factorization r).card ≤ t := by
    intro r hr
    obtain ⟨hrp, hrl⟩ := hR r hr
    have hex : ∃ k, A < r ^ k := ⟨A, scg_lt_pow hrp.two_le A⟩
    have hkA : A < r ^ Nat.find hex := Nat.find_spec hex
    have hk0 : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
      · rw [h, pow_zero] at hkA
        omega
      · exact h
    by_contra hc
    push Not at hc
    have hchoose := choose_le_of_prime_roots (D := D) (H := H) hl hrp hrl hk0
      (P.filter fun p => A < r ^ (∑ i ∈ range l, p ^ i).factorization r) ?_ ?_
    · have := Nat.choose_le_choose D (show t + 1 + D ≤
        (P.filter fun p => A < r ^ (∑ i ∈ range l, p ^ i).factorization r).card + D by omega)
      omega
    · intro p hp
      obtain ⟨hpP, hpA⟩ := mem_filter.mp hp
      obtain ⟨hpp, hpH, -, -⟩ := hP p hpP
      refine ⟨hpp, hpH, ?_⟩
      have hkv : Nat.find hex ≤ (∑ i ∈ range l, p ^ i).factorization r :=
        Nat.find_min' hex hpA
      exact scg_pow_modEq_one ((pow_dvd_pow r hkv).trans (Nat.ordProj_dvd _ r))
    · exact hkA
  have hsub : P ⊆ R.biUnion
      (fun r => P.filter fun p => A < r ^ (∑ i ∈ range l, p ^ i).factorization r) := by
    intro p hp
    obtain ⟨r, hr, hA'⟩ := hrecv p hp
    exact mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hp, hA'⟩⟩
  calc P.card ≤ _ := card_le_card hsub
    _ ≤ R.card * t := card_biUnion_le_card_mul _ _ _ hfib
    _ ≤ w * t := Nat.mul_le_mul_right _ hw

/-- Count supported primes in the shell `(T, T ^ 2]`.
Restricted result; no published source was checked; novelty not verified. -/
theorem card_shell_le_general {l w D t T : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (R P : Finset ℕ)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hw : R.card ≤ w) (hw1 : 1 ≤ w) (hD1 : 1 ≤ D)
    (hD : 2 * D * w ≤ l - 2) (ht : l < (t + 1 + D).choose D) (hT : 1 ≤ T)
    (hP : ∀ p ∈ P, p.Prime ∧ T < p ∧ p ≤ T ^ 2 ∧
      ∀ s, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    P.card ≤ w * t := by
  refine scg_card_le (H := T ^ 2) hl hl2 R P hR hw hw1 hD1 ht ?_
  intro p hp
  obtain ⟨hpp, hTp, hpH, hsupp⟩ := hP p hp
  refine ⟨hpp, hpH, ?_, hsupp⟩
  calc (T ^ 2) ^ (D * w) = T ^ (2 * D * w) := by rw [← pow_mul, Nat.mul_assoc]
    _ ≤ T ^ (l - 2) := Nat.pow_le_pow_right hT hD
    _ ≤ p ^ (l - 2) := Nat.pow_le_pow_left hTp.le _

/-- Count supported primes in the interval `[3, B]` under a bound on a power of `B`.
Restricted result; no published source was checked; novelty not verified. -/
theorem card_head_le {l w D t B : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (R P : Finset ℕ)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hw : R.card ≤ w) (hw1 : 1 ≤ w) (hD1 : 1 ≤ D)
    (hB : B ^ (D * w) ≤ 3 ^ (l - 2)) (ht : l < (t + 1 + D).choose D)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ B ∧
      ∀ s, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    P.card ≤ w * t := by
  refine scg_card_le (H := B) hl hl2 R P hR hw hw1 hD1 ht ?_
  intro p hp
  obtain ⟨hpp, hp3, hpB, hsupp⟩ := hP p hp
  exact ⟨hpp, hpB, hB.trans (Nat.pow_le_pow_left hp3 _), hsupp⟩

/-- Bound the sum of reciprocals of predecessors of supported primes above `B`.
Restricted result; no published source was checked; novelty not verified. -/
theorem sum_inv_pred_le_of_supported_general {l w D t B : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (R P : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hw : R.card ≤ w) (hw1 : 1 ≤ w)
    (hD1 : 1 ≤ D) (hD : 2 * D * w ≤ l - 2) (ht : l < (t + 1 + D).choose D) (hB : 2 ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ B < p ∧
      ∀ s, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) - 1) ≤ ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1) := by
  refine sum_inv_pred_le_of_interval_card hB (fun p hp => (hP p hp).2.1) ?_
  intro j hj
  have hB1 : 1 ≤ B := by omega
  have hBj : 1 ≤ B ^ j := Nat.one_le_pow _ _ hB1
  refine card_shell_le_general hl hl2 R _ hR hw hw1 hD1 hD ht hBj ?_
  intro p hp
  obtain ⟨hpP, h1, h2⟩ := mem_filter.mp hp
  obtain ⟨hpp, -, hsupp⟩ := hP p hpP
  refine ⟨hpp, h1, ?_, hsupp⟩
  rw [← pow_mul]
  exact h2.trans (Nat.pow_le_pow_right hB1 (by omega))

/-- Bound the product of ratios of supported primes above `B` to their predecessors.
Restricted result; no published source was checked; novelty not verified. -/
theorem prod_div_pred_le_of_supported_general {l w D t B : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (R P : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hw : R.card ≤ w) (hw1 : 1 ≤ w)
    (hD1 : 1 ≤ D) (hD : 2 * D * w ≤ l - 2) (ht : l < (t + 1 + D).choose D) (hB : 2 ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ B < p ∧
      ∀ s, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hwt : w * t < B - 1) :
    ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) ≤ 1 / (1 - ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1)) := by
  have hsum := sum_inv_pred_le_of_supported_general hl hl2 R P hR hw hw1 hD1 hD ht hB hP
  have hB1 : (1 : ℚ) < B := by exact_mod_cast (show 1 < B by omega)
  have hwtq : ((w * t : ℕ) : ℚ) < (B : ℚ) - 1 := by
    have : ((w * t : ℕ) : ℚ) < ((B - 1 : ℕ) : ℚ) := by exact_mod_cast hwt
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hlt1 : ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1) < 1 := (div_lt_one (by linarith)).mpr hwtq
  have hrw : ∀ p ∈ P, (p : ℚ) / ((p : ℚ) - 1) = 1 + 1 / ((p : ℚ) - 1) := by
    intro p hp
    have h1p : (1 : ℚ) < p := by exact_mod_cast (hP p hp).1.one_lt
    have hne : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1p)
    rw [one_add_div hne, sub_add_cancel]
  have hx : ∀ p ∈ P, 0 ≤ (fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1)) p := by
    intro p hp
    have h1p : (1 : ℚ) < p := by exact_mod_cast (hP p hp).1.one_lt
    exact div_nonneg zero_le_one (by linarith)
  rw [prod_congr rfl hrw]
  calc ∏ p ∈ P, (1 + (1 : ℚ) / ((p : ℚ) - 1))
      ≤ 1 / (1 - ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) - 1)) :=
        prod_one_add_le_inv_one_sub P (fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1)) hx
          (lt_of_le_of_lt hsum hlt1)
    _ ≤ 1 / (1 - ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)

end OddPerfect

#print axioms OddPerfect.le_of_prime_dvd_row
#print axioms OddPerfect.card_shell_le_general
#print axioms OddPerfect.card_head_le
#print axioms OddPerfect.sum_inv_pred_le_of_supported_general
#print axioms OddPerfect.prod_div_pred_le_of_supported_general
