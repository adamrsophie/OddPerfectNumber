import OddPerfect.IndexCoreSink
import OddPerfect.IndexCoreRelay
import OddPerfect.IndexCoreMenu
import OddPerfect.FermatSpecialSender
import OddPerfect.SquareRowLevels

/-!
# The index core at special exponent 1: a cubic bound and a lower bound for the core

Setting: `N = q^a m^2` odd perfect with special prime `q`, `D` the index core, `C = σ(D)`.
One sender hypothesis: a prime `u` that is 1 modulo `q` has `q` dividing `e_u + 1`, and no
other prime factor of `N` that is 1 modulo `q` has this property. Under it
`N < q^(a + j) σ(q^a) D^3`, where `q^j` is the power of `q` in `e_u + 1`.

At `a = 1` one of two cases holds. If `q` divides `C`, then `N < q (q + 1) D^2`, which is
below `D^3`. If `q` does not divide `C`, the one sender hypothesis holds with `j = 1`,
`(2 q)^(q − 2) < D` and `N < q^2 (q + 1) D^3`. Hence `3 · 10^48 < D` for every odd perfect
number with special exponent 1, from the bound `10^150 < N` of this library. With the
hypothesis `10^1500 ≤ N` the same argument gives `5 · 10^497 < D`; that hypothesis is the
bound that Ochem and Rao (2012) reached, and it is not proved in this library. For a special
prime `q` with `q − 1` a power of two and `a = 1` the second case holds; for `q = 5` with 3
not dividing `D` this gives `N < 150 D^3`.

Branch results: special exponent 1, or the one sender hypothesis, which is an assumption.
The core `D` is not bounded from above and nothing is excluded. Statements about a
hypothetical odd perfect number. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma icos_special_odd {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : Odd q := by
  have ha := SquareRowTable.odd_special_exponent h hq hN hqm
  have hd : q ∣ N := hN ▸ (dvd_pow_self q ha.pos.ne').mul_right (m ^ 2)
  exact h.odd.of_dvd_nat hd

private lemma icos_sigma_even {q a : ℕ} (hq : q.Prime) (hqo : Odd q) (ha : Odd a) :
    2 ∣ σ 1 (q ^ a) := by
  rw [sigma_one_apply_prime_pow hq, Nat.dvd_iff_mod_eq_zero, Finset.sum_nat_mod]
  have hp : ∀ i ∈ Finset.range (a + 1), q ^ i % 2 = 1 := fun i _ => by
    simp [Nat.pow_mod, Nat.odd_iff.mp hqo]
  rw [Finset.sum_congr rfl hp]
  have ham := Nat.odd_iff.mp ha
  simpa using (show (a + 1) % 2 = 0 by omega)

private lemma icos_one_le_factorization {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hd : q ∣ n) : 1 ≤ n.factorization q :=
  (hq.pow_dvd_iff_le_factorization hn).mp (by simpa only [pow_one] using hd)

private lemma icos_factorization_prod_apply (s : Finset ℕ) (f : ℕ → ℕ) (r : ℕ)
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).factorization r = ∑ p ∈ s, (f p).factorization r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ t ∈ s, f t ≠ 0 := fun t ht => hf t (Finset.mem_insert_of_mem ht)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul (hf p (Finset.mem_insert_self p s)) (Finset.prod_ne_zero_iff.mpr hs),
      Finsupp.add_apply, ih hs]

private lemma icos_noncongruent_prod_mul_two_le {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q ≠ 1),
      p ^ N.factorization p) * 2 ≤ σ 1 (q ^ a) * σ 1 (indexCore N q) := by
  let s := (N.primeFactors.erase q).filter (fun p => p % q ≠ 1)
  let f := fun p => p ^ N.factorization p
  let X := σ 1 (q ^ a) * σ 1 (indexCore N q)
  change (∏ p ∈ s, f p) * 2 ≤ X
  have hS0 := (sigma_pos 1 _ (pow_ne_zero a hq.ne_zero)).ne'
  have hC0 := (sigma_pos 1 _ (indexCore_ne_zero N q)).ne'
  have hX0 : X ≠ 0 := mul_ne_zero hS0 hC0
  have hs (p : ℕ) (hp : p ∈ s) : p ∈ N.primeFactors.erase q := (Finset.mem_filter.mp hp).1
  have hpr (p : ℕ) (hp : p ∈ s) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (hs p hp)).2
  have hf (p : ℕ) (hp : p ∈ s) : f p ≠ 0 := pow_ne_zero _ (hpr p hp).ne_zero
  have htwo : 2 ∉ s := fun hp =>
    h.not_two_dvd (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (hs 2 hp)).2)
  have hX2 : 2 ∣ X :=
    (icos_sigma_even hq (icos_special_odd h hq hN hqm)
      (SquareRowTable.odd_special_exponent h hq hN hqm)).mul_right _
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hX0)
  have hprod0 : (∏ p ∈ s, f p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hprod0 two_ne_zero) hX0).mp
  intro r
  rw [Nat.factorization_mul hprod0 two_ne_zero, Finsupp.add_apply,
    icos_factorization_prod_apply s f r hf]
  have hterm (p : ℕ) (hp : p ∈ s) (hpr' : p ≠ r) : (f p).factorization r = 0 := by
    change (p ^ N.factorization p).factorization r = 0
    rw [(hpr p hp).factorization_pow, Finsupp.single_apply, ite_eq_right_iff]
    exact fun he => absurd he hpr'
  have h2f : (2 : ℕ).factorization = Finsupp.single 2 1 := by
    simpa only [pow_one] using
      (show (2 ^ 1 : ℕ).factorization = Finsupp.single 2 1 by
        rw [Nat.prime_two.factorization_pow])
  by_cases hr : r ∈ s
  · rw [Finset.sum_eq_single_of_mem r hr hterm]
    have hr2 : r ≠ 2 := fun he => htwo (he ▸ hr)
    change (r ^ N.factorization r).factorization r + (2 : ℕ).factorization r ≤ X.factorization r
    rw [(hpr r hr).factorization_pow, Finsupp.single_eq_same, h2f, Finsupp.single_apply]
    have hv := factorization_sigma_special_add_sigma_indexCore h hq hN hqm (hpr r hr) hr2
      (Finset.mem_erase.mp (hs r hr)).1 (Finset.mem_filter.mp hr).2
    rw [factorization_indexCore_add_one (Finset.mem_erase.mp (hs r hr)).1, mul_comm,
      Nat.ordProj_mul_ordCompl_eq_self] at hv
    have hXr : X.factorization r = N.factorization r := by
      change (σ 1 (q ^ a) * σ 1 (indexCore N q)).factorization r = N.factorization r
      rw [Nat.factorization_mul hS0 hC0, Finsupp.add_apply]
      omega
    simp [Ne.symm hr2, hXr]
  · rw [Finset.sum_eq_zero (fun p hp => hterm p hp (fun he => hr (he ▸ hp))), zero_add]
    by_cases hr2 : r = 2
    · subst r
      rw [h2f, Finsupp.single_eq_same]
      exact icos_one_le_factorization Nat.prime_two hX0 hX2
    · rw [h2f, Finsupp.single_apply]
      simp [Ne.symm hr2]

private lemma icos_noncongruent_prod_lt {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q ≠ 1),
      p ^ N.factorization p) < σ 1 (q ^ a) * indexCore N q := by
  have h1 := icos_noncongruent_prod_mul_two_le h hq hN hqm
  have h2 := mul_lt_mul_of_pos_left (sigma_indexCore_lt_two_mul h hq hN hqm)
    (sigma_pos 1 _ (pow_ne_zero a hq.ne_zero))
  rw [mul_comm 2 (indexCore N q), ← mul_assoc] at h2
  omega

private lemma icos_partition {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    m ^ 2 = (∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q ≠ 1),
      p ^ N.factorization p) *
      (∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q = 1), p ^ N.factorization p) := by
  have he :
      (∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q = 1), p ^ N.factorization p) *
        (∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q ≠ 1), p ^ N.factorization p) =
        ∏ p ∈ N.primeFactors.erase q, p ^ N.factorization p := by
    apply Finset.prod_filter_mul_prod_filter_not
  exact (sq_eq_ordinary_prod h hq hN hqm).trans (he.symm.trans (mul_comm _ _))

private lemma icos_filtered_core_le (N q : ℕ) :
    (∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q = 1),
      p ^ (indexCore N q).factorization p) ≤ indexCore N q := by
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero (indexCore_ne_zero N q))
  calc
    _ ∣ ∏ p ∈ N.primeFactors.erase q, p ^ (indexCore N q).factorization p := by
      apply Finset.prod_dvd_prod_of_subset
      exact Finset.filter_subset _ _
    _ = ∏ p ∈ N.primeFactors.erase q, p ^ (ordCompl[q] (N.factorization p + 1) - 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [factorization_indexCore (Finset.mem_erase.mp hp).1]
    _ = indexCore N q := rfl

private lemma icos_ne_of_mod_one {p q : ℕ} (hp : p % q = 1) : p ≠ q := by
  rintro rfl
  simp at hp

private lemma icos_core_exp_le {N q p : ℕ} (hpq : p ≠ q) :
    (indexCore N q).factorization p ≤ N.factorization p := by
  rw [factorization_indexCore hpq]
  have hle := Nat.div_le_self (N.factorization p + 1)
    (q ^ (N.factorization p + 1).factorization q)
  change ordCompl[q] (N.factorization p + 1) ≤ N.factorization p + 1 at hle
  omega

private lemma icos_core_exp_eq {N q p : ℕ} (hpq : p ≠ q)
    (hd : ¬ q ∣ N.factorization p + 1) : (indexCore N q).factorization p = N.factorization p := by
  rw [factorization_indexCore hpq, Nat.factorization_eq_zero_of_not_dvd hd, pow_zero, Nat.div_one,
    Nat.add_sub_cancel]

private lemma icos_not_dvd_tail {N q u : ℕ} (hq : q.Prime) (hu : u.Prime) :
    ¬ u ∣ indexCoreTail q u (N.factorization u) := by
  let j := (N.factorization u + 1).factorization q
  let t := ordCompl[q] (N.factorization u + 1)
  let b := u ^ t
  have ht : 0 < t := Nat.ordCompl_pos q (Nat.succ_ne_zero _)
  have hb : (b : ZMod u) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self u ht.ne')
  have hterm (i : ℕ) : (b : ZMod u) ^ (i + 1) = 0 := by rw [pow_succ, hb, mul_zero]
  have hlen : q ^ j = (q ^ j - 1) + 1 := (Nat.sub_add_cancel (pow_pos hq.pos j)).symm
  have hcast : (indexCoreTail q u (N.factorization u) : ZMod u) = 1 := by
    change ((∑ i ∈ Finset.range (q ^ j), b ^ i : ℕ) : ZMod u) = 1
    rw [hlen, Nat.cast_sum, Finset.sum_range_succ']
    simp [Nat.cast_pow, hterm]
  intro hd
  have hm := (ZMod.natCast_eq_natCast_iff' (indexCoreTail q u (N.factorization u)) 1 u).mp
    (by simpa only [Nat.cast_one] using hcast)
  rw [Nat.dvd_iff_mod_eq_zero.mp hd, Nat.mod_eq_of_lt hu.one_lt] at hm
  exact Nat.zero_ne_one hm

private lemma icos_sink {N q u : ℕ} (h : OddPerfect N) (hq : q.Prime) (hq2 : q ≠ 2)
    (hu : u.Prime)
    (huniq : ∀ r, r.Prime → r ∣ N → r % q = 1 → r ≠ u → ¬ q ∣ N.factorization r + 1) :
    ∀ r, r.Prime → r ≠ q → r ∣ indexCoreTail q u (N.factorization u) →
      ¬ q ∣ N.factorization r + 1 := by
  intro r hr hrq hd
  have hr1 := (prime_dvd_geom_sum_prime_pow hq hr
    (show r ∣ ∑ i ∈ Finset.range (q ^ (N.factorization u + 1).factorization q),
      (u ^ ordCompl[q] (N.factorization u + 1)) ^ i from hd)).resolve_left hrq
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hlt : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
    rw [Nat.mod_eq_of_lt hlt] at hr1
    omega
  have ht : indexCoreTail q u (N.factorization u) ∣ 2 * N := by
    have hc := OPNStarter.component_sigma_dvd h.perfect hu rfl
    rw [sigma_prime_pow_eq_mul_indexCoreTail (q := q) hu] at hc
    exact ((dvd_refl (indexCoreTail q u (N.factorization u))).mul_left _).trans hc
  have hrN := (hr.dvd_mul.mp (hd.trans ht)).resolve_left fun hrTwo =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hrTwo)
  exact huniq r hr hrN hr1 (fun he => icos_not_dvd_tail hq hu (he ▸ hd))

private lemma icos_sender_product {N q u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hu : u.Prime) (hu1 : u % q = 1) (hj : q ∣ N.factorization u + 1)
    (huniq : ∀ r, r.Prime → r ∣ N → r % q = 1 → r ≠ u → ¬ q ∣ N.factorization r + 1) :
    (∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q = 1), p ^ N.factorization p) =
      u ^ (N.factorization u - (indexCore N q).factorization u) *
        ∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q = 1),
          p ^ (indexCore N q).factorization p := by
  let s := (N.primeFactors.erase q).filter (fun p => p % q = 1)
  let e := fun p => N.factorization p
  let d := fun p => (indexCore N q).factorization p
  have huq := icos_ne_of_mod_one hu1
  have huN : u ∣ N := by
    by_contra hd
    have he := Nat.factorization_eq_zero_of_not_dvd hd
    rw [he, zero_add] at hj
    exact hq.one_lt.ne' (Nat.dvd_one.mp hj)
  have hus : u ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨huq, Nat.mem_primeFactors.mpr ⟨hu, huN, h.ne_zero⟩⟩, hu1⟩
  have hsplit (f : ℕ → ℕ) : (∏ p ∈ s, f p) = f u * ∏ p ∈ s.erase u, f p := by
    symm
    apply Finset.mul_prod_erase
    exact hus
  have hrest : (∏ p ∈ s.erase u, p ^ e p) = ∏ p ∈ s.erase u, p ^ d p := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hpu, hps⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpP, hp1⟩ := Finset.mem_filter.mp hps
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hpP
    have hd := huniq p (Nat.prime_of_mem_primeFactors hpN) (Nat.dvd_of_mem_primeFactors hpN)
      hp1 hpu
    rw [show d p = e p from icos_core_exp_eq hpq hd]
  have hpow : u ^ e u = u ^ (e u - d u) * u ^ d u := by
    have hle : d u ≤ e u := icos_core_exp_le huq
    calc
      _ = u ^ ((e u - d u) + d u) :=
        congrArg (fun n => u ^ n) (Nat.sub_add_cancel hle).symm
      _ = _ := pow_add _ _ _
  change (∏ p ∈ s, p ^ e p) = u ^ (e u - d u) * ∏ p ∈ s, p ^ d p
  calc
    _ = u ^ e u * ∏ p ∈ s.erase u, p ^ e p := hsplit _
    _ = _ := by rw [hpow, hrest, mul_assoc, ← hsplit (fun p => p ^ d p)]

/-- Under the one sender hypothesis only, the odd perfect number is less than the cube of
the index core times the special divisor sum and the special prime to the combined exponent.
No published source was checked; novelty not verified. -/
theorem lt_special_pow_mul_sigma_mul_indexCore_cube_of_one_sender {N q a m u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hu : u.Prime)
    (hu1 : u % q = 1) (hj : q ∣ N.factorization u + 1)
    (huniq : ∀ r, r.Prime → r ∣ N → r % q = 1 → r ≠ u → ¬ q ∣ N.factorization r + 1) :
    N < q ^ (a + (N.factorization u + 1).factorization q) * σ 1 (q ^ a) *
      indexCore N q ^ 3 := by
  let A := ∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q ≠ 1), p ^ N.factorization p
  let B := ∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q = 1), p ^ N.factorization p
  let D := indexCore N q
  let j := (N.factorization u + 1).factorization q
  have hq2 : q ≠ 2 := fun he =>
    (icos_special_odd h hq hN hqm).not_two_dvd_nat (he.symm ▸ dvd_refl 2)
  have hA : A < σ 1 (q ^ a) * D := icos_noncongruent_prod_lt h hq hN hqm
  have hB : B ≤ q ^ j * D * D := by
    change (∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q = 1),
      p ^ N.factorization p) ≤ q ^ j * D * D
    rw [icos_sender_product h hq hu hu1 hj huniq]
    exact Nat.mul_le_mul
      (prime_pow_sub_lt_special_pow_mul_indexCore h hq hq2 hu hu1 hj
        (icos_sink h hq hq2 hu huniq)).le (icos_filtered_core_le N q)
  have hD : 0 < D := Nat.pos_of_ne_zero (indexCore_ne_zero N q)
  have hAB : A * B < (σ 1 (q ^ a) * D) * (q ^ j * D * D) :=
    (Nat.mul_le_mul_left A hB).trans_lt
      (mul_lt_mul_of_pos_right hA (mul_pos (mul_pos (pow_pos hq.pos _) hD) hD))
  calc
    N = q ^ a * (A * B) := hN.trans (congrArg (fun x => q ^ a * x) (icos_partition h hq hN hqm))
    _ < q ^ a * ((σ 1 (q ^ a) * D) * (q ^ j * D * D)) :=
      mul_lt_mul_of_pos_left hAB (pow_pos hq.pos _)
    _ = q ^ (a + j) * σ 1 (q ^ a) * D ^ 3 := by rw [pow_add]; ring

private lemma icos_sigma_one {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 1) = q + 1 := by
  rw [sigma_one_apply_prime_pow hq]
  calc
    (∑ i ∈ Finset.range (1 + 1), q ^ i) = 1 + q := by norm_num [Finset.sum_range_succ]
    _ = _ := Nat.add_comm _ _

private lemma icos_mem_active {N q p : ℕ} (hq : q.Prime)
    (hp : p ∈ N.primeFactors.erase q) (hp1 : p % q = 1) : p ∈ activePrimes N q := by
  rw [activePrimes]
  apply Finset.mem_filter.mpr
  refine ⟨hp, ?_⟩
  rw [Nat.pow_mod, hp1, one_pow]
  exact Nat.mod_eq_of_lt hq.one_lt

private lemma icos_index_le_active_sum {N q p : ℕ} (hp : p ∈ activePrimes N q) :
    (N.factorization p + 1).factorization q ≤
      ∑ r ∈ activePrimes N q, (N.factorization r + 1).factorization q :=
  Finset.single_le_sum (fun r _ => Nat.zero_le ((N.factorization r + 1).factorization q)) hp

/-- At special exponent one only, when the special prime divides the core divisor sum, the
odd perfect number is below the core squared times the special prime and its successor.
No published source was checked; novelty not verified. -/
theorem lt_special_mul_succ_mul_indexCore_sq_of_dvd_sigma {N q m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ 1 * m ^ 2) (hqm : ¬ q ∣ m)
    (hc : q ∣ σ 1 (indexCore N q)) :
    N < q * (q + 1) * indexCore N q ^ 2 := by
  let A := ∏ p ∈ (N.primeFactors.erase q).filter (fun p => p % q ≠ 1), p ^ N.factorization p
  let s := (N.primeFactors.erase q).filter (fun p => p % q = 1)
  let B := ∏ p ∈ s, p ^ N.factorization p
  let D := indexCore N q
  have hA : A < (q + 1) * D := by
    have ha := icos_noncongruent_prod_lt h hq hN hqm
    rw [icos_sigma_one hq] at ha
    exact ha
  have he : 1 = (σ 1 (indexCore N q)).factorization q +
      ∑ p ∈ activePrimes N q, (N.factorization p + 1).factorization q :=
    special_exponent_eq_add_sum h hq hN hqm
  have hcv := icos_one_le_factorization hq (sigma_pos 1 _ (indexCore_ne_zero N q)).ne' hc
  have hzero : (∑ p ∈ activePrimes N q, (N.factorization p + 1).factorization q) = 0 := by
    have hle := Nat.add_le_add_right hcv
      (∑ p ∈ activePrimes N q, (N.factorization p + 1).factorization q)
    rw [← he] at hle
    omega
  have hB : B ≤ D := by
    calc
      B = ∏ p ∈ s, p ^ D.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        obtain ⟨hpP, hp1⟩ := Finset.mem_filter.mp hp
        have hpq := (Finset.mem_erase.mp hpP).1
        have hv : (N.factorization p + 1).factorization q ≤
            ∑ r ∈ activePrimes N q, (N.factorization r + 1).factorization q :=
          icos_index_le_active_sum (icos_mem_active hq hpP hp1)
        rw [hzero] at hv
        have hn : ¬ q ∣ N.factorization p + 1 := by
          intro hd
          have hpos : 1 ≤ (N.factorization p + 1).factorization q :=
            icos_one_le_factorization hq (Nat.succ_ne_zero _) hd
          exact (by decide : ¬ (1 : ℕ) ≤ 0) (hpos.trans hv)
        rw [icos_core_exp_eq hpq hn]
      _ ≤ D := icos_filtered_core_le N q
  have hAB : A * B < ((q + 1) * D) * D :=
    (Nat.mul_le_mul_left A hB).trans_lt
      (mul_lt_mul_of_pos_right hA (Nat.pos_of_ne_zero (indexCore_ne_zero N q)))
  calc
    N = q ^ 1 * (A * B) := hN.trans (congrArg (fun x => q ^ 1 * x) (icos_partition h hq hN hqm))
    _ < q ^ 1 * (((q + 1) * D) * D) := mul_lt_mul_of_pos_left hAB (pow_pos hq.pos _)
    _ = q * (q + 1) * D ^ 2 := by rw [pow_one]; ring

private lemma icos_mod_one_of_active {N q p : ℕ} (hq : q.Prime)
    (hc : ¬ q ∣ σ 1 (indexCore N q)) (hp : p ∈ activePrimes N q) : p % q = 1 := by
  let t := ordCompl[q] (N.factorization p + 1)
  have ht : 0 < t := Nat.ordCompl_pos q (Nat.succ_ne_zero _)
  have hp' : p ∈ N.primeFactors.erase q ∧ p ^ t % q = 1 := Finset.mem_filter.mp hp
  obtain ⟨hpP, hpow⟩ := hp'
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hpP).2
  by_contra hmod
  have hpred : ¬ q ∣ p - 1 := by
    intro hd
    have he := Nat.add_mod (p - 1) 1 q
    rw [Nat.sub_add_cancel hpp.one_lt.le, Nat.dvd_iff_mod_eq_zero.mp hd, zero_add,
      Nat.mod_mod] at he
    exact hmod (he.trans (Nat.mod_eq_of_lt hq.one_lt))
  have hd : q ∣ p ^ t - 1 := by
    have he := Nat.mod_add_div (p ^ t) q
    rw [hpow] at he
    exact ⟨p ^ t / q, by omega⟩
  have hgeom : σ 1 (p ^ (t - 1)) * (p - 1) = p ^ t - 1 := by
    rw [sigma_one_apply_prime_pow hpp, Nat.sub_add_cancel ht]
    have hp1 := hpp.one_le
    have ht1 := Nat.one_le_pow t p hpp.pos
    zify [hp1, ht1]
    exact geom_sum_mul (p : ℤ) t
  rw [← hgeom] at hd
  have hrow : σ 1 (p ^ (t - 1)) ∣ σ 1 (indexCore N q) := by
    rw [sigma_indexCore_rows]
    apply Finset.dvd_prod_of_mem
    exact hpP
  exact hc (((hq.dvd_mul.mp hd).resolve_right hpred).trans hrow)

/-- At special exponent one only, if the special prime does not divide the core divisor sum,
the core exceeds the stated power and its scaled cube exceeds the odd perfect number.
No published source was checked; novelty not verified. -/
theorem two_mul_special_pow_lt_indexCore_of_not_dvd_sigma {N q m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ 1 * m ^ 2) (hqm : ¬ q ∣ m)
    (hc : ¬ q ∣ σ 1 (indexCore N q)) :
    (2 * q) ^ (q - 2) < indexCore N q ∧ N < q ^ 2 * (q + 1) * indexCore N q ^ 3 := by
  let j := fun p => (N.factorization p + 1).factorization q
  have he : 1 = ∑ p ∈ activePrimes N q, j p := by
    simpa only [Nat.factorization_eq_zero_of_not_dvd hc, zero_add] using
      special_exponent_eq_add_sum h hq hN hqm
  have hex : ∃ u ∈ activePrimes N q, j u ≠ 0 := by
    by_contra hn
    have hz : (∑ p ∈ activePrimes N q, j p) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      by_contra hne
      exact hn ⟨p, hp, hne⟩
    omega
  obtain ⟨u, huA, huj⟩ := hex
  have huP := (Finset.mem_filter.mp huA).1
  have hu := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp huP).2
  have hu1 := icos_mod_one_of_active hq hc huA
  have hju : j u = 1 := by
    have hv : j u ≤ ∑ p ∈ activePrimes N q, j p := icos_index_le_active_sum huA
    omega
  have hj : q ∣ N.factorization u + 1 := by
    have hd := (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (N.factorization u))).mpr
      (show 1 ≤ j u by omega)
    simpa only [pow_one] using hd
  have huniq (r : ℕ) (hr : r.Prime) (hrN : r ∣ N) (hr1 : r % q = 1) (hru : r ≠ u) :
      ¬ q ∣ N.factorization r + 1 := by
    intro hd
    have hrA := icos_mem_active hq
      (Finset.mem_erase.mpr ⟨icos_ne_of_mod_one hr1, Nat.mem_primeFactors.mpr
        ⟨hr, hrN, h.ne_zero⟩⟩) hr1
    have hsub : ({u, r} : Finset ℕ) ⊆ activePrimes N q := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact huA
      · exact hrA
    have hp : (∑ p ∈ ({u, r} : Finset ℕ), j p) ≤ ∑ p ∈ activePrimes N q, j p :=
      Finset.sum_le_sum_of_subset hsub
    have hne : u ∉ ({r} : Finset ℕ) := fun hm => hru (Finset.mem_singleton.mp hm).symm
    rw [Finset.sum_insert hne, Finset.sum_singleton] at hp
    have hpos : 1 ≤ j r := icos_one_le_factorization hq (Nat.succ_ne_zero _) hd
    omega
  have hq2 : q ≠ 2 := fun heq =>
    (icos_special_odd h hq hN hqm).not_two_dvd_nat (heq.symm ▸ dvd_refl 2)
  refine ⟨two_mul_special_pow_lt_indexCore_of_sink h hq hq2 hu hu1 hj
    (icos_sink h hq hq2 hu huniq), ?_⟩
  have hb := lt_special_pow_mul_sigma_mul_indexCore_cube_of_one_sender h hq hN hqm hu hu1 hj huniq
  change N < q ^ (1 + j u) * σ 1 (q ^ 1) * indexCore N q ^ 3 at hb
  rw [hju, icos_sigma_one hq] at hb
  exact hb

/-- At special exponent one, either the core cubed exceeds the odd perfect number or the
core and its scaled cube satisfy the one sender bounds.
No published source was checked; novelty not verified. -/
theorem lt_indexCore_cube_or_of_special_exponent_one {N q m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ 1 * m ^ 2) (hqm : ¬ q ∣ m) :
    N < indexCore N q ^ 3 ∨
      ((2 * q) ^ (q - 2) < indexCore N q ∧ N < q ^ 2 * (q + 1) * indexCore N q ^ 3) := by
  by_cases hc : q ∣ σ 1 (indexCore N q)
  · left
    calc
      N < q * (q + 1) * indexCore N q ^ 2 :=
        lt_special_mul_succ_mul_indexCore_sq_of_dvd_sigma h hq hN hqm hc
      _ < indexCore N q * indexCore N q ^ 2 :=
        mul_lt_mul_of_pos_right (special_mul_succ_lt_indexCore_of_dvd_sigma h hq hN hqm hc)
          (pow_pos (Nat.pos_of_ne_zero (indexCore_ne_zero N q)) _)
      _ = indexCore N q ^ 3 := by ring
  · exact Or.inr (two_mul_special_pow_lt_indexCore_of_not_dvd_sigma h hq hN hqm hc)

/-- At special exponent one, a cutoff controlling both the scaled cube and the power bound
gives a strict lower bound on the index core.
No published source was checked; novelty not verified. -/
theorem lt_indexCore_of_special_exponent_one_of_le {N q m T Q : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ 1 * m ^ 2) (hqm : ¬ q ∣ m) (hQ : 1 ≤ Q)
    (h1 : Q ^ 2 * (Q + 1) * T ^ 3 ≤ N) (h2 : T ≤ (2 * (Q + 1)) ^ (Q - 1)) :
    T < indexCore N q := by
  by_contra hn
  have hDT := le_of_not_gt hn
  have hD3 := Nat.pow_le_pow_left hDT 3
  rcases lt_indexCore_cube_or_of_special_exponent_one h hq hN hqm with hcube | ⟨hpow, hcube⟩
  · have hcoef : 1 ≤ Q ^ 2 * (Q + 1) := mul_pos (pow_pos (by omega) _) (Nat.succ_pos Q)
    have hT3 : T ^ 3 ≤ Q ^ 2 * (Q + 1) * T ^ 3 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (T ^ 3) hcoef
    exact (not_lt_of_ge (hD3.trans (hT3.trans h1))) hcube
  · by_cases hqQ : q ≤ Q
    · have hle : q ^ 2 * (q + 1) * indexCore N q ^ 3 ≤ Q ^ 2 * (Q + 1) * T ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hqQ 2) (by omega)) hD3
      exact (not_lt_of_ge (hle.trans h1)) hcube
    · have hle : (2 * (Q + 1)) ^ (Q - 1) ≤ (2 * q) ^ (q - 2) :=
        (Nat.pow_le_pow_left (by omega : 2 * (Q + 1) ≤ 2 * q) (Q - 1)).trans
          (pow_le_pow_right₀ (by have := hq.two_le; omega) (by omega))
      exact (not_lt_of_ge hDT) ((h2.trans hle).trans_lt hpow)

/-- At special exponent one the index core exceeds three times ten to the forty eighth power.
No published source was checked; novelty not verified. -/
theorem three_mul_ten_pow_lt_indexCore_of_special_exponent_one {N q m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ 1 * m ^ 2) (hqm : ¬ q ∣ m) :
    3 * 10 ^ 48 < indexCore N q := by
  apply lt_indexCore_of_special_exponent_one_of_le h hq hN hqm (Q := 32) (by decide)
  · exact (show 32 ^ 2 * (32 + 1) * (3 * 10 ^ 48) ^ 3 ≤ 10 ^ 150 by norm_num).trans
      (OddPerfect.LowerBoundTwo.lower_bound h).le
  · norm_num

private lemma icos_large_cube :
    (199 : ℕ) ^ 2 * (199 + 1) * (5 * 10 ^ 497) ^ 3 ≤ 10 ^ 1500 := by decide +kernel

private lemma icos_large_power :
    (5 : ℕ) * 10 ^ 497 ≤ (2 * (199 + 1)) ^ (199 - 1) := by decide +kernel

/-- At special exponent one the index core exceeds five times ten to the power 497 under
the hypothesis `10 ^ 1500 ≤ N`. This is the bound that Ochem and Rao (2012) reached, and this
library does not prove it.
No published source was checked; novelty not verified. -/
theorem five_mul_ten_pow_lt_indexCore_of_special_exponent_one_of_le {N q m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ 1 * m ^ 2) (hqm : ¬ q ∣ m)
    (hB : 10 ^ 1500 ≤ N) :
    5 * 10 ^ 497 < indexCore N q := by
  exact lt_indexCore_of_special_exponent_one_of_le h hq hN hqm (Q := 199) (by decide)
    (icos_large_cube.trans hB) icos_large_power

/-- At special exponent one with the special prime one more than a power of two, the core
exceeds the stated power and its scaled cube exceeds the odd perfect number.
No published source was checked; novelty not verified. -/
theorem two_mul_special_pow_lt_indexCore_of_pred_two_pow {N q m k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ 1 * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k) :
    (2 * q) ^ (q - 2) < indexCore N q ∧ N < q ^ 2 * (q + 1) * indexCore N q ^ 3 :=
  two_mul_special_pow_lt_indexCore_of_not_dvd_sigma h hq hN hqm
    (not_dvd_sigma_indexCore_of_pred_two_pow h hq hN hqm hk)

/-- When the special prime is five and three does not divide the core, the odd perfect number
is below 150 times the cube of the core.
No published source was checked; novelty not verified. -/
theorem lt_mul_indexCore_cube_of_not_three_dvd_indexCore {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ a * m ^ 2) (hm : ¬ 5 ∣ m) (hD : ¬ 3 ∣ indexCore N 5) :
    N < 150 * indexCore N 5 ^ 3 := by
  have ha := (special_exponent_eq_one_of_not_three_dvd_indexCore h hN hm hD).1
  subst a
  have hb := (two_mul_special_pow_lt_indexCore_of_pred_two_pow h Nat.prime_five hN hm
    (k := 2) (by decide)).2
  have hcoef : (5 : ℕ) ^ 2 * (5 + 1) = 150 := by decide
  rwa [hcoef] at hb

end OddPerfect

#print axioms OddPerfect.lt_special_pow_mul_sigma_mul_indexCore_cube_of_one_sender
#print axioms OddPerfect.lt_special_mul_succ_mul_indexCore_sq_of_dvd_sigma
#print axioms OddPerfect.two_mul_special_pow_lt_indexCore_of_not_dvd_sigma
#print axioms OddPerfect.lt_indexCore_cube_or_of_special_exponent_one
#print axioms OddPerfect.lt_indexCore_of_special_exponent_one_of_le
#print axioms OddPerfect.three_mul_ten_pow_lt_indexCore_of_special_exponent_one
#print axioms OddPerfect.five_mul_ten_pow_lt_indexCore_of_special_exponent_one_of_le
#print axioms OddPerfect.two_mul_special_pow_lt_indexCore_of_pred_two_pow
#print axioms OddPerfect.lt_mul_indexCore_cube_of_not_three_dvd_indexCore
