import OddPerfect.EulerIndexSquarefreeModThree
import OddPerfect.SpecialHalfSquarePureRows

/-!
# The parts prime to the special prime of the rows

Let N = q^a m^2 be an odd perfect number in Euler's form, q the special prime, q ∤ m. The row
of a prime p of m is σ(p^e), e the exponent of p in N; its cofactor is the part of the row
prime to q. This module states for general use what earlier modules proved inside their
proofs.

* The cofactors of the primes of m multiply to the Euler index J = σ(m^2)/q^a.
* With σ(q^a)/2 = b^2 u: an odd prime r has valuation 2 v_r(b) + v_r(u) in σ(q^a). An odd prime
  r with r ∤ a + 1 and r^k ∣ σ(q^a) has r^k ∣ q^(r-1) - 1; so a common prime r of b and u
  outside (a + 1)/2 has r^3 ∣ q^(r-1) - 1.
* If J is squarefree (and u is squarefree): J = u, the cofactors are pairwise coprime, a prime
  r ≠ q has exponent 2 v_r(u) + 2 v_r(b) in N, and a prime of u outside b has row r^2 + r + 1.
* If σ(p^e) = q^w with e > 0, then p divides q^w - 1 exactly once, and p ∤ w for odd p. For a
  squarefree J and a common prime p of b and u whose row is a power of q, the valuation of p in
  (a + 1)/2 is e - 1 if q ≡ 1 mod p and e - 2 otherwise.

These are necessary conditions and bookkeeping; nothing is excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eico_primeFactors_pow (x : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (x ^ k).primeFactors = x.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, hn⟩
    exact ⟨hp, hp.dvd_of_dvd_pow hd, fun hz => hn (by rw [hz, zero_pow hk])⟩
  · rintro ⟨hp, hd, hn⟩
    exact ⟨hp, hd.trans (dvd_pow_self x hk), pow_ne_zero k hn⟩

private lemma eico_prod_dvd {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma eico_factor_dvd {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    eico_prod_dvd (Finset.singleton_subset_iff.mpr hp) f

private lemma eico_dvd_prod_iff {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
    q ∣ (∏ p ∈ S, f p) ↔ ∃ p ∈ S, q ∣ f p := by
  constructor
  · induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact fun hd => False.elim (hq.ne_one (Nat.dvd_one.mp hd))
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp, hq.dvd_mul]
      rintro (hd | hd)
      · exact ⟨p, Finset.mem_insert_self _ _, hd⟩
      · obtain ⟨r, hr, hdr⟩ := ih hd
        exact ⟨r, Finset.mem_insert_of_mem hr, hdr⟩
  · rintro ⟨p, hp, hd⟩
    exact hd.trans (eico_factor_dvd f hp)

private lemma eico_sigma_prime_pow_product (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, σ 1 (p ^ e p)) = σ 1 (∏ p ∈ S, p ^ e p) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, isMultiplicative_sigma.map_one]
  | @insert p S hp ih =>
    have hpp := hS p (Finset.mem_insert_self _ _)
    have hpr : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hc : Nat.Coprime p (∏ r ∈ S, r ^ e r) := by
      apply hpp.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨r, hr, hdr⟩ := (eico_dvd_prod_iff hpp S (fun r => r ^ e r)).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq hpp (hpr r hr)).mp (hpp.dvd_of_dvd_pow hdr)
      exact hp (he.symm ▸ hr)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, ih hpr]
    exact (isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (e p))).symm

private lemma eico_sigma_product {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p)) = σ 1 n := by
  have hprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  exact (eico_sigma_prime_pow_product _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)).trans
    (congrArg (fun x => σ 1 x) hprod)

private lemma eico_coprime_of_mul_dvd {x y u : ℕ} (hu : Squarefree u) (hd : x * y ∣ u) :
    Nat.Coprime x y := by
  by_contra hc
  have hg : Nat.gcd x y ≠ 1 := hc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpx := hpg.trans (Nat.gcd_dvd_left x y)
  have hpy := hpg.trans (Nat.gcd_dvd_right x y)
  have hu' : IsUnit p := hu p ((mul_dvd_mul hpx hpy).trans hd)
  exact hp.ne_one (Nat.dvd_one.mp hu'.dvd)

private lemma eico_prod_pow (S : Finset ℕ) (q : ℕ) (v : ℕ → ℕ) :
    (∏ p ∈ S, q ^ v p) = q ^ (∑ p ∈ S, v p) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
  | @insert p S hp ih => rw [Finset.prod_insert hp, Finset.sum_insert hp, ih, pow_add]

private lemma eico_ordCompl_product {q a u : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (S : Finset ℕ) (f : ℕ → ℕ) (hf0 : ∀ p ∈ S, f p ≠ 0)
    (hf : (∏ p ∈ S, f p) = q ^ a * u) :
    (∏ p ∈ S, ordCompl[q] (f p)) = u := by
  let C := ∏ p ∈ S, ordCompl[q] (f p)
  let W := ∑ p ∈ S, (f p).factorization q
  have he : q ^ W * C = q ^ a * u := by
    change q ^ (∑ p ∈ S, (f p).factorization q) * (∏ p ∈ S, ordCompl[q] (f p)) = _
    rw [← eico_prod_pow, ← Finset.prod_mul_distrib, ← hf]
    refine Finset.prod_congr rfl fun p _ => ?_
    change ordProj[q] (f p) * ordCompl[q] (f p) = f p
    rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hCq : Nat.Coprime C q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨p, hp, hpd⟩ := (eico_dvd_prod_iff hq S (fun r => ordCompl[q] (f r))).mp hd
    exact (hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq (hf0 p hp))) hpd
  have huq := (hq.coprime_iff_not_dvd.mpr hqu).symm
  apply Nat.dvd_antisymm
  · exact (hCq.pow_right a).dvd_of_dvd_mul_left (he ▸ dvd_mul_left C (q ^ W))
  · exact (huq.pow_right W).dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left u (q ^ a))

private lemma eico_sigma_ne_zero {p : ℕ} (hp : p.Prime) (a : ℕ) : σ 1 (p ^ a) ≠ 0 :=
  (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'

private lemma eico_half_identity {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    σ 1 (q ^ a) = 2 * (b ^ 2 * u) ∧ (b ^ 2 * u) * eulerIndex q a m = m ^ 2 := by
  have hprod := sigma_special_mul_eulerIndex h hq hN hqm
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [hprod, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have he : σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by omega
  rw [hT] at he
  refine ⟨he, ?_⟩
  rw [he, mul_assoc] at hprod
  exact Nat.eq_of_mul_eq_mul_left two_pos hprod

private lemma eico_dvd_m_of_dvd_u {N q a m b u r : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hr : r.Prime) (hru : r ∣ u) : r ∣ m := by
  have hd : r ∣ m ^ 2 := by
    rw [← (eico_half_identity h hq hN hqm hT).2]
    exact (hru.mul_left (b ^ 2)).mul_right _
  exact hr.dvd_of_dvd_pow hd

private lemma eico_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma eico_half_succ {a : ℕ} (ha : Odd a) : a + 1 = 2 * ((a + 1) / 2) := by
  have := Nat.odd_iff.mp ha
  omega

private lemma eico_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 :=
  fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

private lemma eico_not_dvd_pred {p : ℕ} (hp : p.Prime) : ¬ p ∣ p - 1 := by
  intro hd
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hlt : p - 1 < p := Nat.sub_lt hp.pos Nat.zero_lt_one
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hd)

private lemma eico_padic_eq_factorization {p x : ℕ} (hp : p.Prime) :
    padicValNat p x = x.factorization p := by
  rw [Nat.factorization_def _ hp, Nat.padicValNat_def]

private lemma eico_padic_mul {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValNat p (x * y) = padicValNat p x + padicValNat p y := by
  simp only [eico_padic_eq_factorization hp, Nat.factorization_mul hx hy, Finsupp.add_apply]

private lemma eico_padic_zero {p x : ℕ} (hd : ¬ p ∣ x) : padicValNat p x = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hd

private lemma eico_val_dvd_iff {p k x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    p ^ k ∣ x ↔ k ≤ padicValNat p x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_dvd_iff_le hx

private lemma eico_padic_div {p x d : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hd : d ∣ x)
    (hpd : ¬ p ∣ d) : padicValNat p (x / d) = padicValNat p x := by
  have he := Nat.mul_div_cancel' hd
  have hd0 : d ≠ 0 := fun hz => hpd (hz.symm ▸ dvd_zero p)
  have hquot0 : x / d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hx he.symm
  calc
    padicValNat p (x / d) = padicValNat p (d * (x / d)) := by
      rw [eico_padic_mul hp hd0 hquot0, eico_padic_zero hpd, zero_add]
    _ = padicValNat p x := congrArg (padicValNat p) he

private lemma eico_pow_sub_one_dvd {x d n : ℕ} (hd : d ∣ n) : x ^ d - 1 ∣ x ^ n - 1 := by
  obtain ⟨k, hk⟩ := hd
  rw [hk, pow_mul]
  exact Nat.sub_one_dvd_pow_sub_one _ _

private lemma eico_dvd_sub_one_iff {p x : ℕ} (hx : 1 ≤ x) :
    p ∣ x - 1 ↔ (x : ZMod p) = 1 := by
  rw [← Nat.modEq_iff_dvd' hx, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]

private lemma eico_factorization_pos {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : n ≠ 0) :
    0 < n.factorization p := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
  exact Nat.pos_of_ne_zero hm

private lemma eico_squarefree_factorization {p n : ℕ} (hp : p.Prime) (hd : p ∣ n)
    (hn : n ≠ 0) (hs : Squarefree n) : n.factorization p = 1 := by
  have := eico_factorization_pos hp hd hn
  have := hs.natFactorization_le_one p
  omega

private lemma eico_geom_three (y : ℕ) :
    (∑ i ∈ Finset.range 3, y ^ i) = y ^ 2 + y + 1 := by
  rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
    Finset.sum_range_zero]
  ring

private lemma eico_sigma_succ_mul {p : ℕ} (hp : p.Prime) (j : ℕ) :
    σ 1 (p ^ (j + 1)) = 1 + p * σ 1 (p ^ j) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
    Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

private lemma eico_pow_pred_eq {p e q w : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hrow : σ 1 (p ^ e) = q ^ w) : q ^ w - 1 = p * σ 1 (p ^ (e - 1)) := by
  cases e with
  | zero => exact (he rfl).elim
  | succ j =>
    have hs := eico_sigma_succ_mul hp j
    rw [← hrow]
    change σ 1 (p ^ (j + 1)) - 1 = p * σ 1 (p ^ j)
    omega

private lemma eico_pow_pred_pos {p e q w : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hrow : σ 1 (p ^ e) = q ^ w) : 0 < q ^ w - 1 := by
  rw [eico_pow_pred_eq hp he hrow]
  exact Nat.mul_pos hp.pos (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))

/-- For a prime `q` and `x ≠ 0`: the part of `x` prime to `q` is `1` exactly when `x` is a
power of `q`.
No published source was checked; novelty not verified. -/
theorem ordCompl_eq_one_iff_exists_eq_pow {q x : ℕ} (hq : q.Prime) (hx : x ≠ 0) :
    ordCompl[q] x = 1 ↔ ∃ w, x = q ^ w := by
  constructor
  · intro hc
    have hs : ordProj[q] x * ordCompl[q] x = x := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]
    rw [hc, mul_one] at hs
    exact ⟨x.factorization q, hs.symm⟩
  · rintro ⟨w, rfl⟩
    have hs : ordProj[q] (q ^ w) * ordCompl[q] (q ^ w) = q ^ w := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]
    have hproj : ordProj[q] (q ^ w) = q ^ w := by
      rw [hq.factorization_pow, Finsupp.single_eq_same]
    have hmul : q ^ w * ordCompl[q] (q ^ w) = q ^ w :=
      (congrArg (fun t => t * ordCompl[q] (q ^ w)) hproj.symm).trans hs
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx) (hmul.trans (mul_one _).symm)

/-- The parts prime to `q` of the rows of the primes of `m` multiply to the Euler index.
No published source was checked; novelty not verified. -/
theorem prod_ordCompl_sigma_eq_eulerIndex {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    ∏ p ∈ m.primeFactors, ordCompl[q] (σ 1 (p ^ N.factorization p)) = eulerIndex q a m := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hqJ : ¬ q ∣ eulerIndex q a m :=
    fun hd => hqm (hq.dvd_of_dvd_pow (hd.trans (eulerIndex_dvd_sq h hq hN hqm)))
  refine eico_ordCompl_product (a := a) hq hqJ m.primeFactors
    (fun p => σ 1 (p ^ N.factorization p)) ?_ ?_
  · intro p hp
    exact eico_sigma_ne_zero (Nat.prime_of_mem_primeFactors hp) _
  · rw [← sigma_sq_eq_mul_eulerIndex h hq hN hqm,
      ← eico_sigma_product (pow_ne_zero 2 hm), eico_primeFactors_pow m two_ne_zero]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpq : p ≠ q := fun he => hqm (he ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [hfac p hpq]

/-- The part prime to `q` of the row of a prime of `m` divides the Euler index.
No published source was checked; novelty not verified. -/
theorem ordCompl_sigma_dvd_eulerIndex {N q a m p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hp : p.Prime) (hpm : p ∣ m) :
    ordCompl[q] (σ 1 (p ^ N.factorization p)) ∣ eulerIndex q a m := by
  have hm : m ≠ 0 := fun hz => hqm (hz.symm ▸ dvd_zero q)
  rw [← prod_ordCompl_sigma_eq_eulerIndex h hq hN hqm]
  exact eico_factor_dvd (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)))
    (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩)

/-- With `σ(q ^ a) / 2 = b ^ 2 * u`, an odd prime `r` has valuation `2 v_r(b) + v_r(u)` in
`σ(q ^ a)`.
No published source was checked; novelty not verified. -/
theorem padicValNat_sigma_special_eq_two_mul_add {N q a m b u r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hr : r.Prime) (hr2 : r ≠ 2) :
    padicValNat r (σ 1 (q ^ a)) = 2 * padicValNat r b + padicValNat r u := by
  have hs := (eico_half_identity h hq hN hqm hT).1
  have hbu : b ^ 2 * u ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hs
    exact eico_sigma_ne_zero hq a hs
  obtain ⟨hb2, hu0⟩ := mul_ne_zero_iff.mp hbu
  have hb0 : b ≠ 0 := by
    intro hz
    exact hb2 (by rw [hz, zero_pow two_ne_zero])
  rw [hs, eico_padic_mul hr (by decide : (2 : ℕ) ≠ 0) hbu,
    eico_padic_zero (eico_not_dvd_two hr hr2), zero_add, eico_padic_mul hr hb2 hu0,
    pow_two b, eico_padic_mul hr hb0 hb0, two_mul]

/-- An odd prime `r` with `r ∤ a + 1` and `r ^ k ∣ σ(q ^ a)` has `r ^ k ∣ q ^ (r - 1) - 1`.
No published source was checked; novelty not verified. -/
theorem pow_dvd_fermat_of_pow_dvd_sigma_of_not_dvd_succ {q a r k : ℕ} (hq : q.Prime)
    (hr : r.Prime) (hr2 : r ≠ 2) (hra : ¬ r ∣ a + 1) (hd : r ^ k ∣ σ 1 (q ^ a)) :
    r ^ k ∣ q ^ (r - 1) - 1 := by
  by_cases hk : k = 0
  · simp [hk]
  have hrs : r ∣ σ 1 (q ^ a) := (dvd_pow_self r hk).trans hd
  obtain ⟨hrq, hcases⟩ := prime_dvd_sigma_prime_pow hq hr hrs
  rcases hcases with ⟨-, hc⟩ | ⟨hord, hda, hdr⟩
  · exact (hra hc).elim
  · have hrc : ¬ r ∣ (a + 1) / orderOf (q : ZMod r) :=
      fun hdiv => hra (hdiv.trans (Nat.div_dvd_of_dvd hda))
    have hval := padicValNat_sigma_prime_pow_of_orderOf_dvd hq hr hr2 hrq.symm hord hda
    rw [eico_padic_zero hrc, add_zero] at hval
    have hqd : q ^ orderOf (q : ZMod r) - 1 ≠ 0 := by
      have := Nat.one_lt_pow (show orderOf (q : ZMod r) ≠ 0 by omega) hq.one_lt
      omega
    have hkval := (eico_val_dvd_iff hr (eico_sigma_ne_zero hq a)).mp hd
    rw [hval] at hkval
    exact ((eico_val_dvd_iff hr hqd).mpr hkval).trans (eico_pow_sub_one_dvd hdr)

/-- A common prime `r` of `b` and `u` that does not divide `(a + 1) / 2` has
`r ^ 3 ∣ q ^ (r - 1) - 1`. No hypothesis on the Euler index.
No published source was checked; novelty not verified. -/
theorem cube_dvd_fermat_of_dvd_of_dvd_of_not_dvd_half_succ {N q a m b u r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hr : r.Prime) (hrb : r ∣ b) (hru : r ∣ u)
    (hrn : ¬ r ∣ (a + 1) / 2) :
    r ^ 3 ∣ q ^ (r - 1) - 1 := by
  have hrm := eico_dvd_m_of_dvd_u h hq hN hqm hT hr hru
  have hr2 : r ≠ 2 := fun he => (eico_odd_m h hN).not_two_dvd_nat (he ▸ hrm)
  have ha : Odd a := (EqSupport.euler_frame h hq hN hqm).2.2.1
  have hra : ¬ r ∣ a + 1 := by
    rw [eico_half_succ ha]
    intro hd
    exact hrn ((hr.dvd_mul.mp hd).resolve_left (eico_not_dvd_two hr hr2))
  apply pow_dvd_fermat_of_pow_dvd_sigma_of_not_dvd_succ hq hr hr2 hra
  rw [(eico_half_identity h hq hN hqm hT).1]
  have hd : r ^ 3 ∣ b ^ 2 * u := by
    rw [pow_succ r 2]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hrb 2) hru
  exact hd.mul_left 2

/-- If the Euler index is squarefree and `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, the
Euler index is `u`.
No published source was checked; novelty not verified. -/
theorem eulerIndex_eq_of_squarefree_eulerIndex {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) :
    eulerIndex q a m = u := by
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have he := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hub : u * b ≠ 0 := he ▸ hm
  have hk : m / (u * b) = 1 := by
    rw [he, Nat.div_self (Nat.pos_of_ne_zero hub)]
  have hindex := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).2
  simpa only [hk, one_pow, mul_one] using hindex

/-- If the Euler index is squarefree, the parts prime to `q` of the rows of two distinct primes
of `m` are coprime.
No published source was checked; novelty not verified. -/
theorem coprime_ordCompl_sigma_of_squarefree_eulerIndex {N q a m p r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) (hp : p.Prime) (hpm : p ∣ m) (hr : r.Prime)
    (hrm : r ∣ m) (hne : p ≠ r) :
    Nat.Coprime (ordCompl[q] (σ 1 (p ^ N.factorization p)))
      (ordCompl[q] (σ 1 (r ^ N.factorization r))) := by
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hpS := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩
  have hrS := Nat.mem_primeFactors.mpr ⟨hr, hrm, hm⟩
  have hsub : insert p ({r} : Finset ℕ) ⊆ m.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hpS
    · exact hrS
  let f (t : ℕ) := ordCompl[q] (σ 1 (t ^ N.factorization t))
  have hd := eico_prod_dvd hsub f
  have hnot : p ∉ ({r} : Finset ℕ) := fun hm' => hne (Finset.mem_singleton.mp hm')
  rw [Finset.prod_insert hnot, Finset.prod_singleton] at hd
  have hprod : (∏ t ∈ m.primeFactors, f t) = eulerIndex q a m :=
    prod_ordCompl_sigma_eq_eulerIndex h hq hN hqm
  rw [hprod] at hd
  exact eico_coprime_of_mul_dvd hJ hd

/-- If the Euler index is squarefree and `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, a
prime `r ≠ q` has exponent `2 v_r(u) + 2 v_r(b)` in `N`.
No published source was checked; novelty not verified. -/
theorem factorization_eq_of_squarefree_eulerIndex {N q a m b u r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hr : r.Prime) (hrq : r ≠ q) :
    N.factorization r = 2 * u.factorization r + 2 * b.factorization r := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hv := eico_padic_mul hr hu0 hb0
  rw [← hmul] at hv
  simp only [eico_padic_eq_factorization hr] at hv
  rw [hfac r hrq, Nat.factorization_pow]
  change 2 * m.factorization r = _
  omega

/-- If the Euler index is squarefree, a prime `r` of `u` that does not divide `b` has exponent
`2` in `N`, and its row is `r ^ 2 + r + 1`.
No published source was checked; novelty not verified. -/
theorem sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex {N q a m b u r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hr : r.Prime) (hru : r ∣ u) (hrb : ¬ r ∣ b) :
    N.factorization r = 2 ∧ σ 1 (r ^ N.factorization r) = r ^ 2 + r + 1 := by
  have hrm := eico_dvd_m_of_dvd_u h hq hN hqm hT hr hru
  have hrq : r ≠ q := fun he => hqm (he ▸ hrm)
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hu0 : u ≠ 0 := (mul_ne_zero_iff.mp (hmul ▸ hm)).1
  have huval := eico_squarefree_factorization hr hru hu0 hu
  have he := factorization_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hr hrq
  rw [huval, Nat.factorization_eq_zero_of_not_dvd hrb] at he
  have he2 : N.factorization r = 2 := by omega
  refine ⟨he2, ?_⟩
  rw [he2, sigma_one_apply_prime_pow hr, eico_geom_three]

/-- If `σ(p ^ e) = q ^ w` with `p` prime and `e ≠ 0`, then `p` divides `q ^ w - 1` exactly once.
No published source was checked; novelty not verified. -/
theorem padicValNat_pow_pred_eq_one_of_sigma_eq {p e q w : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hrow : σ 1 (p ^ e) = q ^ w) :
    padicValNat p (q ^ w - 1) = 1 := by
  have hs0 := eico_sigma_ne_zero hp (e - 1)
  have hself : (p ^ 1).factorization p = 1 := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  rw [eico_pow_pred_eq hp he hrow, eico_padic_mul hp hp.ne_zero hs0,
    padicValNat_sigma_prime_pow_self hp, add_zero, eico_padic_eq_factorization hp]
  simpa only [pow_one] using hself

/-- If `σ(p ^ e) = q ^ w` with `p` an odd prime and `e ≠ 0`, then `p ∤ w`.
No published source was checked; novelty not verified. -/
theorem not_dvd_exponent_of_sigma_eq {p e q w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : e ≠ 0)
    (hrow : σ 1 (p ^ e) = q ^ w) :
    ¬ p ∣ w := by
  intro hw
  obtain ⟨t, ht⟩ := hw
  have : Fact p.Prime := ⟨hp⟩
  let x := q ^ t
  have hxpow : q ^ w = x ^ p := by rw [ht, mul_comm p t, pow_mul]
  have hpos := eico_pow_pred_pos hp he hrow
  rw [hxpow] at hpos
  have hxgt : 1 < x := by
    by_contra hn
    rcases (show x = 0 ∨ x = 1 by omega) with hx0 | hx1
    · rw [hx0, zero_pow hp.ne_zero] at hpos
      omega
    · rw [hx1, one_pow] at hpos
      omega
  have hdiv : p ∣ x ^ p - 1 := by
    rw [← hxpow, eico_pow_pred_eq hp he hrow]
    exact dvd_mul_right _ _
  have hxcast : (x : ZMod p) ^ p = 1 := by
    rw [← Nat.cast_pow]
    exact (eico_dvd_sub_one_iff (by omega : 1 ≤ x ^ p)).mp hdiv
  have hcast0 : (x : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hp.ne_zero] at hxcast
    exact zero_ne_one hxcast
  have horder : orderOf (x : ZMod p) = 1 := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hxcast) with h1 | hp'
    · exact h1
    · have hdp := ZMod.orderOf_dvd_card_sub_one hcast0
      rw [hp'] at hdp
      exact (eico_not_dvd_pred hp hdp).elim
  have hxd : p ∣ x - 1 :=
    (eico_dvd_sub_one_iff hxgt.le).mpr (orderOf_eq_one_iff.mp horder)
  have hxp : ¬ p ∣ x := fun hd => hcast0 ((ZMod.natCast_eq_zero_iff _ _).mpr hd)
  have hlte := Nat.multiplicity_pow_sub_pow (p := p) (x := x) (y := 1)
    (hp.odd_of_ne_two hp2) hxgt hxd hxp (n := p) hp.ne_zero
  rw [one_pow] at hlte
  have hval := padicValNat_pow_pred_eq_one_of_sigma_eq hp he hrow
  rw [hxpow] at hval
  have hvx : 1 ≤ padicValNat p (x - 1) :=
    (eico_val_dvd_iff hp (by omega : x - 1 ≠ 0)).mp (by simpa only [pow_one] using hxd)
  have hvp : 1 ≤ padicValNat p p :=
    (eico_val_dvd_iff hp hp.ne_zero).mp (by rw [pow_one])
  simp only [Nat.padicValNat_def] at *
  omega

/-- If the Euler index is squarefree and a common prime `p` of `b` and `u` has a row
`σ(p ^ e) = q ^ w`, then `v_p((a + 1) / 2)` is `e - 1` if `q % p = 1` and `e - 2` otherwise.
No published source was checked; novelty not verified. -/
theorem padicValNat_half_succ_of_pure_common_of_squarefree_eulerIndex {N q a m b u p w : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hp : p.Prime) (hpb : p ∣ b) (hpu : p ∣ u)
    (hrow : σ 1 (p ^ N.factorization p) = q ^ w) :
    padicValNat p ((a + 1) / 2) =
      if q % p = 1 then N.factorization p - 1 else N.factorization p - 2 := by
  obtain ⟨hm, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hpm := eico_dvd_m_of_dvd_u h hq hN hqm hT hp hpu
  have hpq : p ≠ q := fun he => hqm (he ▸ hpm)
  have hp2 : p ≠ 2 := fun he => (eico_odd_m h hN).not_two_dvd_nat (he ▸ hpm)
  have huval := eico_squarefree_factorization hp hpu hu0 hu
  have hbval := eico_factorization_pos hp hpb hb0
  have he := factorization_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hp hpq
  rw [huval] at he
  have he4 : 4 ≤ N.factorization p := by omega
  have he0 : N.factorization p ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 4) he4).ne'
  have hval := padicValNat_sigma_special_eq_two_mul_add h hq hN hqm hT hp hp2
  rw [eico_padic_eq_factorization (x := b) hp, eico_padic_eq_factorization (x := u) hp,
    huval] at hval
  have hhalf : padicValNat p ((a + 1) / 2) = padicValNat p (a + 1) :=
    eico_padic_div hp (Nat.succ_ne_zero a)
      (by rw [eico_half_succ ha]; exact dvd_mul_right _ _) (eico_not_dvd_two hp hp2)
  rw [hhalf]
  split_ifs with hmod
  · have hpred : p ∣ q - 1 := (eico_dvd_sub_one_iff hq.one_lt.le).mpr (by
      rw [← ZMod.natCast_mod, hmod, Nat.cast_one])
    rw [padicValNat_sigma_prime_pow_of_dvd_pred hq hp hp2 hpred] at hval
    omega
  · have hps : p ∣ σ 1 (q ^ a) := by
      rw [(eico_half_identity h hq hN hqm hT).1]
      exact (hpu.mul_left (b ^ 2)).mul_left 2
    obtain ⟨hord, hda, hdp⟩ :=
      (prime_dvd_sigma_prime_pow hq hp hps).2.resolve_left (fun he' => hmod he'.1)
    let d := orderOf (q : ZMod p)
    have hdpos : 1 < d := hord
    have hqd : 1 < q ^ d := Nat.one_lt_pow (show d ≠ 0 by omega) hq.one_lt
    have hqd0 : q ^ d - 1 ≠ 0 := by omega
    have hpqd : p ∣ q ^ d - 1 := (eico_dvd_sub_one_iff hqd.le).mpr (by
      rw [Nat.cast_pow]
      exact pow_orderOf_eq_one _)
    have hwpos := eico_pow_pred_pos hp he0 hrow
    have hwp : p ∣ q ^ w - 1 := by
      rw [eico_pow_pred_eq hp he0 hrow]
      exact dvd_mul_right _ _
    have hdw : d ∣ w := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← Nat.cast_pow]
      exact (eico_dvd_sub_one_iff (by omega : 1 ≤ q ^ w)).mp hwp
    have hvw := padicValNat_pow_pred_eq_one_of_sigma_eq hp he0 hrow
    have hv₁ : 1 ≤ padicValNat p (q ^ d - 1) :=
      (eico_val_dvd_iff hp hqd0).mp (by simpa only [pow_one] using hpqd)
    have hv₂ : padicValNat p (q ^ d - 1) ≤ 1 := by
      have hd := (eico_val_dvd_iff hp hqd0).mpr (le_refl (padicValNat p (q ^ d - 1)))
      have hv := (eico_val_dvd_iff hp hwpos.ne').mp (hd.trans (eico_pow_sub_one_dvd hdw))
      rwa [hvw] at hv
    have hvd : padicValNat p (q ^ d - 1) = 1 := le_antisymm hv₂ hv₁
    have hnd : ¬ p ∣ d := fun hd => eico_not_dvd_pred hp (hd.trans hdp)
    have hs := padicValNat_sigma_prime_pow_of_orderOf_dvd hq hp hp2 hpq.symm hord hda
    change padicValNat p (σ 1 (q ^ a)) =
      padicValNat p (q ^ d - 1) + padicValNat p ((a + 1) / d) at hs
    rw [hvd, eico_padic_div hp (Nat.succ_ne_zero a) hda hnd] at hs
    have hbalance : 1 + padicValNat p (a + 1) = 1 + 2 * b.factorization p := by
      exact (hs.symm.trans hval).trans (Nat.add_comm _ _)
    rw [Nat.add_left_cancel hbalance, he]
    omega

end OddPerfect

#print axioms OddPerfect.ordCompl_eq_one_iff_exists_eq_pow
#print axioms OddPerfect.prod_ordCompl_sigma_eq_eulerIndex
#print axioms OddPerfect.ordCompl_sigma_dvd_eulerIndex
#print axioms OddPerfect.padicValNat_sigma_special_eq_two_mul_add
#print axioms OddPerfect.pow_dvd_fermat_of_pow_dvd_sigma_of_not_dvd_succ
#print axioms OddPerfect.cube_dvd_fermat_of_dvd_of_dvd_of_not_dvd_half_succ
#print axioms OddPerfect.eulerIndex_eq_of_squarefree_eulerIndex
#print axioms OddPerfect.coprime_ordCompl_sigma_of_squarefree_eulerIndex
#print axioms OddPerfect.factorization_eq_of_squarefree_eulerIndex
#print axioms OddPerfect.sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex
#print axioms OddPerfect.padicValNat_pow_pred_eq_one_of_sigma_eq
#print axioms OddPerfect.not_dvd_exponent_of_sigma_eq
#print axioms OddPerfect.padicValNat_half_succ_of_pure_common_of_squarefree_eulerIndex
