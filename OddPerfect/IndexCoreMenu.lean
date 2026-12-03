import OddPerfect.IndexCoreLevels
import OddPerfect.Valuation
import OddPerfect.Cyclotomic

/-!
# The index core: the possible exponents of a prime

Setting: N = q^a m^2 odd perfect, D the index core, C = σ(D). D is an odd square, C < 2D,
q does not divide D, and q divides C or 2D − C. For an odd prime p other than q that is not
1 modulo q, the exponent e of p in N is even, e + 1 is (v_p(D) + 1) times a power of q, and
e is v_p(C), or v_p(C) + f + w, where f is 0 if p divides q − 1 and the valuation of
q^(p−1) − 1 at p otherwise, and w is the valuation of (a + 1)/2 at p; the first case needs
q not ±1 modulo p, and if w > 0 some prime s of D C other than q, not 1 modulo q, has
p^w dividing s − 1. So the pair (D, q) leaves finitely many candidates for e, computable
from D and q alone. Necessary conditions on a hypothetical odd perfect number; nothing is
excluded. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-! ## Helpers -/

private lemma icm_sigma_lt_twice {N d : ℕ} (h : OddPerfect N) (hd : d ∣ N) (hne : d ≠ N) :
    σ 1 d < 2 * d := by
  have hd0 : d ≠ 0 := by rintro rfl; exact h.ne_zero (zero_dvd_iff.mp hd)
  have hab := abundancy_lt_of_dvd_of_ne h.ne_zero hd hne
  rw [(perfect_iff_abundancy_eq_two h.pos).mp h.perfect, abundancy] at hab
  have hDrat : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  exact_mod_cast (div_lt_iff₀ hDrat).mp hab

private lemma icm_factorization_prod_apply (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).factorization q = ∑ p ∈ s, (f p).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ r ∈ s, f r ≠ 0 := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul (hf p (Finset.mem_insert_self p s)) (Finset.prod_ne_zero_iff.mpr hs),
      Finsupp.add_apply, ih hs]

private lemma icm_factorization_indexCore {N q s : ℕ} (hsq : s ≠ q) :
    (indexCore N q).factorization s = ordCompl[q] (N.factorization s + 1) - 1 := by
  have hpr : ∀ p ∈ N.primeFactors.erase q, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  rw [indexCore,
    icm_factorization_prod_apply _ _ _ fun p hp => pow_ne_zero _ (hpr p hp).ne_zero]
  by_cases hmem : s ∈ N.primeFactors.erase q
  · rw [Finset.sum_eq_single_of_mem s hmem fun p hp hps => ?_]
    · rw [(hpr s hmem).factorization_pow, Finsupp.single_eq_same]
    · rw [(hpr p hp).factorization_pow, Finsupp.single_apply, ite_eq_right_iff]
      exact fun he => absurd he hps
  · have h0 : N.factorization s = 0 := by
      by_contra hne
      exact hmem (Finset.mem_erase.mpr
        ⟨hsq, by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne⟩)
    rw [Finset.sum_eq_zero fun p hp => ?_, h0]
    · simp
    · have hps : p ≠ s := fun he => hmem (he ▸ hp)
      rw [(hpr p hp).factorization_pow, Finsupp.single_apply, ite_eq_right_iff]
      exact fun he => absurd he hps

/-- `v_p(D) + 1` is the part of `e_p + 1` prime to `q`, for `p ≠ q`. -/
private lemma icm_succ_eq {N q p : ℕ} (hpq : p ≠ q) :
    (indexCore N q).factorization p + 1 = ordCompl[q] (N.factorization p + 1) := by
  rw [icm_factorization_indexCore hpq]
  have := Nat.ordCompl_pos q (show N.factorization p + 1 ≠ 0 by omega)
  omega

/-- `p` divides `x - 1` exactly when `x` is 1 in `ZMod p` (for `x ≥ 1`). -/
private lemma icm_dvd_sub_one_iff {p x : ℕ} (hx : 1 ≤ x) : p ∣ x - 1 ↔ (x : ZMod p) = 1 := by
  rw [← Nat.modEq_iff_dvd' hx, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]

private lemma icm_cast_eq_one_iff {p q : ℕ} (hp : 1 < p) : (q : ZMod p) = 1 ↔ q % p = 1 := by
  have h := ZMod.natCast_eq_natCast_iff' q 1 p
  rw [Nat.cast_one, Nat.mod_eq_of_lt hp] at h
  exact h

/-- For `p ≠ q`, the exponent of `p` in `N` is even. -/
private lemma icm_even {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hpq : p ≠ q) : Even (N.factorization p) := by
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  rw [hfac p hpq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨m.factorization p, two_mul _⟩

/-! ## The shape of the index core -/

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, the index core is the
square of an odd number.
No published source was checked; novelty not verified. -/
theorem exists_odd_sq_eq_indexCore {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : ∃ x, Odd x ∧ indexCore N q = x ^ 2 := by
  have hsq : indexCore N q = (∏ p ∈ N.primeFactors.erase q,
      p ^ ((ordCompl[q] (N.factorization p + 1) - 1) / 2)) ^ 2 := by
    rw [indexCore, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hodd : Odd (ordCompl[q] (N.factorization p + 1)) :=
      ((icm_even h hq hN hqm (Finset.mem_erase.mp hp).1).add_one).of_dvd_nat
        (Nat.ordCompl_dvd _ q)
    rw [← pow_mul]
    congr 1
    obtain ⟨c, hc⟩ := hodd
    omega
  refine ⟨_, ?_, hsq⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have hDN : indexCore N q ∣ N := hN ▸ (indexCore_dvd_sq h hq hN hqm).mul_left (q ^ a)
  rw [hsq] at hDN
  exact h.not_two_dvd ((h2.trans (dvd_pow_self _ two_ne_zero)).trans hDN)

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, the divisor sum of
the index core is less than twice the index core.
No published source was checked; novelty not verified. -/
theorem sigma_indexCore_lt_two_mul {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (indexCore N q) < 2 * indexCore N q := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hdm := indexCore_dvd_sq h hq hN hqm
  have hdN : indexCore N q ∣ N := hN ▸ hdm.mul_left (q ^ a)
  have hqD : ¬ q ∣ indexCore N q := fun hd' => hqm (hq.dvd_of_dvd_pow (hd'.trans hdm))
  have hqN : q ∣ N := hN ▸ (dvd_pow_self q ha.pos.ne').mul_right (m ^ 2)
  exact icm_sigma_lt_twice h hdN (fun he => hqD (by rw [he]; exact hqN))

/-- The special prime `q` does not divide the index core of any `N` at `q`.
No published source was checked; novelty not verified. -/
theorem not_special_dvd_indexCore (N : ℕ) {q : ℕ} (hq : q.Prime) : ¬ q ∣ indexCore N q := by
  intro hd
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have he := (Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow hqp)
  exact (Finset.mem_erase.mp hp).1 he.symm

/-- The special prime `q` does not divide one more than any exponent of the index core at `q`.
No published source was checked; novelty not verified. -/
theorem not_dvd_factorization_indexCore_succ (N : ℕ) {q : ℕ} (hq : q.Prime) (p : ℕ) :
    ¬ q ∣ (indexCore N q).factorization p + 1 := by
  by_cases hpq : p = q
  · subst hpq
    rw [Nat.factorization_eq_zero_of_not_dvd (not_special_dvd_indexCore N hq), zero_add]
    exact hq.not_dvd_one
  · rw [icm_succ_eq hpq]
    exact Nat.not_dvd_ordCompl hq (Nat.succ_ne_zero _)

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, `q` divides the
divisor sum `C` of the index core `D`, or it divides `2 D - C`.
No published source was checked; novelty not verified. -/
theorem special_dvd_sigma_indexCore_or_dvd_sub {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    q ∣ σ 1 (indexCore N q) ∨ q ∣ 2 * indexCore N q - σ 1 (indexCore N q) := by
  by_cases hqC : q ∣ σ 1 (indexCore N q)
  · exact Or.inl hqC
  · right
    have hmod := ordCompl_sigma_indexCore_modEq h hq hN hqm
    rw [Nat.factorization_eq_zero_of_not_dvd hqC, pow_zero, Nat.div_one] at hmod
    exact (Nat.modEq_iff_dvd' (sigma_indexCore_lt_two_mul h hq hN hqm).le).mp hmod

/-! ## The menu of exponents -/

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, index core `D` and
`C = σ(D)`, and an odd prime `p ≠ q` that is not 1 modulo `q`, the exponent `e` of `p` in `N` is
even, `e + 1` is `v_p(D) + 1` times a power of `q`, and either `e = v_p(C)` with `q` not 1 and
not `-1` modulo `p`, or `e = v_p(C) + f + w` where `f` is 0 when `q` is 1 modulo `p` and the
valuation of `q ^ (p - 1) - 1` at `p` otherwise, and `w = 0` or `p ^ w` divides `s - 1` for a
prime `s ≠ q` of `D C` that is not 1 modulo `q`.
No published source was checked; novelty not verified. -/
theorem factorization_menu {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q)
    (hp1 : p % q ≠ 1) :
    Even (N.factorization p) ∧
      (∃ j, N.factorization p + 1 = ((indexCore N q).factorization p + 1) * q ^ j) ∧
      ((N.factorization p = (σ 1 (indexCore N q)).factorization p ∧ q % p ≠ 1 ∧
          q % p ≠ p - 1) ∨
        ∃ w, N.factorization p = (σ 1 (indexCore N q)).factorization p +
            (if q % p = 1 then 0 else (q ^ (p - 1) - 1).factorization p) + w ∧
          (w = 0 ∨ ∃ s, s.Prime ∧ s ≠ q ∧ s % q ≠ 1 ∧
            s ∣ indexCore N q * σ 1 (indexCore N q) ∧ p ^ w ∣ s - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hm, -, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  obtain ⟨k, hk⟩ := ha
  refine ⟨icm_even h hq hN hqm hpq, ⟨(N.factorization p + 1).factorization q, ?_⟩, ?_⟩
  · rw [icm_succ_eq hpq, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp2d : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd two_pos hd; omega
  have hqp : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hq0 : (q : ZMod p) ≠ 0 := fun h0 => hqp ((ZMod.natCast_eq_zero_iff q p).mp h0)
  -- `e = v_p(σ(q ^ a)) + v_p(C)`
  have hJ := factorization_eulerIndex_eq_sigma_indexCore h hq hN hqm hp hpq hp1
  have hS0 : σ 1 (q ^ a) ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'
  have hprod := sigma_special_mul_eulerIndex h hq hN hqm
  have hJ0 : eulerIndex q a m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact (mul_ne_zero two_ne_zero (pow_ne_zero 2 hm)) hprod.symm
  have he : N.factorization p = multiplicity p (σ 1 (q ^ a)) +
      (σ 1 (indexCore N q)).factorization p := by
    have h1 := congrArg (fun n => n.factorization p) hprod
    rw [Nat.factorization_mul hS0 hJ0, Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hm),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp2d, zero_add,
      hJ, Nat.factorization_def (σ 1 (q ^ a)) hp] at h1
    rw [hfac p hpq, ← h1]
  -- `v_p(a + 1) = w`
  have hw : multiplicity p (a + 1) = ((a + 1) / 2).factorization p := by
    have ha1 : a + 1 = 2 * ((a + 1) / 2) := by omega
    have hL0 : (a + 1) / 2 ≠ 0 := by omega
    rw [← Nat.factorization_def _ hp]
    conv_lhs => rw [ha1]
    rw [Nat.factorization_mul two_ne_zero hL0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp2d, zero_add]
  -- the order of `q` modulo `p`
  have hdp : orderOf (q : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hq0
  have hd0 : orderOf (q : ZMod p) ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at hdp
    omega
  have hpd : ¬ p ∣ orderOf (q : ZMod p) := fun h' => by
    have := Nat.le_of_dvd (by omega) (h'.trans hdp)
    omega
  have hd1 : orderOf (q : ZMod p) = 1 ↔ q % p = 1 := by
    rw [orderOf_eq_one_iff, icm_cast_eq_one_iff hp.one_lt]
  have hneg : q % p = p - 1 → orderOf (q : ZMod p) ∣ a + 1 := by
    intro hm1
    have hcast : (q : ZMod p) = -1 := by
      rw [← ZMod.natCast_mod, hm1, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one,
        zero_sub]
    have h2 : orderOf (q : ZMod p) ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [hcast, neg_one_sq])
    exact h2.trans ⟨k + 1, by omega⟩
  by_cases hda : orderOf (q : ZMod p) ∣ a + 1
  · right
    refine ⟨((a + 1) / 2).factorization p, ?_, ?_⟩
    · rw [he]
      by_cases hq1 : q % p = 1
      · simp only [hq1, ↓reduceIte]
        have hq1' : p ∣ q - 1 :=
          (icm_dvd_sub_one_iff hq.one_le).mpr ((icm_cast_eq_one_iff hp.one_lt).mpr hq1)
        have hv := padicValNat_sigma_prime_pow_of_dvd_pred (a := a) hq hp hp2 hq1'
        simp only [Nat.padicValNat_def] at hv
        rw [hv, hw]
        omega
      · simp only [hq1, ↓reduceIte]
        have h1d : 1 < orderOf (q : ZMod p) := by
          have : orderOf (q : ZMod p) ≠ 1 := fun h' => hq1 (hd1.mp h')
          omega
        have hlift : multiplicity p (q ^ orderOf (q : ZMod p) - 1) =
            (q ^ (p - 1) - 1).factorization p := by
          obtain ⟨k', hk'⟩ := hdp
          have hk0 : k' ≠ 0 := by
            rintro rfl
            rw [mul_zero] at hk'
            omega
          have hpk : ¬ p ∣ k' := fun h' => by
            have := Nat.le_of_dvd (by omega) (h'.trans (Dvd.intro_left _ hk'.symm))
            omega
          have hx1 : 1 < q ^ orderOf (q : ZMod p) := Nat.one_lt_pow hd0 hq.one_lt
          have hpx : p ∣ q ^ orderOf (q : ZMod p) - 1 :=
            (icm_dvd_sub_one_iff hx1.le).mpr (by rw [Nat.cast_pow]; exact pow_orderOf_eq_one _)
          have hpx' : ¬ p ∣ q ^ orderOf (q : ZMod p) := fun h' => hqp (hp.dvd_of_dvd_pow h')
          have hlte := Nat.multiplicity_pow_sub_pow (p := p) (x := q ^ orderOf (q : ZMod p))
            (y := 1) (hp.odd_of_ne_two hp2) hx1 hpx hpx' hk0
          rw [one_pow, ← pow_mul, ← hk', multiplicity_eq_zero_of_not_dvd hpk, add_zero] at hlte
          rw [Nat.factorization_def _ hp, hlte]
        have hquot : multiplicity p ((a + 1) / orderOf (q : ZMod p)) =
            ((a + 1) / 2).factorization p := by
          obtain ⟨c, hc⟩ := hda
          have hc0 : c ≠ 0 := by
            rintro rfl
            omega
          rw [← hw, hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0),
            Nat.multiplicity_mul hd0 hc0, multiplicity_eq_zero_of_not_dvd hpd, zero_add]
        have hv := padicValNat_sigma_prime_pow_of_orderOf_dvd hq hp hp2 (Ne.symm hpq) h1d hda
        simp only [Nat.padicValNat_def] at hv
        rw [hv, hlift, hquot]
        omega
    · rcases Nat.eq_zero_or_pos (((a + 1) / 2).factorization p) with h0 | hpos
      · exact Or.inl h0
      · right
        have hrd : p ∣ q ^ (a + 1) - 1 :=
          (icm_dvd_sub_one_iff (Nat.one_le_pow _ _ hq.pos)).mpr
            (by rw [Nat.cast_pow]; exact orderOf_dvd_iff_pow_eq_one.mp hda)
        obtain ⟨s, hsp, hsq, hs1, hsDC, hvs, -⟩ :=
          exists_prime_orderOf_factorization_eq_of_level h hq hN hqm hp hp2 hp1 hrd hpos
            (Nat.ordProj_dvd _ p)
        have : Fact s.Prime := ⟨hsp⟩
        have hqs0 : (q : ZMod s) ≠ 0 := fun h0 =>
          hsq ((Nat.prime_dvd_prime_iff_eq hsp hq).mp ((ZMod.natCast_eq_zero_iff q s).mp h0))
        have hrd' : p ^ ((a + 1) / 2).factorization p ∣ orderOf (q : ZMod s) := by
          have := Nat.ordProj_dvd (orderOf (q : ZMod s)) p
          rwa [hvs] at this
        exact ⟨s, hsp, hsq, hs1, hsDC, hrd'.trans (ZMod.orderOf_dvd_card_sub_one hqs0)⟩
  · left
    have h0 := padicValNat_sigma_prime_pow_of_not_orderOf_dvd hq hp hda
    simp only [Nat.padicValNat_def] at h0
    refine ⟨by rw [he, h0, zero_add], fun hq1 => hda ?_, fun hm1 => hda (hneg hm1)⟩
    rw [hd1.mpr hq1]
    exact one_dvd _

/-- The menu of `factorization_menu` with explicit caps: with `f` the valuation of
`q ^ (p - 1) - 1` at `p` (or 0 when `q` is 1 modulo `p`) and `W` such that `p ^ (W + 1)` divides
`s - 1` for no prime `s ≠ q` of `D σ(D)` that is not 1 modulo `q`, the exponent `e` of `p` in
`N` is even, `e + 1` is `v_p(D) + 1` times `q ^ j` with `j ≤ e + 1`, and either
`e = v_p(σ(D))` with `q` not 1 and not `-1` modulo `p`, or `e = v_p(σ(D)) + f + w` with
`w ≤ W`.
No published source was checked; novelty not verified. -/
theorem factorization_menu_of_cap {N q a m p f W : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q)
    (hp1 : p % q ≠ 1) (hf1 : q % p = 1 → f = 0)
    (hf2 : q % p ≠ 1 → p ^ f ∣ q ^ (p - 1) - 1 ∧ ¬ p ^ (f + 1) ∣ q ^ (p - 1) - 1)
    (hW : ∀ s, s.Prime → s ∣ indexCore N q * σ 1 (indexCore N q) → s ≠ q → s % q ≠ 1 →
      ¬ p ^ (W + 1) ∣ s - 1) :
    Even (N.factorization p) ∧
      (∃ j ≤ N.factorization p + 1,
        N.factorization p + 1 = ((indexCore N q).factorization p + 1) * q ^ j) ∧
      ((N.factorization p = (σ 1 (indexCore N q)).factorization p ∧ q % p ≠ 1 ∧
          q % p ≠ p - 1) ∨
        ∃ w ≤ W, N.factorization p = (σ 1 (indexCore N q)).factorization p + f + w) := by
  obtain ⟨he, ⟨j, hj⟩, h3⟩ := factorization_menu h hq hN hqm hp hp2 hpq hp1
  refine ⟨he, ⟨j, ?_, hj⟩, ?_⟩
  · have hle : q ^ j ≤ ((indexCore N q).factorization p + 1) * q ^ j :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact (Nat.lt_pow_self hq.one_lt).le.trans (hle.trans hj.symm.le)
  rcases h3 with hL | ⟨w, hw, hor⟩
  · exact Or.inl hL
  · right
    have hif : (if q % p = 1 then 0 else (q ^ (p - 1) - 1).factorization p) = f := by
      by_cases hq1 : q % p = 1
      · simp only [hq1, ↓reduceIte, hf1 hq1]
      · simp only [hq1, ↓reduceIte]
        obtain ⟨hd1, hd2⟩ := hf2 hq1
        have hX : q ^ (p - 1) - 1 ≠ 0 := by
          have := Nat.one_lt_pow (show p - 1 ≠ 0 by have := hp.two_le; omega) hq.one_lt
          omega
        have h1 := (hp.pow_dvd_iff_le_factorization hX).mp hd1
        have h2 : ¬ f + 1 ≤ (q ^ (p - 1) - 1).factorization p := fun hle =>
          hd2 ((hp.pow_dvd_iff_le_factorization hX).mpr hle)
        omega
    rw [hif] at hw
    refine ⟨w, ?_, hw⟩
    by_contra hlt
    rcases hor with h0 | ⟨s, hsp, hsq, hs1, hsDC, hdv⟩
    · omega
    · exact hW s hsp hsDC hsq hs1 ((pow_dvd_pow p (by omega : W + 1 ≤ w)).trans hdv)

end OddPerfect

#print axioms OddPerfect.exists_odd_sq_eq_indexCore
#print axioms OddPerfect.sigma_indexCore_lt_two_mul
#print axioms OddPerfect.not_special_dvd_indexCore
#print axioms OddPerfect.not_dvd_factorization_indexCore_succ
#print axioms OddPerfect.special_dvd_sigma_indexCore_or_dvd_sub
#print axioms OddPerfect.factorization_menu
#print axioms OddPerfect.factorization_menu_of_cap
