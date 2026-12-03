import OddPerfect.IndexCoreEvenOrder

/-!
# The index core: level primes and the visible part of the index

Setting as in IndexCore, L = (a + 1)/2. Let r be an odd prime dividing L and q^(a + 1) − 1 that
is not 1 modulo q. For every i from 1 to the valuation of r in L there is a prime s dividing
D·σ(D), different from q and not 1 modulo q, such that the valuation of r in the order of q
modulo s is exactly i; then s ≥ 2 r^i + 1. Hence the square of the product of 2 r^j + 1 over the
levels j is below 4 D^3, and so is the square of the product of the full powers in L of all such
primes r. The part of L at the other primes is not bounded. Statements about a hypothetical
odd perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-! ## Helpers -/

private lemma icl_geom_nat (u n : ℕ) (hu : 1 ≤ u) :
    (∑ i ∈ Finset.range n, u ^ i) * (u - 1) = u ^ n - 1 := by
  have h1 : 1 ≤ u ^ n := Nat.one_le_pow _ _ hu
  zify [hu, h1]
  exact geom_sum_mul (u : ℤ) n

private lemma icl_sigma_two_mul {q L : ℕ} (hq : q.Prime) (hqo : Odd q) (hL : 1 ≤ L) :
    (q - 1) * (2 * (σ 1 (q ^ (2 * L - 1)) / 2)) = q ^ (2 * L) - 1 := by
  rw [sigma_one_apply_prime_pow hq, show 2 * L - 1 + 1 = 2 * L by omega]
  have h2 : 2 ∣ ∑ i ∈ Finset.range (2 * L), q ^ i := by
    rw [Nat.dvd_iff_mod_eq_zero, Finset.sum_nat_mod]
    have : ∀ i ∈ Finset.range (2 * L), q ^ i % 2 = 1 := fun i _ => by
      simp [Nat.pow_mod, Nat.odd_iff.mp hqo]
    rw [Finset.sum_congr rfl this]
    simp
  rw [Nat.mul_div_cancel' h2, mul_comm, icl_geom_nat q _ hq.one_le]

private lemma icl_special_facts {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 ∧ a % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := special_mod_four h hq (hqa ▸ ha)
  rwa [hqa] at h4

private lemma icl_le_sigma {n : ℕ} (hn : n ≠ 0) : n ≤ σ 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self n hn)

private lemma icl_sigma_lt_twice {N d : ℕ} (h : OddPerfect N) (hd : d ∣ N) (hne : d ≠ N) :
    σ 1 d < 2 * d := by
  have hd0 : d ≠ 0 := by rintro rfl; exact h.ne_zero (zero_dvd_iff.mp hd)
  have hab := abundancy_lt_of_dvd_of_ne h.ne_zero hd hne
  rw [(perfect_iff_abundancy_eq_two h.pos).mp h.perfect, abundancy] at hab
  have hDrat : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  exact_mod_cast (div_lt_iff₀ hDrat).mp hab

private lemma icl_factorization_prod_apply (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).factorization q = ∑ p ∈ s, (f p).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ r ∈ s, f r ≠ 0 := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul (hf p (Finset.mem_insert_self p s)) (Finset.prod_ne_zero_iff.mpr hs),
      Finsupp.add_apply, ih hs]

private lemma icl_factorization_indexCore {N q s : ℕ} (hsq : s ≠ q) :
    (indexCore N q).factorization s = ordCompl[q] (N.factorization s + 1) - 1 := by
  have hpr : ∀ p ∈ N.primeFactors.erase q, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  rw [indexCore,
    icl_factorization_prod_apply _ _ _ fun p hp => pow_ne_zero _ (hpr p hp).ne_zero]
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

private lemma icl_prod_pow_dvd (E : Finset ℕ) (e : ℕ → ℕ) (z : ℕ) (hp : ∀ r ∈ E, r.Prime)
    (hd : ∀ r ∈ E, r ^ e r ∣ z) : ∏ r ∈ E, r ^ e r ∣ z := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert r E hr ih =>
    rw [Finset.prod_insert hr]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro x hx
      exact Nat.coprime_pow_primes _ _ (hp r (Finset.mem_insert_self r E))
        (hp x (Finset.mem_insert_of_mem hx)) (fun he => hr (he ▸ hx))
    · exact hd r (Finset.mem_insert_self r E)
    · exact ih (fun x hx => hp x (Finset.mem_insert_of_mem hx))
        (fun x hx => hd x (Finset.mem_insert_of_mem hx))

/-- A number at most the product of the primes of `D σ(D)` has square below `4 D ^ 3`. -/
private lemma icl_sq_lt {N q a m X : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hX : X ≤ ∏ p ∈ (indexCore N q * σ 1 (indexCore N q)).primeFactors, p) :
    X ^ 2 < 4 * indexCore N q ^ 3 := by
  obtain ⟨-, -, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hD0 := indexCore_ne_zero N q
  have hdm := indexCore_dvd_sq h hq hN hqm
  have hdN : indexCore N q ∣ N := hN ▸ hdm.mul_left (q ^ a)
  have hqD : ¬ q ∣ indexCore N q := fun hd' => hqm (hq.dvd_of_dvd_pow (hd'.trans hdm))
  have hqN : q ∣ N := hN ▸ (dvd_pow_self q ha.pos.ne').mul_right (m ^ 2)
  have hCD : σ 1 (indexCore N q) < 2 * indexCore N q :=
    icl_sigma_lt_twice h hdN (fun he => hqD (by rw [he]; exact hqN))
  have hv2 : ∀ p ∈ (indexCore N q).primeFactors, 2 ≤ (indexCore N q).factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpD := Nat.dvd_of_mem_primeFactors hp
    have hpq : p ≠ q := fun he => hqD (he ▸ hpD)
    have h1 : 1 ≤ (indexCore N q).factorization p :=
      (hpp.dvd_iff_one_le_factorization hD0).mp hpD
    rw [icl_factorization_indexCore hpq] at h1 ⊢
    have hodd : Odd (ordCompl[q] (N.factorization p + 1)) := by
      have he : Odd (N.factorization p + 1) := by
        rw [hfac p hpq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        exact ⟨m.factorization p, rfl⟩
      exact he.of_dvd_nat (Nat.ordCompl_dvd _ q)
    generalize ordCompl[q] (N.factorization p + 1) = t at h1 hodd ⊢
    obtain ⟨c, hc⟩ := hodd
    omega
  have hC0 : σ 1 (indexCore N q) ≠ 0 := (sigma_pos 1 _ hD0).ne'
  generalize indexCore N q = D at hX hv2 hD0 hCD hC0
  have hR : ∏ p ∈ (D * σ 1 D).primeFactors, p ≤ (∏ p ∈ D.primeFactors, p) * σ 1 D := by
    rw [Nat.primeFactors_mul hD0 hC0]
    calc ∏ p ∈ D.primeFactors ∪ (σ 1 D).primeFactors, p
        ≤ (∏ p ∈ D.primeFactors ∪ (σ 1 D).primeFactors, p) *
            ∏ p ∈ D.primeFactors ∩ (σ 1 D).primeFactors, p :=
          Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
      _ = (∏ p ∈ D.primeFactors, p) * ∏ p ∈ (σ 1 D).primeFactors, p :=
          Finset.prod_union_inter
      _ ≤ (∏ p ∈ D.primeFactors, p) * σ 1 D :=
          Nat.mul_le_mul_left _
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hC0) (Nat.prod_primeFactors_dvd _))
  have hrad : (∏ p ∈ D.primeFactors, p) ^ 2 ∣ D := by
    rw [← Finset.prod_pow]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hD0]
    rw [Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hv2 p hp)
  have hradle : (∏ p ∈ D.primeFactors, p) ^ 2 ≤ D := Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hrad
  have h1 : X ^ 2 ≤ ((∏ p ∈ D.primeFactors, p) * σ 1 D) ^ 2 :=
    Nat.pow_le_pow_left (hX.trans hR) 2
  have h2 : σ 1 D ^ 2 < (2 * D) ^ 2 := Nat.pow_lt_pow_left hCD two_ne_zero
  generalize ∏ p ∈ D.primeFactors, p = R at h1 hradle
  generalize σ 1 D = C at h1 h2
  calc X ^ 2 ≤ (R * C) ^ 2 := h1
    _ = R ^ 2 * C ^ 2 := mul_pow R C 2
    _ ≤ D * C ^ 2 := Nat.mul_le_mul_right _ hradle
    _ < D * (2 * D) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (Nat.pos_of_ne_zero hD0)
    _ = 4 * D ^ 3 := by ring

/-! ## Level primes -/

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, an odd prime `r` that
is not 1 modulo `q` and divides `q ^ (a + 1) - 1`, and a power `r ^ i` with `i > 0` dividing
`(a + 1) / 2`, some prime `s ≠ q` that is not 1 modulo `q` divides `D σ(D)` (with `D` the index
core), the valuation of `r` in the order of `q` modulo `s` is exactly `i`, and `2 r ^ i + 1 ≤ s`.
No published source was checked; novelty not verified. -/
theorem exists_prime_orderOf_factorization_eq_of_level {N q a m r i : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hr1 : r % q ≠ 1) (hrd : r ∣ q ^ (a + 1) - 1) (hi : 0 < i) (hd : r ^ i ∣ (a + 1) / 2) :
    ∃ s, s.Prime ∧ s ≠ q ∧ s % q ≠ 1 ∧ s ∣ indexCore N q * σ 1 (indexCore N q) ∧
      (orderOf (q : ZMod s)).factorization r = i ∧ 2 * r ^ i + 1 ≤ s := by
  obtain ⟨hq4, ha4⟩ := icl_special_facts h hq hN hqm
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (a + 1) / 2 := ⟨_, rfl⟩
  rw [← hL] at hd
  have ha1 : a + 1 = 2 * L := by omega
  rw [ha1] at hrd
  have hL0 : L ≠ 0 := by omega
  have hqo : Odd q := Nat.odd_iff.mpr (by omega)
  have hro : Odd r := hr.odd_of_ne_two hr2
  have hq2 := hq.two_le
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hr2d : ¬ r ∣ 2 := fun hdv => by have := Nat.le_of_dvd two_pos hdv; omega
  -- `r` does not divide `q`
  have hrq : ¬ r ∣ q := fun hdv => by
    have hrqq : r ∣ q ^ (2 * L) := dvd_pow hdv (by omega)
    have h1 : r ∣ q ^ (2 * L) - (q ^ (2 * L) - 1) := Nat.dvd_sub hrqq hrd
    rw [show q ^ (2 * L) - (q ^ (2 * L) - 1) = 1 by
      have := Nat.one_le_pow (2 * L) q hq.pos; omega] at h1
    exact hr.one_lt.ne' (Nat.dvd_one.mp h1)
  -- `L = r ^ j * u` with `r ∤ u`
  obtain ⟨j, hj⟩ : ∃ j, j = L.factorization r := ⟨_, rfl⟩
  have hij : i ≤ j := by rw [hj]; exact (hr.pow_dvd_iff_le_factorization hL0).mp hd
  obtain ⟨u, hu⟩ : ∃ u, u = ordCompl[r] L := ⟨_, rfl⟩
  have hLu : r ^ j * u = L := by rw [hj, hu]; exact Nat.ordProj_mul_ordCompl_eq_self L r
  have hru : ¬ r ∣ u := hu ▸ Nat.not_dvd_ordCompl hr hL0
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hLu; exact hL0 hLu.symm
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * u * r ^ (i - 1) := ⟨_, rfl⟩
  have hK0 : K ≠ 0 := by
    rw [hK]; exact mul_ne_zero (mul_ne_zero two_ne_zero hu0) (pow_ne_zero _ hr.ne_zero)
  have hM : K * r = 2 * u * r ^ i := by
    have : r ^ i = r ^ (i - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hi]
    rw [hK, this]; ring
  have hKr0 : K * r ≠ 0 := mul_ne_zero hK0 hr.ne_zero
  have h2L : 2 * L = K * r * r ^ (j - i) := by
    have hrj : r ^ j = r ^ i * r ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij]
    rw [hM, ← hLu, hrj]; ring
  -- `Y = q ^ K` and the row `G`
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q ^ K := ⟨_, rfl⟩
  have hY2 : 1 < Y := by rw [hY]; exact Nat.one_lt_pow hK0 hq.one_lt
  have hY1 : 1 ≤ Y := hY2.le
  have hYr : Y ^ r = q ^ (K * r) := by rw [hY, ← pow_mul]
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ k ∈ Finset.range r, Y ^ k := ⟨_, rfl⟩
  have hGY : G * (Y - 1) = Y ^ r - 1 := by rw [hG]; exact icl_geom_nat Y r hY1
  have hG0 : G ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hGY
    have := Nat.one_lt_pow hr.ne_zero hY2
    omega
  have hGq : (G : ZMod q) = 1 := by
    have hY0 : (Y : ZMod q) = 0 := by rw [hY, Nat.cast_pow, ZMod.natCast_self, zero_pow hK0]
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [hG, Nat.cast_sum, hr', Finset.sum_range_succ']
    simp [hY0]
  -- `r ∣ Y - 1`
  have hqr0 : (q : ZMod r) ≠ 0 := fun h0 => hrq ((ZMod.natCast_eq_zero_iff q r).mp h0)
  have hq2L : (q : ZMod r) ^ (2 * L) = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (q ^ (2 * L) - 1) r).mpr hrd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hdr : orderOf (q : ZMod r) ∣ K := by
    have h1 : orderOf (q : ZMod r) ∣ 2 * u * r ^ j := by
      have := orderOf_dvd_of_pow_eq_one hq2L
      rwa [← hLu, show 2 * (r ^ j * u) = 2 * u * r ^ j by ring] at this
    have h2 : Nat.Coprime (orderOf (q : ZMod r)) (r ^ j) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hr]
      intro hrd'
      have := Nat.le_of_dvd (by omega) (hrd'.trans (ZMod.orderOf_dvd_card_sub_one hqr0))
      omega
    have h4 := h2.dvd_of_dvd_mul_right h1
    rw [hK]
    exact h4.trans (dvd_mul_right _ _)
  have hYr1 : (Y : ZMod r) = 1 := by
    rw [hY, Nat.cast_pow]; exact orderOf_dvd_iff_pow_eq_one.mp hdr
  have hrY : r ∣ Y - 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_sub hY1, hYr1, Nat.cast_one, sub_self])
  have hrYn : ¬ r ∣ Y := fun hdv => hrq (hr.dvd_of_dvd_pow (hY ▸ hdv))
  -- the valuation of `r` in `G` is 1
  have hvrG : multiplicity r G = 1 := by
    have hlte := Nat.multiplicity_pow_sub_pow (p := r) hro hY2 hrY hrYn hr.ne_zero
    rw [one_pow, ← hGY, Nat.multiplicity_mul hG0 (by omega),
      Nat.multiplicity_self hr.one_lt] at hlte
    omega
  have hvrG' : G.factorization r = 1 := by
    rw [Nat.factorization_def _ hr]
    exact hvrG
  -- a prime `s ≠ r` of `G` with a nontrivial power modulo `q`
  have hrq1 : (r : ZMod q) ≠ 1 := by
    intro h1
    have h2 := (ZMod.natCast_eq_natCast_iff' r 1 q).mp (by rw [h1, Nat.cast_one])
    rw [Nat.mod_eq_of_lt hq.one_lt] at h2
    exact hr1 h2
  obtain ⟨s, hsupp, hsr, hspow⟩ : ∃ s ∈ G.factorization.support, s ≠ r ∧
      (s : ZMod q) ^ G.factorization s ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hprod := congrArg (Nat.cast : ℕ → ZMod q) (Nat.prod_factorization_pow_eq_self hG0)
    rw [Finsupp.prod, Nat.cast_prod] at hprod
    simp only [Nat.cast_pow] at hprod
    rw [Finset.prod_eq_single r (fun b hb hbr => hcon b hb hbr) (fun hrs => by
      rw [Finsupp.notMem_support_iff.mp hrs, pow_zero]), hvrG', pow_one, hGq] at hprod
    exact hrq1 hprod
  rw [Nat.support_factorization] at hsupp
  have hsp : s.Prime := Nat.prime_of_mem_primeFactors hsupp
  have hsG : s ∣ G := Nat.dvd_of_mem_primeFactors hsupp
  have : Fact s.Prime := ⟨hsp⟩
  have hsq : s ≠ q := by
    intro he
    rw [he] at hsG
    rw [(ZMod.natCast_eq_zero_iff G q).mpr hsG] at hGq
    exact zero_ne_one hGq
  have hs1 : s % q ≠ 1 := by
    intro h1
    apply hspow
    rw [← ZMod.natCast_mod, h1, Nat.cast_one, one_pow]
  -- `s ∤ Y - 1`
  have hsY : ¬ s ∣ Y - 1 := by
    intro hdv
    have hY1s : (Y : ZMod s) = 1 := by
      have h0 := (ZMod.natCast_eq_zero_iff (Y - 1) s).mpr hdv
      rw [Nat.cast_sub hY1, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have hGs : (G : ZMod s) = r := by
      rw [hG, Nat.cast_sum]
      simp only [Nat.cast_pow, hY1s, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    rw [(ZMod.natCast_eq_zero_iff G s).mpr hsG] at hGs
    exact hsr ((Nat.prime_dvd_prime_iff_eq hsp hr).mp
      ((ZMod.natCast_eq_zero_iff r s).mp hGs.symm))
  have hs2 : s ≠ 2 := by
    rintro rfl
    apply hsY
    obtain ⟨c, hc⟩ : Odd Y := by rw [hY]; exact hqo.pow
    exact ⟨c, by omega⟩
  have hqs0 : (q : ZMod s) ≠ 0 := fun h0 =>
    hsq ((Nat.prime_dvd_prime_iff_eq hsp hq).mp ((ZMod.natCast_eq_zero_iff q s).mp h0))
  have hsM : s ∣ q ^ (K * r) - 1 := by
    rw [← hYr, ← hGY]; exact dvd_mul_of_dvd_left hsG _
  have hqM : (q : ZMod s) ^ (K * r) = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ s).mpr hsM
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hqK : ¬ orderOf (q : ZMod s) ∣ K := by
    intro hdv
    apply hsY
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hdv
    apply (ZMod.natCast_eq_zero_iff (Y - 1) s).mp
    rw [Nat.cast_sub hY1, hY, Nat.cast_pow, h1, Nat.cast_one, sub_self]
  -- the valuation of `r` in the order of `q` modulo `s`
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one hqM
  have hrc : ¬ r ∣ c := by
    rintro ⟨c', rfl⟩
    apply hqK
    refine ⟨c', ?_⟩
    have : K * r = orderOf (q : ZMod s) * c' * r := by rw [hc]; ring
    exact Nat.eq_of_mul_eq_mul_right hr.pos this
  have hd0 : orderOf (q : ZMod s) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hc; exact hKr0 hc
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hKr0 hc
  have hvM : (K * r).factorization r = i := by
    rw [hM, Nat.factorization_mul (mul_ne_zero two_ne_zero hu0) (pow_ne_zero _ hr.ne_zero),
      Nat.factorization_mul two_ne_zero hu0, hr.factorization_pow, Finsupp.add_apply,
      Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hru,
      Nat.factorization_eq_zero_of_not_dvd hr2d]
    simp
  have hvd : (orderOf (q : ZMod s)).factorization r = i := by
    have h1 : (K * r).factorization r = (orderOf (q : ZMod s) * c).factorization r := by
      rw [hc]
    rw [Nat.factorization_mul hd0 hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hrc, hvM] at h1
    omega
  -- the valuation of `s` in `H` equals that in `G`
  have hsq1 : ¬ s ∣ q - 1 := by
    intro hdv
    apply hqK
    have h0 := (ZMod.natCast_eq_zero_iff (q - 1) s).mpr hdv
    rw [Nat.cast_sub hq.one_le, Nat.cast_one, sub_eq_zero] at h0
    rw [h0, orderOf_one]
    exact one_dvd K
  have hsqn : ¬ s ∣ q ^ (K * r) := fun hdv =>
    hsq ((Nat.prime_dvd_prime_iff_eq hsp hq).mp (hsp.dvd_of_dvd_pow hdv))
  have hqKr : 1 < q ^ (K * r) := Nat.one_lt_pow hKr0 hq.one_lt
  have hsrj : ¬ s ∣ r ^ (j - i) := fun hdv =>
    hsr ((Nat.prime_dvd_prime_iff_eq hsp hr).mp (hsp.dvd_of_dvd_pow hdv))
  have hv2L : multiplicity s (q ^ (2 * L) - 1) = multiplicity s G := by
    have hlte := Nat.multiplicity_pow_sub_pow (p := s) (hsp.odd_of_ne_two hs2) hqKr hsM hsqn
      (pow_ne_zero (j - i) hr.ne_zero)
    rw [one_pow, ← pow_mul, ← h2L, multiplicity_eq_zero_of_not_dvd hsrj, add_zero] at hlte
    rw [hlte, ← hYr, ← hGY, Nat.multiplicity_mul hG0 (by omega),
      multiplicity_eq_zero_of_not_dvd hsY, add_zero]
  have hid := icl_sigma_two_mul hq hqo (by omega : 1 ≤ L)
  rw [show 2 * L - 1 = a by omega] at hid
  have hH0 : σ 1 (q ^ a) / 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero] at hid
    have := Nat.one_lt_pow (by omega : 2 * L ≠ 0) hq.one_lt
    omega
  have hvH : (σ 1 (q ^ a) / 2).factorization s = G.factorization s := by
    have h1 := congrArg (multiplicity s) hid
    have hs2' : ¬ s ∣ 2 := fun hdv => hs2 ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_two).mp hdv)
    rw [Nat.multiplicity_mul (by omega) (mul_ne_zero two_ne_zero hH0),
      Nat.multiplicity_mul two_ne_zero hH0, multiplicity_eq_zero_of_not_dvd hsq1,
      multiplicity_eq_zero_of_not_dvd hs2', hv2L] at h1
    rw [Nat.factorization_def _ hsp, Nat.factorization_def _ hsp]
    omega
  have hkey := zmod_pow_factorization_indexCore_eq h hq hN hqm hsp hsq
  rw [hvH] at hkey
  refine ⟨s, hsp, hsq, hs1, ?_, hvd, ?_⟩
  · by_contra hDC
    have hsD : ¬ s ∣ indexCore N q := fun hd' => hDC (dvd_mul_of_dvd_left hd' _)
    have hsC : ¬ s ∣ σ 1 (indexCore N q) := fun hd' => hDC (dvd_mul_of_dvd_right hd' _)
    rw [Nat.factorization_eq_zero_of_not_dvd hsD, Nat.factorization_eq_zero_of_not_dvd hsC,
      pow_zero, mul_one] at hkey
    exact hspow hkey.symm
  · have hrd' : r ^ i ∣ orderOf (q : ZMod s) := by
      have := Nat.ordProj_dvd (orderOf (q : ZMod s)) r
      rwa [hvd] at this
    have hds := hrd'.trans (ZMod.orderOf_dvd_card_sub_one hqs0)
    have h2s : 2 ∣ s - 1 := by
      obtain ⟨c, hc⟩ := hsp.odd_of_ne_two hs2
      exact ⟨c, by omega⟩
    have hcop : Nat.Coprime 2 (r ^ i) :=
      ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)).pow_right _
    have hs2le := hsp.two_le
    have := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2s hds)
    omega

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, an odd prime `r` that
is not 1 modulo `q` and divides `q ^ (a + 1) - 1`, and a power `r ^ i` dividing `(a + 1) / 2`,
twice `r ^ i` is less than the divisor sum of the index core.
No published source was checked; novelty not verified. -/
theorem two_mul_prime_pow_lt_sigma_indexCore_of_dvd_pow_sub_one {N q a m r i : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime)
    (hr2 : r ≠ 2) (hr1 : r % q ≠ 1) (hrd : r ∣ q ^ (a + 1) - 1) (hd : r ^ i ∣ (a + 1) / 2) :
    2 * r ^ i < σ 1 (indexCore N q) := by
  have hqD := special_lt_indexCore h hq hN hqm
  have hD0 := indexCore_ne_zero N q
  have hDC := icl_le_sigma hD0
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have := hq.two_le
    rw [pow_zero, mul_one]
    omega
  · obtain ⟨s, hs, -, -, hsDC, -, hle⟩ :=
      exists_prime_orderOf_factorization_eq_of_level h hq hN hqm hr hr2 hr1 hrd hi hd
    have hsC : s ≤ σ 1 (indexCore N q) := by
      rcases (Nat.Prime.dvd_mul hs).mp hsDC with hd' | hd'
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hd').trans hDC
      · exact Nat.le_of_dvd (sigma_pos 1 _ hD0) hd'
    omega

/-! ## Products over the levels -/

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, an odd prime `r` that
is not 1 modulo `q` and divides `q ^ (a + 1) - 1`, and `r ^ t` dividing `(a + 1) / 2`, the square
of the product of `2 r ^ j + 1` over `j` from 1 to `t` is less than `4 D ^ 3`, `D` the index
core.
No published source was checked; novelty not verified. -/
theorem prod_two_mul_prime_pow_add_one_sq_lt_indexCore {N q a m r t : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hr1 : r % q ≠ 1) (hrd : r ∣ q ^ (a + 1) - 1) (hd : r ^ t ∣ (a + 1) / 2) :
    (∏ j ∈ Finset.Icc 1 t, (2 * r ^ j + 1)) ^ 2 < 4 * indexCore N q ^ 3 := by
  apply icl_sq_lt h hq hN hqm
  have hex : ∀ j ∈ Finset.Icc 1 t, ∃ s, s.Prime ∧ s ≠ q ∧ s % q ≠ 1 ∧
      s ∣ indexCore N q * σ 1 (indexCore N q) ∧
      (orderOf (q : ZMod s)).factorization r = j ∧ 2 * r ^ j + 1 ≤ s := fun j hj => by
    obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
    exact exists_prime_orderOf_factorization_eq_of_level h hq hN hqm hr hr2 hr1 hrd
      (by omega) ((pow_dvd_pow r hjt).trans hd)
  choose! f hf using hex
  have hD0 := indexCore_ne_zero N q
  have hDC0 : indexCore N q * σ 1 (indexCore N q) ≠ 0 :=
    mul_ne_zero hD0 (sigma_pos 1 _ hD0).ne'
  have hinj : Set.InjOn f (Finset.Icc 1 t : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := (hf x hx).2.2.2.2.1
    have h2 := (hf y hy).2.2.2.2.1
    rw [hxy] at h1
    exact h1.symm.trans h2
  calc ∏ j ∈ Finset.Icc 1 t, (2 * r ^ j + 1) ≤ ∏ j ∈ Finset.Icc 1 t, f j :=
        Finset.prod_le_prod fun j hj => (hf j hj).2.2.2.2.2
    _ = ∏ s ∈ (Finset.Icc 1 t).image f, s := (Finset.prod_image (f := fun s => s) hinj).symm
    _ ≤ ∏ p ∈ (indexCore N q * σ 1 (indexCore N q)).primeFactors, p := by
        apply Nat.le_of_dvd (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
        apply Finset.prod_dvd_prod_of_subset
        intro s hs
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
        exact Nat.mem_primeFactors.mpr ⟨(hf j hj).1, (hf j hj).2.2.2.1, hDC0⟩

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, the square of the
product of the full powers in `(a + 1) / 2` of its primes `r` that are not 1 modulo `q` and
divide `q ^ (a + 1) - 1` is less than `4 D ^ 3`, `D` the index core.
No published source was checked; novelty not verified. -/
theorem visible_index_part_sq_lt_indexCore {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (∏ r ∈ ((a + 1) / 2).primeFactors.filter
        (fun r => r % q ≠ 1 ∧ r ∣ q ^ (a + 1) - 1),
        r ^ ((a + 1) / 2).factorization r) ^ 2 < 4 * indexCore N q ^ 3 := by
  apply icl_sq_lt h hq hN hqm
  obtain ⟨-, ha4⟩ := icl_special_facts h hq hN hqm
  have hL0 : (a + 1) / 2 ≠ 0 := by omega
  have hLodd : Odd ((a + 1) / 2) := ⟨a / 4, by omega⟩
  have hD0 := indexCore_ne_zero N q
  have hDC0 : indexCore N q * σ 1 (indexCore N q) ≠ 0 :=
    mul_ne_zero hD0 (sigma_pos 1 _ hD0).ne'
  have hdvd : ∏ r ∈ ((a + 1) / 2).primeFactors.filter
        (fun r => r % q ≠ 1 ∧ r ∣ q ^ (a + 1) - 1), r ^ ((a + 1) / 2).factorization r ∣
      ∏ s ∈ (indexCore N q * σ 1 (indexCore N q)).primeFactors, (s - 1) := by
    apply icl_prod_pow_dvd
    · intro r hr
      exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    · intro r hrE
      obtain ⟨hrL, hr1, hrd⟩ := Finset.mem_filter.mp hrE
      have hrp := Nat.prime_of_mem_primeFactors hrL
      have hrdL := Nat.dvd_of_mem_primeFactors hrL
      have hr2 : r ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hLodd) (even_iff_two_dvd.mpr hrdL)
      have hi : 0 < ((a + 1) / 2).factorization r :=
        (hrp.dvd_iff_one_le_factorization hL0).mp hrdL
      obtain ⟨s, hsp, hsq, -, hsDC, hvs, -⟩ :=
        exists_prime_orderOf_factorization_eq_of_level h hq hN hqm hrp hr2 hr1 hrd hi
          (Nat.ordProj_dvd _ r)
      have : Fact s.Prime := ⟨hsp⟩
      have hqs0 : (q : ZMod s) ≠ 0 := fun h0 =>
        hsq ((Nat.prime_dvd_prime_iff_eq hsp hq).mp ((ZMod.natCast_eq_zero_iff q s).mp h0))
      have hrd' : r ^ ((a + 1) / 2).factorization r ∣ orderOf (q : ZMod s) := by
        have := Nat.ordProj_dvd (orderOf (q : ZMod s)) r
        rwa [hvs] at this
      exact (hrd'.trans (ZMod.orderOf_dvd_card_sub_one hqs0)).trans
        (Finset.dvd_prod_of_mem (fun x => x - 1) (Nat.mem_primeFactors.mpr ⟨hsp, hsDC, hDC0⟩))
  calc _ ≤ ∏ s ∈ (indexCore N q * σ 1 (indexCore N q)).primeFactors, (s - 1) :=
        Nat.le_of_dvd (Finset.prod_pos fun s hs => by
          have := (Nat.prime_of_mem_primeFactors hs).two_le; omega) hdvd
    _ ≤ ∏ s ∈ (indexCore N q * σ 1 (indexCore N q)).primeFactors, s :=
        Finset.prod_le_prod fun s _ => Nat.sub_le s 1

end OddPerfect

#print axioms OddPerfect.exists_prime_orderOf_factorization_eq_of_level
#print axioms OddPerfect.two_mul_prime_pow_lt_sigma_indexCore_of_dvd_pow_sub_one
#print axioms OddPerfect.prod_two_mul_prime_pow_add_one_sq_lt_indexCore
#print axioms OddPerfect.visible_index_part_sq_lt_indexCore
