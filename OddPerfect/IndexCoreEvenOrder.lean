import OddPerfect.IndexCoreMass

/-!
# The index core: an identity over the primes of even order

Setting as in IndexCore. Let S be the set of primes s ≠ q dividing D·σ(D) for which q
has even order modulo s. Then 2·∏_{s ∈ S} s^(v_s(D)) ≡ ∏_{s ∈ S} s^(v_s(σ(D))) modulo q. The
special exponent does not occur in the identity: it is a necessary condition on the pair
(D, q). In particular S is not empty. Statements about a hypothetical odd perfect number;
nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma iceo_zmod_pow_prime_pow {q : ℕ} [Fact q.Prime] (x : ZMod q) (j : ℕ) :
    x ^ (q ^ j) = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private lemma iceo_succ_eq_ordCompl_mul_pow (q e : ℕ) :
    e + 1 = ordCompl[q] (e + 1) * q ^ (e + 1).factorization q := by
  rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]

private lemma iceo_factorization_prod_apply (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).factorization q = ∑ p ∈ s, (f p).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ r ∈ s, f r ≠ 0 := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul (hf p (Finset.mem_insert_self p s)) (Finset.prod_ne_zero_iff.mpr hs),
      Finsupp.add_apply, ih hs]

/-- The valuation of the index core at a prime `s ≠ q`. -/
private lemma iceo_factorization_indexCore {N q s : ℕ} (hsq : s ≠ q) :
    (indexCore N q).factorization s = ordCompl[q] (N.factorization s + 1) - 1 := by
  have hpr : ∀ p ∈ N.primeFactors.erase q, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  rw [indexCore, iceo_factorization_prod_apply _ _ _ fun p hp => pow_ne_zero _ (hpr p hp).ne_zero]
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

/-- The geometric sum identity in `ℕ`. -/
private lemma iceo_geom_nat (u n : ℕ) (hu : 1 ≤ u) :
    (∑ i ∈ Finset.range n, u ^ i) * (u - 1) = u ^ n - 1 := by
  have h1 : 1 ≤ u ^ n := Nat.one_le_pow _ _ hu
  zify [hu, h1]
  exact geom_sum_mul (u : ℤ) n

/-- `(q - 1) (2 H) = (q ^ L - 1) (q ^ L + 1)` for `H = σ(q ^ (2 L - 1)) / 2`. -/
private lemma iceo_sigma_two_mul {q L : ℕ} (hq : q.Prime) (hqo : Odd q) (hL : 1 ≤ L) :
    (q - 1) * (2 * (σ 1 (q ^ (2 * L - 1)) / 2)) = (q ^ L - 1) * (q ^ L + 1) := by
  rw [sigma_one_apply_prime_pow hq, show 2 * L - 1 + 1 = 2 * L by omega]
  have h2 : 2 ∣ ∑ i ∈ Finset.range (2 * L), q ^ i := by
    rw [Nat.dvd_iff_mod_eq_zero, Finset.sum_nat_mod]
    have : ∀ i ∈ Finset.range (2 * L), q ^ i % 2 = 1 := fun i _ => by
      simp [Nat.pow_mod, Nat.odd_iff.mp hqo]
    rw [Finset.sum_congr rfl this]
    simp
  rw [Nat.mul_div_cancel' h2, mul_comm, iceo_geom_nat q _ hq.one_le]
  have hA : 1 ≤ q ^ L := Nat.one_le_pow _ _ hq.pos
  rw [two_mul, pow_add]
  generalize q ^ L = A at hA ⊢
  have hAA : 1 ≤ A * A := by nlinarith
  zify [hA, hAA]
  ring

/-- Basic facts of the Euler form. -/
private lemma iceo_facts {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    q % 4 = 1 ∧ a % 4 = 1 ∧ (σ 1 (q ^ a) / 2) * eulerIndex q a m = m ^ 2 ∧
      eulerIndex q a m ≠ 0 ∧ σ 1 (q ^ a) / 2 ≠ 0 := by
  obtain ⟨hm, hfac, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := special_mod_four h hq (hfac ▸ ha)
  rw [hfac] at h4
  have hJ3 := three_le_eulerIndex h hq hN hqm
  have he : (σ 1 (q ^ a) / 2) * eulerIndex q a m = m ^ 2 := by
    rw [sigma_special_div_two h hq hN hqm]
    exact Nat.div_mul_cancel (eulerIndex_dvd_sq h hq hN hqm)
  have hm2 : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm) 2
  refine ⟨h4.1, h4.2, he, by omega, fun h0 => ?_⟩
  rw [h0, zero_mul] at he
  omega

/-- The arithmetic core of the identity, with abstract `H`, `D`, `C` and `S`. -/
private lemma iceo_main {q L E H D C : ℕ} {S : Finset ℕ} (hq : q.Prime) (hL : Odd L)
    (hE : q ^ L + 1 = 2 * E) (hEo : E % 2 = 1)
    (hid : (q - 1) * (2 * H) = (q ^ L - 1) * (q ^ L + 1)) (hH0 : H ≠ 0)
    (h1 : ∀ s, s.Prime → s ≠ q → (s : ZMod q) ^ D.factorization s =
      (s : ZMod q) ^ H.factorization s * (s : ZMod q) ^ C.factorization s)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ q ∧ x ∣ D * C ∧ Even (orderOf (q : ZMod x))) :
    (2 : ZMod q) * ∏ s ∈ S, (s : ZMod q) ^ D.factorization s =
      ∏ s ∈ S, (s : ZMod q) ^ C.factorization s := by
  have hL1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ hq.pos
  have hE0 : E ≠ 0 := by omega
  have hid' : (q - 1) * H = (q ^ L - 1) * E := by
    rw [hE] at hid
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
    calc 2 * ((q - 1) * H) = (q - 1) * (2 * H) := mul_left_comm _ _ _
      _ = (q ^ L - 1) * (2 * E) := hid
      _ = 2 * ((q ^ L - 1) * E) := mul_left_comm _ _ _
  -- a prime factor of `E` is odd, divides `q ^ L + 1` and not `q ^ L - 1`
  have hEx : ∀ x, x.Prime → x ∣ E → x ≠ 2 ∧ x ∣ q ^ L + 1 ∧ ¬ x ∣ q ^ L - 1 := by
    intro x hx hxE
    have hx2 : x ≠ 2 := by
      rintro rfl
      omega
    have hx1 : x ∣ q ^ L + 1 := by rw [hE]; exact hxE.mul_left 2
    refine ⟨hx2, hx1, fun hxm => hx2 ?_⟩
    have h2 : x ∣ (q ^ L + 1) - (q ^ L - 1) := Nat.dvd_sub hx1 hxm
    rw [show q ^ L + 1 - (q ^ L - 1) = 2 by omega] at h2
    exact (Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).mp h2
  -- a prime factor of `E` has even order of `q`
  have hEven : ∀ x, x.Prime → x ∣ E → Even (orderOf (q : ZMod x)) := by
    intro x hx hxE
    obtain ⟨hx2, hx1, -⟩ := hEx x hx hxE
    have hz : (q : ZMod x) ^ L + 1 = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ _).mpr hx1
      push_cast at this
      exact this
    have hneg : (q : ZMod x) ^ L = -1 := by linear_combination hz
    have h2L : (q : ZMod x) ^ (2 * L) = 1 := by
      rw [pow_mul', hneg]
      norm_num
    by_contra hodd
    have hd : orderOf (q : ZMod x) ∣ L :=
      (Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hodd)).dvd_of_dvd_mul_left
        (orderOf_dvd_of_pow_eq_one h2L)
    rw [orderOf_dvd_iff_pow_eq_one.mp hd] at hz
    have h2 : ((2 : ℕ) : ZMod x) = 0 := by
      push_cast
      linear_combination hz
    exact hx2 ((Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h2))
  -- a prime with even order of `q` dividing `H` divides `E`
  have hstep3 : ∀ x, x.Prime → Even (orderOf (q : ZMod x)) → x ∣ H → x ∣ E := by
    intro x hx hev hxH
    have hdiv : x ∣ (q ^ L - 1) * E := by rw [← hid']; exact hxH.mul_left _
    rcases (Nat.Prime.dvd_mul hx).mp hdiv with hm | hE'
    · exfalso
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hm
      rw [Nat.cast_sub hL1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
      obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one hz
      exact Nat.not_even_iff_odd.mpr hL (by rw [hc]; exact hev.mul_right c)
    · exact hE'
  -- the valuations of `H` and `E` agree at the primes of `E`
  have hval : ∀ x, x.Prime → x ∣ E → H.factorization x = E.factorization x := by
    intro x hx hxE
    obtain ⟨-, -, hxm⟩ := hEx x hx hxE
    have hxq : ¬ x ∣ q - 1 := fun hd => hxm (hd.trans (by
      simpa only [pow_one] using
        (Nat.pow_sub_one_dvd_pow_sub_one_iff hq.one_lt).mpr (one_dvd L)))
    have hq1 : q - 1 ≠ 0 := by have := hq.two_le; omega
    have hm0 : q ^ L - 1 ≠ 0 := fun h0 => hxm (by rw [h0]; exact dvd_zero x)
    have := congrArg (fun n => n.factorization x) hid'
    simp only [Nat.factorization_mul hq1 hH0, Nat.factorization_mul hm0 hE0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hxq, Nat.factorization_eq_zero_of_not_dvd hxm,
      zero_add] at this
    exact this
  have hqE : ¬ q ∣ E := fun hd => by
    have h1' : q ∣ q ^ L + 1 := by rw [hE]; exact hd.mul_left 2
    have h2' : q ∣ q ^ L := dvd_pow_self q hL.pos.ne'
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h2').mp h1'))
  have hEprod : (E : ZMod q) = ∏ x ∈ E.primeFactors, (x : ZMod q) ^ H.factorization x := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hE0]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Nat.cast_pow, hval x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx)]
  have hU1 : ∀ x ∈ S ∪ E.primeFactors, x ∉ S → (x : ZMod q) ^ H.factorization x = 1 := by
    intro x hx hxS
    have hxP : x ∈ E.primeFactors := (Finset.mem_union.mp hx).resolve_left hxS
    have hxp := Nat.prime_of_mem_primeFactors hxP
    have hxE := Nat.dvd_of_mem_primeFactors hxP
    have hxq : x ≠ q := fun he => hqE (by rw [← he]; exact hxE)
    have hnd : ¬ x ∣ D * C := fun hd => hxS ((hS x).mpr ⟨hxp, hxq, hd, hEven x hxp hxE⟩)
    have hD0 : D.factorization x = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd => hnd (hd.mul_right C)
    have hC0 : C.factorization x = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd => hnd (hd.mul_left D)
    have := h1 x hxp hxq
    simp only [hD0, hC0, pow_zero, mul_one] at this
    exact this.symm
  have hU2 : ∀ x ∈ S ∪ E.primeFactors, x ∉ E.primeFactors →
      (x : ZMod q) ^ H.factorization x = 1 := by
    intro x hx hxP
    have hxS : x ∈ S := (Finset.mem_union.mp hx).resolve_right hxP
    obtain ⟨hxp, -, -, hev⟩ := (hS x).mp hxS
    have hH : H.factorization x = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hxP (Nat.mem_primeFactors.mpr ⟨hxp, hstep3 x hxp hev hd, hE0⟩)
    rw [hH, pow_zero]
  have hsub : ∏ x ∈ S, (x : ZMod q) ^ H.factorization x =
      ∏ x ∈ E.primeFactors, (x : ZMod q) ^ H.factorization x :=
    (Finset.prod_subset Finset.subset_union_left hU1).trans
      (Finset.prod_subset Finset.subset_union_right hU2).symm
  have h2E : (2 : ZMod q) * (E : ZMod q) = 1 := by
    have := congrArg (fun n : ℕ => (n : ZMod q)) hE
    push_cast at this
    rw [ZMod.natCast_self, zero_pow hL.pos.ne', zero_add] at this
    exact this.symm
  have hS1 : ∀ s ∈ S, (s : ZMod q) ^ D.factorization s =
      (s : ZMod q) ^ H.factorization s * (s : ZMod q) ^ C.factorization s := fun s hs => by
    obtain ⟨hp, hne, -, -⟩ := (hS s).mp hs
    exact h1 s hp hne
  rw [Finset.prod_congr rfl hS1, Finset.prod_mul_distrib, ← mul_assoc, hsub, ← hEprod, h2E,
    one_mul]

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, `q ∤ m`, and every
prime `s ≠ q`: modulo `q`, `s` raised to its valuation in the index core equals `s` raised to
its valuation in `σ(q ^ a) / 2` times `s` raised to its valuation in `σ` of the index core.
No published source was checked; novelty not verified. -/
theorem zmod_pow_factorization_indexCore_eq {N q a m s : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hs : s.Prime) (hsq : s ≠ q) :
    (s : ZMod q) ^ (indexCore N q).factorization s =
      (s : ZMod q) ^ (σ 1 (q ^ a) / 2).factorization s *
        (s : ZMod q) ^ (σ 1 (indexCore N q)).factorization s := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨-, -, hHJ, hJ0, hH0⟩ := iceo_facts h hq hN hqm
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  by_cases hs1 : s % q = 1
  · have hu : (s : ZMod q) = 1 := by rw [← ZMod.natCast_mod, hs1, Nat.cast_one]
    simp only [hu, one_pow, mul_one]
  · have hJC := factorization_eulerIndex_eq_sigma_indexCore h hq hN hqm hs hsq hs1
    have hm2 : (m ^ 2).factorization s =
        (σ 1 (q ^ a) / 2).factorization s + (eulerIndex q a m).factorization s := by
      rw [← hHJ, Nat.factorization_mul hH0 hJ0, Finsupp.add_apply]
    rw [← hJC, ← pow_add, ← hm2, ← hfac s hsq, iceo_factorization_indexCore hsq]
    have hu0 : (s : ZMod q) ≠ 0 := fun hz =>
      hsq ((Nat.prime_dvd_prime_iff_eq hq hs).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)).symm
    have ht : 0 < ordCompl[q] (N.factorization s + 1) := Nat.ordCompl_pos q (Nat.succ_ne_zero _)
    have he := iceo_succ_eq_ordCompl_mul_pow q (N.factorization s)
    generalize ordCompl[q] (N.factorization s + 1) = t at he ht ⊢
    have hpows : (s : ZMod q) ^ (N.factorization s + 1) = (s : ZMod q) ^ (t - 1 + 1) := by
      rw [he, pow_mul, iceo_zmod_pow_prime_pow, Nat.sub_add_cancel ht]
    exact mul_right_cancel₀ hu0 (by simpa only [pow_succ] using hpows.symm)

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q` and `q ∤ m`, let `D`
be the index core and `S` the set of primes `s ≠ q` dividing `D σ(D)` for which `q` has even
order modulo `s`. Then, modulo `q`, twice the product over `S` of `s` raised to its valuation in
`D` equals the product over `S` of `s` raised to its valuation in `σ(D)`.
No published source was checked; novelty not verified. -/
theorem two_mul_prod_even_order_indexCore {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (2 : ZMod q) *
        ∏ s ∈ ((indexCore N q * σ 1 (indexCore N q)).primeFactors.erase q).filter
          (fun s => Even (orderOf (q : ZMod s))),
          (s : ZMod q) ^ (indexCore N q).factorization s =
      ∏ s ∈ ((indexCore N q * σ 1 (indexCore N q)).primeFactors.erase q).filter
        (fun s => Even (orderOf (q : ZMod s))),
        (s : ZMod q) ^ (σ 1 (indexCore N q)).factorization s := by
  obtain ⟨hq4, ha4, -, -, hH0⟩ := iceo_facts h hq hN hqm
  have hL : Odd ((a + 1) / 2) := ⟨a / 4, by omega⟩
  have hp4 : q ^ ((a + 1) / 2) % 4 = 1 := by rw [Nat.pow_mod, hq4]; simp
  have hid := iceo_sigma_two_mul hq (Nat.odd_iff.mpr (by omega)) hL.pos
  rw [show 2 * ((a + 1) / 2) - 1 = a by omega] at hid
  have hD0 := indexCore_ne_zero N q
  have hDC : indexCore N q * σ 1 (indexCore N q) ≠ 0 := mul_ne_zero hD0 (sigma_pos 1 _ hD0).ne'
  refine iceo_main hq hL (E := (q ^ ((a + 1) / 2) + 1) / 2) (by omega) (by omega) hid hH0
    (fun s hs hsq => zmod_pow_factorization_indexCore_eq h hq hN hqm hs hsq) fun x => ?_
  rw [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hne, hp, hd, -⟩, hev⟩
    exact ⟨hp, hne, hd, hev⟩
  · rintro ⟨hp, hne, hd, hev⟩
    exact ⟨⟨hne, hp, hd, hDC⟩, hev⟩

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q` and `q ∤ m`, some prime
`s ≠ q` divides `D σ(D)`, `D` the index core, and `q` has even order modulo `s`.
No published source was checked; novelty not verified. -/
theorem exists_prime_even_order_dvd_indexCore_mul_sigma {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    ∃ s, s.Prime ∧ s ≠ q ∧ s ∣ indexCore N q * σ 1 (indexCore N q) ∧
      Even (orderOf (q : ZMod s)) := by
  have : Fact q.Prime := ⟨hq⟩
  by_contra hno
  have hempty : ((indexCore N q * σ 1 (indexCore N q)).primeFactors.erase q).filter
      (fun s => Even (orderOf (q : ZMod s))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx hev
    rw [Finset.mem_erase, Nat.mem_primeFactors] at hx
    exact hno ⟨x, hx.2.1, hx.1, hx.2.2.1, hev⟩
  have h2 := two_mul_prod_even_order_indexCore h hq hN hqm
  rw [hempty, Finset.prod_empty, Finset.prod_empty, mul_one] at h2
  have h1 : (1 : ZMod q) = 0 := by linear_combination h2
  exact one_ne_zero h1

end OddPerfect

#print axioms OddPerfect.zmod_pow_factorization_indexCore_eq
#print axioms OddPerfect.two_mul_prod_even_order_indexCore
#print axioms OddPerfect.exists_prime_even_order_dvd_indexCore_mul_sigma
