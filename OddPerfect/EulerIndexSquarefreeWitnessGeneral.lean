import OddPerfect.EulerIndexSquarefreeWitnessCount
import OddPerfect.NagellPrime

/-!
# Squarefree Euler index: witness primes without a condition on q + 1

Let N = q^a m^2 be odd perfect with a squarefree Euler index, σ(q^a)/2 = b^2 u with u
squarefree, n = (a + 1)/2. A witness is an odd prime L of σ(q^a) such that the order of q
modulo L is even and, for every odd prime t of L - 1, t does not divide q (q - 1) and L is
not 1 + x + ... + x^(t-1) for an odd prime x. (`EulerIndexSquarefreeWitness` asks the last
condition for every natural number x; here only odd primes x are excluded, so for example
L = 7 = 1 + 2 + 4 is allowed.) Examples: L = 3 when q = 2 mod 3; a Fermat prime of q + 1.

By the landed theorem of Nagell (`NagellPrime`), a prime r of u outside b whose row
r^2 + r + 1 is a power of q has r^2 + r + 1 = q, so there is at most one such prime, and none
when q is not x^2 + x + 1 with x prime. Hence for a finite set W of witnesses and t the
number of common primes of b and u whose row is a power of q:
|W| ≤ 2 t + 2, and |W| ≤ 2 t when q is not x^2 + x + 1 with x prime.
Three witnesses force a common prime with a pure row; so does one witness when q is not
x^2 + x + 1 with x prime. No prime K of q + 1 is needed.

A necessary condition only: a squarefree Euler index is not excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eiswg_even_half {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  omega

private lemma eiswg_sq_mul_squarefree (n : ℕ) :
    ∃ b u : ℕ, n = b ^ 2 * u ∧ Squarefree u := by
  obtain ⟨b, u, h₁, h₂⟩ := exists_sq_mul_squarefree n
  exact ⟨b, u, by solve_by_elim only [Eq.symm, h₁, h₂], by assumption⟩

private lemma eiswg_prod_dvd {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma eiswg_factor_dvd {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    eiswg_prod_dvd (Finset.singleton_subset_iff.mpr hp) f

private lemma eiswg_dvd_prod_iff {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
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
    exact hd.trans (eiswg_factor_dvd f hp)

private lemma eiswg_coprime_of_mul_dvd {x y u : ℕ} (hu : Squarefree u) (hd : x * y ∣ u) :
    Nat.Coprime x y := by
  by_contra hc
  have hg : Nat.gcd x y ≠ 1 := hc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpx := hpg.trans (Nat.gcd_dvd_left x y)
  have hpy := hpg.trans (Nat.gcd_dvd_right x y)
  have hu' : IsUnit p := hu p ((mul_dvd_mul hpx hpy).trans hd)
  exact hp.ne_one (Nat.dvd_one.mp hu'.dvd)

private lemma eiswg_factorization_pos {p n : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.pos_of_ne_zero hp

private lemma eiswg_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma eiswg_odd_weight {p e q w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : Even e) (he0 : e ≠ 0) (hq : q.Prime) (hq4 : q % 4 = 1)
    (hrow : σ 1 (p ^ e) = q ^ w) : Odd w := by
  rcases odd_weight_or_three_pow_four hp hp2 he he0 hq hrow with hw | ⟨_, _, hq11, _⟩
  · exact hw
  · omega

private lemma eiswg_length_lt_sigma {p : ℕ} (hp : p.Prime) {L : ℕ} (hL : 2 ≤ L) :
    L < σ 1 (p ^ (L - 1)) := by
  have hsum (n : ℕ) : n ≤ ∑ j ∈ Finset.range n, p ^ j := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := pow_pos hp.pos n
      omega
  have hlast := Nat.one_lt_pow (show L - 1 ≠ 0 by omega) hp.one_lt
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
  have := hsum (L - 1)
  omega

private lemma eiswg_cofactor_eq_prime {c u L : ℕ} (hu : Squarefree u) (hcu : c ∣ u)
    (hL : L.Prime) (hLc : L ∣ c) (honly : ∀ r, r.Prime → r ∣ c → r = L) : c = L := by
  obtain ⟨k, hk⟩ := hLc
  have hk1 : k = 1 := by
    by_contra hne
    obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hne
    have hrc : r ∣ c := by rw [hk]; exact hrk.mul_left L
    have hLk : L ∣ k := honly r hr hrc ▸ hrk
    have hsq : L * L ∣ c := by rw [hk]; exact mul_dvd_mul (dvd_refl L) hLk
    exact hL.ne_one (Nat.dvd_one.mp (hu L (hsq.trans hcu)).dvd)
  rw [hk, hk1, mul_one]

private lemma eiswg_short_row_dvd {p e t : ℕ} (hp : p.Prime) (ht : t.Prime)
    (htlen : t ∣ e + 1) : σ 1 (p ^ (t - 1)) ∣ σ 1 (p ^ e) := by
  apply ForcingClosed.sigma_prime_pow_dvd_of_dvd hp
  rwa [Nat.sub_add_cancel ht.one_lt.le]

private lemma eiswg_witness_cofactor_impossible {p e q w L : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : Even e) (hq : q.Prime) (hL : L.Prime) (hLq : L ≠ q)
    (hLe : Even (orderOf (q : ZMod L)))
    (hLt : ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
      ¬ t ∣ q * (q - 1) ∧
        ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L)
    (hrow : σ 1 (p ^ e) = q ^ w * L) : False := by
  have hLrow : L ∣ σ 1 (p ^ e) := hrow.symm ▸ dvd_mul_left L (q ^ w)
  rcases (prime_dvd_sigma_prime_pow hp hL hLrow).2 with ⟨-, hlen⟩ | ⟨ho, hde, hdL⟩
  · have hshort : σ 1 (p ^ (L - 1)) ∣ q ^ w * L := by
      rw [← hrow]
      exact eiswg_short_row_dvd hp hL hlen
    have hqnd : ¬ q ∣ σ 1 (p ^ (L - 1)) := by
      intro hd
      rcases prime_dvd_sigma_prime_pow_of_prime_length hp hq hL hd with heq | hmod
      · exact hLq heq.symm
      · have hc : (q : ZMod L) = 1 := by rw [← ZMod.natCast_mod, hmod, Nat.cast_one]
        have hord : orderOf (q : ZMod L) = 1 := orderOf_eq_one_iff.mpr hc
        obtain ⟨j, hj⟩ := hLe
        omega
    have hcop := (hq.coprime_iff_not_dvd.mpr hqnd).symm
    have hd := (hcop.pow_right w).dvd_of_dvd_mul_left hshort
    exact (not_lt_of_ge (Nat.le_of_dvd hL.pos hd)) (eiswg_length_lt_sigma hp hL.two_le)
  · obtain ⟨t, ht, hto⟩ :=
      Nat.exists_prime_and_dvd (show orderOf (p : ZMod L) ≠ 1 by omega)
    have hte := hto.trans hde
    have ht2 : t ≠ 2 := by
      intro ht2
      rw [ht2] at hte
      obtain ⟨j, hj⟩ := he
      omega
    obtain ⟨htnd, hgeom⟩ := hLt t ht ht2 (hto.trans hdL)
    have hshort : σ 1 (p ^ (t - 1)) ∣ q ^ w * L := by
      rw [← hrow]
      exact eiswg_short_row_dvd hp ht hte
    have hqnd : ¬ q ∣ σ 1 (p ^ (t - 1)) := by
      intro hd
      rcases prime_dvd_sigma_prime_pow_of_prime_length hp hq ht hd with heq | hmod
      · apply htnd
        rw [heq]
        exact dvd_mul_right t (t - 1)
      · have hmodEq : 1 ≡ q [MOD t] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt ht.one_lt, hmod]
        have htd : t ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_lt.le).mp hmodEq
        exact htnd (htd.mul_left q)
    have hcop := (hq.coprime_iff_not_dvd.mpr hqnd).symm
    have hd := (hcop.pow_right w).dvd_of_dvd_mul_left hshort
    have hgt := eiswg_length_lt_sigma hp ht.two_le
    have heq : σ 1 (p ^ (t - 1)) = L :=
      ((Nat.dvd_prime hL).mp hd).resolve_left (ne_of_gt (lt_trans ht.one_lt hgt))
    apply hgeom p hp hp2
    rw [← heq, sigma_one_apply_prime_pow hp, Nat.sub_add_cancel ht.one_lt.le]

private lemma eiswg_sigma_ne_zero {p : ℕ} (hp : p.Prime) (a : ℕ) : σ 1 (p ^ a) ≠ 0 :=
  (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'

private lemma eiswg_val_dvd_iff {p k x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    p ^ k ∣ x ↔ k ≤ padicValNat p x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_dvd_iff_le hx

private lemma eiswg_gcd_ne_zero {b u : ℕ} (hb : b ≠ 0) : Nat.gcd b u ≠ 0 := by
  intro hz
  exact hb (Nat.eq_zero_of_zero_dvd (hz ▸ Nat.gcd_dvd_left b u))

private lemma eiswg_mem_common {b u r : ℕ} (hb : b ≠ 0) :
    r ∈ (Nat.gcd b u).primeFactors ↔ r.Prime ∧ r ∣ b ∧ r ∣ u := by
  constructor
  · intro hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    exact ⟨Nat.prime_of_mem_primeFactors hr, hd.trans (Nat.gcd_dvd_left b u),
      hd.trans (Nat.gcd_dvd_right b u)⟩
  · rintro ⟨hr, hrb, hru⟩
    exact Nat.mem_primeFactors.mpr ⟨hr, Nat.dvd_gcd hrb hru, eiswg_gcd_ne_zero hb⟩

private lemma eiswg_sum_card_primeFactors {u : ℕ} (hu : Squarefree u)
    (S : Finset ℕ) (f : ℕ → ℕ) (hd : (∏ x ∈ S, f x) ∣ u) :
    (∑ x ∈ S, (f x).primeFactors.card) = (∏ x ∈ S, f x).primeFactors.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx] at hd ⊢
    have hc := eiswg_coprime_of_mul_dvd hu hd
    rw [Finset.sum_insert hx, hc.primeFactors_mul,
      Finset.card_union_of_disjoint hc.disjoint_primeFactors,
      ih ((dvd_mul_left _ _).trans hd)]

private lemma eiswg_card_biUnion_le (S : Finset ℕ) (F : ℕ → Finset ℕ) :
    (S.biUnion F).card ≤ ∑ x ∈ S, (F x).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have he : (insert x S).biUnion F = F x ∪ S.biUnion F := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨z, rfl | hz, hy⟩
        · exact Or.inl hy
        · exact Or.inr ⟨z, hz, hy⟩
      · rintro (hy | ⟨z, hz, hy⟩)
        · exact ⟨x, Or.inl rfl, hy⟩
        · exact ⟨z, Or.inr hz, hy⟩
    rw [he, Finset.sum_insert hx]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma eiswg_common_row_data {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m))
    (hp : p.Prime) (hpb : p ∣ b) (hpu : p ∣ u) :
    p ≠ 2 ∧ Even (N.factorization p) ∧ 4 ≤ N.factorization p := by
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hpm : p ∣ m := hpu.trans (hmul.symm ▸ dvd_mul_right u b)
  have hpq : p ≠ q := fun he => hqm (he ▸ hpm)
  have hpo := (eiswg_odd_m h hN).of_dvd_nat hpm
  have he := factorization_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hp hpq
  have hbu := eiswg_factorization_pos (Nat.mem_primeFactors.mpr ⟨hp, hpu, hu0⟩)
  have hbb := eiswg_factorization_pos (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb0⟩)
  exact ⟨fun hp2 => hpo.not_two_dvd_nat (hp2 ▸ dvd_refl p),
    ⟨u.factorization p + b.factorization p, by omega⟩, by omega⟩

private lemma eiswg_odd_half_succ {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : Odd ((a + 1) / 2) := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := (mod_four_special h hq (hqa ▸ ha)).2
  rw [hqa] at h4
  exact Nat.odd_iff.mpr (by omega)

private lemma eiswg_count_with_phi3
    {N q a m b u : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ≠ 2 ∧ L ∣ σ 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
        ¬ t ∣ q * (q - 1) ∧
          ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L) :
    W.card ≤ 2 * (((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card +
      (u.primeFactors.filter (fun r => phi3 r = q)).card) := by
  classical
  obtain ⟨hm, hqa, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 := (mod_four_special h hq (hqa ▸ ha)).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  let S := m.primeFactors
  let U := u.primeFactors
  let row (x : ℕ) := σ 1 (x ^ N.factorization x)
  let c (x : ℕ) := ordCompl[q] (row x)
  let g (x : ℕ) := (c x).primeFactors.card
  let P := (Nat.gcd b u).primeFactors.filter (fun x => c x = 1)
  let I := U.filter (fun x => c x ≠ 1)
  let R := U.filter (fun x => phi3 x = q)
  change W.card ≤ 2 * (P.card + R.card)
  have hS : S = U ∪ b.primeFactors := by
    change m.primeFactors = u.primeFactors ∪ b.primeFactors
    rw [hmul, Nat.primeFactors_mul hu0 hb0]
  have hUS : U ⊆ S := by
    rw [hS]
    exact fun _ hx => Finset.mem_union.mpr (Or.inl hx)
  have hdegree {x : ℕ} (hx : x ∈ S) : N.factorization x = 2 * m.factorization x := by
    have hxq : x ≠ q := fun he => hqm (he ▸ Nat.dvd_of_mem_primeFactors hx)
    have he := hfac x hxq
    rw [Nat.factorization_pow] at he
    exact he
  have hEven {x : ℕ} (hx : x ∈ S) : Even (N.factorization x) :=
    ⟨m.factorization x, by have he := hdegree hx; omega⟩
  have hnot2 {x : ℕ} (hx : x ∈ S) : x ≠ 2 := by
    have hxo := (eiswg_odd_m h hN).of_dvd_nat (Nat.dvd_of_mem_primeFactors hx)
    exact fun he => hxo.not_two_dvd_nat (he ▸ dvd_refl x)
  have hpow {x : ℕ} (hx : x ∈ S) (hc : c x = 1) : ∃ w, Odd w ∧ row x = q ^ w := by
    have hp := Nat.prime_of_mem_primeFactors hx
    have he0 : N.factorization x ≠ 0 := by
      have he := hdegree hx
      have hv := eiswg_factorization_pos hx
      omega
    obtain ⟨w, hw⟩ :=
      (ordCompl_eq_one_iff_exists_eq_pow hq (eiswg_sigma_ne_zero hp _)).mp hc
    exact ⟨w, eiswg_odd_weight hp (hnot2 hx) (hEven hx) he0 hq hq4 hw, hw⟩
  /- Every pure row indexed by U is common or has its index in the root set R. -/
  have hpure : U.filter (fun x => c x = 1) ⊆ P ∪ R := by
    intro x hx
    obtain ⟨hxU, hc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp, hxu, -⟩ := Nat.mem_primeFactors.mp hxU
    apply Finset.mem_union.mpr
    by_cases hxb : x ∣ b
    · exact Or.inl (Finset.mem_filter.mpr ⟨(eiswg_mem_common hb0).mpr ⟨hp, hxb, hxu⟩, hc⟩)
    · obtain ⟨w, hodd, hw⟩ := hpow (hUS hxU) hc
      have hr := (sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex
        h hq hN hqm hT hu hJ hp hxu hxb).2
      have hphi : phi3 x = q ^ w := hr.symm.trans hw
      have hwpos : 1 ≤ w := by
        obtain ⟨j, hj⟩ := hodd
        omega
      have hw1 := phi3_eq_prime_pow_exponent hq hp hwpos hphi
      rw [hw1, pow_one] at hphi
      exact Or.inr (Finset.mem_filter.mpr ⟨hxU, hphi⟩)
  have hPI : (U.filter (fun x => c x = 1)).card + I.card = U.card :=
    Finset.card_filter_add_card_filter_not (fun x => c x = 1)
  have hpure_card : (U.filter (fun x => c x = 1)).card ≤ P.card + R.card :=
    (Finset.card_le_card hpure).trans (Finset.card_union_le _ _)
  have hprod : (∏ x ∈ S, c x) = u :=
    (prod_ordCompl_sigma_eq_eulerIndex h hq hN hqm).trans
      (eulerIndex_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ)
  have hcd {x : ℕ} (hx : x ∈ S) : c x ∣ u :=
    hprod ▸ eiswg_factor_dvd c hx
  have hc0 {x : ℕ} (hx : x ∈ S) : c x ≠ 0 := by
    intro he
    exact hu0 (Nat.eq_zero_of_zero_dvd (he ▸ hcd hx))
  have hgpos {x : ℕ} (hx : x ∈ S) (hc : c x ≠ 1) : 1 ≤ g x := by
    obtain ⟨L, hp, hd⟩ := Nat.exists_prime_and_dvd hc
    exact Finset.card_pos.mpr ⟨L, Nat.mem_primeFactors.mpr ⟨hp, hd, hc0 hx⟩⟩
  have hsumg : (∑ x ∈ S, g x) = U.card := by
    change (∑ x ∈ S, (c x).primeFactors.card) = u.primeFactors.card
    have hd : (∏ x ∈ S, c x) ∣ u := by simp [hprod]
    rw [eiswg_sum_card_primeFactors hu S c hd, hprod]
  have hlarge {x L : ℕ} (hx : x ∈ S) (hLW : L ∈ W) (hLx : L ∈ (c x).primeFactors) :
      2 ≤ g x := by
    by_contra hsmall
    have hle : (c x).primeFactors.card ≤ 1 := by
      change ¬ 2 ≤ (c x).primeFactors.card at hsmall
      omega
    obtain ⟨hLp, -, hLsig, hLe, hLt⟩ := hW L hLW
    have hcL : c x = L := by
      apply eiswg_cofactor_eq_prime hu (hcd hx) hLp (Nat.dvd_of_mem_primeFactors hLx)
      intro r hr hrd
      apply Finset.card_le_one.mp hle
      · exact Nat.mem_primeFactors.mpr ⟨hr, hrd, hc0 hx⟩
      · exact hLx
    have hrow := (Nat.ordProj_mul_ordCompl_eq_self (row x) q).symm
    change row x = q ^ (row x).factorization q * c x at hrow
    rw [hcL] at hrow
    exact eiswg_witness_cofactor_impossible (Nat.prime_of_mem_primeFactors hx) (hnot2 hx)
      (hEven hx) hq hLp (prime_dvd_sigma_prime_pow hq hLp hLsig).1 hLe hLt hrow
  have himpure {x : ℕ} (hx : x ∈ S) (hxW : x ∈ W) : c x ≠ 1 := by
    intro hc
    obtain ⟨hp, -, -, horder, -⟩ := hW x hxW
    obtain ⟨w, hw, he⟩ := hpow hx hc
    have hone : (↑(row x) : ZMod x) = 1 := by
      change (↑(σ 1 (x ^ N.factorization x)) : ZMod x) = 1
      rw [sigma_one_apply_prime_pow hp]
      push_cast
      simp [Finset.sum_range_succ']
    rw [he, Nat.cast_pow] at hone
    have htwo : 2 ∣ orderOf (q : ZMod x) := by
      obtain ⟨j, hj⟩ := horder
      exact ⟨j, by omega⟩
    exact hw.not_two_dvd_nat (htwo.trans (orderOf_dvd_of_pow_eq_one hone))
  /- A row covers its cofactor witnesses, and its own witness outside U. -/
  let A (x : ℕ) := (c x).primeFactors.filter (fun L => L ∈ W)
  let F (x : ℕ) := if x ∈ W ∧ x ∉ U then ({x} : Finset ℕ) ∪ A x else A x
  have hcover : W ⊆ S.biUnion F := by
    intro L hLW
    obtain ⟨hLp, hL2, hLsig, -, -⟩ := hW L hLW
    apply Finset.mem_biUnion.mpr
    by_cases hLU : L ∈ U
    · have hLprod : L ∣ ∏ x ∈ S, c x := by
        rw [hprod]
        exact Nat.dvd_of_mem_primeFactors hLU
      obtain ⟨x, hx, hLx⟩ := (eiswg_dvd_prod_iff hLp S c).mp hLprod
      have hLA : L ∈ A x :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hLp, hLx, hc0 hx⟩, hLW⟩
      refine ⟨x, hx, ?_⟩
      by_cases hself : x ∈ W ∧ x ∉ U
      · have hF : F x = ({x} : Finset ℕ) ∪ A x := by simp [F, hself]
        rw [hF]
        exact Finset.mem_union.mpr (Or.inr hLA)
      · have hF : F x = A x := by simp [F, hself]
        rwa [hF]
    · have hLnu : ¬ L ∣ u := fun hd => hLU (Nat.mem_primeFactors.mpr ⟨hLp, hd, hu0⟩)
      have hn2 : ¬ L ∣ 2 :=
        fun hd => hL2 ((Nat.prime_dvd_prime_iff_eq hLp Nat.prime_two).mp hd)
      rw [eiswg_even_half h hq hN hqm, hT] at hLsig
      have hLbu := (hLp.dvd_mul.mp hLsig).resolve_left hn2
      have hLb := hLp.dvd_of_dvd_pow ((hLp.dvd_mul.mp hLbu).resolve_right hLnu)
      have hLS : L ∈ S := by
        rw [hS]
        exact Finset.mem_union.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hLp, hLb, hb0⟩))
      refine ⟨L, hLS, ?_⟩
      have hself : L ∈ W ∧ L ∉ U := ⟨hLW, hLU⟩
      have hF : F L = ({L} : Finset ℕ) ∪ A L := by simp [F, hself]
      rw [hF]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr rfl))
  have hA (x : ℕ) : (A x).card ≤ g x :=
    Finset.card_le_card (fun _ hx => (Finset.mem_filter.mp hx).1)
  /- Reserve two units of capacity for each impure row indexed by U. -/
  let cost (x : ℕ) : ℕ := if x ∈ I then 2 else 0
  have hlocal (x : ℕ) (hx : x ∈ S) : (F x).card + cost x ≤ 2 * g x := by
    by_cases hxu : x ∈ U
    · have hself : ¬ (x ∈ W ∧ x ∉ U) := fun he => he.2 hxu
      have hF : F x = A x := by simp [F, hself]
      rw [hF]
      by_cases hc : c x = 1
      · have hnI : x ∉ I := fun he => (Finset.mem_filter.mp he).2 hc
        have hcost : cost x = 0 := by simp [cost, hnI]
        rw [hcost, Nat.add_zero]
        have hle := hA x
        omega
      · have hxI : x ∈ I := Finset.mem_filter.mpr ⟨hxu, hc⟩
        have hcost : cost x = 2 := by simp [cost, hxI]
        rw [hcost]
        by_cases he : 0 < (A x).card
        · obtain ⟨L, hL⟩ := Finset.card_pos.mp he
          obtain ⟨hLx, hLW⟩ := Finset.mem_filter.mp hL
          have htwo := hlarge hx hLW hLx
          have hle := hA x
          omega
        · have hpos := hgpos hx hc
          omega
    · have hnI : x ∉ I := fun he => hxu (Finset.mem_filter.mp he).1
      have hcost : cost x = 0 := by simp [cost, hnI]
      rw [hcost, Nat.add_zero]
      by_cases hxW : x ∈ W
      · have hself : x ∈ W ∧ x ∉ U := ⟨hxW, hxu⟩
        have hF : F x = ({x} : Finset ℕ) ∪ A x := by simp [F, hself]
        rw [hF]
        have hle : (({x} : Finset ℕ) ∪ A x).card ≤ 1 + (A x).card := by
          simpa only [Finset.card_singleton] using
            (Finset.card_union_le ({x} : Finset ℕ) (A x))
        have hpos := hgpos hx (himpure hx hxW)
        have hleA := hA x
        omega
      · have hself : ¬ (x ∈ W ∧ x ∉ U) := fun he => hxW he.1
        have hF : F x = A x := by simp [F, hself]
        rw [hF]
        have hle := hA x
        omega
  have hSI : S.filter (fun x => x ∈ I) = I := by
    ext x
    constructor
    · exact fun hx => (Finset.mem_filter.mp hx).2
    · intro hx
      exact Finset.mem_filter.mpr ⟨hUS (Finset.mem_filter.mp hx).1, hx⟩
  have hsumcost : (∑ x ∈ S, cost x) = I.card * 2 := by
    change (∑ x ∈ S, if x ∈ I then (2 : ℕ) else 0) = I.card * 2
    rw [← Finset.sum_filter, hSI]
    calc
      (∑ _x ∈ I, (2 : ℕ)) = I.card • (2 : ℕ) := by rw [Finset.sum_const]
      _ = I.card * 2 := by simp
  have hbudget : (∑ x ∈ S, ((F x).card + cost x)) ≤ ∑ x ∈ S, 2 * g x :=
    Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumg, hsumcost] at hbudget
  have hWcard := (Finset.card_le_card hcover).trans (eiswg_card_biUnion_le S F)
  omega

private lemma eiswg_pure_common_dvd {N q a m b u p w : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hp : p.Prime) (hpb : p ∣ b) (hpu : p ∣ u)
    (hrow : σ 1 (p ^ N.factorization p) = q ^ w) :
    p ^ (N.factorization p - 2) ∣ (a + 1) / 2 := by
  have hn : (a + 1) / 2 ≠ 0 := by
    have ho := Nat.odd_iff.mp (eiswg_odd_half_succ h hq hN hqm)
    omega
  apply (eiswg_val_dvd_iff hp hn).mpr
  rw [padicValNat_half_succ_of_pure_common_of_squarefree_eulerIndex
    h hq hN hqm hT hu hJ hp hpb hpu hrow]
  split_ifs <;> omega

private lemma eiswg_exists_pure_common {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hpos : 0 < ((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ (N.factorization p + 1).Prime ∧
      q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧
      ∃ w, Odd w ∧ σ 1 (p ^ N.factorization p) = q ^ w := by
  obtain ⟨hm, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 := (mod_four_special h hq (hqa ▸ ha)).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hb0 : b ≠ 0 := (mul_ne_zero_iff.mp (hmul ▸ hm)).2
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨hpm, hc⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpp, hpb, hpu⟩ := (eiswg_mem_common hb0).mp hpm
  obtain ⟨w, hrow⟩ :=
    (ordCompl_eq_one_iff_exists_eq_pow hq (eiswg_sigma_ne_zero hpp _)).mp hc
  obtain ⟨hp2, he, he4⟩ := eiswg_common_row_data h hq hN hqm hT hu hJ hpp hpb hpu
  have he0 : N.factorization p ≠ 0 := by omega
  have he2 : 2 ≤ N.factorization p := by omega
  exact ⟨p, hpp, hpb, hpu,
    prime_succ_of_sigma_prime_pow_eq_prime_pow hpp hp2 he he0 hq hrow,
    receiver_mod_index_of_pure hpp hp2 he2 hq hrow,
    eiswg_pure_common_dvd h hq hN hqm hT hu hJ hpp hpb hpu hrow,
    w, eiswg_odd_weight hpp hp2 he he0 hq hq4 hrow, hrow⟩

private lemma eiswg_large_exponent {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (htwo : 1 < ((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card) :
    449 ≤ a := by
  let P := (Nat.gcd b u).primeFactors.filter
    (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)
  change 1 < P.card at htwo
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hb0 : b ≠ 0 := (mul_ne_zero_iff.mp (hmul ▸ hm)).2
  have hsquare {p : ℕ} (hp : p ∈ P) : p.Prime ∧ p ^ 2 ∣ (a + 1) / 2 := by
    obtain ⟨hpm, hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hpb, hpu⟩ := (eiswg_mem_common hb0).mp hpm
    obtain ⟨w, hrow⟩ :=
      (ordCompl_eq_one_iff_exists_eq_pow hq (eiswg_sigma_ne_zero hpp _)).mp hc
    obtain ⟨-, -, he4⟩ := eiswg_common_row_data h hq hN hqm hT hu hJ hpp hpb hpu
    have hd := eiswg_pure_common_dvd h hq hN hqm hT hu hJ hpp hpb hpu hrow
    exact ⟨hpp, (pow_dvd_pow p (by omega : 2 ≤ N.factorization p - 2)).trans hd⟩
  obtain ⟨p, hpP, r, hrP, hne⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨hp, hpd⟩ := hsquare hpP
  obtain ⟨hr, hrd⟩ := hsquare hrP
  have ho := eiswg_odd_half_succ h hq hN hqm
  have hn : 0 < (a + 1) / 2 := by
    have hm := Nat.odd_iff.mp ho
    omega
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hpd
    exact ho.not_two_dvd_nat ((dvd_pow_self 2 two_ne_zero).trans hpd)
  have hr2 : r ≠ 2 := by
    intro he
    rw [he] at hrd
    exact ho.not_two_dvd_nat ((dvd_pow_self 2 two_ne_zero).trans hrd)
  have hp3 : 3 ≤ p := by have hle := hp.two_le; omega
  have hr3 : 3 ≤ r := by have hle := hr.two_le; omega
  have hp4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
  have hr4 : r ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hr)
  have hcop : Nat.Coprime p r :=
    hp.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd)
  have hdiv := (hcop.pow 2 2).mul_dvd_of_dvd_of_dvd hpd hrd
  have h15 : 15 ≤ p * r := by
    by_cases hp5 : 5 ≤ p
    · calc
        15 = 5 * 3 := by decide
        _ ≤ p * r := Nat.mul_le_mul hp5 hr3
    · have hr5 : 5 ≤ r := by omega
      calc
        15 = 3 * 5 := by decide
        _ ≤ p * r := Nat.mul_le_mul hp3 hr5
  have h225 : 225 ≤ p ^ 2 * r ^ 2 := by
    calc
      225 = 15 ^ 2 := by decide
      _ ≤ (p * r) ^ 2 := Nat.pow_le_pow_left h15 2
      _ = p ^ 2 * r ^ 2 := mul_pow p r 2
  have hbound := h225.trans (Nat.le_of_dvd hn hdiv)
  omega

/-- Squarefree Euler index, `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, and a finite
set `W` of witness primes `L` (odd primes of `σ(q ^ a)` with even order of `q`, such that every
odd prime `t` of `L - 1` does not divide `q * (q - 1)` and `L` is not `1 + x + ... + x ^ (t - 1)`
for an odd prime `x`): the number of witnesses is at most `2 * t + 2`, with `t` the number of
common primes of `b` and `u` whose row is a power of `q`.
No published source was checked; novelty not verified. -/
theorem card_witnesses_le_two_mul_card_pure_common_add_two
    {N q a m b u : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ≠ 2 ∧ L ∣ σ 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
        ¬ t ∣ q * (q - 1) ∧
          ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L) :
    W.card ≤ 2 * ((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card + 2 := by
  have hcount := eiswg_count_with_phi3 h hq hN hqm hT hu hJ hW
  have hroots : (u.primeFactors.filter (fun r => phi3 r = q)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hxq := (Finset.mem_filter.mp hx).2
    have hyq := (Finset.mem_filter.mp hy).2
    exact phi3_strictMono.injective (hxq.trans hyq.symm)
  omega

/-- In the same setting, if `q` is not `x ^ 2 + x + 1` with `x` prime, the number of witnesses
is at most `2 * t`.
No published source was checked; novelty not verified. -/
theorem card_witnesses_le_two_mul_card_pure_common_of_ne_sq_add_add_one
    {N q a m b u : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hF : ∀ x, x.Prime → x ^ 2 + x + 1 ≠ q)
    (hW : ∀ L ∈ W, L.Prime ∧ L ≠ 2 ∧ L ∣ σ 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
        ¬ t ∣ q * (q - 1) ∧
          ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L) :
    W.card ≤ 2 * ((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card := by
  have hcount := eiswg_count_with_phi3 h hq hN hqm hT hu hJ hW
  have hroots : ¬ 0 < (u.primeFactors.filter (fun r => phi3 r = q)).card := by
    intro hpos
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    obtain ⟨hru, hrq⟩ := Finset.mem_filter.mp hr
    exact hF r (Nat.prime_of_mem_primeFactors hru) hrq
  omega

/-- Three witnesses force a common prime of `b` and `u` whose row is a power of `q`.
No published source was checked; novelty not verified. -/
theorem pure_common_prime_of_squarefree_eulerIndex_of_three_witnesses
    {N q a m b u : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ≠ 2 ∧ L ∣ σ 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
        ¬ t ∣ q * (q - 1) ∧
          ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L)
    (h3 : 3 ≤ W.card) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ (N.factorization p + 1).Prime ∧
      q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧
      ∃ w, Odd w ∧ σ 1 (p ^ N.factorization p) = q ^ w := by
  have hcount := card_witnesses_le_two_mul_card_pure_common_add_two h hq hN hqm hT hu hJ hW
  exact eiswg_exists_pure_common h hq hN hqm hT hu hJ (by omega)

/-- One witness forces a common prime of `b` and `u` whose row is a power of `q` when `q` is
not `x ^ 2 + x + 1` with `x` prime.
No published source was checked; novelty not verified. -/
theorem pure_common_prime_of_squarefree_eulerIndex_of_witness_of_ne_sq_add_add_one
    {N q a m b u : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hF : ∀ x, x.Prime → x ^ 2 + x + 1 ≠ q)
    (hW : ∀ L ∈ W, L.Prime ∧ L ≠ 2 ∧ L ∣ σ 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
        ¬ t ∣ q * (q - 1) ∧
          ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L)
    (h1 : 1 ≤ W.card) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ (N.factorization p + 1).Prime ∧
      q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧
      ∃ w, Odd w ∧ σ 1 (p ^ N.factorization p) = q ^ w := by
  have hcount := card_witnesses_le_two_mul_card_pure_common_of_ne_sq_add_add_one
    h hq hN hqm hT hu hJ hF hW
  exact eiswg_exists_pure_common h hq hN hqm hT hu hJ (by omega)

/-- Three witnesses: `a ≥ 49`.
No published source was checked; novelty not verified. -/
theorem forty_nine_le_of_squarefree_eulerIndex_of_three_witnesses
    {N q a m : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ≠ 2 ∧ L ∣ σ 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
        ¬ t ∣ q * (q - 1) ∧
          ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L)
    (h3 : 3 ≤ W.card) :
    49 ≤ a := by
  obtain ⟨b, u, hT, hu⟩ := eiswg_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, hp, hpb, hpu, -, -, hd, w, hw, hrow⟩ :=
    pure_common_prime_of_squarefree_eulerIndex_of_three_witnesses h hq hN hqm hT hu hJ hW h3
  obtain ⟨hp2, he, he4⟩ := eiswg_common_row_data h hq hN hqm hT hu hJ hp hpb hpu
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hn : 0 < (a + 1) / 2 := by
    have := Nat.odd_iff.mp ha
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hn25 : 25 ≤ (a + 1) / 2 := by
    by_cases he6 : 6 ≤ N.factorization p
    · have hp4 : p ^ 4 ∣ (a + 1) / 2 :=
        (pow_dvd_pow p (by omega : 4 ≤ N.factorization p - 2)).trans hd
      have h81 : 81 ≤ p ^ 4 := Nat.pow_le_pow_left hp3 4
      have := h81.trans (Nat.le_of_dvd hn hp4)
      omega
    have heq : N.factorization p = 4 := by
      obtain ⟨j, hj⟩ := he
      omega
    have hp_ne3 : p ≠ 3 := by
      intro hp_eq
      rw [heq, hp_eq] at hrow
      have h121 : σ 1 (3 ^ 4) = 11 ^ 2 := by
        rw [sigma_one_apply_prime_pow Nat.prime_three]
        norm_num [Finset.sum_range_succ]
      have hw0 : w ≠ 0 := by
        obtain ⟨j, hj⟩ := hw
        omega
      have hd11 : q ∣ 11 ^ 2 := (h121.symm.trans hrow) ▸ dvd_pow_self q hw0
      have hq11 : q = 11 :=
        (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow hd11)
      have hq4 := (mod_four_special h hq (hqa ▸ ha)).1
      omega
    have hp_ne4 : p ≠ 4 := fun hp_eq => (by decide : ¬ Nat.Prime 4) (hp_eq ▸ hp)
    have hp5 : 5 ≤ p := by omega
    have hp_sq : p ^ 2 ∣ (a + 1) / 2 :=
      (pow_dvd_pow p (by omega : 2 ≤ N.factorization p - 2)).trans hd
    exact (show 25 ≤ p ^ 2 from Nat.pow_le_pow_left hp5 2).trans (Nat.le_of_dvd hn hp_sq)
  omega

/-- Five witnesses: `a ≥ 449`.
No published source was checked; novelty not verified. -/
theorem four_hundred_forty_nine_le_of_squarefree_eulerIndex_of_five_witnesses
    {N q a m : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ≠ 2 ∧ L ∣ σ 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
        ¬ t ∣ q * (q - 1) ∧
          ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L)
    (h5 : 5 ≤ W.card) :
    449 ≤ a := by
  obtain ⟨b, u, hT, hu⟩ := eiswg_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  have hcount := card_witnesses_le_two_mul_card_pure_common_add_two h hq hN hqm hT hu hJ hW
  exact eiswg_large_exponent h hq hN hqm hT hu hJ (by omega)

/-- Three witnesses and `q` not `x ^ 2 + x + 1` with `x` prime: `a ≥ 449`.
No published source was checked; novelty not verified. -/
theorem four_hundred_forty_nine_le_of_three_witnesses_of_ne_sq_add_add_one
    {N q a m : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m))
    (hF : ∀ x, x.Prime → x ^ 2 + x + 1 ≠ q)
    (hW : ∀ L ∈ W, L.Prime ∧ L ≠ 2 ∧ L ∣ σ 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
        ¬ t ∣ q * (q - 1) ∧
          ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L)
    (h3 : 3 ≤ W.card) :
    449 ≤ a := by
  obtain ⟨b, u, hT, hu⟩ := eiswg_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  have hcount := card_witnesses_le_two_mul_card_pure_common_of_ne_sq_add_add_one
    h hq hN hqm hT hu hJ hF hW
  exact eiswg_large_exponent h hq hN hqm hT hu hJ (by omega)

end OddPerfect

#print axioms OddPerfect.card_witnesses_le_two_mul_card_pure_common_add_two
#print axioms OddPerfect.card_witnesses_le_two_mul_card_pure_common_of_ne_sq_add_add_one
#print axioms OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_three_witnesses
#print axioms OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_witness_of_ne_sq_add_add_one
#print axioms OddPerfect.forty_nine_le_of_squarefree_eulerIndex_of_three_witnesses
#print axioms OddPerfect.four_hundred_forty_nine_le_of_squarefree_eulerIndex_of_five_witnesses
#print axioms OddPerfect.four_hundred_forty_nine_le_of_three_witnesses_of_ne_sq_add_add_one
