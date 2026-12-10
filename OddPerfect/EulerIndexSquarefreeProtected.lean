import OddPerfect.EulerIndexSquarefreeWitnessGeneral

/-!
# Squarefree Euler index: protected primes

Let N = q^a m^2 be odd perfect with a squarefree Euler index, σ(q^a)/2 = b^2 u with u
squarefree, n = (a + 1)/2. Call a prime L of m protected when its own row σ(L^e) is not a
power of q and no row of a prime of m equals q^w L. For a finite set W of protected primes,
t the number of common primes of b and u whose row is a power of q, and s the number of
primes of u outside b whose row is a power of q:
|W| ≤ 2 (t + s), and s ≤ 1 (by the landed theorem of Nagell).

Two ways to check the two conditions:
* a row σ(x^e) of a prime x with e even is never q^w L when q % L ≠ 1 and every odd prime t of
  L - 1 satisfies: t does not divide q (q - 1), and 1 + x + ... + x^(t-1) ≠ L;
* the row of a prime of m outside n is never a power of q.

So the odd primes L of σ(q^a) outside n that pass the test are protected, whatever the
parity of the order of q modulo L (`EulerIndexSquarefreeWitnessGeneral` asks for an even
order).

A necessary condition only: a squarefree Euler index is not excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eisp_even_half {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  omega

private lemma eisp_sq_mul_squarefree (n : ℕ) :
    ∃ b u : ℕ, n = b ^ 2 * u ∧ Squarefree u := by
  obtain ⟨b, u, h₁, h₂⟩ := exists_sq_mul_squarefree n
  exact ⟨b, u, by solve_by_elim only [Eq.symm, h₁, h₂], by assumption⟩

private lemma eisp_prod_dvd {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma eisp_factor_dvd {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    eisp_prod_dvd (Finset.singleton_subset_iff.mpr hp) f

private lemma eisp_dvd_prod_iff {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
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
    exact hd.trans (eisp_factor_dvd f hp)

private lemma eisp_coprime_of_mul_dvd {x y u : ℕ} (hu : Squarefree u) (hd : x * y ∣ u) :
    Nat.Coprime x y := by
  by_contra hc
  have hg : Nat.gcd x y ≠ 1 := hc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpx := hpg.trans (Nat.gcd_dvd_left x y)
  have hpy := hpg.trans (Nat.gcd_dvd_right x y)
  have hu' : IsUnit p := hu p ((mul_dvd_mul hpx hpy).trans hd)
  exact hp.ne_one (Nat.dvd_one.mp hu'.dvd)

private lemma eisp_factorization_pos {p n : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.pos_of_ne_zero hp

private lemma eisp_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma eisp_odd_weight {p e q w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : Even e) (he0 : e ≠ 0) (hq : q.Prime) (hq4 : q % 4 = 1)
    (hrow : σ 1 (p ^ e) = q ^ w) : Odd w := by
  rcases odd_weight_or_three_pow_four hp hp2 he he0 hq hrow with hw | ⟨_, _, hq11, _⟩
  · exact hw
  · omega

private lemma eisp_length_lt_sigma {p : ℕ} (hp : p.Prime) {L : ℕ} (hL : 2 ≤ L) :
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

private lemma eisp_cofactor_eq_prime {c u L : ℕ} (hu : Squarefree u) (hcu : c ∣ u)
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

private lemma eisp_short_row_dvd {p e t : ℕ} (hp : p.Prime) (ht : t.Prime)
    (htlen : t ∣ e + 1) : σ 1 (p ^ (t - 1)) ∣ σ 1 (p ^ e) := by
  apply ForcingClosed.sigma_prime_pow_dvd_of_dvd hp
  rwa [Nat.sub_add_cancel ht.one_lt.le]

private lemma eisp_sigma_ne_zero {p : ℕ} (hp : p.Prime) (a : ℕ) : σ 1 (p ^ a) ≠ 0 :=
  (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'

private lemma eisp_val_dvd_iff {p k x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    p ^ k ∣ x ↔ k ≤ padicValNat p x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_dvd_iff_le hx

private lemma eisp_gcd_ne_zero {b u : ℕ} (hb : b ≠ 0) : Nat.gcd b u ≠ 0 := by
  intro hz
  exact hb (Nat.eq_zero_of_zero_dvd (hz ▸ Nat.gcd_dvd_left b u))

private lemma eisp_mem_common {b u r : ℕ} (hb : b ≠ 0) :
    r ∈ (Nat.gcd b u).primeFactors ↔ r.Prime ∧ r ∣ b ∧ r ∣ u := by
  constructor
  · intro hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    exact ⟨Nat.prime_of_mem_primeFactors hr, hd.trans (Nat.gcd_dvd_left b u),
      hd.trans (Nat.gcd_dvd_right b u)⟩
  · rintro ⟨hr, hrb, hru⟩
    exact Nat.mem_primeFactors.mpr ⟨hr, Nat.dvd_gcd hrb hru, eisp_gcd_ne_zero hb⟩

private lemma eisp_sum_card_primeFactors {u : ℕ} (hu : Squarefree u)
    (S : Finset ℕ) (f : ℕ → ℕ) (hd : (∏ x ∈ S, f x) ∣ u) :
    (∑ x ∈ S, (f x).primeFactors.card) = (∏ x ∈ S, f x).primeFactors.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx] at hd ⊢
    have hc := eisp_coprime_of_mul_dvd hu hd
    rw [Finset.sum_insert hx, hc.primeFactors_mul,
      Finset.card_union_of_disjoint hc.disjoint_primeFactors,
      ih ((dvd_mul_left _ _).trans hd)]

private lemma eisp_card_biUnion_le (S : Finset ℕ) (F : ℕ → Finset ℕ) :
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

private lemma eisp_common_row_data {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m))
    (hp : p.Prime) (hpb : p ∣ b) (hpu : p ∣ u) :
    p ≠ 2 ∧ Even (N.factorization p) ∧ 4 ≤ N.factorization p := by
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hpm : p ∣ m := hpu.trans (hmul.symm ▸ dvd_mul_right u b)
  have hpq : p ≠ q := fun he => hqm (he ▸ hpm)
  have hpo := (eisp_odd_m h hN).of_dvd_nat hpm
  have he := factorization_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hp hpq
  have hbu := eisp_factorization_pos (Nat.mem_primeFactors.mpr ⟨hp, hpu, hu0⟩)
  have hbb := eisp_factorization_pos (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb0⟩)
  exact ⟨fun hp2 => hpo.not_two_dvd_nat (hp2 ▸ dvd_refl p),
    ⟨u.factorization p + b.factorization p, by omega⟩, by omega⟩

private lemma eisp_odd_half_succ {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : Odd ((a + 1) / 2) := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := (mod_four_special h hq (hqa ▸ ha)).2
  rw [hqa] at h4
  exact Nat.odd_iff.mpr (by omega)

private lemma eisp_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 :=
  fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

private lemma eisp_padic_eq_factorization {p x : ℕ} (hp : p.Prime) :
    padicValNat p x = x.factorization p := by
  rw [Nat.factorization_def _ hp, Nat.padicValNat_def]

private lemma eisp_padic_zero {p x : ℕ} (hd : ¬ p ∣ x) : padicValNat p x = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hd

private lemma eisp_mod_ne_one_of_dvd_sigma {N q a m L : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hL : L.Prime) (hL2 : L ≠ 2) (hLsig : L ∣ σ 1 (q ^ a))
    (hLn : ¬ L ∣ (a + 1) / 2) : q % L ≠ 1 := by
  intro hq1
  rcases (prime_dvd_sigma_prime_pow hq hL hLsig).2 with ⟨_, hlen⟩ | ⟨hord, _, _⟩
  · have ha := (EqSupport.euler_frame h hq hN hqm).2.2.1
    have hhalf : a + 1 = 2 * ((a + 1) / 2) := by
      have := Nat.odd_iff.mp ha
      omega
    rw [hhalf] at hlen
    exact hLn ((hL.dvd_mul.mp hlen).resolve_left (eisp_not_dvd_two hL hL2))
  · have hc : (q : ZMod L) = 1 := by rw [← ZMod.natCast_mod, hq1, Nat.cast_one]
    have he := orderOf_eq_one_iff.mpr hc
    omega

private lemma eisp_pure_bare_eq_phi3 {N q a m b u x : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hx : x.Prime) (hxu : x ∣ u) (hxb : ¬ x ∣ b)
    (hc : ordCompl[q] (σ 1 (x ^ N.factorization x)) = 1) :
    phi3 x = q := by
  obtain ⟨w, hw⟩ := (ordCompl_eq_one_iff_exists_eq_pow hq (eisp_sigma_ne_zero hx _)).mp hc
  have hr := (sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex
    h hq hN hqm hT hu hJ hx hxu hxb).2
  have hphi : phi3 x = q ^ w := hr.symm.trans hw
  have hwpos : 1 ≤ w := by
    by_contra hn
    rw [show w = 0 by omega, pow_zero] at hphi
    have hxp := hx.pos
    unfold phi3 at hphi
    omega
  have hw1 := phi3_eq_prime_pow_exponent hq hx hwpos hphi
  rwa [hw1, pow_one] at hphi

/-- Row test. Let `x`, `q`, `L` be primes, `L ≠ q`, `q % L ≠ 1`, `e` even.
If every odd prime `t` of `L - 1` satisfies: `t` does not divide `q * (q - 1)` and
`1 + x + ... + x ^ (t - 1) ≠ L`, then `σ(x ^ e) ≠ q ^ w * L`.
No published source was checked; novelty not verified. -/
theorem sigma_prime_pow_ne_prime_pow_mul_of_repunit_test {x e q w L : ℕ}
    (hx : x.Prime) (he : Even e) (hq : q.Prime) (hL : L.Prime) (hLq : L ≠ q)
    (hq1 : q % L ≠ 1)
    (hLt : ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
      ¬ t ∣ q * (q - 1) ∧ ∑ i ∈ Finset.range t, x ^ i ≠ L) :
    σ 1 (x ^ e) ≠ q ^ w * L := by
  have hL2 : L ≠ 2 := by
    intro hEq
    have hq2 : 2 ∣ q := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [hEq] at hq1
      omega
    exact hLq (hEq.trans ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hq2))
  intro hrow
  have hLge : 2 ≤ L := (lt_of_le_of_ne hL.two_le hL2.symm).le
  have hLrow : L ∣ σ 1 (x ^ e) := hrow.symm ▸ dvd_mul_left L (q ^ w)
  rcases (prime_dvd_sigma_prime_pow hx hL hLrow).2 with ⟨-, hlen⟩ | ⟨ho, hde, hdL⟩
  · have hshort : σ 1 (x ^ (L - 1)) ∣ q ^ w * L := by
      rw [← hrow]
      exact eisp_short_row_dvd hx hL hlen
    have hqnd : ¬ q ∣ σ 1 (x ^ (L - 1)) := by
      intro hd
      rcases prime_dvd_sigma_prime_pow_of_prime_length hx hq hL hd with heq | hmod
      · exact hLq heq.symm
      · exact hq1 hmod
    have hcop := (hq.coprime_iff_not_dvd.mpr hqnd).symm
    have hd := (hcop.pow_right w).dvd_of_dvd_mul_left hshort
    exact (not_lt_of_ge (Nat.le_of_dvd hL.pos hd)) (eisp_length_lt_sigma hx hLge)
  · obtain ⟨t, ht, hto⟩ :=
      Nat.exists_prime_and_dvd (show orderOf (x : ZMod L) ≠ 1 by omega)
    have hte := hto.trans hde
    have ht2 : t ≠ 2 := by
      intro ht2
      rw [ht2] at hte
      obtain ⟨j, hj⟩ := he
      omega
    obtain ⟨htnd, hgeom⟩ := hLt t ht ht2 (hto.trans hdL)
    have hshort : σ 1 (x ^ (t - 1)) ∣ q ^ w * L := by
      rw [← hrow]
      exact eisp_short_row_dvd hx ht hte
    have hqnd : ¬ q ∣ σ 1 (x ^ (t - 1)) := by
      intro hd
      rcases prime_dvd_sigma_prime_pow_of_prime_length hx hq ht hd with heq | hmod
      · apply htnd
        rw [heq]
        exact dvd_mul_right t (t - 1)
      · have hmodEq : 1 ≡ q [MOD t] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt ht.one_lt, hmod]
        have htd : t ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_lt.le).mp hmodEq
        exact htnd (htd.mul_left q)
    have hcop := (hq.coprime_iff_not_dvd.mpr hqnd).symm
    have hd := (hcop.pow_right w).dvd_of_dvd_mul_left hshort
    have hgt := eisp_length_lt_sigma hx ht.two_le
    have heq : σ 1 (x ^ (t - 1)) = L :=
      ((Nat.dvd_prime hL).mp hd).resolve_left (ne_of_gt (lt_trans ht.one_lt hgt))
    apply hgeom
    rw [← heq, sigma_one_apply_prime_pow hx, Nat.sub_add_cancel ht.one_lt.le]

/-- Squarefree Euler index: the row of a prime `L` of `m` that does not divide
`n = (a + 1) / 2` is not a power of `q`.
No published source was checked; novelty not verified. -/
theorem ordCompl_sigma_ne_one_of_not_dvd_half_succ_of_squarefree_eulerIndex {N q a m L : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m))
    (hL : L.Prime) (hLm : L ∣ m) (hLn : ¬ L ∣ (a + 1) / 2) :
    ordCompl[q] (σ 1 (L ^ N.factorization L)) ≠ 1 := by
  intro hc
  obtain ⟨b, u, hT, hu⟩ := eisp_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hb0 : b ≠ 0 := (mul_ne_zero_iff.mp (hmul ▸ hm)).2
  have hLo := (eisp_odd_m h hN).of_dvd_nat hLm
  have hL2 : L ≠ 2 := fun he => hLo.not_two_dvd_nat (he ▸ dvd_refl L)
  have hLbu : L ∣ u * b := hmul ▸ hLm
  have hLsig : L ∣ σ 1 (q ^ a) := by
    rw [eisp_even_half h hq hN hqm, hT]
    rcases hL.dvd_mul.mp hLbu with hLu | hLb
    · exact (hLu.mul_left (b ^ 2)).mul_left 2
    · exact ((hLb.trans (dvd_pow_self b two_ne_zero)).mul_right u).mul_left 2
  have hq1 := eisp_mod_ne_one_of_dvd_sigma h hq hN hqm hL hL2 hLsig hLn
  obtain ⟨w, hrow⟩ := (ordCompl_eq_one_iff_exists_eq_pow hq (eisp_sigma_ne_zero hL _)).mp hc
  have hv := padicValNat_half_succ_add_of_sigma_eq_special_pow h hq hN hqm hT hL hL2 hLsig hrow
  have hval : 1 = 2 * padicValNat L b + padicValNat L u := by
    simpa [hq1, eisp_padic_zero hLn] using hv
  have hLnb : ¬ L ∣ b := by
    intro hLb
    have hpos := eisp_factorization_pos (Nat.mem_primeFactors.mpr ⟨hL, hLb, hb0⟩)
    rw [eisp_padic_eq_factorization (x := b) hL] at hval
    omega
  have hLu := (hL.dvd_mul.mp hLbu).resolve_right hLnb
  have hphi := eisp_pure_bare_eq_phi3 h hq hN hqm hT hu hJ hL hLu hLnb hc
  apply hq1
  rw [← hphi]
  unfold phi3
  have hd : L ∣ L ^ 2 + L := dvd_add (dvd_pow_self L two_ne_zero) (dvd_refl L)
  have hmod : 1 % L = 1 := Nat.mod_eq_of_lt hL.one_lt
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd, hmod, zero_add, hmod]

/-- Squarefree Euler index, `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree: at most one
prime of `u` outside `b` has a row that is a power of `q`.
No published source was checked; novelty not verified. -/
theorem card_pure_bare_le_one_of_squarefree_eulerIndex {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) :
    (u.primeFactors.filter
      (fun r => ¬ r ∣ b ∧ ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxU, hxb, hxc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyU, hyb, hyc⟩ := Finset.mem_filter.mp hy
  have hxq := eisp_pure_bare_eq_phi3 h hq hN hqm hT hu hJ
    (Nat.prime_of_mem_primeFactors hxU) (Nat.dvd_of_mem_primeFactors hxU) hxb hxc
  have hyq := eisp_pure_bare_eq_phi3 h hq hN hqm hT hu hJ
    (Nat.prime_of_mem_primeFactors hyU) (Nat.dvd_of_mem_primeFactors hyU) hyb hyc
  exact phi3_strictMono.injective (hxq.trans hyq.symm)

/-- Squarefree Euler index: a finite set `W` of protected primes (primes `L` of `m` whose
row is not a power of `q` and such that no row of a prime of `m` is `q ^ w * L`) has at most
`2 * (t + s)` elements, with `t` the number of common primes of `b` and `u` whose row is a
power of `q` and `s` the number of primes of `u` outside `b` whose row is a power of `q`.
No published source was checked; novelty not verified. -/
theorem card_protected_le_two_mul_card_pure_of_squarefree_eulerIndex
    {N q a m b u : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ∣ m ∧
      ordCompl[q] (σ 1 (L ^ N.factorization L)) ≠ 1 ∧
      ∀ x, x.Prime → x ∣ m → ∀ w, σ 1 (x ^ N.factorization x) ≠ q ^ w * L) :
    W.card ≤ 2 * (((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card +
      (u.primeFactors.filter
      (fun r => ¬ r ∣ b ∧ ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card) := by
  classical
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  let S := m.primeFactors
  let U := u.primeFactors
  let row (x : ℕ) := σ 1 (x ^ N.factorization x)
  let c (x : ℕ) := ordCompl[q] (row x)
  let g (x : ℕ) := (c x).primeFactors.card
  let P := (Nat.gcd b u).primeFactors.filter (fun x => c x = 1)
  let I := U.filter (fun x => c x ≠ 1)
  let R := U.filter (fun x => ¬ x ∣ b ∧ c x = 1)
  change W.card ≤ 2 * (P.card + R.card)
  have hS : S = U ∪ b.primeFactors := by
    change m.primeFactors = u.primeFactors ∪ b.primeFactors
    rw [hmul, Nat.primeFactors_mul hu0 hb0]
  have hUS : U ⊆ S := by
    rw [hS]
    exact fun _ hx => Finset.mem_union.mpr (Or.inl hx)
  /- Split the pure rows indexed by U into common and bare rows. -/
  have hpure : U.filter (fun x => c x = 1) ⊆ P ∪ R := by
    intro x hx
    obtain ⟨hxU, hc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp, hxu, -⟩ := Nat.mem_primeFactors.mp hxU
    apply Finset.mem_union.mpr
    by_cases hxb : x ∣ b
    · exact Or.inl (Finset.mem_filter.mpr ⟨(eisp_mem_common hb0).mpr ⟨hp, hxb, hxu⟩, hc⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hxU, hxb, hc⟩)
  have hPI : (U.filter (fun x => c x = 1)).card + I.card = U.card :=
    Finset.card_filter_add_card_filter_not (fun x => c x = 1)
  have hpure_card : (U.filter (fun x => c x = 1)).card ≤ P.card + R.card :=
    (Finset.card_le_card hpure).trans (Finset.card_union_le _ _)
  have hprod : (∏ x ∈ S, c x) = u :=
    (prod_ordCompl_sigma_eq_eulerIndex h hq hN hqm).trans
      (eulerIndex_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ)
  have hcd {x : ℕ} (hx : x ∈ S) : c x ∣ u :=
    hprod ▸ eisp_factor_dvd c hx
  have hc0 {x : ℕ} (hx : x ∈ S) : c x ≠ 0 := by
    intro he
    exact hu0 (Nat.eq_zero_of_zero_dvd (he ▸ hcd hx))
  have hgpos {x : ℕ} (hx : x ∈ S) (hc : c x ≠ 1) : 1 ≤ g x := by
    obtain ⟨L, hp, hd⟩ := Nat.exists_prime_and_dvd hc
    exact Finset.card_pos.mpr ⟨L, Nat.mem_primeFactors.mpr ⟨hp, hd, hc0 hx⟩⟩
  have hsumg : (∑ x ∈ S, g x) = U.card := by
    change (∑ x ∈ S, (c x).primeFactors.card) = u.primeFactors.card
    have hd : (∏ x ∈ S, c x) ∣ u := by simp [hprod]
    rw [eisp_sum_card_primeFactors hu S c hd, hprod]
  have hlarge {x L : ℕ} (hx : x ∈ S) (hLW : L ∈ W) (hLx : L ∈ (c x).primeFactors) :
      2 ≤ g x := by
    by_contra hsmall
    have hle : (c x).primeFactors.card ≤ 1 := by
      change ¬ 2 ≤ (c x).primeFactors.card at hsmall
      omega
    obtain ⟨hLp, -, -, havoid⟩ := hW L hLW
    have hcL : c x = L := by
      apply eisp_cofactor_eq_prime hu (hcd hx) hLp (Nat.dvd_of_mem_primeFactors hLx)
      intro r hr hrd
      apply Finset.card_le_one.mp hle
      · exact Nat.mem_primeFactors.mpr ⟨hr, hrd, hc0 hx⟩
      · exact hLx
    have hrow := (Nat.ordProj_mul_ordCompl_eq_self (row x) q).symm
    change row x = q ^ (row x).factorization q * c x at hrow
    rw [hcL] at hrow
    exact havoid x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx) _ hrow
  /- A row covers protected primes in its cofactor and its protected index outside U. -/
  let A (x : ℕ) := (c x).primeFactors.filter (fun L => L ∈ W)
  let F (x : ℕ) := if x ∈ W ∧ x ∉ U then ({x} : Finset ℕ) ∪ A x else A x
  have hcover : W ⊆ S.biUnion F := by
    intro L hLW
    obtain ⟨hLp, hLm, -, -⟩ := hW L hLW
    apply Finset.mem_biUnion.mpr
    by_cases hLU : L ∈ U
    · have hLprod : L ∣ ∏ x ∈ S, c x := by
        rw [hprod]
        exact Nat.dvd_of_mem_primeFactors hLU
      obtain ⟨x, hx, hLx⟩ := (eisp_dvd_prod_iff hLp S c).mp hLprod
      have hLA : L ∈ A x :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hLp, hLx, hc0 hx⟩, hLW⟩
      refine ⟨x, hx, ?_⟩
      by_cases hself : x ∈ W ∧ x ∉ U
      · have hF : F x = ({x} : Finset ℕ) ∪ A x := by simp [F, hself]
        rw [hF]
        exact Finset.mem_union.mpr (Or.inr hLA)
      · have hF : F x = A x := by simp [F, hself]
        rwa [hF]
    · have hLS : L ∈ S := Nat.mem_primeFactors.mpr ⟨hLp, hLm, hm⟩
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
        have hpos := hgpos hx (hW x hxW).2.2.1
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
  have hWcard := (Finset.card_le_card hcover).trans (eisp_card_biUnion_le S F)
  omega

/-- In the same setting the number of protected primes is at most `2 * t + 2`.
No published source was checked; novelty not verified. -/
theorem card_protected_le_two_mul_card_pure_common_add_two
    {N q a m b u : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ∣ m ∧
      ordCompl[q] (σ 1 (L ^ N.factorization L)) ≠ 1 ∧
      ∀ x, x.Prime → x ∣ m → ∀ w, σ 1 (x ^ N.factorization x) ≠ q ^ w * L) :
    W.card ≤ 2 * ((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card + 2 := by
  have hcount :=
    card_protected_le_two_mul_card_pure_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hW
  have hbare := card_pure_bare_le_one_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  omega

/-- In the same setting, if `q` is not `x ^ 2 + x + 1` with `x` prime, the number of protected
primes is at most `2 * t`.
No published source was checked; novelty not verified. -/
theorem card_protected_le_two_mul_card_pure_common_of_ne_sq_add_add_one
    {N q a m b u : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hF : ∀ x, x.Prime → x ^ 2 + x + 1 ≠ q)
    (hW : ∀ L ∈ W, L.Prime ∧ L ∣ m ∧
      ordCompl[q] (σ 1 (L ^ N.factorization L)) ≠ 1 ∧
      ∀ x, x.Prime → x ∣ m → ∀ w, σ 1 (x ^ N.factorization x) ≠ q ^ w * L) :
    W.card ≤ 2 * ((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card := by
  have hcount :=
    card_protected_le_two_mul_card_pure_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hW
  have hbare : ¬ 0 < (u.primeFactors.filter
      (fun r => ¬ r ∣ b ∧ ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card := by
    intro hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨hxU, hxb, hc⟩ := Finset.mem_filter.mp hx
    have hxp := Nat.prime_of_mem_primeFactors hxU
    exact hF x hxp (eisp_pure_bare_eq_phi3 h hq hN hqm hT hu hJ
      hxp (Nat.dvd_of_mem_primeFactors hxU) hxb hc)
  omega

private lemma eisp_pure_common_dvd {N q a m b u p w : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hp : p.Prime) (hpb : p ∣ b) (hpu : p ∣ u)
    (hrow : σ 1 (p ^ N.factorization p) = q ^ w) :
    p ^ (N.factorization p - 2) ∣ (a + 1) / 2 := by
  have hn : (a + 1) / 2 ≠ 0 := by
    have ho := Nat.odd_iff.mp (eisp_odd_half_succ h hq hN hqm)
    omega
  apply (eisp_val_dvd_iff hp hn).mpr
  rw [padicValNat_half_succ_of_pure_common_of_squarefree_eulerIndex
    h hq hN hqm hT hu hJ hp hpb hpu hrow]
  split_ifs <;> omega

private lemma eisp_exists_pure_common {N q a m b u : ℕ}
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
  obtain ⟨hpp, hpb, hpu⟩ := (eisp_mem_common hb0).mp hpm
  obtain ⟨w, hrow⟩ :=
    (ordCompl_eq_one_iff_exists_eq_pow hq (eisp_sigma_ne_zero hpp _)).mp hc
  obtain ⟨hp2, he, he4⟩ := eisp_common_row_data h hq hN hqm hT hu hJ hpp hpb hpu
  have he0 : N.factorization p ≠ 0 := by omega
  have he2 : 2 ≤ N.factorization p := by omega
  exact ⟨p, hpp, hpb, hpu,
    prime_succ_of_sigma_prime_pow_eq_prime_pow hpp hp2 he he0 hq hrow,
    receiver_mod_index_of_pure hpp hp2 he2 hq hrow,
    eisp_pure_common_dvd h hq hN hqm hT hu hJ hpp hpb hpu hrow,
    w, eisp_odd_weight hpp hp2 he he0 hq hq4 hrow, hrow⟩

/-- Three protected primes force a common prime of `b` and `u` whose row is a power of `q`.
No published source was checked; novelty not verified. -/
theorem pure_common_prime_of_squarefree_eulerIndex_of_three_protected
    {N q a m b u : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ∣ m ∧
      ordCompl[q] (σ 1 (L ^ N.factorization L)) ≠ 1 ∧
      ∀ x, x.Prime → x ∣ m → ∀ w, σ 1 (x ^ N.factorization x) ≠ q ^ w * L)
    (h3 : 3 ≤ W.card) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ (N.factorization p + 1).Prime ∧
      q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧
      ∃ w, Odd w ∧ σ 1 (p ^ N.factorization p) = q ^ w := by
  have hcount := card_protected_le_two_mul_card_pure_common_add_two h hq hN hqm hT hu hJ hW
  exact eisp_exists_pure_common h hq hN hqm hT hu hJ (by omega)

private lemma eisp_outside_protected {N q a m : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ≠ 2 ∧ L ∣ σ 1 (q ^ a) ∧ ¬ L ∣ (a + 1) / 2 ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
        ¬ t ∣ q * (q - 1) ∧
          ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L) :
    ∀ L ∈ W, L.Prime ∧ L ∣ m ∧
      ordCompl[q] (σ 1 (L ^ N.factorization L)) ≠ 1 ∧
      ∀ x, x.Prime → x ∣ m → ∀ w, σ 1 (x ^ N.factorization x) ≠ q ^ w * L := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  intro L hLW
  obtain ⟨hL, hL2, hLsig, hLn, hLt⟩ := hW L hLW
  have hLm : L ∣ m := by
    have hd := hLsig.mul_right (eulerIndex q a m)
    rw [sigma_special_mul_eulerIndex h hq hN hqm] at hd
    exact hL.dvd_of_dvd_pow ((hL.dvd_mul.mp hd).resolve_left (eisp_not_dvd_two hL hL2))
  refine ⟨hL, hLm, ordCompl_sigma_ne_one_of_not_dvd_half_succ_of_squarefree_eulerIndex
    h hq hN hqm hJ hL hLm hLn, ?_⟩
  intro x hx hxm w
  have hxq : x ≠ q := fun he => hqm (he ▸ hxm)
  have hxo := (eisp_odd_m h hN).of_dvd_nat hxm
  have hx2 : x ≠ 2 := fun he => hxo.not_two_dvd_nat (he ▸ dvd_refl x)
  have hxe := even_factorization_of_ne h hq (hqa ▸ ha) hx hxq
  have hLq : L ≠ q := fun he => hqm (he ▸ hLm)
  have hq1 := eisp_mod_ne_one_of_dvd_sigma h hq hN hqm hL hL2 hLsig hLn
  apply sigma_prime_pow_ne_prime_pow_mul_of_repunit_test hx hxe hq hL hLq hq1
  intro t ht ht2 htL
  obtain ⟨hnd, hgeom⟩ := hLt t ht ht2 htL
  exact ⟨hnd, hgeom x hx hx2⟩

/-- Squarefree Euler index: the odd primes `L` of `σ(q ^ a)` outside `n = (a + 1) / 2` such
that every odd prime `t` of `L - 1` does not divide `q * (q - 1)` and `L` is not
`1 + x + ... + x ^ (t - 1)` for an odd prime `x` are protected: a finite set `W` of them has
at most `2 * (t + s)` elements. No condition on the order of `q` modulo `L`.
No published source was checked; novelty not verified. -/
theorem card_outside_witnesses_le_two_mul_card_pure_of_squarefree_eulerIndex
    {N q a m b u : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ≠ 2 ∧ L ∣ σ 1 (q ^ a) ∧ ¬ L ∣ (a + 1) / 2 ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
        ¬ t ∣ q * (q - 1) ∧
          ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L) :
    W.card ≤ 2 * (((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card +
      (u.primeFactors.filter
      (fun r => ¬ r ∣ b ∧ ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card) := by
  exact card_protected_le_two_mul_card_pure_of_squarefree_eulerIndex
    h hq hN hqm hT hu hJ (eisp_outside_protected h hq hN hqm hJ hW)

/-- Three such primes outside `n` force a common prime of `b` and `u` whose row is a power
of `q`.
No published source was checked; novelty not verified. -/
theorem pure_common_prime_of_squarefree_eulerIndex_of_three_outside_witnesses
    {N q a m b u : ℕ} {W : Finset ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ≠ 2 ∧ L ∣ σ 1 (q ^ a) ∧ ¬ L ∣ (a + 1) / 2 ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
        ¬ t ∣ q * (q - 1) ∧
          ∀ x, x.Prime → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L)
    (h3 : 3 ≤ W.card) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ (N.factorization p + 1).Prime ∧
      q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧
      ∃ w, Odd w ∧ σ 1 (p ^ N.factorization p) = q ^ w := by
  exact pure_common_prime_of_squarefree_eulerIndex_of_three_protected
    h hq hN hqm hT hu hJ (eisp_outside_protected h hq hN hqm hJ hW) h3

end OddPerfect

#print axioms OddPerfect.sigma_prime_pow_ne_prime_pow_mul_of_repunit_test
#print axioms OddPerfect.ordCompl_sigma_ne_one_of_not_dvd_half_succ_of_squarefree_eulerIndex
#print axioms OddPerfect.card_pure_bare_le_one_of_squarefree_eulerIndex
#print axioms OddPerfect.card_protected_le_two_mul_card_pure_of_squarefree_eulerIndex
#print axioms OddPerfect.card_protected_le_two_mul_card_pure_common_add_two
#print axioms OddPerfect.card_protected_le_two_mul_card_pure_common_of_ne_sq_add_add_one
#print axioms OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_three_protected
#print axioms OddPerfect.card_outside_witnesses_le_two_mul_card_pure_of_squarefree_eulerIndex
#print axioms OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_three_outside_witnesses
