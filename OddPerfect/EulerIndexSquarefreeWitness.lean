import OddPerfect.EulerIndexSquarefreeFermat

/-!
# Squarefree Euler index: two witness primes force a common prime with a pure row

Setting: N = q^a m^2 odd perfect with special prime q, J = σ(m^2)/q^a the Euler index,
σ(q^a)/2 = b^2 u with u squarefree, n = (a + 1)/2. No hypothesis on q modulo 3.

First witness: a prime K ∣ q + 1 such that -7 is not a square modulo K. Then
x^2 + x + 1 = q^w is impossible for odd w, so no prime of u outside b has a row that is a
power of q.

Second witness: an odd prime L ∣ σ(q^a) such that the order of q modulo L is even and, for
every odd prime t ∣ L - 1: t ∤ q (q - 1) and L is not of the form 1 + x + ... + x^(t-1). Then
no row is L times a power of q, and the row of L is not a power of q.

If J is squarefree and both witnesses exist, some common prime p of b and u has a row
σ(p^e) = q^w with w odd, e + 1 prime, q ≡ 1 mod (e + 1) and p^(e-2) ∣ n. So n is not
squarefree and a ≥ 49. A Fermat prime L ≥ 5 dividing q + 1 is both witnesses at once (that
case is `EulerIndexSquarefreeFermat`); q = 1033 has the witnesses K = 47, L = 11.

These are necessary conditions. A squarefree Euler index is not excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eisw_even_half {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  omega

private lemma eisw_sq_mul_squarefree (n : ℕ) :
    ∃ b u : ℕ, n = b ^ 2 * u ∧ Squarefree u := by
  obtain ⟨b, u, h₁, h₂⟩ := exists_sq_mul_squarefree n
  exact ⟨b, u, by solve_by_elim only [Eq.symm, h₁, h₂], by assumption⟩

private lemma eisw_prod_dvd {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma eisw_factor_dvd {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    eisw_prod_dvd (Finset.singleton_subset_iff.mpr hp) f

private lemma eisw_dvd_prod_iff {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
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
    exact hd.trans (eisw_factor_dvd f hp)

private lemma eisw_coprime_of_mul_dvd {x y u : ℕ} (hu : Squarefree u) (hd : x * y ∣ u) :
    Nat.Coprime x y := by
  by_contra hc
  have hg : Nat.gcd x y ≠ 1 := hc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpx := hpg.trans (Nat.gcd_dvd_left x y)
  have hpy := hpg.trans (Nat.gcd_dvd_right x y)
  have hu' : IsUnit p := hu p ((mul_dvd_mul hpx hpy).trans hd)
  exact hp.ne_one (Nat.dvd_one.mp hu'.dvd)

private lemma eisw_sigma_mul_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  have he := sigma_prime_pow_mul_pred hp e
  rw [mul_comm (σ 1 (p ^ e)) (p - 1)] at he
  have := pow_pos hp.pos (e + 1)
  omega

private lemma eisw_factorization_pos {p n : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.pos_of_ne_zero hp

private lemma eisw_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma eisw_pow_dvd_half_of_pure {q a p e w k : ℕ} (hq : q.Prime)
    (hp : p.Prime) (hpo : Odd p) (ha : Odd a) (hk : k ≤ e + 1)
    (hsigma : p ^ k ∣ σ 1 (q ^ a)) (hrow : σ 1 (p ^ e) = q ^ w) :
    p ^ (k - 1) ∣ (a + 1) / 2 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp hpo
    omega
  let P := p ^ k
  let n := (a + 1) / 2
  have h2n : a + 1 = 2 * n := by
    have := Nat.odd_iff.mp ha
    dsimp [n]
    omega
  have hn : n ≠ 0 := by omega
  have hPpow : P ∣ p ^ (e + 1) := pow_dvd_pow p hk
  have hqzero : (↑((q - 1) * σ 1 (q ^ a)) : ZMod P) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hsigma.mul_left _)
  have hqone : (q : ZMod P) ^ (a + 1) = 1 := by
    calc
      _ = (↑((q - 1) * σ 1 (q ^ a) + 1) : ZMod P) := by
        rw [eisw_sigma_mul_add_one hq, Nat.cast_pow]
      _ = 1 := by rw [Nat.cast_add, hqzero, Nat.cast_one, zero_add]
  have hpzero : (p : ZMod P) ^ (e + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hPpow
  have hpeq := congrArg (fun z : ℕ => (z : ZMod P)) (eisw_sigma_mul_add_one hp e)
  change (↑((p - 1) * σ 1 (p ^ e) + 1) : ZMod P) = ↑(p ^ (e + 1)) at hpeq
  rw [hrow, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, hpzero] at hpeq
  have hpmone : (↑(p - 1) : ZMod P) * (q : ZMod P) ^ w = -1 := by
    calc
      _ = (↑(p - 1) : ZMod P) * (q : ZMod P) ^ w + 1 - 1 := by ring
      _ = -1 := by rw [hpeq, zero_sub]
  have hqw : ((q : ZMod P) ^ w) ^ (2 * n) = 1 := by
    rw [← pow_mul, mul_comm w (2 * n), ← h2n, pow_mul (q : ZMod P) (a + 1) w, hqone, one_pow]
  have hxone : ((↑(p - 1) : ZMod P) ^ 2) ^ n = 1 := by
    calc
      _ = (((↑(p - 1) : ZMod P) * (q : ZMod P) ^ w) ^ (2 * n)) := by
        rw [mul_pow, hqw, mul_one, pow_mul (↑(p - 1) : ZMod P) 2 n]
      _ = 1 := by rw [hpmone, pow_mul (-1 : ZMod P) 2 n]; norm_num
  let x := (p - 1) ^ 2
  have hx : 1 < x := Nat.one_lt_pow two_ne_zero (show 1 < p - 1 by omega)
  have hxn : 1 < x ^ n := Nat.one_lt_pow hn hx
  have hxpred : x - 1 = p * (p - 2) := by
    have hxpos : 1 ≤ x := hx.le
    dsimp [x] at hxpos ⊢
    zify [hxpos, show 1 ≤ p by omega, show 2 ≤ p by omega]
    ring
  have hxcast : (↑(x ^ n) : ZMod P) = 1 := by
    simpa only [x, Nat.cast_pow] using hxone
  have hdiv : P ∣ x ^ n - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hxn.le, hxcast, Nat.cast_one, sub_self]
  have hnotx : ¬ p ∣ x := by
    intro hd
    have hpd := hp.dvd_of_dvd_pow (show p ∣ (p - 1) ^ 2 from hd)
    have := Nat.le_of_dvd (by omega : 0 < p - 1) hpd
    omega
  have hnot2 : ¬ p ∣ p - 2 := by
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < p - 2) hd
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hlte := Nat.multiplicity_pow_sub_pow (p := p) (x := x) (y := 1)
    hpo hx (by rw [hxpred]; exact dvd_mul_right _ _) hnotx hn
  have hx0 : x - 1 ≠ 0 := by omega
  have hvx : multiplicity p (x - 1) = 1 := by
    have h1 : 1 ≤ multiplicity p (x - 1) := (multiplicity_dvd_iff_le hx0).mp (by
      rw [pow_one, hxpred]
      exact dvd_mul_right _ _)
    have h2 : ¬ 2 ≤ multiplicity p (x - 1) := by
      intro h2
      obtain ⟨t, ht⟩ := (multiplicity_dvd_iff_le hx0).mpr h2
      rw [hxpred, pow_two, mul_assoc] at ht
      exact hnot2 ⟨t, Nat.eq_of_mul_eq_mul_left hp.pos ht⟩
    omega
  rw [one_pow, hvx] at hlte
  have hle : k ≤ multiplicity p (x ^ n - 1) :=
    (multiplicity_dvd_iff_le (by omega : x ^ n - 1 ≠ 0)).mp hdiv
  exact (multiplicity_dvd_iff_le hn).mpr (by omega)

private lemma eisw_impure_rows {u : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0)
    {S : Finset ℕ} {f : ℕ → ℕ} (hsub : u.primeFactors ⊆ S)
    (hprod : (∏ p ∈ S, f p) = u) (hf : ∀ p ∈ u.primeFactors, f p ≠ 1) :
    (∀ p ∈ S, p ∉ u.primeFactors → f p = 1) ∧
      (∀ p ∈ u.primeFactors, ∀ r, r.Prime → r ∣ f p → r = (f p).minFac) := by
  have howner {p t r : ℕ} (hp : p ∈ S) (ht : t ∈ S) (hr : r.Prime)
      (hrp : r ∣ f p) (hrt : r ∣ f t) : p = t := by
    by_contra hne
    have hpt : insert p ({t} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact ht
    have hd := eisw_prod_dvd hpt f
    rw [Finset.prod_insert (show p ∉ ({t} : Finset ℕ) from
      fun hm => hne (Finset.mem_singleton.mp hm)), Finset.prod_singleton, hprod] at hd
    have hc : Nat.gcd (f p) (f t) = 1 := eisw_coprime_of_mul_dvd hu hd
    exact hr.ne_one (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hrp hrt))
  let g (p : ℕ) := (f p).minFac
  have hg (p : ℕ) (hp : p ∈ u.primeFactors) : (g p).Prime := Nat.minFac_prime (hf p hp)
  have hfdvd {p : ℕ} (hp : p ∈ S) : f p ∣ u := hprod ▸ eisw_factor_dvd f hp
  have hmem {p r : ℕ} (hp : p ∈ S) (hr : r.Prime) (hd : r ∣ f p) :
      r ∈ u.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, hd.trans (hfdvd hp), hu0⟩
  have hinj : Set.InjOn g (↑u.primeFactors : Set ℕ) := by
    intro p hp t ht he
    exact howner (hsub hp) (hsub ht) (hg p hp) (Nat.minFac_dvd (f p))
      (he.symm ▸ (show g t ∣ f t from Nat.minFac_dvd (f t)))
  have himage : u.primeFactors.image g = u.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      exact hmem (hsub hp) (hg p hp) (Nat.minFac_dvd (f p))
    · have hcard : (u.primeFactors.image g).card = u.primeFactors.card :=
        Finset.card_image_iff.mpr hinj
      exact hcard.symm.le
  have hcover {r : ℕ} (hr : r ∈ u.primeFactors) : ∃ t ∈ u.primeFactors, g t = r :=
    Finset.mem_image.mp (himage.symm ▸ hr)
  constructor
  · intro p hp hpu
    by_contra hne
    obtain ⟨r, hr, hrp⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨t, ht, he⟩ := hcover (hmem hp hr hrp)
    have hrt : r ∣ f t := he ▸ (show g t ∣ f t from Nat.minFac_dvd (f t))
    have hpt := howner hp (hsub ht) hr hrp hrt
    exact hpu (hpt.symm ▸ ht)
  · intro p hp r hr hrp
    obtain ⟨t, ht, he⟩ := hcover (hmem (hsub hp) hr hrp)
    have hrt : r ∣ f t := he ▸ (show g t ∣ f t from Nat.minFac_dvd (f t))
    have hpt := howner (hsub hp) (hsub ht) hr hrp hrt
    exact he.symm.trans (congrArg g hpt.symm)

private lemma eisw_cast_eq_neg_one {q L : ℕ} (hLq : L ∣ q + 1) :
    (q : ZMod L) = -1 := by
  have hz : (↑(q + 1 : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hLq
  rw [Nat.cast_add, Nat.cast_one] at hz
  linear_combination hz

private lemma eisw_odd_pow_neg_one {q w L : ℕ} (hLq : L ∣ q + 1) (hw : Odd w) :
    (q : ZMod L) ^ w = -1 := by
  obtain ⟨j, hj⟩ := hw
  have hwj : w = 2 * j + 1 := by omega
  rw [eisw_cast_eq_neg_one hLq, hwj, pow_add, pow_mul,
    show (-1 : ZMod L) ^ 2 = 1 by ring, one_pow, pow_one, one_mul]

private lemma eisw_odd_weight {p e q w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : Even e) (he0 : e ≠ 0) (hq : q.Prime) (hq4 : q % 4 = 1)
    (hrow : σ 1 (p ^ e) = q ^ w) : Odd w := by
  rcases odd_weight_or_three_pow_four hp hp2 he he0 hq hrow with hw | ⟨_, _, hq11, _⟩
  · exact hw
  · omega

private lemma eisw_length_lt_sigma {p : ℕ} (hp : p.Prime) {L : ℕ} (hL : 2 ≤ L) :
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

private lemma eisw_cofactor_eq_prime {c u L : ℕ} (hu : Squarefree u) (hcu : c ∣ u)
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

private lemma eisw_common_row_data {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m))
    (hp : p.Prime) (hpb : p ∣ b) (hpu : p ∣ u) :
    p ≠ 2 ∧ Even (N.factorization p) ∧ 4 ≤ N.factorization p := by
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hpm : p ∣ m := hpu.trans (hmul.symm ▸ dvd_mul_right u b)
  have hpq : p ≠ q := fun he => hqm (he ▸ hpm)
  have hpo := (eisw_odd_m h hN).of_dvd_nat hpm
  have he := factorization_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hp hpq
  have hbu := eisw_factorization_pos (Nat.mem_primeFactors.mpr ⟨hp, hpu, hu0⟩)
  have hbb := eisw_factorization_pos (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb0⟩)
  exact ⟨fun hp2 => hpo.not_two_dvd_nat (hp2 ▸ dvd_refl p),
    ⟨u.factorization p + b.factorization p, by omega⟩, by omega⟩

private lemma eisw_one_ne_neg_one {L : ℕ} (hL : L.Prime) (hL2 : L ≠ 2) :
    (1 : ZMod L) ≠ -1 := by
  intro he
  have hz : (↑(2 : ℕ) : ZMod L) = 0 := by
    rw [Nat.cast_ofNat]
    linear_combination he
  exact hL2 ((Nat.prime_dvd_prime_iff_eq hL Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp hz))

private lemma eisw_short_row_dvd {p e t : ℕ} (hp : p.Prime) (ht : t.Prime)
    (htlen : t ∣ e + 1) : σ 1 (p ^ (t - 1)) ∣ σ 1 (p ^ e) := by
  apply ForcingClosed.sigma_prime_pow_dvd_of_dvd hp
  rwa [Nat.sub_add_cancel ht.one_lt.le]

private lemma eisw_witness_cofactor_impossible {p e q w L : ℕ}
    (hp : p.Prime) (he : Even e) (hq : q.Prime) (hL : L.Prime) (hLq : L ≠ q)
    (hLe : Even (orderOf (q : ZMod L)))
    (hLt : ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
      ¬ t ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t, x ^ i ≠ L)
    (hrow : σ 1 (p ^ e) = q ^ w * L) : False := by
  have hLrow : L ∣ σ 1 (p ^ e) := hrow.symm ▸ dvd_mul_left L (q ^ w)
  rcases (prime_dvd_sigma_prime_pow hp hL hLrow).2 with ⟨-, hlen⟩ | ⟨ho, hde, hdL⟩
  · have hshort : σ 1 (p ^ (L - 1)) ∣ q ^ w * L := by
      rw [← hrow]
      exact eisw_short_row_dvd hp hL hlen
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
    exact (not_lt_of_ge (Nat.le_of_dvd hL.pos hd)) (eisw_length_lt_sigma hp hL.two_le)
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
      exact eisw_short_row_dvd hp ht hte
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
    have hgt := eisw_length_lt_sigma hp ht.two_le
    have heq : σ 1 (p ^ (t - 1)) = L :=
      ((Nat.dvd_prime hL).mp hd).resolve_left (ne_of_gt (lt_trans ht.one_lt hgt))
    apply hgeom p
    rw [← heq, sigma_one_apply_prime_pow hp, Nat.sub_add_cancel ht.one_lt.le]

/-- If a prime `K` divides `q + 1` and `-7` is not a square modulo `K`, then
`x ^ 2 + x + 1 = q ^ w` is impossible for odd `w`.
No published source was checked; novelty not verified. -/
theorem sq_add_add_one_ne_pow_of_neg_seven_not_isSquare {x q w K : ℕ}
    (hK : K.Prime) (hKq : K ∣ q + 1) (hK7 : ¬ IsSquare (-7 : ZMod K)) (hw : Odd w) :
    x ^ 2 + x + 1 ≠ q ^ w := by
  have : Fact K.Prime := ⟨hK⟩
  intro he
  have hc := congrArg (fun t : ℕ => (t : ZMod K)) he
  push_cast at hc
  rw [eisw_odd_pow_neg_one hKq hw] at hc
  have hs : (2 * (x : ZMod K) + 1) ^ 2 = -7 := by
    linear_combination 4 * hc
  rw [pow_two] at hs
  exact hK7 ⟨2 * (x : ZMod K) + 1, hs.symm⟩

/-- Squarefree Euler index with the two witness primes `K` and `L`: some common prime `p` of
`b` and `u` has a row `σ(p ^ e) = q ^ w` with `w` odd, `e + 1` prime, `q ≡ 1` modulo `e + 1`
and `p ^ (e - 2) ∣ (a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem pure_common_prime_of_squarefree_eulerIndex_of_witnesses {N q a m b u K L : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hK : K.Prime) (hKq : K ∣ q + 1) (hK7 : ¬ IsSquare (-7 : ZMod K))
    (hL : L.Prime) (hL2 : L ≠ 2) (hLT : L ∣ σ 1 (q ^ a))
    (hLe : Even (orderOf (q : ZMod L)))
    (hLt : ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
      ¬ t ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t, x ^ i ≠ L) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ (N.factorization p + 1).Prime ∧
      q % (N.factorization p + 1) = 1 ∧ p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧
      ∃ w, Odd w ∧ σ 1 (p ^ N.factorization p) = q ^ w := by
  obtain ⟨hm, hqa, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hmpf : m.primeFactors = u.primeFactors ∪ b.primeFactors := by
    rw [hmul, Nat.primeFactors_mul hu0 hb0]
  have hsub : u.primeFactors ⊆ m.primeFactors := by
    rw [hmpf]
    exact fun _ hp => Finset.mem_union.mpr (Or.inl hp)
  have hpmq {p : ℕ} (hp : p ∈ m.primeFactors) : p ≠ q :=
    fun he => hqm (he ▸ Nat.dvd_of_mem_primeFactors hp)
  have heven {p : ℕ} (hp : p ∈ m.primeFactors) :
      N.factorization p = 2 * m.factorization p := by
    have he := hfac p (hpmq hp)
    rw [Nat.factorization_pow] at he
    exact he
  have hpos {p : ℕ} (hp : p ∈ m.primeFactors) : 2 ≤ N.factorization p := by
    have := heven hp
    have := eisw_factorization_pos hp
    omega
  have hEven {p : ℕ} (hp : p ∈ m.primeFactors) : Even (N.factorization p) :=
    ⟨m.factorization p, by have := heven hp; omega⟩
  have hodd {p : ℕ} (hp : p ∈ m.primeFactors) : Odd p :=
    (eisw_odd_m h hN).of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hnot2 {p : ℕ} (hp : p ∈ m.primeFactors) : p ≠ 2 := by
    have := Nat.odd_iff.mp (hodd hp)
    omega
  have huval {p : ℕ} (hp : p ∈ u.primeFactors) : u.factorization p = 1 := by
    have := hu.natFactorization_le_one p
    have := eisw_factorization_pos hp
    omega
  let row (p : ℕ) := σ 1 (p ^ N.factorization p)
  let c (p : ℕ) := ordCompl[q] (row p)
  have hsplit (p : ℕ) : q ^ (row p).factorization q * c p = row p := by
    change ordProj[q] (row p) * ordCompl[q] (row p) = row p
    rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hpower {p : ℕ} (hc : c p = 1) : row p = q ^ (row p).factorization q := by
    have hs := hsplit p
    rw [hc, mul_one] at hs
    exact hs.symm
  by_cases hcommon : ∃ p ∈ u.primeFactors, p ∣ b ∧ c p = 1
  · obtain ⟨p, hp, hpb, hc⟩ := hcommon
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpu := Nat.dvd_of_mem_primeFactors hp
    have hpM := hsub hp
    have he2 := hpos hpM
    have he0 : N.factorization p ≠ 0 := by omega
    have he := hEven hpM
    have hpow := hpower hc
    have hw := eisw_odd_weight hpp (hnot2 hpM) he he0 hq hq4 hpow
    have hev : N.factorization p = 2 * (1 + b.factorization p) := by
      rw [heven hpM, hmul, Nat.factorization_mul hu0 hb0, Finsupp.add_apply, huval hp]
    have hdiv : p ^ (N.factorization p - 1) ∣ σ 1 (q ^ a) := by
      have hbd : p ^ b.factorization p ∣ b := by
        have : Fact p.Prime := ⟨hpp⟩
        rw [Nat.factorization_def _ hpp]
        exact pow_multiplicity_dvd _ _
      have hpowb : p ^ (2 * b.factorization p) ∣ b ^ 2 := by
        rw [mul_comm 2, pow_mul]
        exact pow_dvd_pow_of_dvd hbd 2
      have he1 : N.factorization p - 1 = 2 * b.factorization p + 1 := by omega
      rw [he1, pow_succ, eisw_even_half h hq hN hqm, hT]
      exact (mul_dvd_mul hpowb hpu).mul_left 2
    have hle : N.factorization p - 1 ≤ N.factorization p + 1 := by omega
    have hd := eisw_pow_dvd_half_of_pure hq hpp (hodd hpM) ha hle hdiv hpow
    rw [show N.factorization p - 1 - 1 = N.factorization p - 2 by omega] at hd
    exact ⟨p, hpp, hpb, hpu,
      prime_succ_of_sigma_prime_pow_eq_prime_pow hpp (hnot2 hpM) he he0 hq hpow,
      receiver_mod_index_of_pure hpp (hnot2 hpM) he2 hq hpow, hd, _, hw, hpow⟩
  have hf (p : ℕ) (hp : p ∈ u.primeFactors) : c p ≠ 1 := by
    intro hc
    by_cases hpb : p ∣ b
    · exact hcommon ⟨p, hp, hpb, hc⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpu := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨he2, hrow⟩ :=
      sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hpp hpu hpb
    have he0 : N.factorization p ≠ 0 := by omega
    have hpow := hpower hc
    have hw := eisw_odd_weight hpp (hnot2 (hsub hp)) (hEven (hsub hp)) he0 hq hq4 hpow
    exact sq_add_add_one_ne_pow_of_neg_seven_not_isSquare hK hKq hK7 hw
      (hrow.symm.trans hpow)
  have hcprod : (∏ p ∈ m.primeFactors, c p) = u :=
    (prod_ordCompl_sigma_eq_eulerIndex h hq hN hqm).trans
      (eulerIndex_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ)
  obtain ⟨hout, honly⟩ := eisw_impure_rows hu hu0 hsub hcprod hf
  have hLq : L ≠ q := (prime_dvd_sigma_prime_pow hq hL hLT).1
  have hLσ := hLT
  rw [eisw_even_half h hq hN hqm, hT] at hLσ
  have hnotdiv2 : ¬ L ∣ 2 :=
    fun hd => hL2 ((Nat.prime_dvd_prime_iff_eq hL Nat.prime_two).mp hd)
  have hLbu := (hL.dvd_mul.mp hLσ).resolve_left hnotdiv2
  have hLb_or_u : L ∣ b ∨ L ∣ u :=
    (hL.dvd_mul.mp hLbu).imp (fun hd => hL.dvd_of_dvd_pow hd) id
  have hLu : ¬ L ∣ u := by
    intro hd
    rw [← hcprod] at hd
    obtain ⟨p, hp, hLc⟩ := (eisw_dvd_prod_iff hL m.primeFactors c).mp hd
    have hpu : p ∈ u.primeFactors := by
      by_contra hnot
      rw [hout p hp hnot] at hLc
      exact hL.ne_one (Nat.dvd_one.mp hLc)
    have hcd : c p ∣ u := hcprod ▸ eisw_factor_dvd c hp
    have hcp : c p = L :=
      eisw_cofactor_eq_prime hu hcd hL hLc fun r hr hrc =>
        (honly p hpu r hr hrc).trans (honly p hpu L hL hLc).symm
    have hs := (hsplit p).symm
    rw [hcp] at hs
    exact eisw_witness_cofactor_impossible (Nat.prime_of_mem_primeFactors hp) (hEven hp)
      hq hL hLq hLe hLt hs
  have hLb : L ∣ b := hLb_or_u.resolve_right hLu
  have hLm : L ∈ m.primeFactors := by
    rw [hmpf]
    exact Finset.mem_union.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hL, hLb, hb0⟩))
  have hLnot : L ∉ u.primeFactors := fun hp => hLu (Nat.dvd_of_mem_primeFactors hp)
  have hLpow := hpower (hout L hLm hLnot)
  have hLe0 : N.factorization L ≠ 0 := by have := hpos hLm; omega
  have hw := eisw_odd_weight hL (hnot2 hLm) (hEven hLm) hLe0 hq hq4 hLpow
  have hc1 : (↑(row L) : ZMod L) = 1 := by
    change (↑(σ 1 (L ^ N.factorization L)) : ZMod L) = 1
    rw [sigma_one_apply_prime_pow hL]
    push_cast
    simp [Finset.sum_range_succ']
  rw [hLpow, Nat.cast_pow] at hc1
  have htwo : 2 ∣ orderOf (q : ZMod L) := by
    obtain ⟨j, hj⟩ := hLe
    exact ⟨j, by omega⟩
  exact (hw.not_two_dvd_nat (htwo.trans (orderOf_dvd_of_pow_eq_one hc1))).elim

/-- The same with a second witness `L` that divides `q + 1`.
No published source was checked; novelty not verified. -/
theorem pure_common_prime_of_squarefree_eulerIndex_of_witnesses_dvd_succ
    {N q a m b u K L : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hK : K.Prime) (hKq : K ∣ q + 1) (hK7 : ¬ IsSquare (-7 : ZMod K))
    (hL : L.Prime) (hL2 : L ≠ 2) (hLq : L ∣ q + 1)
    (hLt : ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
      ¬ t ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t, x ^ i ≠ L) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ (N.factorization p + 1).Prime ∧
      q % (N.factorization p + 1) = 1 ∧ p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧
      ∃ w, Odd w ∧ σ 1 (p ^ N.factorization p) = q ^ w := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hLT : L ∣ σ 1 (q ^ a) := by
    rw [← hqa]
    exact hLq.trans (succ_dvd_sigma_special hq (hqa ▸ ha))
  have horder : orderOf (q : ZMod L) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [eisw_cast_eq_neg_one hLq]
    have hpow : (-1 : ZMod L) ^ 2 = 1 := by ring
    have hne : (-1 : ZMod L) ≠ 1 := (eisw_one_ne_neg_one hL hL2).symm
    exact orderOf_eq_prime (by assumption) (by assumption)
  have hLe : Even (orderOf (q : ZMod L)) := by
    rw [horder]
    exact ⟨1, by decide⟩
  exact pure_common_prime_of_squarefree_eulerIndex_of_witnesses h hq hN hqm hT hu hJ
    hK hKq hK7 hL hL2 hLT hLe hLt

/-- Squarefree Euler index with the two witness primes: `(a + 1) / 2` is not squarefree.
No published source was checked; novelty not verified. -/
theorem not_squarefree_half_succ_of_squarefree_eulerIndex_of_witnesses {N q a m K L : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m))
    (hK : K.Prime) (hKq : K ∣ q + 1) (hK7 : ¬ IsSquare (-7 : ZMod K))
    (hL : L.Prime) (hL2 : L ≠ 2) (hLT : L ∣ σ 1 (q ^ a))
    (hLe : Even (orderOf (q : ZMod L)))
    (hLt : ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
      ¬ t ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t, x ^ i ≠ L) :
    ¬ Squarefree ((a + 1) / 2) := by
  intro hs
  obtain ⟨b, u, hT, hu⟩ := eisw_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, hp, hpb, hpu, -, -, hd, -⟩ :=
    pure_common_prime_of_squarefree_eulerIndex_of_witnesses h hq hN hqm hT hu hJ
      hK hKq hK7 hL hL2 hLT hLe hLt
  have he4 := (eisw_common_row_data h hq hN hqm hT hu hJ hp hpb hpu).2.2
  have hd2 := (pow_dvd_pow p (by omega : 2 ≤ N.factorization p - 2)).trans hd
  rw [pow_two] at hd2
  exact hp.ne_one (Nat.dvd_one.mp (hs p hd2).dvd)

/-- Squarefree Euler index with the two witness primes: `49 ≤ a`.
No published source was checked; novelty not verified. -/
theorem forty_nine_le_of_squarefree_eulerIndex_of_witnesses {N q a m K L : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m))
    (hK : K.Prime) (hKq : K ∣ q + 1) (hK7 : ¬ IsSquare (-7 : ZMod K))
    (hL : L.Prime) (hL2 : L ≠ 2) (hLT : L ∣ σ 1 (q ^ a))
    (hLe : Even (orderOf (q : ZMod L)))
    (hLt : ∀ t, t.Prime → t ≠ 2 → t ∣ L - 1 →
      ¬ t ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t, x ^ i ≠ L) :
    49 ≤ a := by
  obtain ⟨b, u, hT, hu⟩ := eisw_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, hp, hpb, hpu, -, -, hd, w, hw, hrow⟩ :=
    pure_common_prime_of_squarefree_eulerIndex_of_witnesses h hq hN hqm hT hu hJ
      hK hKq hK7 hL hL2 hLT hLe hLt
  obtain ⟨hp2, he, he4⟩ := eisw_common_row_data h hq hN hqm hT hu hJ hp hpb hpu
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

end OddPerfect

#print axioms OddPerfect.sq_add_add_one_ne_pow_of_neg_seven_not_isSquare
#print axioms OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_witnesses
#print axioms OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_witnesses_dvd_succ
#print axioms OddPerfect.not_squarefree_half_succ_of_squarefree_eulerIndex_of_witnesses
#print axioms OddPerfect.forty_nine_le_of_squarefree_eulerIndex_of_witnesses
