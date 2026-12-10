import OddPerfect.EulerIndexSquarefree
import OddPerfect.SpecialHalfSquareOrders
import OddPerfect.SpecialHalfSquareFermatRows

/-!
# A squarefree Euler index forces a prime p with p^3 dividing q^(p-1) - 1

Setting: N = q^a m^2 odd perfect with special prime q, J = σ(m^2)/q^a the Euler index,
σ(q^a)/2 = b^2 u with u squarefree. If J is squarefree, then m = u b (`EulerIndexSquarefree`).
The count of that module is done here without the assumption that b and u are coprime: with G the
set of common primes of b and u, ω(N) ≤ ω((a + 1)/2) + 4 + 2 |G|. A common prime p whose row
σ(p^e) is a power of q has p^2 dividing (a + 1)/2. If every common prime divided (a + 1)/2, the
count would give ω(N) ≤ 3 + 2 ω((a + 1)/2) + (number of such p), against ω(N) ≥ 7 and
τ(a + 1) ≤ ω(N). So some common prime p does not divide (a + 1)/2. For it, p^3 divides σ(q^a)
and p does not divide a + 1, so the order d of q modulo p exceeds 1, p^3 divides Φ_d(q)
(`SpecialHalfSquareOrders`) and p^3 divides q^(p-1) - 1. This is a necessary condition; a
squarefree Euler index is not excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eisc_even_half {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  omega

private lemma eisc_sq_mul_squarefree (n : ℕ) :
    ∃ b u : ℕ, n = b ^ 2 * u ∧ Squarefree u := by
  obtain ⟨b, u, h₁, h₂⟩ := exists_sq_mul_squarefree n
  exact ⟨b, u, by solve_by_elim only [Eq.symm, h₁, h₂], by assumption⟩

private lemma eisc_primeFactors_pow (x : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (x ^ k).primeFactors = x.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, hn⟩
    exact ⟨hp, hp.dvd_of_dvd_pow hd, fun hz => hn (by rw [hz, zero_pow hk])⟩
  · rintro ⟨hp, hd, hn⟩
    exact ⟨hp, hd.trans (dvd_pow_self x hk), pow_ne_zero k hn⟩

private lemma eisc_prod_dvd {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma eisc_factor_dvd {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    eisc_prod_dvd (Finset.singleton_subset_iff.mpr hp) f

private lemma eisc_dvd_prod_iff {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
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
    exact hd.trans (eisc_factor_dvd f hp)

private lemma eisc_sigma_prime_pow_product (S : Finset ℕ) (e : ℕ → ℕ)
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
      obtain ⟨r, hr, hdr⟩ := (eisc_dvd_prod_iff hpp S (fun r => r ^ e r)).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq hpp (hpr r hr)).mp (hpp.dvd_of_dvd_pow hdr)
      exact hp (he.symm ▸ hr)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, ih hpr]
    exact (isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (e p))).symm

private lemma eisc_sigma_product {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p)) = σ 1 n := by
  have hprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  exact (eisc_sigma_prime_pow_product _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)).trans
    (congrArg (fun x => σ 1 x) hprod)

private lemma eisc_coprime_of_mul_dvd {x y u : ℕ} (hu : Squarefree u) (hd : x * y ∣ u) :
    Nat.Coprime x y := by
  by_contra hc
  have hg : Nat.gcd x y ≠ 1 := hc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpx := hpg.trans (Nat.gcd_dvd_left x y)
  have hpy := hpg.trans (Nat.gcd_dvd_right x y)
  have hu' : IsUnit p := hu p ((mul_dvd_mul hpx hpy).trans hd)
  exact hp.ne_one (Nat.dvd_one.mp hu'.dvd)

private lemma eisc_card_le_product {u : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0)
    (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ S, f p ≠ 1)
    (hd : (∏ p ∈ S, f p) ∣ u) :
    S.card ≤ (∏ p ∈ S, f p).primeFactors.card := by
  induction S using Finset.induction_on with
  | empty => exact Nat.zero_le _
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp] at hd ⊢
    have hc := eisc_coprime_of_mul_dvd hu hd
    have hfp := hf p (Finset.mem_insert_self _ _)
    have hfp0 : f p ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hd
      exact hu0 (Nat.eq_zero_of_zero_dvd hd)
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hfp
    have hpos : 0 < (f p).primeFactors.card :=
      Finset.card_pos.mpr ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrd, hfp0⟩⟩
    have hle := ih (fun r hr => hf r (Finset.mem_insert_of_mem hr))
      ((dvd_mul_left _ _).trans hd)
    rw [Finset.card_insert_of_notMem hp, hc.primeFactors_mul,
      Finset.card_union_of_disjoint hc.disjoint_primeFactors]
    omega

private lemma eisc_padic_eq_factorization {q n : ℕ} (hq : q.Prime) :
    padicValNat q n = n.factorization q := by
  rw [Nat.factorization_def _ hq, Nat.padicValNat_def]

private lemma eisc_pure_square_dvd_half {r q a : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hr2 : r ≠ 2) (hrσ : r ∣ σ 1 (q ^ a)) (hrow : phi3 r = q)
    (hhalf : a + 1 = 2 * ((a + 1) / 2)) : r ∣ (a + 1) / 2 := by
  have hpred : r ∣ q - 1 := by
    rw [← hrow, phi3, Nat.add_sub_cancel]
    exact ⟨r + 1, by ring⟩
  have hlte := padicValNat_sigma_prime_pow_of_dvd_pred (a := a) hq hr hr2 hpred
  have hσ0 := (sigma_pos 1 (q ^ a) (pow_ne_zero a hq.ne_zero)).ne'
  have hv : 1 ≤ (σ 1 (q ^ a)).factorization r := by
    have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrσ, hσ0⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hrmem
    exact Nat.pos_of_ne_zero hrmem
  have hle : 1 ≤ (a + 1).factorization r := by
    rw [eisc_padic_eq_factorization hr, eisc_padic_eq_factorization hr] at hlte
    rwa [← hlte]
  have hra : r ∣ a + 1 := by
    have hrmem : r ∈ (a + 1).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    exact Nat.dvd_of_mem_primeFactors hrmem
  rw [hhalf] at hra
  exact (hr.dvd_mul.mp hra).resolve_left fun hd =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)

private lemma eisc_two_pow_le_card_divisors {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hn
  have hle : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p + 1 := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  rw [hcard, ← Finset.prod_const]
  exact Finset.prod_le_prod hle

private lemma eisc_primeFactors_subset {v u : ℕ} (hu : u ≠ 0) (hd : v ∣ u) :
    v.primeFactors ⊆ u.primeFactors :=
  fun _ hp => Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd, hu⟩

private lemma eisc_card_impure_le {u : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0)
    {S : Finset ℕ} {f : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hS : (∏ p ∈ S, f p) ∣ u) (hf : ∀ p ∈ S.filter P, f p ≠ 1) :
    (S.filter P).card ≤ (∏ p ∈ S, f p).primeFactors.card := by
  have hsub := eisc_prod_dvd (show S.filter P ⊆ S from
    fun _ hp => (Finset.mem_filter.mp hp).1) f
  have hS0 : (∏ p ∈ S, f p) ≠ 0 := by
    intro h0
    rw [h0] at hS
    exact hu0 (Nat.eq_zero_of_zero_dvd hS)
  exact (eisc_card_le_product hu hu0 _ f hf (hsub.trans hS)).trans
    (Finset.card_le_card (eisc_primeFactors_subset hS0 hsub))

private lemma eisc_sigma_mul_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  have he := sigma_prime_pow_mul_pred hp e
  rw [mul_comm (σ 1 (p ^ e)) (p - 1)] at he
  have := pow_pos hp.pos (e + 1)
  omega

private lemma eisc_factorization_pos {p n : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.pos_of_ne_zero hp

private lemma eisc_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma eisc_cube_dvd_sigma {N q a m b u p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hpb : p ∣ b) (hpu : p ∣ u) : p ^ 3 ∣ σ 1 (q ^ a) := by
  have hd : p ^ 3 ∣ b ^ 2 * u := by
    rw [pow_succ p 2]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hpb 2) hpu
  rw [eisc_even_half h hq hN hqm, hT]
  exact hd.mul_left 2

private lemma eisc_sq_dvd_half_of_pure_cube {q a p e w : ℕ} (hq : q.Prime)
    (hp : p.Prime) (hpo : Odd p) (ha : Odd a) (he : 2 ≤ e)
    (hcube : p ^ 3 ∣ σ 1 (q ^ a)) (hrow : σ 1 (p ^ e) = q ^ w) :
    p ^ 2 ∣ (a + 1) / 2 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp hpo
    omega
  let P := p ^ 3
  let n := (a + 1) / 2
  have h2n : a + 1 = 2 * n := by
    have := Nat.odd_iff.mp ha
    dsimp [n]
    omega
  have hn : n ≠ 0 := by omega
  have hPpow : P ∣ p ^ (e + 1) := pow_dvd_pow p (by omega)
  have hqzero : (↑((q - 1) * σ 1 (q ^ a)) : ZMod P) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hcube.mul_left _)
  have hqone : (q : ZMod P) ^ (a + 1) = 1 := by
    calc
      _ = (↑((q - 1) * σ 1 (q ^ a) + 1) : ZMod P) := by
        rw [eisc_sigma_mul_add_one hq, Nat.cast_pow]
      _ = 1 := by rw [Nat.cast_add, hqzero, Nat.cast_one, zero_add]
  have hpzero : (p : ZMod P) ^ (e + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hPpow
  have hpeq := congrArg (fun z : ℕ => (z : ZMod P)) (eisc_sigma_mul_add_one hp e)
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
      obtain ⟨k, hk⟩ := (multiplicity_dvd_iff_le hx0).mpr h2
      rw [hxpred, pow_two, mul_assoc] at hk
      exact hnot2 ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos hk⟩
    omega
  rw [one_pow, hvx] at hlte
  have hle : 3 ≤ multiplicity p (x ^ n - 1) :=
    (multiplicity_dvd_iff_le (by omega : x ^ n - 1 ≠ 0)).mp hdiv
  exact (multiplicity_dvd_iff_le hn).mpr (by omega)

private lemma eisc_count {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m)) :
    let n := (a + 1) / 2
    let t := n.primeFactors.card
    N.primeFactors.card ≤ t + 4 + 2 * (Nat.gcd b u).primeFactors.card ∧
      ((∀ p, p.Prime → p ∣ b → p ∣ u → p ∣ n) →
        (N.primeFactors.card ≤ 3 + 2 * t ∨
          (N.primeFactors.card ≤ 3 + 3 * t ∧ ∃ p, p.Prime ∧ p ^ 2 ∣ n))) := by
  classical
  dsimp only
  obtain ⟨hm, -, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hk : m / (u * b) = 1 := by
    rw [hmul, Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hu0 hb0))]
  have hJu : eulerIndex q a m = u := by
    have he := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).2
    simpa only [hk, one_pow, mul_one] using he
  let R := u.primeFactors
  let E := b.primeFactors
  let A := R.filter (fun p => p ∉ E)
  let G := R.filter (fun p => p ∈ E)
  let n := (a + 1) / 2
  let row (p : ℕ) := σ 1 (p ^ N.factorization p)
  let c (p : ℕ) := ordCompl[q] (row p)
  let pure (p : ℕ) : Prop := row p = q ^ padicValNat q (row p)
  let Z := A.filter pure
  let B := E.filter pure
  let I := A.filter (fun p => ¬ pure p)
  let F := E.filter (fun p => ¬ pure p)
  let K := ∏ p ∈ A, c p
  let L := ∏ p ∈ E, c p
  have hG : G = (Nat.gcd b u).primeFactors := by
    have hg0 : Nat.gcd b u ≠ 0 := by
      intro hz
      have hd := Nat.gcd_dvd_left b u
      rw [hz] at hd
      exact hb0 (Nat.eq_zero_of_zero_dvd hd)
    ext p
    simp only [G, R, E, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hpu, _⟩, ⟨_, hpb, _⟩⟩
      exact ⟨hp, Nat.dvd_gcd hpb hpu, hg0⟩
    · rintro ⟨hp, hg, _⟩
      exact ⟨⟨hp, hg.trans (Nat.gcd_dvd_right b u), hu0⟩,
        ⟨hp, hg.trans (Nat.gcd_dvd_left b u), hb0⟩⟩
  have hRG : G.card + A.card = R.card :=
    Finset.card_filter_add_card_filter_not (fun p => p ∈ E)
  have hdis : Disjoint A E :=
    Finset.disjoint_left.mpr fun _ hr he => (Finset.mem_filter.mp hr).2 he
  have hmpf : m.primeFactors = A ∪ E := by
    rw [hmul, Nat.primeFactors_mul hu0 hb0]
    change R ∪ E = A ∪ E
    ext p
    by_cases he : p ∈ E <;> simp [A, he]
  have hpmq {p : ℕ} (hp : p ∈ m.primeFactors) : p ≠ q :=
    fun he => hqm (he ▸ Nat.dvd_of_mem_primeFactors hp)
  have hAm : A ⊆ m.primeFactors := by
    intro r hr
    rw [hmpf]
    exact Finset.mem_union.mpr (Or.inl hr)
  have hEm : E ⊆ m.primeFactors := by
    intro r hr
    rw [hmpf]
    exact Finset.mem_union.mpr (Or.inr hr)
  have hnotb {r : ℕ} (hr : r ∈ A) : ¬ r ∣ b := by
    obtain ⟨hru, hre⟩ := Finset.mem_filter.mp hr
    intro hd
    exact hre (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hru, hd, hb0⟩)
  have hqs : q.primeFactors = {q} := by
    ext p
    rw [Finset.mem_singleton]
    constructor
    · intro hp
      exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hq).mp
        (Nat.dvd_of_mem_primeFactors hp)
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨hq, dvd_refl _, hq.ne_zero⟩
  have hNpf : N.primeFactors = insert q (A ∪ E) := by
    rw [hN, Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
      eisc_primeFactors_pow q ha.pos.ne', eisc_primeFactors_pow m two_ne_zero,
      hqs, hmpf]
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have hNcard : N.primeFactors.card = A.card + E.card + 1 := by
    have hqnot : q ∉ A ∪ E := fun hp => hpmq (hmpf.symm ▸ hp) rfl
    rw [hNpf, Finset.card_insert_of_notMem hqnot, Finset.card_union_of_disjoint hdis]
  have hrowA {r : ℕ} (hr : r ∈ A) : row r = phi3 r := by
    have hru : r ∈ u.primeFactors := (Finset.mem_filter.mp hr).1
    have huval : u.factorization r = 1 := by
      have := hu.natFactorization_le_one r
      have := eisc_factorization_pos hru
      omega
    have hmval : m.factorization r = 1 := by
      rw [hmul, Nat.factorization_mul hu0 hb0, Finsupp.add_apply, huval,
        Nat.factorization_eq_zero_of_not_dvd (hnotb hr), add_zero]
    have hnval := hfac r (hpmq (hAm hr))
    rw [Nat.factorization_pow] at hnval
    change N.factorization r = 2 * m.factorization r at hnval
    rw [hmval, mul_one] at hnval
    change σ 1 (r ^ N.factorization r) = phi3 r
    rw [hnval]
    exact sigma_prime_sq (Nat.prime_of_mem_primeFactors hru)
  have hrowprod : (∏ p ∈ m.primeFactors, row p) = σ 1 (m ^ 2) := by
    rw [← eisc_sigma_product (pow_ne_zero 2 hm), eisc_primeFactors_pow m two_ne_zero]
    exact Finset.prod_congr rfl fun p hp => by
      change σ 1 (p ^ N.factorization p) = σ 1 (p ^ (m ^ 2).factorization p)
      rw [hfac p (hpmq hp)]
  have hσm : σ 1 (m ^ 2) = q ^ a * u := by
    rw [sigma_sq_eq_mul_eulerIndex h hq hN hqm, hJu]
  have hsplit (p : ℕ) : ordProj[q] (row p) * c p = row p := by
    change ordProj[q] (row p) * ordCompl[q] (row p) = row p
    rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hc_dvd (p : ℕ) : c p ∣ row p := by
    rw [← hsplit p]
    exact dvd_mul_left _ _
  have hcnonunit {p : ℕ} (hp : ¬ pure p) : c p ≠ 1 := by
    intro hc
    have hs := hsplit p
    rw [hc, mul_one] at hs
    apply hp
    change row p = q ^ padicValNat q (row p)
    rw [eisc_padic_eq_factorization hq]
    exact hs.symm
  have hKL : K * L ∣ u := by
    change (∏ p ∈ A, c p) * (∏ p ∈ E, c p) ∣ u
    rw [← Finset.prod_union hdis, ← hmpf]
    have hd : (∏ p ∈ m.primeFactors, c p) ∣ q ^ a * u := by
      rw [← hσm, ← hrowprod]
      apply Finset.prod_dvd_prod_of_dvd
      intro p _
      exact hc_dvd p
    have hcoprod : Nat.Coprime (∏ p ∈ m.primeFactors, c p) (q ^ a) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply hq.coprime_iff_not_dvd.mpr
      intro hdiv
      obtain ⟨p, hp, hpd⟩ := (eisc_dvd_prod_iff hq m.primeFactors c).mp hdiv
      have hp0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hrow0 : row p ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hp0)).ne'
      exact (hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hrow0)) hpd
    exact hcoprod.dvd_of_dvd_mul_left hd
  have hKd : K ∣ u := (dvd_mul_right K L).trans hKL
  have hLd : L ∣ u := (dvd_mul_left L K).trans hKL
  have hKLcard : K.primeFactors.card + L.primeFactors.card ≤ R.card := by
    have hc := eisc_coprime_of_mul_dvd hu hKL
    rw [← Finset.card_union_of_disjoint hc.disjoint_primeFactors, ← hc.primeFactors_mul]
    exact Finset.card_le_card (eisc_primeFactors_subset hu0 hKL)
  have hIcard : I.card ≤ K.primeFactors.card :=
    eisc_card_impure_le hu hu0 (S := A) (f := c) (P := fun p => ¬ pure p) hKd
      (fun _ hp => hcnonunit (Finset.mem_filter.mp hp).2)
  have hZA : Z.card + I.card = A.card :=
    Finset.card_filter_add_card_filter_not pure
  have hFle : F.card ≤ L.primeFactors.card :=
    eisc_card_impure_le hu hu0 (S := E) (f := c) (P := fun p => ¬ pure p) hLd
      (fun _ hp => hcnonunit (Finset.mem_filter.mp hp).2)
  have hFcard : F.card ≤ G.card + Z.card := by omega
  have hBE : B.card + F.card = E.card :=
    Finset.card_filter_add_card_filter_not pure
  have hZrow {r : ℕ} (hr : r ∈ Z) : phi3 r = q := by
    obtain ⟨hrA, hpure⟩ := Finset.mem_filter.mp hr
    have hru : r ∈ u.primeFactors := (Finset.mem_filter.mp hrA).1
    have he : phi3 r = q ^ padicValNat q (row r) := (hrowA hrA).symm.trans hpure
    have hpos : 1 < phi3 r := by
      have hprime := (Nat.prime_of_mem_primeFactors hru).two_le
      unfold phi3
      omega
    have hj : 1 ≤ padicValNat q (row r) := by
      by_contra hj
      rw [show padicValNat q (row r) = 0 by omega, pow_zero] at he
      omega
    rw [phi3_eq_prime_pow_exponent hq (Nat.prime_of_mem_primeFactors hru) hj he, pow_one] at he
    exact he
  have hZcard : Z.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr s hs
    exact phi3_strictMono.injective ((hZrow hr).trans (hZrow hs).symm)
  let R1 := A.filter (fun r => r % 3 = 1)
  let P1 := R.filter (fun r => r = 3 ∨ r % 3 = 1)
  have hR1 : R1.card ≤ 1 := by
    have he : R.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))) = R1 := by
      ext r
      simp only [R1, A, E, Finset.mem_filter, hk, mul_one]
      constructor
      · rintro ⟨hru, hr1, hn⟩
        exact ⟨⟨hru, fun he => hn (Nat.dvd_of_mem_primeFactors he)⟩, hr1⟩
      · rintro ⟨⟨hru, hn⟩, hr1⟩
        exact ⟨hru, hr1, fun hd => hn
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hru, hd, hb0⟩)⟩
    have hle := card_receivers_le_eulerIndex h hq hN hqm hT hu
    rw [he] at hle
    exact hle.trans (hJ.natFactorization_le_one 3)
  have hKP : K.primeFactors ⊆ P1 := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hru : r ∈ R := eisc_primeFactors_subset hu0 hKd hr
    have hd : r ∣ ∏ p ∈ A, c p := Nat.dvd_of_mem_primeFactors hr
    obtain ⟨p, hp, hpd⟩ := (eisc_dvd_prod_iff hrp A c).mp hd
    have hphi : r ∣ phi3 p := (hrowA hp) ▸ (hpd.trans (hc_dvd p))
    refine Finset.mem_filter.mpr ⟨hru, ?_⟩
    by_cases hr3 : r = 3
    · exact Or.inl hr3
    · exact Or.inr (prime_dvd_phi3_mod_three hrp hr3 hphi)
  have hPcard : P1.card ≤ 2 + G.card := by
    have hsub : P1 ⊆ insert 3 (R1 ∪ G) := by
      intro r hr
      obtain ⟨hru, hr⟩ := Finset.mem_filter.mp hr
      rcases hr with hr3 | hr1
      · exact Finset.mem_insert.mpr (Or.inl hr3)
      · apply Finset.mem_insert_of_mem
        by_cases hre : r ∈ E
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hru, hre⟩))
        · exact Finset.mem_union.mpr (Or.inl
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hru, hre⟩, hr1⟩))
    have := Finset.card_le_card hsub
    have := Finset.card_insert_le 3 (R1 ∪ G)
    have := Finset.card_union_le R1 G
    omega
  have hAcard : A.card ≤ Z.card + 2 + G.card := by
    have := Finset.card_le_card hKP
    omega
  have hupper : N.primeFactors.card ≤ 3 + 2 * Z.card + 2 * G.card + B.card := by omega
  have hhalf : a + 1 = 2 * n := by
    have := Nat.odd_iff.mp ha
    dsimp [n]
    omega
  have hn : n ≠ 0 := by omega
  have hZsub : Z ⊆ n.primeFactors := by
    intro r hr
    have hrA : r ∈ A := (Finset.mem_filter.mp hr).1
    have hru : r ∈ u.primeFactors := (Finset.mem_filter.mp hrA).1
    have hrp := Nat.prime_of_mem_primeFactors hru
    have hro := (eisc_odd_m h hN).of_dvd_nat (Nat.dvd_of_mem_primeFactors (hAm hrA))
    have hr2 : r ≠ 2 := by have := Nat.odd_iff.mp hro; omega
    have hrσ : r ∣ σ 1 (q ^ a) := by
      rw [eisc_even_half h hq hN hqm, hT]
      exact ((Nat.dvd_of_mem_primeFactors hru).trans (dvd_mul_left u (b ^ 2))).mul_left 2
    exact Nat.mem_primeFactors.mpr
      ⟨hrp, eisc_pure_square_dvd_half hrp hq hr2 hrσ (hZrow hr) hhalf, hn⟩
  have hBsub : B ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨hrb, hpure⟩ := Finset.mem_filter.mp hr
    change r ∈ b.primeFactors at hrb
    have hrp := Nat.prime_of_mem_primeFactors hrb
    have hd := pow_dvd_half_succ_of_sigma_eq_special_pow h hq hN hqm hT hrp
      (Nat.dvd_of_mem_primeFactors hrb) hpure
    have := eisc_factorization_pos hrb
    exact Nat.mem_primeFactors.mpr
      ⟨hrp, (dvd_pow_self r (by omega : 2 * b.factorization r - 1 ≠ 0)).trans hd, hn⟩
  have hZdis : Disjoint Z E :=
    Finset.disjoint_left.mpr fun _ hr hs =>
      (Finset.disjoint_left.mp hdis) (Finset.mem_filter.mp hr).1 hs
  have hZB : Z.card + B.card ≤ n.primeFactors.card := by
    have hdis' : Disjoint Z B :=
      Finset.disjoint_left.mpr fun _ hr hs =>
        (Finset.disjoint_left.mp hZdis) hr (Finset.mem_filter.mp hs).1
    rw [← Finset.card_union_of_disjoint hdis']
    exact Finset.card_le_card (Finset.union_subset hZsub hBsub)
  refine ⟨?_, ?_⟩
  · rw [← hG]
    change N.primeFactors.card ≤ n.primeFactors.card + 4 + 2 * G.card
    omega
  · intro hall
    let PG := B.filter (fun p => p ∈ G)
    let PE := B.filter (fun p => p ∉ G)
    have hPsplit : PG.card + PE.card = B.card :=
      Finset.card_filter_add_card_filter_not (fun p => p ∈ G)
    have hGsub : G ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hpu, hpb⟩ := Finset.mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpu
      exact Nat.mem_primeFactors.mpr ⟨hpp,
        hall p hpp (Nat.dvd_of_mem_primeFactors hpb) (Nat.dvd_of_mem_primeFactors hpu), hn⟩
    have hPG : PG.card ≤ n.primeFactors.card :=
      Finset.card_le_card (fun p hp => hGsub ((Finset.mem_filter.mp hp).2))
    have hsum : Z.card + (G.card + PE.card) ≤ n.primeFactors.card := by
      have hGE : Disjoint G PE :=
        Finset.disjoint_left.mpr fun _ hp hr => (Finset.mem_filter.mp hr).2 hp
      have hZG : Disjoint Z (G ∪ PE) := by
        apply Finset.disjoint_left.mpr
        intro p hp hr
        apply (Finset.disjoint_left.mp hZdis) hp
        rcases Finset.mem_union.mp hr with hr | hr
        · exact (Finset.mem_filter.mp hr).2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      have hPEsub : PE ⊆ n.primeFactors :=
        fun p hp => hBsub (show p ∈ B from (Finset.mem_filter.mp hp).1)
      rw [← Finset.card_union_of_disjoint hGE, ← Finset.card_union_of_disjoint hZG]
      exact Finset.card_le_card (Finset.union_subset hZsub (Finset.union_subset hGsub hPEsub))
    change N.primeFactors.card ≤ 3 + 2 * n.primeFactors.card ∨
      (N.primeFactors.card ≤ 3 + 3 * n.primeFactors.card ∧ ∃ p, p.Prime ∧ p ^ 2 ∣ n)
    by_cases hz : PG.card = 0
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, ?_⟩
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
      obtain ⟨hpB, hpG⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpu, hpb⟩ := Finset.mem_filter.mp hpG
      have hpp := Nat.prime_of_mem_primeFactors hpu
      have hpm := Nat.dvd_of_mem_primeFactors (hEm hpb)
      have he := hfac p (hpmq (hEm hpb))
      rw [Nat.factorization_pow] at he
      change N.factorization p = 2 * m.factorization p at he
      have := eisc_factorization_pos (hEm hpb)
      exact ⟨p, hpp, eisc_sq_dvd_half_of_pure_cube (e := N.factorization p) hq hpp
        ((eisc_odd_m h hN).of_dvd_nat hpm) ha (by omega) (eisc_cube_dvd_sigma h hq hN hqm hT
          (Nat.dvd_of_mem_primeFactors hpb) (Nat.dvd_of_mem_primeFactors hpu))
        ((Finset.mem_filter.mp hpB).2)⟩

private lemma eisc_val_dvd_iff {p k x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    p ^ k ∣ x ↔ k ≤ padicValNat p x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_dvd_iff_le hx

private lemma eisc_three_two_pow_le_twice_card_divisors {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hd : p ^ 2 ∣ n) :
    3 * 2 ^ n.primeFactors.card ≤ 2 * n.divisors.card := by
  have hpS := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p two_ne_zero).trans hd, hn⟩
  let S := n.primeFactors.erase p
  have hS : insert p S = n.primeFactors := Finset.insert_erase hpS
  have hnot : p ∉ S := by simp [S]
  have hcard : S.card + 1 = n.primeFactors.card := by
    rw [← hS, Finset.card_insert_of_notMem hnot]
  have hprod : n.divisors.card = (n.factorization p + 1) *
      (∏ r ∈ S, (n.factorization r + 1)) := by
    rw [Nat.card_divisors hn, ← hS, Finset.prod_insert hnot]
  have hpval := (eisc_val_dvd_iff hp hn).mp hd
  rw [eisc_padic_eq_factorization hp] at hpval
  have hle : 2 ^ S.card ≤ ∏ r ∈ S, (n.factorization r + 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun r hr => by
      have := eisc_factorization_pos (Finset.mem_erase.mp hr).2
      omega
  have hbound := Nat.mul_le_mul (show 3 ≤ n.factorization p + 1 by omega) hle
  rw [← hcard, pow_succ, hprod]
  calc
    3 * (2 ^ S.card * 2) = 2 * (3 * 2 ^ S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 hbound

private lemma eisc_growth {t : ℕ} (ht : 2 ≤ t) :
    3 + 2 * t < 2 * 2 ^ t ∧ 3 + 3 * t < 3 * 2 ^ t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  clear ht
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih
    rw [show k.succ + 2 = (k + 2) + 1 by omega, pow_succ]
    constructor <;> omega

private lemma eisc_outside_data {N q a m b u p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m))
    (hp : p.Prime) (hpb : p ∣ b) (hpu : p ∣ u) (hpn : ¬ p ∣ (a + 1) / 2) :
    p ∣ m ∧ p ≠ 2 ∧ p ≠ q ∧ 1 < orderOf (q : ZMod p) ∧
      orderOf (q : ZMod p) ∣ a + 1 ∧ orderOf (q : ZMod p) ∣ p - 1 ∧
      3 ≤ padicValNat p (σ 1 (q ^ a)) ∧
      padicValNat p ((a + 1) / orderOf (q : ZMod p)) = 0 := by
  have hpm : p ∣ m := by
    rw [eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ]
    exact hpb.mul_left u
  have hpo := (eisc_odd_m h hN).of_dvd_nat hpm
  have hp2 : p ≠ 2 := by have := Nat.odd_iff.mp hpo; omega
  have hhalf : a + 1 = 2 * ((a + 1) / 2) := by
    have := Nat.odd_iff.mp (EqSupport.euler_frame h hq hN hqm).2.2.1
    omega
  have hpna : ¬ p ∣ a + 1 := by
    rw [hhalf]
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    · exact hpn hd
  have hcube := eisc_cube_dvd_sigma h hq hN hqm hT hpb hpu
  have hv := (eisc_val_dvd_iff hp (sigma_pos 1 _ (pow_ne_zero a hq.ne_zero)).ne').mp hcube
  have hps := (dvd_pow_self p (by decide : (3 : ℕ) ≠ 0)).trans hcube
  obtain ⟨hpq, hcases⟩ := prime_dvd_sigma_prime_pow hq hp hps
  rcases hcases with ⟨-, hd⟩ | ⟨hord, hda, hdp⟩
  · exact (hpna hd).elim
  · refine ⟨hpm, hp2, hpq, hord, hda, hdp, hv, ?_⟩
    rw [Nat.padicValNat_def]
    apply multiplicity_eq_zero_of_not_dvd
    intro hpdiv
    apply hpna
    exact hpdiv.trans ⟨orderOf (q : ZMod p), by
      rw [mul_comm ((a + 1) / orderOf (q : ZMod p)), Nat.mul_div_cancel' hda]⟩

private lemma eisc_val_int_cast (p n : ℕ) : padicValInt p (n : ℤ) = padicValNat p n := by
  unfold padicValInt
  simp [Nat.padicValNat_def]

/-- If the Euler index is squarefree and `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, then
`ω(N) ≤ ω((a + 1) / 2) + 4 + 2 ω(gcd(b, u))`.
No published source was checked; novelty not verified. -/
theorem card_primeFactors_le_add_gcd_of_squarefree_eulerIndex {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m)) :
    N.primeFactors.card ≤
      ((a + 1) / 2).primeFactors.card + 4 + 2 * (Nat.gcd b u).primeFactors.card :=
  (eisc_count h hq hN hqm hT hu hJ).1

/-- If the Euler index is squarefree and `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, then
some common prime of `b` and `u` does not divide `(a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem exists_prime_dvd_gcd_not_dvd_half_succ_of_squarefree_eulerIndex {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m)) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ ¬ p ∣ (a + 1) / 2 := by
  by_contra hnone
  have hall : ∀ p, p.Prime → p ∣ b → p ∣ u → p ∣ (a + 1) / 2 := by
    intro p hp hpb hpu
    by_contra hpn
    exact hnone ⟨p, hp, hpb, hpu, hpn⟩
  let n := (a + 1) / 2
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have ha4 := (mod_four_special h hq (hqa ▸ ha)).2
  rw [hqa] at ha4
  have hhalf : a + 1 = 2 * n := by dsimp [n]; omega
  have hn : n ≠ 0 := by omega
  have hodd : Odd n := Nat.odd_iff.mpr (by dsimp [n]; omega)
  have hqN : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, hN ▸ (dvd_pow_self q ha.pos.ne').mul_right (m ^ 2), h.ne_zero⟩
  have htau := card_divisors_succ_factorization_le h hqN
  rw [hqa] at htau
  have htwice : (a + 1).divisors.card = 2 * n.divisors.card := by
    rw [hhalf]
    have hc := Nat.coprime_two_left.mpr hodd
    have htwo : (2 : ℕ).divisors.card = 2 := by decide
    simpa only [htwo] using hc.card_divisors_mul
  rw [htwice] at htau
  have hseven := seven_le_card_primeFactors h
  rcases (eisc_count h hq hN hqm hT hu hJ).2 hall with hup | ⟨hup, p, hp, hpd⟩
  · change N.primeFactors.card ≤ 3 + 2 * n.primeFactors.card at hup
    have ht : 2 ≤ n.primeFactors.card := by omega
    have hlo := Nat.mul_le_mul_left 2 (eisc_two_pow_le_card_divisors hn)
    exact (not_lt_of_ge (hlo.trans (htau.trans hup))) (eisc_growth ht).1
  · change N.primeFactors.card ≤ 3 + 3 * n.primeFactors.card at hup
    have ht : 2 ≤ n.primeFactors.card := by omega
    have hlo := eisc_three_two_pow_le_twice_card_divisors hn hp hpd
    exact (not_lt_of_ge (hlo.trans (htau.trans hup))) (eisc_growth ht).2

/-- If the Euler index is squarefree, some prime `p` of `m` outside `(a + 1) / 2` has order
`d > 1` of `q` modulo `p` with `d ∣ a + 1` and `p ^ 3 ∣ Φ_d(q)`.
No published source was checked; novelty not verified. -/
theorem exists_prime_cube_dvd_cyclotomic_of_squarefree_eulerIndex {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) :
    ∃ p, p.Prime ∧ p ∣ m ∧ ¬ p ∣ (a + 1) / 2 ∧ 1 < orderOf (q : ZMod p) ∧
      orderOf (q : ZMod p) ∣ a + 1 ∧
      (p : ℤ) ^ 3 ∣ (Polynomial.cyclotomic (orderOf (q : ZMod p)) ℤ).eval (q : ℤ) := by
  obtain ⟨b, u, hT, hu⟩ := eisc_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, hp, hpb, hpu, hpn⟩ :=
    exists_prime_dvd_gcd_not_dvd_half_succ_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hpm, hp2, -, hord, hda, -, hv, hquot⟩ :=
    eisc_outside_data h hq hN hqm hT hu hJ hp hpb hpu hpn
  refine ⟨p, hp, hpm, hpn, hord, hda, ?_⟩
  let C := (Polynomial.cyclotomic (orderOf (q : ZMod p)) ℤ).eval (q : ℤ)
  have hC : 0 < C := Polynomial.cyclotomic_pos' _ (by exact_mod_cast hq.one_lt)
  have hvC := padicValNat_sigma_eq_padicValInt_cyclotomic_add hq hp hp2 hord hda
  rw [hquot, add_zero] at hvC
  have hvabs : padicValNat p C.natAbs = padicValInt p C := by
    rw [← eisc_val_int_cast, Int.natAbs_of_nonneg hC.le]
  have hC0 : C.natAbs ≠ 0 := by
    intro hz
    have he := Int.natAbs_of_nonneg hC.le
    rw [hz, Nat.cast_zero] at he
    exact hC.ne' he.symm
  have hd : p ^ 3 ∣ C.natAbs := (eisc_val_dvd_iff hp hC0).mpr (by
    rw [hvabs, ← hvC]
    exact hv)
  change (p : ℤ) ^ 3 ∣ C
  rw [← Nat.cast_pow, ← Int.natAbs_of_nonneg hC.le]
  exact Int.natCast_dvd_natCast.mpr hd

/-- If the Euler index is squarefree, some prime `p` of `m` has `p ^ 3 ∣ q ^ (p - 1) - 1`.
No published source was checked; novelty not verified. -/
theorem exists_prime_cube_dvd_fermat_of_squarefree_eulerIndex {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) :
    ∃ p, p.Prime ∧ p ∣ m ∧ p ^ 3 ∣ q ^ (p - 1) - 1 := by
  obtain ⟨b, u, hT, hu⟩ := eisc_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, hp, hpb, hpu, hpn⟩ :=
    exists_prime_dvd_gcd_not_dvd_half_succ_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hpm, hp2, hpq, hord, hda, hdp, hv, hquot⟩ :=
    eisc_outside_data h hq hN hqm hT hu hJ hp hpb hpu hpn
  let d := orderOf (q : ZMod p)
  have hpos : 1 < d := hord
  have hd : q ^ d - 1 ≠ 0 := by
    have := Nat.one_lt_pow (show d ≠ 0 by omega) hq.one_lt
    omega
  have hval := padicValNat_sigma_prime_pow_of_orderOf_dvd hq hp hp2 hpq.symm hord hda
  rw [hquot, add_zero] at hval
  have hc : p ^ 3 ∣ q ^ d - 1 :=
    (eisc_val_dvd_iff hp hd).mpr (hval ▸ hv)
  obtain ⟨k, hk⟩ := hdp
  refine ⟨p, hp, hpm, hc.trans ?_⟩
  change q ^ d - 1 ∣ q ^ (p - 1) - 1
  rw [hk, pow_mul]
  simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (q ^ d) 1 k

end OddPerfect

#print axioms OddPerfect.card_primeFactors_le_add_gcd_of_squarefree_eulerIndex
#print axioms OddPerfect.exists_prime_dvd_gcd_not_dvd_half_succ_of_squarefree_eulerIndex
#print axioms OddPerfect.exists_prime_cube_dvd_cyclotomic_of_squarefree_eulerIndex
#print axioms OddPerfect.exists_prime_cube_dvd_fermat_of_squarefree_eulerIndex
