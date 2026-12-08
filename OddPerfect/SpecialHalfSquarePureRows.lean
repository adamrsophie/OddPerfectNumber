import OddPerfect.SpecialHalfSquarePart

/-!
# Half the special divisor sum: primes of b whose row is a power of q

Setting: N = q^a m^2 odd perfect with special prime q, σ(q^a)/2 = T = b^2 u, n = (a + 1)/2.
Let p be a prime of b, β = v_p(b), e = v_p(N). Then p^(2β) divides T, hence q^(a+1) - 1, and
e ≥ 2β. If the row of p is a power of q, σ(p^e) = q^w, then q^w (p - 1) = p^(e+1) - 1, so
(q^w (p - 1))^2 ≡ 1 and q^(a+1) ≡ 1 modulo p^(2β) give ((p - 1)^2)^n ≡ 1 modulo p^(2β); by
lifting the exponent, v_p(((p - 1)^2)^n - 1) = 1 + v_p(n), so p^(2β - 1) divides n. Hence the
part of b on such primes divides n. Every other prime p of b has a row σ(p^e) whose part prime
to q is odd and at least 3, and these parts divide the Euler index J = σ(m^2)/q^a. So
3^ω(b) ≤ 3^ω(n) J.
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shq_half_data {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    σ 1 (q ^ a) = 2 * (b ^ 2 * u) ∧ b ∣ m := by
  have hprod := sigma_special_mul_eulerIndex h hq hN hqm
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [hprod, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have he : σ 1 (q ^ a) = 2 * (b ^ 2 * u) := by omega
  rw [he, mul_assoc] at hprod
  have ht := Nat.eq_of_mul_eq_mul_left two_pos hprod
  have hd : b ^ 2 ∣ m ^ 2 := ⟨u * eulerIndex q a m, by rw [← mul_assoc, ht]⟩
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  have hb : b ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero 2 hm) (Nat.eq_zero_of_zero_dvd (by simpa using hd))
  refine ⟨he, (Nat.factorization_le_iff_dvd hb hm).mp ?_⟩
  intro p
  have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hb) (pow_ne_zero 2 hm)).mpr hd p
  rw [Nat.factorization_pow, Nat.factorization_pow] at hv
  change 2 * b.factorization p ≤ 2 * m.factorization p at hv
  omega

private lemma shq_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma shq_factorization_pos {p b : ℕ} (hp : p ∈ b.primeFactors) :
    0 < b.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.pos_of_ne_zero hp

private lemma shq_sigma_mul_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  have hpred : p - 1 + 1 = p := by have := hp.one_lt; omega
  induction e with
  | zero =>
    rw [sigma_one_apply_prime_pow hp]
    simp [hpred]
  | succ e ih =>
    have hs : σ 1 (p ^ (e + 1)) = σ 1 (p ^ e) + p ^ (e + 1) := by
      rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ _ (e + 1),
        ← sigma_one_apply_prime_pow hp]
    calc
      (p - 1) * σ 1 (p ^ (e + 1)) + 1
          = (p - 1) * p ^ (e + 1) + ((p - 1) * σ 1 (p ^ e) + 1) := by
              rw [hs, mul_add]
              ac_rfl
      _ = ((p - 1) + 1) * p ^ (e + 1) := by rw [ih, add_mul, one_mul]
      _ = p ^ (e + 1 + 1) := by rw [hpred, pow_succ p (e + 1), mul_comm]

private lemma shq_odd_sigma {p e : ℕ} (hp : p.Prime) (hpo : Odd p) (he : Even e) :
    Odd (σ 1 (p ^ e)) := by
  have hpcast : (p : ZMod 2) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 2).mpr
      (by rw [Nat.odd_iff.mp hpo, Nat.mod_eq_of_lt (by decide : 1 < 2)])
  have hcast : (↑(σ 1 (p ^ e)) : ZMod 2) = ↑(e + 1) := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
    simp only [Nat.cast_pow, hpcast, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  rw [Nat.odd_iff]
  obtain ⟨k, hk⟩ := he
  omega

private lemma shq_prime_not_dvd_prod {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ s, ¬ q ∣ f p) : ¬ q ∣ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Nat.dvd_one] using hq.ne_one
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    intro hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with hd | hd
    · exact hs p (Finset.mem_insert_self p s) hd
    · exact ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)) hd

private lemma shq_prod_prime_pow_dvd {s : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ^ f p ∣ n) : (∏ p ∈ s, p ^ f p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hps := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ r ∈ s, r.Prime ∧ r ^ f r ∣ n :=
      fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hnd : ¬ p ∣ ∏ r ∈ s, r ^ f r := by
      apply shq_prime_not_dvd_prod hps.1
      intro r hr hd
      have hpr := (Nat.prime_dvd_prime_iff_eq hps.1 (hs' r hr).1).mp
        (hps.1.dvd_of_dvd_pow hd)
      apply hp
      rwa [hpr]
    have hc := (hps.1.coprime_iff_not_dvd.mpr hnd).pow_left (f p)
    rw [Finset.prod_insert hp]
    exact hc.mul_dvd_of_dvd_of_dvd hps.2 (ih hs')

private lemma shq_sigma_prod_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {n : ℕ}
    (hn : n ≠ 0) : (∏ p ∈ s, σ 1 (p ^ n.factorization p)) ∣ σ 1 n := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    let k := ordCompl[p] n
    have hnk : p ^ n.factorization p * k = n := by
      change ordProj[p] n * ordCompl[p] n = n
      rw [Nat.ordProj_mul_ordCompl_eq_self]
    have hk : k ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hnk
      exact hn hnk.symm
    have he : ∀ r ∈ s, n.factorization r = k.factorization r := by
      intro r hr
      have hne : r ≠ p := by rintro rfl; exact hp hr
      have hf := congrArg (fun x : ℕ => x.factorization r) hnk
      rw [Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) hk, Finsupp.add_apply,
        hpp.factorization_pow, Finsupp.single_apply, ite_eq_right (Ne.symm hne), zero_add] at hf
      exact hf.symm
    have heq : (∏ r ∈ s, σ 1 (r ^ n.factorization r)) =
        ∏ r ∈ s, σ 1 (r ^ k.factorization r) :=
      Finset.prod_congr rfl fun r hr => by rw [he r hr]
    have hc : Nat.Coprime (p ^ n.factorization p) k :=
      (Nat.coprime_ordCompl hpp hn).pow_left _
    have hσ : σ 1 (p ^ n.factorization p) * σ 1 k = σ 1 n :=
      (isMultiplicative_sigma.map_mul_of_coprime hc).symm.trans
        (congrArg (fun x : ℕ => σ 1 x) hnk)
    have ht : (∏ r ∈ s, σ 1 (r ^ k.factorization r)) ∣ σ 1 k := by
      apply ih <;> first | exact hs' | exact hk
    rw [Finset.prod_insert hp, heq, ← hσ]
    exact mul_dvd_mul (dvd_refl _) ht

private lemma shq_prod_bounds (s : Finset ℕ) (f g : ℕ → ℕ)
    (hs : ∀ p ∈ s, 3 ≤ f p ∧ f p ∣ g p) :
    (3 ^ s.card ≤ ∏ p ∈ s, f p) ∧ (∏ p ∈ s, f p) ∣ ∏ p ∈ s, g p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨hle, hd⟩ := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
    have hfp := hs p (Finset.mem_insert_self p s)
    have hcard : (insert p s).card = s.card + 1 := Finset.card_insert_of_notMem hp
    rw [hcard, pow_succ, Finset.prod_insert hp,
      Finset.prod_insert hp, mul_comm (3 ^ s.card) 3]
    exact ⟨Nat.mul_le_mul hfp.1 hle, mul_dvd_mul hfp.2 hd⟩

/-- A prime `p` of `b` whose row `σ(p ^ e_p)` is a power of `q` satisfies
`p ^ (2 v_p(b) - 1) ∣ (a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem pow_dvd_half_succ_of_sigma_eq_special_pow {N q a m b u p w : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hp : p.Prime) (hpb : p ∣ b)
    (hrow : σ 1 (p ^ N.factorization p) = q ^ w) :
    p ^ (2 * b.factorization p - 1) ∣ (a + 1) / 2 := by
  obtain ⟨hm, -, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  obtain ⟨hσ, hbm⟩ := shq_half_data h hq hN hqm hT
  have hb : b ≠ 0 := by rintro rfl; exact hm (Nat.eq_zero_of_zero_dvd hbm)
  have hpm := hpb.trans hbm
  have hpq : p ≠ q := by rintro rfl; exact hqm hpm
  have hpo := (shq_odd_m h hN).of_dvd_nat hpm
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp hpo
    omega
  let e := N.factorization p
  let n := (a + 1) / 2
  let P := p ^ (2 * b.factorization p)
  change σ 1 (p ^ e) = q ^ w at hrow
  have h2n : a + 1 = 2 * n := by
    have := Nat.odd_iff.mp ha
    dsimp [n]
    omega
  have hn : n ≠ 0 := by omega
  have he : e = 2 * m.factorization p := by
    have hf := hfac p hpq
    rw [Nat.factorization_pow] at hf
    exact hf
  have hv := (Nat.factorization_le_iff_dvd hb hm).mpr hbm p
  have hPpow : P ∣ p ^ (e + 1) := pow_dvd_pow p (by omega)
  have hPsigma : P ∣ σ 1 (q ^ a) := by
    have hd : p ^ b.factorization p ∣ b := by
      have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp]
      exact pow_multiplicity_dvd _ _
    have hd2 : P ∣ b ^ 2 := by
      change p ^ (2 * b.factorization p) ∣ b ^ 2
      rw [mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd hd 2
    rw [hσ]
    exact (hd2.trans (dvd_mul_right (b ^ 2) u)).mul_left 2
  have hqzero : (↑((q - 1) * σ 1 (q ^ a)) : ZMod P) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hPsigma.mul_left _)
  have hqone : (q : ZMod P) ^ (a + 1) = 1 := by
    calc
      _ = (↑((q - 1) * σ 1 (q ^ a) + 1) : ZMod P) := by
        rw [shq_sigma_mul_add_one hq, Nat.cast_pow]
      _ = 1 := by rw [Nat.cast_add, hqzero, Nat.cast_one, zero_add]
  have hpzero : (p : ZMod P) ^ (e + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hPpow
  have hpeq := congrArg (fun z : ℕ => (z : ZMod P)) (shq_sigma_mul_add_one hp e)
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
  have hle : 2 * b.factorization p ≤ multiplicity p (x ^ n - 1) :=
    (multiplicity_dvd_iff_le (by omega : x ^ n - 1 ≠ 0)).mp hdiv
  change p ^ (2 * b.factorization p - 1) ∣ n
  exact (multiplicity_dvd_iff_le hn).mpr (by omega)

/-- The part of `b` on the primes whose row is a power of `q` divides `(a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem prod_pure_dvd_half_succ {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    (∏ p ∈ b.primeFactors.filter (fun p => σ 1 (p ^ N.factorization p) =
        q ^ padicValNat q (σ 1 (p ^ N.factorization p))),
      p ^ b.factorization p) ∣ (a + 1) / 2 := by
  apply shq_prod_prime_pow_dvd
  intro p hp
  obtain ⟨hpb, hrow⟩ := Finset.mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpb
  have hd := pow_dvd_half_succ_of_sigma_eq_special_pow h hq hN hqm hT hpp
    (Nat.dvd_of_mem_primeFactors hpb) hrow
  have hpos := shq_factorization_pos hpb
  exact ⟨hpp, (pow_dvd_pow p (by omega)).trans hd⟩

/-- The primes of `b` whose row is not a power of `q` number at most `log_3 J`.
No published source was checked; novelty not verified. -/
theorem three_pow_card_impure_le_eulerIndex {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    3 ^ (b.primeFactors.filter (fun p => σ 1 (p ^ N.factorization p) ≠
        q ^ padicValNat q (σ 1 (p ^ N.factorization p)))).card ≤
      eulerIndex q a m := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hbm := (shq_half_data h hq hN hqm hT).2
  let row (p : ℕ) := σ 1 (p ^ N.factorization p)
  let F := b.primeFactors.filter (fun p => row p ≠ q ^ padicValNat q (row p))
  let c (p : ℕ) := ordCompl[q] (row p)
  have hpdata : ∀ p ∈ F, p.Prime ∧ p ∣ m ∧ p ≠ q := by
    intro p hp
    have hpb := (Finset.mem_filter.mp hp).1
    have hpm := (Nat.dvd_of_mem_primeFactors hpb).trans hbm
    exact ⟨Nat.prime_of_mem_primeFactors hpb, hpm, fun he => hqm (he ▸ hpm)⟩
  have hrow0 : ∀ p ∈ F, row p ≠ 0 :=
    fun p hp => (sigma_pos 1 _ (pow_ne_zero _ (hpdata p hp).1.ne_zero)).ne'
  have hsplit (p : ℕ) : ordProj[q] (row p) * c p = row p := by
    change ordProj[q] (row p) * ordCompl[q] (row p) = row p
    rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hc (p : ℕ) (hp : p ∈ F) : 3 ≤ c p ∧ c p ∣ row p := by
    obtain ⟨hpp, hpm, hpq⟩ := hpdata p hp
    have hrowodd : Odd (row p) := by
      apply shq_odd_sigma hpp ((shq_odd_m h hN).of_dvd_nat hpm)
      rw [hfac p hpq, Nat.factorization_pow]
      change Even (2 * m.factorization p)
      exact ⟨m.factorization p, by omega⟩
    have hd : c p ∣ row p := by
      rw [← hsplit p]
      exact dvd_mul_left _ _
    have hcodd := hrowodd.of_dvd_nat hd
    have hc1 : c p ≠ 1 := by
      intro he
      have hsp := hsplit p
      rw [he, mul_one] at hsp
      have : Fact q.Prime := ⟨hq⟩
      have hv : (row p).factorization q = padicValNat q (row p) := by
        rw [Nat.factorization_def _ hq, Nat.padicValNat_def]
      exact (Finset.mem_filter.mp hp).2
        (by simpa only [← hv] using hsp.symm)
    exact ⟨by have := Nat.odd_iff.mp hcodd; omega, hd⟩
  have hrows : (∏ p ∈ F, row p) ∣ σ 1 (m ^ 2) := by
    have heq : (∏ p ∈ F, row p) = ∏ p ∈ F, σ 1 (p ^ (m ^ 2).factorization p) :=
      Finset.prod_congr rfl fun p hp => by dsimp [row]; rw [hfac p (hpdata p hp).2.2]
    rw [heq]
    exact shq_sigma_prod_dvd (fun p hp => (hpdata p hp).1) (pow_ne_zero 2 hm)
  obtain ⟨hle, hd⟩ := shq_prod_bounds F c row hc
  have hcop : Nat.Coprime (∏ p ∈ F, c p) (q ^ a) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    apply shq_prime_not_dvd_prod hq
    intro p hp
    exact hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq (hrow0 p hp))
  have hJ := hd.trans hrows
  rw [sigma_sq_eq_mul_eulerIndex h hq hN hqm] at hJ
  have hJpos : 0 < eulerIndex q a m :=
    lt_of_lt_of_le (by decide) (three_le_eulerIndex h hq hN hqm)
  exact hle.trans (Nat.le_of_dvd hJpos (hcop.dvd_of_dvd_mul_left hJ))

/-- `3 ^ ω(b) ≤ 3 ^ ω((a + 1) / 2) * J`.
Three to the number of prime factors of `b` is at most the Euler index times three to the
number of prime factors of `(a + 1) / 2`, counting distinct primes in both cases.
No published source was checked; novelty not verified. -/
theorem three_pow_card_primeFactors_le {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    3 ^ b.primeFactors.card ≤ 3 ^ ((a + 1) / 2).primeFactors.card * eulerIndex q a m := by
  let n := (a + 1) / 2
  let S := b.primeFactors.filter (fun p => σ 1 (p ^ N.factorization p) =
    q ^ padicValNat q (σ 1 (p ^ N.factorization p)))
  let F := b.primeFactors.filter (fun p => σ 1 (p ^ N.factorization p) ≠
    q ^ padicValNat q (σ 1 (p ^ N.factorization p)))
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hn : n ≠ 0 := by
    have := ha.pos
    dsimp [n]
    omega
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpb, hrow⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpb
    have hd := pow_dvd_half_succ_of_sigma_eq_special_pow h hq hN hqm hT hpp
      (Nat.dvd_of_mem_primeFactors hpb) hrow
    have hpos := shq_factorization_pos hpb
    have hpd := (dvd_pow_self p (by omega : 2 * b.factorization p - 1 ≠ 0)).trans hd
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpd, hn⟩
  have hcard : S.card + F.card = b.primeFactors.card := by
    dsimp [S, F]
    exact Finset.card_filter_add_card_filter_not
      (fun p => σ 1 (p ^ N.factorization p) = q ^ padicValNat q (σ 1 (p ^ N.factorization p)))
  change 3 ^ b.primeFactors.card ≤ 3 ^ n.primeFactors.card * eulerIndex q a m
  rw [← hcard, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Finset.card_le_card hsub))
    (show 3 ^ F.card ≤ eulerIndex q a m from three_pow_card_impure_le_eulerIndex h hq hN hqm hT)

end OddPerfect

#print axioms OddPerfect.pow_dvd_half_succ_of_sigma_eq_special_pow
#print axioms OddPerfect.prod_pure_dvd_half_succ
#print axioms OddPerfect.three_pow_card_impure_le_eulerIndex
#print axioms OddPerfect.three_pow_card_primeFactors_le
