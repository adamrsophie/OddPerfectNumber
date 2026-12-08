import OddPerfect.SpecialHalfSquarePart

/-!
# Half the special divisor sum: primes of b and Fermat quotients of their rows

Setting: N = q^a m^2 odd perfect with special prime q, σ(q^a)/2 = b^2 u, n = (a + 1)/2. Let p
be a prime of b with β = v_p(b), and write its row as σ(p^e) = q^w c. Since p^(2β) divides
q^(2n) - 1 and p^(e+1) with e ≥ 2β, the number z = (p - 1) c satisfies z^(2n) ≡ 1 modulo
p^(2β). If p^2 does not divide z^(p-1) - 1, lifting the exponent gives 2β ≤ 1 + v_p(n), so
p^(2β - 1) divides n. This extends `SpecialHalfSquarePureRows` (the case c = 1). If
p^(2β - 1) does not divide n, then p^2 divides both q^(p-1) - 1 and ((p - 1) c)^(p-1) - 1.
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma sfr_half_data {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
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

private lemma sfr_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma sfr_factorization_pos {p b : ℕ} (hp : p ∈ b.primeFactors) :
    0 < b.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.pos_of_ne_zero hp

private lemma sfr_sigma_mul_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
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

private lemma sfr_prime_not_dvd_prod {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ s, ¬ q ∣ f p) : ¬ q ∣ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Nat.dvd_one] using hq.ne_one
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    intro hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with hd | hd
    · exact hs p (Finset.mem_insert_self p s) hd
    · exact ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)) hd

private lemma sfr_prod_prime_pow_dvd {s : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ^ f p ∣ n) : (∏ p ∈ s, p ^ f p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hps := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ r ∈ s, r.Prime ∧ r ^ f r ∣ n :=
      fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hnd : ¬ p ∣ ∏ r ∈ s, r ^ f r := by
      apply sfr_prime_not_dvd_prod hps.1
      intro r hr hd
      have hpr := (Nat.prime_dvd_prime_iff_eq hps.1 (hs' r hr).1).mp
        (hps.1.dvd_of_dvd_pow hd)
      apply hp
      rwa [hpr]
    have hc := (hps.1.coprime_iff_not_dvd.mpr hnd).pow_left (f p)
    rw [Finset.prod_insert hp]
    exact hc.mul_dvd_of_dvd_of_dvd hps.2 (ih hs')

private lemma sfr_row_frame {N q a m b u p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hp : p.Prime) (hpb : p ∣ b) :
    Odd p ∧ p ≠ q ∧ (a + 1) / 2 ≠ 0 ∧
      p ^ (2 * b.factorization p) ∣ p ^ (N.factorization p + 1) ∧
      (q : ZMod (p ^ (2 * b.factorization p))) ^ (2 * ((a + 1) / 2)) = 1 := by
  obtain ⟨hm, -, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  obtain ⟨hσ, hbm⟩ := sfr_half_data h hq hN hqm hT
  have hb : b ≠ 0 := by rintro rfl; exact hm (Nat.eq_zero_of_zero_dvd hbm)
  have hpm := hpb.trans hbm
  have hpq : p ≠ q := by rintro rfl; exact hqm hpm
  have hpo := (sfr_odd_m h hN).of_dvd_nat hpm
  let e := N.factorization p
  let n := (a + 1) / 2
  let P := p ^ (2 * b.factorization p)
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
  refine ⟨hpo, hpq, hn, hPpow, ?_⟩
  change (q : ZMod P) ^ (2 * n) = 1
  rw [← h2n]
  calc
    _ = (↑((q - 1) * σ 1 (q ^ a) + 1) : ZMod P) := by
      rw [sfr_sigma_mul_add_one hq, Nat.cast_pow]
    _ = 1 := by rw [Nat.cast_add, hqzero, Nat.cast_one, zero_add]

private lemma sfr_row_neg_one {P p q e w c : ℕ} (hp : p.Prime)
    (hrow : σ 1 (p ^ e) = q ^ w * c) (hP : P ∣ p ^ (e + 1)) :
    (↑((p - 1) * c) : ZMod P) * (q : ZMod P) ^ w = -1 := by
  have heq : (p - 1) * c * q ^ w + 1 = p ^ (e + 1) := by
    calc
      _ = (p - 1) * (q ^ w * c) + 1 := by ac_rfl
      _ = _ := by rw [← hrow, sfr_sigma_mul_add_one hp]
  have hs : (↑((p - 1) * c) : ZMod P) * (q : ZMod P) ^ w + 1 = 0 := by
    calc
      _ = (↑((p - 1) * c * q ^ w + 1) : ZMod P) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
      _ = 0 := by
        rw [heq]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hP
  calc
    _ = (↑((p - 1) * c) : ZMod P) * (q : ZMod P) ^ w + 1 - 1 := by ring
    _ = -1 := by rw [hs, zero_sub]

private lemma sfr_dvd_sub_one_iff {d x : ℕ} (hx : 1 ≤ x) :
    d ∣ x - 1 ↔ (x : ZMod d) = 1 := by
  rw [← Nat.modEq_iff_dvd' hx, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]

private lemma sfr_lift_fermat {p z k n : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hz : 1 < z) (hzd : ¬ p ∣ z) (hn : n ≠ 0)
    (hone : (z : ZMod (p ^ k)) ^ (2 * n) = 1)
    (hfq : ¬ p ^ 2 ∣ z ^ (p - 1) - 1) :
    p ^ (k - 1) ∣ n := by
  have : Fact p.Prime := ⟨hp⟩
  let y := z ^ (p - 1)
  have hp1 : p - 1 ≠ 0 := by have := hp.one_lt; omega
  have hy : 1 < y := Nat.one_lt_pow hp1 hz
  have hyn : 1 < y ^ (2 * n) := Nat.one_lt_pow (by omega) hy
  have hz0 : (z : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hzd
  have hyone : (y : ZMod p) = 1 := by
    change (↑(z ^ (p - 1)) : ZMod p) = 1
    rw [Nat.cast_pow]
    obtain ⟨j, hj⟩ := ZMod.orderOf_dvd_card_sub_one hz0
    rw [hj, pow_mul, pow_orderOf_eq_one, one_pow]
  have hyd : p ∣ y - 1 := (sfr_dvd_sub_one_iff hy.le).mpr hyone
  have hv : multiplicity p (y - 1) = 1 := by
    have hy0 : y - 1 ≠ 0 := by omega
    have h1 : 1 ≤ multiplicity p (y - 1) :=
      (multiplicity_dvd_iff_le hy0).mp (by rwa [pow_one])
    have h2 : ¬ 2 ≤ multiplicity p (y - 1) :=
      fun h2 => hfq ((multiplicity_dvd_iff_le hy0).mpr h2)
    omega
  have hpred : ¬ p ∣ 2 := by
    intro hd
    have := Nat.le_of_dvd two_pos hd
    have := hp.two_le
    have := Nat.odd_iff.mp hpo
    omega
  have hvn : multiplicity p (2 * n) = multiplicity p n := by
    rw [Nat.multiplicity_mul two_ne_zero hn, multiplicity_eq_zero_of_not_dvd hpred, zero_add]
  have hlte := Nat.multiplicity_pow_sub_pow (p := p) (x := y) (y := 1)
    hpo hy hyd (fun hd => hzd (hp.dvd_of_dvd_pow hd)) (by omega : 2 * n ≠ 0)
  rw [one_pow, hv, hvn] at hlte
  have hcast : (y : ZMod (p ^ k)) ^ (2 * n) = 1 := by
    change (↑(z ^ (p - 1)) : ZMod (p ^ k)) ^ (2 * n) = 1
    rw [Nat.cast_pow, ← pow_mul, mul_comm (p - 1) (2 * n),
      pow_mul (z : ZMod (p ^ k)) (2 * n) (p - 1), hone, one_pow]
  have hd : p ^ k ∣ y ^ (2 * n) - 1 := (sfr_dvd_sub_one_iff hyn.le).mpr (by
    rw [Nat.cast_pow]
    exact hcast)
  have hle : k ≤ multiplicity p (y ^ (2 * n) - 1) :=
    (multiplicity_dvd_iff_le (by omega : y ^ (2 * n) - 1 ≠ 0)).mp hd
  exact (multiplicity_dvd_iff_le hn).mpr (by omega)

/-- A prime `p` of `b` with row `q ^ w * c` and `p ^ 2 ∤ ((p - 1) * c) ^ (p - 1) - 1`
satisfies `p ^ (2 * v_p(b) - 1) ∣ (a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem pow_dvd_half_succ_of_not_sq_dvd_row {N q a m b u p w c : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hp : p.Prime) (hpb : p ∣ b)
    (hrow : σ 1 (p ^ N.factorization p) = q ^ w * c)
    (hfq : ¬ p ^ 2 ∣ ((p - 1) * c) ^ (p - 1) - 1) :
    p ^ (2 * b.factorization p - 1) ∣ (a + 1) / 2 := by
  obtain ⟨hpo, -, hn, hPpow, hqone⟩ := sfr_row_frame h hq hN hqm hT hp hpb
  let P := p ^ (2 * b.factorization p)
  let z := (p - 1) * c
  let n := (a + 1) / 2
  have hnot : ¬ p ∣ z := by
    have : Fact p.Prime := ⟨hp⟩
    have hc : (z : ZMod p) * (q : ZMod p) ^ w = -1 :=
      sfr_row_neg_one hp hrow (dvd_pow_self p (Nat.succ_ne_zero _))
    intro hd
    have hz0 : (z : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hz0, zero_mul] at hc
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) hc.symm
  have hc0 : c ≠ 0 := by
    intro hc
    apply hnot
    change p ∣ (p - 1) * c
    rw [hc, mul_zero]
    exact dvd_zero _
  have hz : 1 < z := by
    have hle : (p - 1) * 1 ≤ (p - 1) * c :=
      Nat.mul_le_mul_left (p - 1) (Nat.pos_of_ne_zero hc0)
    rw [mul_one] at hle
    have := hp.two_le
    have := Nat.odd_iff.mp hpo
    dsimp [z]
    omega
  have hneg : (z : ZMod P) * (q : ZMod P) ^ w = -1 :=
    sfr_row_neg_one hp hrow hPpow
  have hqw : ((q : ZMod P) ^ w) ^ (2 * n) = 1 := by
    rw [← pow_mul, mul_comm w (2 * n), pow_mul (q : ZMod P) (2 * n) w, hqone, one_pow]
  have hone : (z : ZMod P) ^ (2 * n) = 1 := by
    calc
      _ = ((z : ZMod P) * (q : ZMod P) ^ w) ^ (2 * n) := by
        rw [mul_pow, hqw, mul_one]
      _ = 1 := by rw [hneg, pow_mul (-1 : ZMod P) 2 n]; norm_num
  exact sfr_lift_fermat hp hpo hz hnot hn hone hfq

/-- A prime `p` of `b` with `p ^ (2 * v_p(b) - 1) ∤ (a + 1) / 2` satisfies
`p ^ 2 ∣ q ^ (p - 1) - 1` and `p ^ 2 ∣ ((p - 1) * c) ^ (p - 1) - 1`.
No published source was checked; novelty not verified. -/
theorem sq_dvd_of_not_pow_dvd_half_succ {N q a m b u p w c : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hp : p.Prime) (hpb : p ∣ b)
    (hrow : σ 1 (p ^ N.factorization p) = q ^ w * c)
    (hn : ¬ p ^ (2 * b.factorization p - 1) ∣ (a + 1) / 2) :
    p ^ 2 ∣ q ^ (p - 1) - 1 ∧ p ^ 2 ∣ ((p - 1) * c) ^ (p - 1) - 1 := by
  obtain ⟨hpo, hpq, hn0, -, hqone⟩ := sfr_row_frame h hq hN hqm hT hp hpb
  have hnot : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  constructor
  · by_contra hfq
    exact hn (sfr_lift_fermat hp hpo hq.one_lt hnot hn0 hqone hfq)
  · by_contra hfq
    exact hn (pow_dvd_half_succ_of_not_sq_dvd_row h hq hN hqm hT hp hpb hrow hfq)

/-- The part of `b` on the primes `p` whose row `σ(p ^ e) = q ^ w * c` (`c` prime to `q`) has
`p ^ 2 ∤ ((p - 1) * c) ^ (p - 1) - 1` divides `(a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem prod_fermat_rows_dvd_half_succ {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    (∏ p ∈ b.primeFactors.filter (fun p => ¬ p ^ 2 ∣ ((p - 1) * (σ 1 (p ^ N.factorization p) /
        q ^ padicValNat q (σ 1 (p ^ N.factorization p)))) ^ (p - 1) - 1),
      p ^ b.factorization p) ∣ (a + 1) / 2 := by
  apply sfr_prod_prime_pow_dvd
  intro p hp
  obtain ⟨hpb, hfq⟩ := Finset.mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpb
  let r := σ 1 (p ^ N.factorization p)
  let w := padicValNat q r
  let c := r / q ^ w
  have hrow : r = q ^ w * c := by
    have : Fact q.Prime := ⟨hq⟩
    have hv : r.factorization q = w := by
      dsimp [w]
      rw [Nat.factorization_def _ hq, Nat.padicValNat_def]
    have hs : ordProj[q] r * ordCompl[q] r = r := by rw [Nat.ordProj_mul_ordCompl_eq_self]
    change q ^ r.factorization q * (r / q ^ r.factorization q) = r at hs
    rw [hv] at hs
    exact hs.symm
  have hd := pow_dvd_half_succ_of_not_sq_dvd_row h hq hN hqm hT hpp
    (Nat.dvd_of_mem_primeFactors hpb) hrow hfq
  have hpos := sfr_factorization_pos hpb
  exact ⟨hpp, (pow_dvd_pow p (by omega)).trans hd⟩

end OddPerfect

#print axioms OddPerfect.pow_dvd_half_succ_of_not_sq_dvd_row
#print axioms OddPerfect.sq_dvd_of_not_pow_dvd_half_succ
#print axioms OddPerfect.prod_fermat_rows_dvd_half_succ
