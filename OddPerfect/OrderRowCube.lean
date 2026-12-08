import OddPerfect.RowCostNine
import OddPerfect.StrongSquareRow
import OddPerfect.ThreeFreeParity

/-!
# A cubic bound for rows whose index is not the order

For distinct odd primes p and q with q at least 5 and an even e > 0, let w be the valuation
of q in σ(p^e). If e + 1 is not the order of p modulo q, then q^(3w) ≤ p^e. This sharpens
the contrapositive of `orderOf_eq_of_ordCompl_sigma_pow_three_lt` (RowConcentration), which
gives q^(3w) < (27/8) p^e. It is stronger than 9 q^(2w) ≤ p^e of RowCostNine when q^w ≥ 9;
for q^w equal to 1, 5 or 7 the bound of RowCostNine is the stronger one.

Setting: N = q^a m^2 odd perfect with special prime q. An order row is an ordinary prime p
whose exponent e satisfies e + 1 = ord_q(p). If m ≤ q^a, then q^a times the product of p^e
over the order rows is at most the cube of the product of their powers q^w. If moreover 3
does not divide N, then with S the order rows of exponent 2 and O the other order rows,
(∏_S p^2)^4 (∏_O p^e)^2 ≤ (∏_S q^w)^7 (∏_O q^w)^6. For q − 1 = 3·2^k the set O is empty and
StrongSquareRow gives a stronger bound for a single row (exponent ratio close to 4/3, against
8/7 here); the new content is for other special primes. A general step without the branch:
if 3 does not divide N, the product of p^2 over the ordinary primes of exponent 2 is at most
the product of their powers q^w times the product of p^e over the other ordinary primes.
Branch results: m ≤ q^a is a hypothesis and q^a < m is not proved. Nothing is excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma orc_dvd_sub_one_iff {q x : ℕ} (hx : 1 ≤ x) :
    q ∣ x - 1 ↔ (x : ZMod q) = 1 := by
  rw [← Nat.modEq_iff_dvd' hx, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]

private lemma orc_pow_padicValNat_dvd {q n : ℕ} [Fact q.Prime] :
    q ^ padicValNat q n ∣ n := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd _ _

private lemma orc_succ_cube_le_pow (e : ℕ) (he : 2 ≤ e) : (e + 1) ^ 3 ≤ 11 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    calc
      (k + 1 + 1) ^ 3 ≤ (2 * (k + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (k + 1) ^ 3 := by ring
      _ ≤ 8 * 11 ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ 11 * 11 ^ k := Nat.mul_le_mul_right _ (by decide)
      _ = 11 ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma orc_large_index_le_pow (t : ℕ) (ht : 5 ≤ t) : t ≤ 3 ^ (t - 3) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ]
    exact (show k + 1 ≤ k * 3 by omega).trans (Nat.mul_le_mul_right 3 ih)

private lemma orc_exp {d t e : ℕ} (hd : 3 ≤ d) (ht : 3 ≤ t) (h : e + 1 = d * t) :
    3 * d - 1 + 3 * (t - 3) ≤ e := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 3 := ⟨t - 3, by omega⟩
  rw [Nat.add_sub_cancel, show 3 * (d' + 3) - 1 = 3 * d' + 8 by omega]
  nlinarith [Nat.zero_le (d' * t')]

private lemma orc_cancel_right {x y z : ℕ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y :=
  le_of_not_gt fun hgt => (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right hgt hz)

private lemma orc_ordinary {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p ∈ N.primeFactors) (hpq : p ≠ q) :
    p.Prime ∧ p ≠ 2 ∧ Even (N.factorization p) ∧ 0 < N.factorization p := by
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hpp := Nat.prime_of_mem_primeFactors hp
  refine ⟨hpp, fun h2 => h.not_two_dvd (h2 ▸ Nat.dvd_of_mem_primeFactors hp), ?_, ?_⟩
  · rw [hfac p hpq, Nat.factorization_pow]
    exact ⟨m.factorization p, by simp [two_mul]⟩
  · rw [← Nat.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

private lemma orc_special_ge_five {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : 5 ≤ q := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have := hq.two_le
  omega

private lemma orc_special_prod {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (∏ p ∈ N.primeFactors.erase q, q ^ (σ 1 (p ^ N.factorization p)).factorization q) =
      q ^ a := by
  obtain ⟨-, hqa, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq5 := orc_special_ge_five h hq hN hqm
  have hq2 : q ≠ 2 := by omega
  have hsum : (∑ p ∈ N.primeFactors.erase q,
      (σ 1 (p ^ N.factorization p)).factorization q) = a := by
    rw [← hqa, factorization_eq_sum_erase h.2 hq hq2]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Nat.factorization_def _ hq, ← Nat.padicValNat_def]
  rw [Finset.prod_pow_eq_pow_sum, hsum]

private lemma orc_ordCompl_prod {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[q] (∏ p ∈ S, f p) = ∏ p ∈ S, ordCompl[q] (f p) := by
  have : Fact q.Prime := ⟨hq⟩
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, pow_zero] using
      (show ordCompl[q] (q ^ 0) = 1 by rw [Nat.ordCompl_self_pow hq])
  | @insert p S hp ih =>
    simp only [Finset.prod_insert hp, Nat.ordCompl_mul, ih]

private lemma orc_coprime {x y : ℕ} (h : ∀ p, p.Prime → p ∣ x → ¬ p ∣ y) :
    Nat.Coprime x y := by
  by_contra hc
  have hg : x.gcd y ≠ 1 := hc
  have hd := Nat.minFac_dvd (x.gcd y)
  exact h _ (Nat.minFac_prime hg) (hd.trans (Nat.gcd_dvd_left x y))
    (hd.trans (Nat.gcd_dvd_right x y))

private lemma orc_sq_prod {S : Finset ℕ} {N : ℕ} (f : ℕ → ℕ → ℕ)
    (he : ∀ p ∈ S, N.factorization p = 2) :
    (∏ p ∈ S, f p (N.factorization p)) = ∏ p ∈ S, f p 2 :=
  Finset.prod_congr rfl fun p hp => by rw [he p hp]

private lemma orc_prod_cube {T : Finset ℕ} {x y : ℕ → ℕ}
    (h : ∀ p ∈ T, y p ^ 3 ≤ x p) :
    (∏ p ∈ T, y p) ^ 3 ≤ ∏ p ∈ T, x p := by
  simpa only [Finset.prod_pow] using Finset.prod_le_prod h

private lemma orc_eliminate {XS Xn YO Yn QS Qn RO Rn : ℕ}
    (hXn : 0 < Xn) (hYn : 0 < Yn) (hYO : 0 < YO)
    (hc1 : Qn ^ 3 ≤ Xn) (hc2 : Rn ^ 3 ≤ Yn)
    (hbr : XS * Xn * Yn * YO ≤ (QS * Qn * RO * Rn) ^ 2)
    (hcf : XS * Xn ≤ QS * Qn * (Yn * YO)) :
    XS ^ 4 * YO ^ 2 ≤ QS ^ 7 * RO ^ 6 := by
  have hA : XS ^ 3 * Xn * Yn * YO ^ 3 ≤ QS ^ 6 * RO ^ 6 := by
    apply orc_cancel_right (Nat.mul_pos (pow_pos hXn 2) (pow_pos hYn 2))
    calc
      _ = (XS * Xn * Yn * YO) ^ 3 := by ring
      _ ≤ ((QS * Qn * RO * Rn) ^ 2) ^ 3 := Nat.pow_le_pow_left hbr 3
      _ = QS ^ 6 * RO ^ 6 * ((Qn ^ 3) ^ 2 * (Rn ^ 3) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left hc1 2) (Nat.pow_le_pow_left hc2 2))
  have hB : XS ^ 3 * Xn ^ 2 ≤ QS ^ 3 * Yn ^ 3 * YO ^ 3 := by
    apply orc_cancel_right hXn
    calc
      _ = (XS * Xn) ^ 3 := by ring
      _ ≤ (QS * Qn * (Yn * YO)) ^ 3 := Nat.pow_le_pow_left hcf 3
      _ = (QS ^ 3 * Yn ^ 3 * YO ^ 3) * Qn ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc1
  have hC : XS ^ 12 * Xn ^ 5 * YO ^ 6 ≤ QS ^ 21 * RO ^ 18 := by
    apply orc_cancel_right (Nat.mul_pos (pow_pos hYn 3) (pow_pos hYO 3))
    calc
      _ = (XS ^ 3 * Xn * Yn * YO ^ 3) ^ 3 * (XS ^ 3 * Xn ^ 2) := by ring
      _ ≤ (QS ^ 6 * RO ^ 6) ^ 3 * (QS ^ 3 * Yn ^ 3 * YO ^ 3) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hA 3) hB
      _ = _ := by ring
  have hXn5 : 1 ≤ Xn ^ 5 := pow_pos hXn 5
  have hD : (XS ^ 4 * YO ^ 2) ^ 3 ≤ (QS ^ 7 * RO ^ 6) ^ 3 := calc
    _ = XS ^ 12 * 1 * YO ^ 6 := by ring
    _ ≤ XS ^ 12 * Xn ^ 5 * YO ^ 6 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hXn5)
    _ ≤ QS ^ 21 * RO ^ 18 := hC
    _ = _ := by ring
  exact le_of_not_gt fun hgt => (not_lt_of_ge hD) (Nat.pow_lt_pow_left hgt (by decide))

/-- For distinct odd primes `p` and `q` with `5 ≤ q` and an even `e > 0`: if `e + 1` is not
the order of `p` modulo `q`, then `q ^ (3 w) ≤ p ^ e`, where `w` is the valuation of `q` in
`σ(p ^ e)`.
No published source was checked; novelty not verified. -/
theorem pow_three_mul_factorization_sigma_prime_pow_le {p q e : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hq5 : 5 ≤ q) (hpq : p ≠ q) (he : Even e) (he0 : 0 < e)
    (hne : orderOf (p : ZMod q) ≠ e + 1) :
    q ^ (3 * (σ 1 (p ^ e)).factorization q) ≤ p ^ e := by
  have : Fact q.Prime := ⟨hq⟩
  rw [Nat.factorization_def _ hq, ← Nat.padicValNat_def]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq2 : q ≠ 2 := by omega
  by_cases hdp : q ∣ p - 1
  · rw [padicValNat_sigma_prime_pow_of_dvd_pred hp hq hq2 hdp, pow_mul']
    have he2 : 2 ≤ e := by obtain ⟨k, hk⟩ := he; omega
    have hp11 : 11 ≤ p := by
      obtain ⟨k, hk⟩ := hdp
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hk
        omega
      have hk1 : k ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hk
        have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
        have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
        omega
      have hmul : q * 2 ≤ q * k := Nat.mul_le_mul_left q (by omega)
      omega
    have hle : q ^ padicValNat q (e + 1) ≤ e + 1 :=
      Nat.le_of_dvd (Nat.succ_pos e) orc_pow_padicValNat_dvd
    calc
      _ ≤ (e + 1) ^ 3 := Nat.pow_le_pow_left hle 3
      _ ≤ 11 ^ e := orc_succ_cube_le_pow e he2
      _ ≤ p ^ e := Nat.pow_le_pow_left hp11 e
  set d := orderOf (p : ZMod q)
  by_cases hdv : d ∣ e + 1
  swap
  · rw [padicValNat_sigma_prime_pow_of_not_orderOf_dvd hp hq hdv, mul_zero, pow_zero]
    exact pow_pos hp.pos _
  have hd1 : d ≠ 1 := by
    intro h1
    apply hdp
    rw [orc_dvd_sub_one_iff hp.one_lt.le]
    exact orderOf_eq_one_iff.mp h1
  have hd0 : d ≠ 0 := by rintro h0; rw [h0] at hdv; simp at hdv
  rw [padicValNat_sigma_prime_pow_of_orderOf_dvd hp hq hq2 hpq (by omega) hdv]
  obtain ⟨t, ht⟩ := hdv
  rw [ht, Nat.mul_div_cancel_left _ (by omega)]
  have hodd : Odd (d * t) := by rw [← ht]; exact he.add_one
  have ht1 : t ≠ 1 := by rintro rfl; exact hne (by rw [ht, mul_one])
  have hd3 : 3 ≤ d := by obtain ⟨k, hk⟩ := (Nat.odd_mul.mp hodd).1; omega
  have ht3 : 3 ≤ t := by obtain ⟨k, hk⟩ := (Nat.odd_mul.mp hodd).2; omega
  set w := padicValNat q (p ^ d - 1)
  set u := padicValNat q t
  have hpd : 1 < p ^ d := Nat.one_lt_pow hd0 hp.one_lt
  have hX : q ^ w * (p - 1) ∣ p ^ d - 1 := by
    have hcop : Nat.Coprime (q ^ w) (p - 1) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hdp)
    refine hcop.mul_dvd_of_dvd_of_dvd orc_pow_padicValNat_dvd ?_
    simpa using Nat.sub_dvd_pow_sub_pow p 1 d
  have hA : q ^ w * (p - 1) ≤ p ^ d :=
    (Nat.le_of_dvd (by omega) hX).trans (Nat.sub_le _ _)
  have hpred : p ≤ (p - 1) ^ 3 := by
    have h2 : 2 ≤ p - 1 := by omega
    have hsq := (show 2 ≤ (2 : ℕ) ^ 2 by decide).trans (Nat.pow_le_pow_left h2 2)
    calc
      p ≤ (p - 1) * 2 := by omega
      _ ≤ (p - 1) * (p - 1) ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = _ := by ring
  have hw : (q ^ w) ^ 3 ≤ p ^ (3 * d - 1) := by
    apply orc_cancel_right (pow_pos (by omega : 0 < p - 1) 3)
    calc
      _ = (q ^ w * (p - 1)) ^ 3 := (mul_pow _ _ _).symm
      _ ≤ (p ^ d) ^ 3 := Nat.pow_le_pow_left hA 3
      _ = p ^ (3 * d - 1) * p := by
        rw [← pow_mul, ← pow_succ, show 3 * d - 1 + 1 = d * 3 by omega]
      _ ≤ _ := Nat.mul_le_mul_left _ hpred
  have hu : q ^ u ≤ p ^ (t - 3) := by
    have hud : q ^ u ∣ t := orc_pow_padicValNat_dvd
    by_cases huz : u = 0
    · rw [huz, pow_zero]
      exact pow_pos hp.pos _
    have hqt : q ≤ t := Nat.le_of_dvd (by omega) ((dvd_pow_self q huz).trans hud)
    calc
      _ ≤ t := Nat.le_of_dvd (by omega) hud
      _ ≤ 3 ^ (t - 3) := orc_large_index_le_pow t (hq5.trans hqt)
      _ ≤ _ := Nat.pow_le_pow_left hp3 _
  calc
    q ^ (3 * (w + u)) = (q ^ w) ^ 3 * (q ^ u) ^ 3 := by rw [pow_mul', pow_add, mul_pow]
    _ ≤ p ^ (3 * d - 1) * (p ^ (t - 3)) ^ 3 := Nat.mul_le_mul hw (Nat.pow_le_pow_left hu 3)
    _ = p ^ (3 * d - 1 + 3 * (t - 3)) := by rw [← pow_mul', ← pow_add]
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos (orc_exp hd3 ht3 ht)

/-- If `3` does not divide the odd perfect number `N = q ^ a * m ^ 2`, the product of `p ^ 2`
over the ordinary primes of exponent 2 is at most the product of their powers of `q` in
`σ(p ^ 2)` times the product of `p ^ e` over the other ordinary primes.
No published source was checked; novelty not verified. -/
theorem prod_sq_rows_le_of_not_three_dvd {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (h3 : ¬ 3 ∣ N) :
    ∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p = 2), p ^ 2 ≤
      (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p = 2),
        q ^ (σ 1 (p ^ 2)).factorization q) *
      ∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p ≠ 2),
        p ^ N.factorization p := by
  have : Fact q.Prime := ⟨hq⟩
  let O := N.primeFactors.erase q
  let Sq := O.filter (fun p : ℕ => N.factorization p = 2)
  let Rest := O.filter (fun p : ℕ => N.factorization p ≠ 2)
  let x (p : ℕ) := p ^ N.factorization p
  let s (p : ℕ) := σ 1 (x p)
  let z (p : ℕ) := ordCompl[q] (s p)
  let Z := ∏ p ∈ Sq, z p
  have hSq : Sq ⊆ O := fun _ hp => (Finset.mem_filter.mp hp).1
  have he (p : ℕ) (hp : p ∈ Sq) : N.factorization p = 2 := (Finset.mem_filter.mp hp).2
  have hpO (p : ℕ) (hp : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hmass : m ^ 2 = ∏ p ∈ O, x p := sq_eq_ordinary_prod h hq hN hqm
  have hrows : σ 1 (m ^ 2) = ∏ p ∈ O, s p := by
    rw [hmass]
    exact sigma_prod_prime_powers O N.factorization hpO
  have hZmass : Z ∣ m ^ 2 := by
    have hd : Z ∣ ∏ p ∈ O, z p := by
      rw [← Finset.prod_sdiff hSq]
      exact dvd_mul_left _ _
    have hfull : (∏ p ∈ O, z p) = ordCompl[q] (eulerIndex q a m) := calc
      _ = ordCompl[q] (σ 1 (m ^ 2)) := by rw [hrows, orc_ordCompl_prod hq]
      _ = _ := by
        rw [sigma_sq_eq_mul_eulerIndex h hq hN hqm, Nat.ordCompl_mul,
          Nat.ordCompl_self_pow hq, one_mul]
    rw [hfull] at hd
    exact hd.trans ((Nat.ordCompl_dvd _ _).trans (eulerIndex_dvd_sq h hq hN hqm))
  have hcop : Nat.Coprime Z (∏ p ∈ Sq, x p) := by
    apply orc_coprime
    intro r hr hrZ hrd
    change r ∣ ∏ p ∈ Sq, z p at hrZ
    obtain ⟨p, hp, hrz⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hrZ
    obtain ⟨t, ht, hrt⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hrd
    have hrN : r ∣ N := hN ▸ (hrZ.trans hZmass).mul_left (q ^ a)
    have hgeom : r ∣ ∑ i ∈ Finset.range (3 ^ 1), p ^ i := by
      have hd := hrz.trans (Nat.ordCompl_dvd (s p) q)
      change r ∣ σ 1 (p ^ N.factorization p) at hd
      rw [he p hp, sigma_one_apply_prime_pow (hpO p (hSq hp))] at hd
      simpa only [pow_one] using hd
    rcases prime_dvd_geom_sum_prime_pow (j := 1) Nat.prime_three hr hgeom with heq | hr1
    · exact h3 (heq ▸ hrN)
    have hrt' := (Nat.prime_dvd_prime_iff_eq hr (hpO t (hSq ht))).mp (hr.dvd_of_dvd_pow hrt)
    have hne := factorization_mod_three_ne_two_of_not_three_dvd h h3 hr hrN hr1
    rw [hrt', he t ht] at hne
    exact hne (by decide)
  have hsplit : (∏ p ∈ Sq, x p) * (∏ p ∈ Rest, x p) = ∏ p ∈ O, x p := by
    dsimp only [Sq, Rest]
    apply Finset.prod_filter_mul_prod_filter_not
  have hZrest : Z ∣ ∏ p ∈ Rest, x p := by
    rw [hmass, ← hsplit] at hZmass
    exact hcop.dvd_of_dvd_mul_left hZmass
  have hRestPos : 0 < ∏ p ∈ Rest, x p :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (hpO p (Finset.mem_filter.mp hp).1).ne_zero)
  change (∏ p ∈ Sq, p ^ 2) ≤
    (∏ p ∈ Sq, q ^ (σ 1 (p ^ 2)).factorization q) * ∏ p ∈ Rest, x p
  calc
    _ ≤ ∏ p ∈ Sq, s p := by
      apply Finset.prod_le_prod
      intro p hp
      change p ^ 2 ≤ σ 1 (p ^ N.factorization p)
      rw [he p hp, sigma_one_apply]
      exact Finset.single_le_sum (fun d _ => Nat.zero_le d)
        (Nat.mem_divisors_self (p ^ 2) (pow_ne_zero _ (hpO p (hSq hp)).ne_zero))
    _ = (∏ p ∈ Sq, q ^ (σ 1 (p ^ 2)).factorization q) * Z := by
      dsimp only [Z]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      change σ 1 (p ^ N.factorization p) =
        q ^ (σ 1 (p ^ 2)).factorization q * ordCompl[q] (σ 1 (p ^ N.factorization p))
      rw [he p hp]
      rw [Nat.ordProj_mul_ordCompl_eq_self]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd hRestPos hZrest)

/-- If `m ≤ q ^ a`, then `q ^ a` times the product of `p ^ e` over the order rows is at most
the cube of the product of their powers of `q`.
No published source was checked; novelty not verified. -/
theorem special_pow_mul_prod_order_rows_le_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    q ^ a * ∏ p ∈ (N.primeFactors.erase q).filter
        (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1), p ^ N.factorization p ≤
      (∏ p ∈ (N.primeFactors.erase q).filter
        (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1),
        q ^ (σ 1 (p ^ N.factorization p)).factorization q) ^ 3 := by
  let O := N.primeFactors.erase q
  let F := O.filter (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1)
  let G := O.filter (fun p : ℕ => orderOf (p : ZMod q) ≠ N.factorization p + 1)
  let x (p : ℕ) := p ^ N.factorization p
  let y (p : ℕ) := q ^ (σ 1 (x p)).factorization q
  have hq5 := orc_special_ge_five h hq hN hqm
  have hsplit (f : ℕ → ℕ) :
      (∏ p ∈ F, f p) * (∏ p ∈ G, f p) = ∏ p ∈ O, f p := by
    dsimp only [F, G]
    apply Finset.prod_filter_mul_prod_filter_not
  have hcost : (∏ p ∈ G, y p) ^ 3 ≤ ∏ p ∈ G, x p := by
    apply orc_prod_cube
    intro p hp
    obtain ⟨hpO, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hpO
    obtain ⟨hpp, hp2, hev, hpos⟩ := orc_ordinary h hq hN hqm hpN hpq
    change (q ^ (σ 1 (p ^ N.factorization p)).factorization q) ^ 3 ≤ p ^ N.factorization p
    rw [← pow_mul']
    exact pow_three_mul_factorization_sigma_prime_pow_le hpp hq hp2 hq5 hpq hev hpos hne
  have hmass : m ^ 2 = ∏ p ∈ O, x p := sq_eq_ordinary_prod h hq hN hqm
  have hspecial : (∏ p ∈ O, y p) = q ^ a := orc_special_prod h hq hN hqm
  change q ^ a * (∏ p ∈ F, x p) ≤ (∏ p ∈ F, y p) ^ 3
  apply orc_cancel_right (pow_pos (pow_pos hq.pos a) 2)
  calc
    _ = (q ^ a) ^ 3 * (∏ p ∈ F, x p) := by ring
    _ = (∏ p ∈ F, y p) ^ 3 * ((∏ p ∈ F, x p) * (∏ p ∈ G, y p) ^ 3) := by
      rw [← hspecial, ← hsplit y, mul_pow]
      ac_rfl
    _ ≤ (∏ p ∈ F, y p) ^ 3 * ((∏ p ∈ F, x p) * (∏ p ∈ G, x p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcost)
    _ = (∏ p ∈ F, y p) ^ 3 * m ^ 2 := by rw [hsplit x, ← hmass]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)

/-- If `m ≤ q ^ a` and `3` does not divide `N`, then with `S` the order rows of exponent 2 and
`O` the other order rows, `(∏_S p ^ 2) ^ 4 (∏_O p ^ e) ^ 2 ≤ (∏_S q ^ w) ^ 7 (∏_O q ^ w) ^ 6`.
No published source was checked; novelty not verified. -/
theorem prod_order_rows_pow_le_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (h3 : ¬ 3 ∣ N)
    (hle : m ≤ q ^ a) :
    (∏ p ∈ (N.primeFactors.erase q).filter
        (fun p : ℕ => N.factorization p = 2 ∧ orderOf (p : ZMod q) = 3), p ^ 2) ^ 4 *
      (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ =>
        N.factorization p ≠ 2 ∧ orderOf (p : ZMod q) = N.factorization p + 1),
        p ^ N.factorization p) ^ 2 ≤
      (∏ p ∈ (N.primeFactors.erase q).filter
        (fun p : ℕ => N.factorization p = 2 ∧ orderOf (p : ZMod q) = 3),
        q ^ (σ 1 (p ^ 2)).factorization q) ^ 7 *
      (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ =>
        N.factorization p ≠ 2 ∧ orderOf (p : ZMod q) = N.factorization p + 1),
        q ^ (σ 1 (p ^ N.factorization p)).factorization q) ^ 6 := by
  let O := N.primeFactors.erase q
  let E (p : ℕ) := N.factorization p = 2
  let F (p : ℕ) := orderOf (p : ZMod q) = N.factorization p + 1
  let Sq := O.filter E
  let Rest := O.filter (fun p => ¬ E p)
  let S := Sq.filter F
  let Sn := Sq.filter (fun p => ¬ F p)
  let Ov := Rest.filter F
  let Rn := Rest.filter (fun p => ¬ F p)
  let x (p : ℕ) := p ^ N.factorization p
  let y (p : ℕ) := q ^ (σ 1 (x p)).factorization q
  let XS := ∏ p ∈ S, x p
  let Xn := ∏ p ∈ Sn, x p
  let YO := ∏ p ∈ Ov, x p
  let Yn := ∏ p ∈ Rn, x p
  let QS := ∏ p ∈ S, y p
  let Qn := ∏ p ∈ Sn, y p
  let RO := ∏ p ∈ Ov, y p
  let QRn := ∏ p ∈ Rn, y p
  have hsplitSq (f : ℕ → ℕ) :
      (∏ p ∈ S, f p) * (∏ p ∈ Sn, f p) = ∏ p ∈ Sq, f p := by
    dsimp only [S, Sn]
    apply Finset.prod_filter_mul_prod_filter_not
  have hsplitRest (f : ℕ → ℕ) :
      (∏ p ∈ Rn, f p) * (∏ p ∈ Ov, f p) = ∏ p ∈ Rest, f p := by
    rw [mul_comm]
    dsimp only [Rn, Ov]
    apply Finset.prod_filter_mul_prod_filter_not
  have hsplit (f : ℕ → ℕ) :
      ((∏ p ∈ S, f p) * (∏ p ∈ Sn, f p)) * ((∏ p ∈ Rn, f p) * (∏ p ∈ Ov, f p)) =
        ∏ p ∈ O, f p := by
    rw [hsplitSq f, hsplitRest f]
    dsimp only [Sq, Rest]
    apply Finset.prod_filter_mul_prod_filter_not
  have hq5 := orc_special_ge_five h hq hN hqm
  have hcost (p : ℕ) (hp : p ∈ O) (hne : ¬ F p) : y p ^ 3 ≤ x p := by
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpp, hp2, hev, hpos⟩ := orc_ordinary h hq hN hqm hpN hpq
    change (q ^ (σ 1 (p ^ N.factorization p)).factorization q) ^ 3 ≤ p ^ N.factorization p
    rw [← pow_mul']
    exact pow_three_mul_factorization_sigma_prime_pow_le hpp hq hp2 hq5 hpq hev hpos hne
  have hSn : Sn ⊆ O := fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hRn : Rn ⊆ O := fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hOv : Ov ⊆ O := fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hc1 : Qn ^ 3 ≤ Xn := orc_prod_cube (T := Sn) (x := x) (y := y) fun p hp =>
    hcost p (hSn hp) (Finset.mem_filter.mp hp).2
  have hc2 : QRn ^ 3 ≤ Yn := orc_prod_cube (T := Rn) (x := x) (y := y) fun p hp =>
    hcost p (hRn hp) (Finset.mem_filter.mp hp).2
  have hpos (T : Finset ℕ) (hT : T ⊆ O) : 0 < ∏ p ∈ T, x p :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (hT hp)).2).ne_zero)
  have hbr : XS * Xn * Yn * YO ≤ (QS * Qn * RO * QRn) ^ 2 := calc
    _ = (XS * Xn) * (Yn * YO) := by ac_rfl
    _ = m ^ 2 := (hsplit x).trans (sq_eq_ordinary_prod h hq hN hqm).symm
    _ ≤ (q ^ a) ^ 2 := Nat.pow_le_pow_left hle 2
    _ = ((QS * Qn) * (QRn * RO)) ^ 2 :=
      congrArg (fun b : ℕ => b ^ 2) ((hsplit y).trans (orc_special_prod h hq hN hqm)).symm
    _ = _ := congrArg (fun b : ℕ => b ^ 2) (by ac_rfl)
  have heSq (p : ℕ) (hp : p ∈ Sq) : N.factorization p = 2 := (Finset.mem_filter.mp hp).2
  have hsx : (∏ p ∈ Sq, x p) = ∏ p ∈ Sq, p ^ 2 :=
    orc_sq_prod (fun p e => p ^ e) heSq
  have hsy : (∏ p ∈ Sq, y p) = ∏ p ∈ Sq, q ^ (σ 1 (p ^ 2)).factorization q :=
    orc_sq_prod (fun p e => q ^ (σ 1 (p ^ e)).factorization q) heSq
  have hcf := prod_sq_rows_le_of_not_three_dvd h hq hN hqm h3
  change (∏ p ∈ Sq, p ^ 2) ≤
    (∏ p ∈ Sq, q ^ (σ 1 (p ^ 2)).factorization q) * ∏ p ∈ Rest, x p at hcf
  rw [← hsx, ← hsy, ← hsplitSq x, ← hsplitSq y, ← hsplitRest x] at hcf
  have hbound : XS ^ 4 * YO ^ 2 ≤ QS ^ 7 * RO ^ 6 :=
    orc_eliminate (hpos Sn hSn) (hpos Rn hRn) (hpos Ov hOv) hc1 hc2 hbr hcf
  have heS (p : ℕ) (hp : p ∈ S) : N.factorization p = 2 :=
    heSq p (Finset.mem_filter.mp hp).1
  have hSx : XS = ∏ p ∈ S, p ^ 2 := orc_sq_prod (fun p e => p ^ e) heS
  have hSy : QS = ∏ p ∈ S, q ^ (σ 1 (p ^ 2)).factorization q :=
    orc_sq_prod (fun p e => q ^ (σ 1 (p ^ e)).factorization q) heS
  have hS : S = O.filter (fun p : ℕ => E p ∧ orderOf (p : ZMod q) = 3) := by
    ext p
    simp only [S, Sq, E, F, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, he⟩, hf⟩
      rw [he] at hf
      exact ⟨hp, he, hf⟩
    · rintro ⟨hp, he, hf⟩
      refine ⟨⟨hp, he⟩, ?_⟩
      rw [he]
      exact hf
  have hOv' : Ov = O.filter (fun p : ℕ => ¬ E p ∧ F p) := by
    ext p
    simp only [Ov, Rest, Finset.mem_filter, and_assoc]
  rw [hSx, hSy, hS] at hbound
  dsimp only [YO, RO] at hbound
  rw [hOv'] at hbound
  exact hbound

end OddPerfect

#print axioms OddPerfect.pow_three_mul_factorization_sigma_prime_pow_le
#print axioms OddPerfect.prod_sq_rows_le_of_not_three_dvd
#print axioms OddPerfect.special_pow_mul_prod_order_rows_le_of_le_special_pow
#print axioms OddPerfect.prod_order_rows_pow_le_of_le_special_pow
