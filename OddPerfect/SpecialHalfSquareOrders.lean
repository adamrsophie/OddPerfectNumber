import OddPerfect.SpecialHalfSquareWieferich
import OddPerfect.SpecialHalfSquareSenderWeight

/-!
# Half the special divisor sum: the orders of the primes of the square part

Let q be an odd prime, a odd, n = (a + 1)/2 and σ(q^a)/2 = b^2 u. For an odd prime p such that
the order d of q modulo p exceeds 1 and divides a + 1, lifting the exponent gives
v_p(σ(q^a)) = v_p(Φ_d(q)) + v_p((a + 1)/d), with Φ_d the d-th cyclotomic polynomial; when
p ∣ q - 1, v_p(σ(q^a)) = v_p(a + 1) (`Cyclotomic`). Hence b^2 divides n times the product of
Φ_d(q) over the set D of orders greater than 1 of q modulo the primes of b, and a prime p of b
that does not divide n has order d > 1 with p^(2 v_p(b)) ∣ Φ_d(q). For an odd perfect number
N = q^a m^2 with special prime q, on the branch m ≤ q^a this gives
q^a < 32 (n ∏_{d ∈ D} Φ_d(q))^4 q^W, with W the sender weight of
`SpecialHalfSquareSenderWeight`. These are necessary conditions; q^a < m is not proved in
general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma sho_sigma_ne_zero {q a : ℕ} (hq : q.Prime) : σ 1 (q ^ a) ≠ 0 :=
  (sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'

private lemma sho_two_dvd_sigma {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : Odd a) :
    2 ∣ σ 1 (q ^ a) := by
  have hqmod := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hqcast : (q : ZMod 2) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' q 1 2).mpr
      (by rw [hqmod, Nat.mod_eq_of_lt (by decide : 1 < 2)])
  have hamod := Nat.odd_iff.mp ha
  have ha2 : 2 ∣ a + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hacast : ((a + 1 : ℕ) : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ha2
  rw [← ZMod.natCast_eq_zero_iff, sigma_one_apply_prime_pow hq]
  push_cast
  simpa only [hqcast, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    using hacast

private lemma sho_sq_dvd_sigma {q a b u : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : Odd a) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    b ≠ 0 ∧ b ^ 2 ∣ σ 1 (q ^ a) := by
  have hσ : σ 1 (q ^ a) = 2 * (b ^ 2 * u) := by
    rw [← hT, Nat.mul_div_cancel' (sho_two_dvd_sigma hq hq2 ha)]
  constructor
  · rintro rfl
    exact sho_sigma_ne_zero hq (by simpa using hσ)
  · rw [hσ, mul_comm 2]
    exact (dvd_mul_right (b ^ 2) u).trans (dvd_mul_right _ 2)

private lemma sho_val_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.factorization_def _ hp, Nat.padicValNat_def]

private lemma sho_val_mul {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValNat p (x * y) = padicValNat p x + padicValNat p y := by
  simp only [sho_val_eq_factorization hp, Nat.factorization_mul hx hy, Finsupp.add_apply]

private lemma sho_val_zero {p x : ℕ} (h : ¬ p ∣ x) : padicValNat p x = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd h

private lemma sho_val_le_of_dvd {p x y : ℕ} (hp : p.Prime) (hy : y ≠ 0) (h : x ∣ y) :
    padicValNat p x ≤ padicValNat p y := by
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := h
    exact hy (by simpa using hk)
  simpa only [← sho_val_eq_factorization hp] using
    ((Nat.factorization_le_iff_dvd hx hy).mpr h) p

private lemma sho_dvd_of_val_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValNat p x ≤ padicValNat p y) : x ∣ y := by
  apply (Nat.factorization_le_iff_dvd hx hy).mp
  intro p
  by_cases hp : p.Prime
  · simpa only [sho_val_eq_factorization hp] using h p hp
  · have hz : x.factorization p = 0 := by
      by_contra hn
      have hm : p ∈ x.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hn
      exact hp (Nat.prime_of_mem_primeFactors hm)
    rw [hz]
    exact Nat.zero_le _

private lemma sho_natAbs_cast {x : ℤ} (hx : 0 ≤ x) : (x.natAbs : ℤ) = x := by
  exact Int.natAbs_of_nonneg hx

private lemma sho_natAbs_ne_zero {x : ℤ} (hx : 0 < x) : x.natAbs ≠ 0 := by
  intro hz
  have hc := sho_natAbs_cast hx.le
  rw [hz, Nat.cast_zero] at hc
  exact hx.ne' hc.symm

private lemma sho_dvd_natAbs_iff {k : ℕ} {x : ℤ} (hx : 0 ≤ x) :
    (k : ℤ) ∣ x ↔ k ∣ x.natAbs := by
  conv_lhs => rw [← sho_natAbs_cast hx]
  exact Int.natCast_dvd_natCast

private lemma sho_val_int_cast (p n : ℕ) : padicValInt p (n : ℤ) = padicValNat p n := by
  unfold padicValInt
  simp [Nat.padicValNat_def]

private lemma sho_val_int_natAbs (p : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    padicValInt p x = padicValNat p x.natAbs := by
  rw [← sho_val_int_cast p x.natAbs, sho_natAbs_cast hx]

private lemma sho_val_mul_int {p : ℕ} {x y : ℤ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) :
    padicValInt p (x * y) = padicValInt p x + padicValInt p y := by
  rw [sho_val_int_natAbs p (mul_pos hx hy).le, sho_val_int_natAbs p hx.le,
    sho_val_int_natAbs p hy.le, Int.natAbs_mul,
    sho_val_mul hp (sho_natAbs_ne_zero hx) (sho_natAbs_ne_zero hy)]

private lemma sho_cyclotomic_pos {q : ℕ} (hq : q.Prime) (d : ℕ) :
    0 < (Polynomial.cyclotomic d ℤ).eval (q : ℤ) := by
  have hq' : (1 : ℤ) < (q : ℤ) := by exact_mod_cast hq.one_lt
  exact Polynomial.cyclotomic_pos' d hq'

private lemma sho_cyclotomic_prod_pos {q : ℕ} (hq : q.Prime) (s : Finset ℕ) :
    0 < ∏ d ∈ s, (Polynomial.cyclotomic d ℤ).eval (q : ℤ) :=
  Finset.prod_pos fun d _ => sho_cyclotomic_pos hq d

private lemma sho_not_dvd_natAbs_prod {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℤ)
    (h : ∀ d ∈ s, ¬ p ∣ (f d).natAbs) : ¬ p ∣ (∏ d ∈ s, f d).natAbs := by
  induction s using Finset.induction_on with
  | empty =>
    intro hd
    rw [Finset.prod_empty] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  | @insert d s hd ih =>
    rw [Finset.prod_insert hd, Int.natAbs_mul]
    intro hdiv
    rcases hp.dvd_mul.mp hdiv with hdiv | hdiv
    · exact h d (Finset.mem_insert_self _ _) hdiv
    · exact (ih fun e he => h e (Finset.mem_insert_of_mem he)) hdiv

private lemma sho_half_succ_pos {a : ℕ} (ha : Odd a) : 0 < (a + 1) / 2 := by
  have := ha.pos
  omega

private lemma sho_val_half_succ {a p : ℕ} (ha : Odd a) (hp : p.Prime) (hp2 : p ≠ 2) :
    padicValNat p (a + 1) = padicValNat p ((a + 1) / 2) := by
  have hamod := Nat.odd_iff.mp ha
  have he : 2 ∣ a + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have htwo : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  calc
    padicValNat p (a + 1) = padicValNat p (2 * ((a + 1) / 2)) :=
      congrArg (padicValNat p) (Nat.mul_div_cancel' he).symm
    _ = _ := by
      rw [sho_val_mul hp two_ne_zero (sho_half_succ_pos ha).ne', sho_val_zero htwo, zero_add]

private lemma sho_val_quotient_le {a p d : ℕ} (hp : p.Prime) (hd : d ∣ a + 1) :
    padicValNat p ((a + 1) / d) ≤ padicValNat p (a + 1) := by
  apply sho_val_le_of_dvd hp (Nat.succ_ne_zero a)
  refine ⟨d, ?_⟩
  rw [mul_comm ((a + 1) / d) d, Nat.mul_div_cancel' hd]

private lemma sho_dvd_pred_of_mod_one {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h : q % p = 1) : p ∣ q - 1 :=
  (Nat.modEq_iff_dvd' hq.one_lt.le).mp
    (by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hp.one_lt])

/-- For an odd prime `p` such that the order `d` of `q` modulo `p` exceeds `1` and divides
`a + 1`, the `p`-adic valuation of `σ(q ^ a)` is that of `Φ_d(q)` plus that of `(a + 1) / d`.
No published source was checked; novelty not verified. -/
theorem padicValNat_sigma_eq_padicValInt_cyclotomic_add {q a p : ℕ} (hq : q.Prime)
    (hp : p.Prime) (hp2 : p ≠ 2) (h1 : 1 < orderOf (q : ZMod p))
    (hd : orderOf (q : ZMod p) ∣ a + 1) :
    padicValNat p (σ 1 (q ^ a)) =
      padicValInt p ((Polynomial.cyclotomic (orderOf (q : ZMod p)) ℤ).eval (q : ℤ)) +
        padicValNat p ((a + 1) / orderOf (q : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  let d := orderOf (q : ZMod p)
  have hdpos : 0 < d := lt_trans Nat.zero_lt_one h1
  have hds : d - 1 + 1 = d := Nat.sub_add_cancel (le_of_lt h1)
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro hz
    have ho : orderOf (q : ZMod p) = 0 := by
      apply orderOf_eq_zero_iff'.mpr
      intro n hn hf
      rw [hz, zero_pow hn.ne'] at hf
      exact zero_ne_one hf
    omega
  have hpq : q ≠ p := by
    intro he
    apply hq0
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    subst q
    exact dvd_rfl
  have hdp : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hq0
  have hpd : ¬ p ∣ d := by
    intro h
    have hppos : 0 < p - 1 := by have := hp.one_lt; omega
    have hl := Nat.le_of_dvd hppos hdp
    have hg := Nat.le_of_dvd hdpos h
    omega
  let S := d.divisors.erase 1
  let f := fun e : ℕ => (Polynomial.cyclotomic e ℤ).eval (q : ℤ)
  have hdS : d ∈ S :=
    Finset.mem_erase.mpr ⟨(show d ≠ 1 from ne_of_gt h1),
      Nat.mem_divisors.mpr ⟨dvd_rfl, hdpos.ne'⟩⟩
  have hr : S = insert d (S.erase d) := (Finset.insert_erase hdS).symm
  have hfac := sigma_prime_pow_eq_prod_cyclotomic hq (d - 1)
  rw [hds] at hfac
  change ((σ 1 (q ^ (d - 1)) : ℕ) : ℤ) = (∏ e ∈ S, f e) at hfac
  rw [hr, Finset.prod_insert (show d ∉ S.erase d by simp)] at hfac
  have hrest : ¬ p ∣ (∏ e ∈ S.erase d, f e).natAbs := by
    apply sho_not_dvd_natAbs_prod hp
    intro e he hpe
    obtain ⟨hed, heS⟩ := Finset.mem_erase.mp he
    have hedvd : e ∣ d :=
      (Nat.mem_divisors.mp (Finset.mem_erase.mp heS).2).1
    have hpe' : (p : ℤ) ∣ f e := (sho_dvd_natAbs_iff (sho_cyclotomic_pos hq e).le).mpr hpe
    have heq := (orderOf_eq_of_dvd_cyclotomic_eval hp hpe'
      (fun h => hpd (h.trans hedvd))).1
    exact hed heq.symm
  have hv := congrArg (padicValInt p) hfac
  have hR := sho_cyclotomic_prod_pos hq (S.erase d)
  rw [sho_val_int_cast, sho_val_mul_int hp (sho_cyclotomic_pos hq d) hR,
    sho_val_int_natAbs p hR.le, sho_val_zero hrest, add_zero] at hv
  have hdself : orderOf (q : ZMod p) ∣ d - 1 + 1 := by
    change d ∣ d - 1 + 1
    exact hds.symm ▸ (dvd_rfl : d ∣ d)
  have hs := padicValNat_sigma_prime_pow_of_orderOf_dvd hq hp hp2 hpq h1 hdself
  change padicValNat p (σ 1 (q ^ (d - 1))) =
    padicValNat p (q ^ d - 1) + padicValNat p ((d - 1 + 1) / d) at hs
  have hone : padicValNat p 1 = 0 := sho_val_zero (fun h => hp.ne_one (Nat.dvd_one.mp h))
  rw [hds, Nat.div_self hdpos, hone, add_zero] at hs
  rw [padicValNat_sigma_prime_pow_of_orderOf_dvd hq hp hp2 hpq h1 hd, ← hs, hv]

/-- If `σ(q ^ a) / 2 = b ^ 2 * u` with `q` an odd prime and `a`, `b` odd, then `b ^ 2` divides
`(a + 1) / 2` times the product of `Φ_d(q)` over the orders `d > 1` of `q` modulo the primes
of `b`.
No published source was checked; novelty not verified. -/
theorem sq_dvd_half_succ_mul_prod_cyclotomic {q a b u : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : Odd a) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hbo : Odd b) :
    (b : ℤ) ^ 2 ∣ (((a + 1) / 2 : ℕ) : ℤ) *
      ∏ d ∈ (b.primeFactors.image (fun p => orderOf (q : ZMod p))).filter
        (fun d => 1 < d),
        (Polynomial.cyclotomic d ℤ).eval (q : ℤ) := by
  let S := (b.primeFactors.image (fun p => orderOf (q : ZMod p))).filter (fun d => 1 < d)
  let P := ∏ d ∈ S, (Polynomial.cyclotomic d ℤ).eval (q : ℤ)
  let X := (((a + 1) / 2 : ℕ) : ℤ) * P
  have hn : (0 : ℤ) < (((a + 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast sho_half_succ_pos ha
  have hP : 0 < P := sho_cyclotomic_prod_pos hq S
  have hX : 0 < X := mul_pos hn hP
  obtain ⟨hb0, hbs⟩ := sho_sq_dvd_sigma hq hq2 ha hT
  change (b : ℤ) ^ 2 ∣ X
  rw [← Nat.cast_pow]
  apply (sho_dvd_natAbs_iff hX.le).mpr
  apply sho_dvd_of_val_le (pow_ne_zero 2 hb0) (sho_natAbs_ne_zero hX)
  intro p hp
  by_cases hpb : p ∣ b
  · have hp2 : p ≠ 2 := by
      have hmod := Nat.odd_iff.mp (hbo.of_dvd_nat hpb)
      omega
    have hps : p ∣ σ 1 (q ^ a) := (hpb.trans (dvd_pow_self b two_ne_zero)).trans hbs
    have hv := sho_val_le_of_dvd hp (sho_sigma_ne_zero hq) hbs
    have hvhalf := sho_val_half_succ ha hp hp2
    rw [← sho_val_int_natAbs p hX.le, sho_val_mul_int hp hn hP, sho_val_int_cast]
    rcases (prime_dvd_sigma_prime_pow hq hp hps).2 with ⟨hm, -⟩ | ⟨hdo, hda, -⟩
    · rw [padicValNat_sigma_prime_pow_of_dvd_pred hq hp hp2
        (sho_dvd_pred_of_mod_one hq hp hm), hvhalf] at hv
      omega
    · have hpB := Nat.mem_primeFactors.mpr ⟨hp, hpb, hb0⟩
      have hmem : orderOf (q : ZMod p) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hpB, rfl⟩, hdo⟩
      have hC : (Polynomial.cyclotomic (orderOf (q : ZMod p)) ℤ).eval (q : ℤ) ∣ P :=
        Finset.dvd_prod_of_mem _ hmem
      have hcpos := sho_cyclotomic_pos hq (orderOf (q : ZMod p))
      rw [← sho_natAbs_cast hcpos.le] at hC
      have hVC := sho_val_le_of_dvd hp (sho_natAbs_ne_zero hP)
        ((sho_dvd_natAbs_iff hP.le).mp hC)
      rw [← sho_val_int_natAbs p hcpos.le, ← sho_val_int_natAbs p hP.le] at hVC
      have hVquot := sho_val_quotient_le hp hda
      rw [hvhalf] at hVquot
      rw [padicValNat_sigma_eq_padicValInt_cyclotomic_add hq hp hp2 hdo hda] at hv
      omega
  · have hpb2 : ¬ p ∣ b ^ 2 := fun h => hpb (hp.dvd_of_dvd_pow h)
    rw [sho_val_zero hpb2]
    exact Nat.zero_le _

/-- If `σ(q ^ a) / 2 = b ^ 2 * u` with `q` an odd prime and `a` odd, then an odd prime `p` of
`b` that does not divide `(a + 1) / 2` has order `d > 1` modulo `p` with `d ∣ a + 1`, and
`p ^ (2 * v_p(b))` divides `Φ_d(q)`.
No published source was checked; novelty not verified. -/
theorem pow_dvd_cyclotomic_of_not_dvd_half_succ {q a b u p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : Odd a) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpb : p ∣ b) (hpn : ¬ p ∣ (a + 1) / 2) :
    1 < orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a + 1 ∧
      (p : ℤ) ^ (2 * padicValNat p b) ∣
        (Polynomial.cyclotomic (orderOf (q : ZMod p)) ℤ).eval (q : ℤ) := by
  obtain ⟨hb0, hbs⟩ := sho_sq_dvd_sigma hq hq2 ha hT
  have hps : p ∣ σ 1 (q ^ a) := (hpb.trans (dvd_pow_self b two_ne_zero)).trans hbs
  have hv := sho_val_le_of_dvd hp (sho_sigma_ne_zero hq) hbs
  rw [pow_two, sho_val_mul hp hb0 hb0, ← two_mul] at hv
  have hvhalf := (sho_val_half_succ ha hp hp2).trans (sho_val_zero hpn)
  rcases (prime_dvd_sigma_prime_pow hq hp hps).2 with ⟨hm, -⟩ | ⟨hdo, hda, -⟩
  · have hbv : 1 ≤ padicValNat p b := by
      have : Fact p.Prime := ⟨hp⟩
      rw [Nat.padicValNat_def]
      apply (multiplicity_dvd_iff_le hb0).mp
      rwa [pow_one]
    rw [padicValNat_sigma_prime_pow_of_dvd_pred hq hp hp2
      (sho_dvd_pred_of_mod_one hq hp hm), hvhalf] at hv
    omega
  · refine ⟨hdo, hda, ?_⟩
    let d := orderOf (q : ZMod p)
    let C := (Polynomial.cyclotomic d ℤ).eval (q : ℤ)
    have hVquot : padicValNat p ((a + 1) / d) = 0 :=
      le_antisymm ((sho_val_quotient_le hp hda).trans_eq hvhalf) (Nat.zero_le _)
    rw [padicValNat_sigma_eq_padicValInt_cyclotomic_add hq hp hp2 hdo hda] at hv
    rw [sho_val_int_natAbs p (sho_cyclotomic_pos hq d).le] at hv
    change 2 * padicValNat p b ≤ padicValNat p C.natAbs +
      padicValNat p ((a + 1) / d) at hv
    rw [hVquot, add_zero] at hv
    have hc : p ^ (2 * padicValNat p b) ∣ C.natAbs := by
      apply (pow_dvd_pow p hv).trans
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd _ _
    change (p : ℤ) ^ (2 * padicValNat p b) ∣ C
    rw [← Nat.cast_pow]
    exact (sho_dvd_natAbs_iff (sho_cyclotomic_pos hq d).le).mpr hc

/-- On the branch `m ≤ q ^ a`: `q ^ a < 32 * ((a + 1) / 2 * ∏ Φ_d(q)) ^ 4 * q ^ W`, the product
over the orders `d > 1` of `q` modulo the primes of `b`, with `W` the total `q`-adic valuation
of the rows `p ^ 2 + p + 1` of the primes `p` of `u` outside `b * h`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_le_special_pow_prod_cyclotomic {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hle : m ≤ q ^ a) :
    ((q ^ a : ℕ) : ℤ) < 32 * ((((a + 1) / 2 : ℕ) : ℤ) *
      ∏ d ∈ (b.primeFactors.image (fun p => orderOf (q : ZMod p))).filter
        (fun d => 1 < d),
        (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) ^ 4 *
      (q : ℤ) ^ (∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))),
        padicValNat q (p ^ 2 + p + 1)) := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hq2 : q ≠ 2 := by omega
  have hm : Odd m := h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)
  have hd := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hbo := hm.of_dvd_nat ((dvd_mul_left b u).trans hd)
  let S := (b.primeFactors.image (fun p => orderOf (q : ZMod p))).filter (fun d => 1 < d)
  let X := (((a + 1) / 2 : ℕ) : ℤ) * ∏ d ∈ S, (Polynomial.cyclotomic d ℤ).eval (q : ℤ)
  let W := ∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))),
    padicValNat q (p ^ 2 + p + 1)
  have hn : (0 : ℤ) < (((a + 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast sho_half_succ_pos ha
  have hX : 0 < X := mul_pos hn (sho_cyclotomic_prod_pos hq S)
  have hdiv : (b : ℤ) ^ 2 ∣ X := sq_dvd_half_succ_mul_prod_cyclotomic hq hq2 ha hT hbo
  have hBX : (b : ℤ) ^ 2 ≤ X := Int.le_of_dvd hX hdiv
  have hpower : (b : ℤ) ^ 8 ≤ X ^ 4 := calc
    _ = ((b : ℤ) ^ 2) ^ 4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hBX 4
  have hbound := special_pow_lt_mul_pow_sender_weight_of_le_special_pow h hq hN hqm hT hu hle
  change q ^ a < 32 * b ^ 8 * q ^ W at hbound
  change ((q ^ a : ℕ) : ℤ) < 32 * X ^ 4 * (q : ℤ) ^ W
  calc
    _ < (32 : ℤ) * (b : ℤ) ^ 8 * (q : ℤ) ^ W := by exact_mod_cast hbound
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpower (by norm_num)) (pow_nonneg (by positivity) _)

end OddPerfect

#print axioms OddPerfect.padicValNat_sigma_eq_padicValInt_cyclotomic_add
#print axioms OddPerfect.sq_dvd_half_succ_mul_prod_cyclotomic
#print axioms OddPerfect.pow_dvd_cyclotomic_of_not_dvd_half_succ
#print axioms OddPerfect.special_pow_lt_of_le_special_pow_prod_cyclotomic
