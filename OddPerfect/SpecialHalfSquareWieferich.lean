import OddPerfect.SpecialHalfSquareIndex
import OddPerfect.SpecialHalfSquareRows
import OddPerfect.Cyclotomic

/-!
# Half the special divisor sum: a Wieferich prime to base q in the square part

Let q be an odd prime, a odd and σ(q^a)/2 = b^2 u. For an odd prime p dividing σ(q^a), lifting
the exponent gives v_p(σ(q^a)) = v_p(a + 1) when p ∣ q − 1, and
v_p(σ(q^a)) = v_p(q^d − 1) + v_p(a + 1) when the order d of q modulo p exceeds 1 (then
d ∣ a + 1 and d ∣ p − 1). If b is odd and does not divide a + 1, some prime p ∣ b has
v_p(b) > v_p(a + 1); 2 v_p(b) ≤ v_p(σ(q^a)) excludes p ∣ q − 1 and gives
p^(v_p(a + 1) + 2) ∣ q^d − 1, hence p^2 ∣ q^(p − 1) − 1: p is a Wieferich prime to base q.
For an odd perfect number N = q^a m^2 with special prime q and m ≤ q^a, b divides m, and
b ∣ a + 1 is excluded when 3 ∤ N (`SpecialHalfSquareIndex`) or when no prime of exponent 2 in N
has q ∣ p^2 + p + 1 (`SpecialHalfSquareRows`; the corollary for that case is proved here). So in
both cases the branch m ≤ q^a needs a Wieferich prime to base q dividing b.
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shw_two_dvd_sigma {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : Odd a) :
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

private lemma shw_odd_b {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) : Odd b := by
  have hm : Odd m := h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)
  have hd := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  exact hm.of_dvd_nat ((dvd_mul_left b u).trans hd)

private lemma shw_succ_pow_le (a : ℕ) (ha : 13 ≤ a) : (a + 1) ^ 8 ≤ 8 * 5 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hmul : (k + 1 + 1) ^ 8 * 14 ^ 8 ≤ (8 * 5 ^ (k + 1)) * 14 ^ 8 := calc
      _ = (14 * (k + 1 + 1)) ^ 8 := by rw [mul_pow, mul_comm]
      _ ≤ (15 * (k + 1)) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      _ = 15 ^ 8 * (k + 1) ^ 8 := mul_pow _ _ _
      _ ≤ (5 * 14 ^ 8) * (k + 1) ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (5 * 14 ^ 8) * (8 * 5 ^ k) := Nat.mul_le_mul_left _ ih
      _ = (8 * 5 ^ (k + 1)) * 14 ^ 8 := by rw [pow_succ (5 : ℕ) k]; ac_rfl
    exact le_of_not_gt fun hgt =>
      (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_right hgt (by norm_num))

/-- If `σ 1 (q ^ a) / 2 = b ^ 2 * u` with `q` an odd prime, `a` odd, `b` odd and `b ∤ a + 1`,
then a prime `p ∣ b` has order `d > 1` modulo `p` with `d ∣ a + 1`,
`p ^ (v_p(a + 1) + 2) ∣ q ^ d - 1` and `p ^ 2 ∣ q ^ (p - 1) - 1`.
No published source was checked; novelty not verified. -/
theorem exists_prime_of_not_dvd_succ_of_half_sigma {q a b u : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : Odd a) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hbo : Odd b) (hb : ¬ b ∣ a + 1) :
    ∃ p, p.Prime ∧ p ∣ b ∧ 1 < orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a + 1 ∧
      p ^ (padicValNat p (a + 1) + 2) ∣ q ^ orderOf (q : ZMod p) - 1 ∧ p ^ 2 ∣ q ^ (p - 1) - 1 := by
  have hs0 : σ 1 (q ^ a) ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'
  have h2 := shw_two_dvd_sigma hq hq2 ha
  have hσ : σ 1 (q ^ a) = 2 * (b ^ 2 * u) := by
    rw [← hT, Nat.mul_div_cancel' h2]
  have hbs : b ^ 2 ∣ σ 1 (q ^ a) := by
    rw [hσ, mul_comm 2]
    exact (dvd_mul_right (b ^ 2) u).trans (dvd_mul_right _ 2)
  have hex : ∃ p, (a + 1).factorization p < b.factorization p := by
    by_contra hn
    apply hb
    apply (Nat.factorization_le_iff_dvd hbo.pos.ne' (Nat.succ_ne_zero a)).mp
    intro p
    exact le_of_not_gt (fun hlt => hn ⟨p, hlt⟩)
  obtain ⟨p, hlt⟩ := hex
  have hmem : p ∈ b.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact (lt_of_le_of_lt (Nat.zero_le _) hlt).ne'
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hpb := Nat.dvd_of_mem_primeFactors hmem
  have hpmod := Nat.odd_iff.mp (hbo.of_dvd_nat hpb)
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hps : p ∣ σ 1 (q ^ a) := (hpb.trans (dvd_pow_self b two_ne_zero)).trans hbs
  have hvlt : padicValNat p (a + 1) < padicValNat p b := by
    simpa only [Nat.factorization_def _ hp, Nat.padicValNat_def] using hlt
  have hvle : 2 * padicValNat p b ≤ padicValNat p (σ 1 (q ^ a)) := by
    have hf := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hbo.pos.ne') hs0).mpr hbs p
    rw [Nat.factorization_pow] at hf
    change 2 * b.factorization p ≤ (σ 1 (q ^ a)).factorization p at hf
    simpa only [Nat.factorization_def _ hp, Nat.padicValNat_def] using hf
  obtain ⟨hpq, hmod | ⟨hdo, hda, hdp⟩⟩ := prime_dvd_sigma_prime_pow hq hp hps
  · have hpred : p ∣ q - 1 :=
      (Nat.modEq_iff_dvd' hq.one_lt.le).mp
        (by rw [Nat.ModEq, hmod.1, Nat.mod_eq_of_lt hp.one_lt])
    rw [padicValNat_sigma_prime_pow_of_dvd_pred hq hp hp2 hpred] at hvle
    omega
  · let d := orderOf (q : ZMod p)
    change 1 < d at hdo
    change d ∣ a + 1 at hda
    change d ∣ p - 1 at hdp
    have hdpos : 0 < d := by omega
    have hppos : 0 < p - 1 := by have := hp.one_lt; omega
    have hdlt : d < p := by
      have := Nat.le_of_dvd hppos hdp
      omega
    have hpd : ¬ p ∣ d := fun hdiv => (not_le_of_gt hdlt) (Nat.le_of_dvd hdpos hdiv)
    have hprod : d * ((a + 1) / d) = a + 1 := Nat.mul_div_cancel' hda
    have hn0 : (a + 1) / d ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hprod
      exact (Nat.succ_ne_zero a) hprod.symm
    have hf : (d * ((a + 1) / d)).factorization p = (a + 1).factorization p :=
      congrArg (fun n : ℕ => n.factorization p) hprod
    rw [Nat.factorization_mul hdpos.ne' hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpd, zero_add] at hf
    have hval : padicValNat p ((a + 1) / d) = padicValNat p (a + 1) := by
      simpa only [Nat.factorization_def _ hp, Nat.padicValNat_def] using hf
    have hs := padicValNat_sigma_prime_pow_of_orderOf_dvd hq hp hp2 hpq.symm hdo hda
    change padicValNat p (σ 1 (q ^ a)) =
      padicValNat p (q ^ d - 1) + padicValNat p ((a + 1) / d) at hs
    rw [hval] at hs
    have hpow0 : q ^ d - 1 ≠ 0 := by
      have := Nat.one_lt_pow hdpos.ne' hq.one_lt
      omega
    have hdeep : p ^ (padicValNat p (a + 1) + 2) ∣ q ^ d - 1 := by
      apply (multiplicity_dvd_iff_le hpow0).mpr
      rw [← Nat.padicValNat_def]
      omega
    refine ⟨p, hp, hpb, hdo, hda, hdeep, ?_⟩
    have hsmall : p ^ 2 ∣ q ^ d - 1 :=
      (pow_dvd_pow p (show 2 ≤ padicValNat p (a + 1) + 2 by omega)).trans hdeep
    obtain ⟨k, hk⟩ := hdp
    rw [hk, pow_mul]
    exact hsmall.trans (Nat.sub_one_dvd_pow_sub_one _ _)

/-- If no prime `p` of exponent `2` in `N` has `q ∣ p ^ 2 + p + 1` and `b ∣ a + 1`, then
`q ^ a < m`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_rows_coprime_of_dvd_succ {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hrow : ∀ p, p.Prime → N.factorization p = 2 → ¬ q ∣ p ^ 2 + p + 1) (hb : b ∣ a + 1) :
    q ^ a < m := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  have hbo := shw_odd_b h hq hN hqm hT hu
  have ha2 := Nat.odd_iff.mp ha
  have htwo : 2 ∣ a + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h2b : 2 * b ∣ a + 1 :=
    (Nat.coprime_two_right.mpr hbo).symm.mul_dvd_of_dvd_of_dvd htwo hb
  have hble := Nat.le_of_dvd (Nat.succ_pos a) h2b
  by_cases hsmall : a ≤ 11
  · have hb2 := Nat.odd_iff.mp hbo
    have hcases : b = 1 ∨ b = 3 ∨ b = 5 := by omega
    apply special_pow_lt_of_half_sigma_eq_of_small h hq hN hqm hT hu
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨Nat.prime_three, by decide⟩
    · exact Or.inr ⟨Nat.prime_five, by decide⟩
  · have halarge : 13 ≤ a := by omega
    have hscale : 8 * (32 * b ^ 8) ≤ 8 * q ^ a := calc
      _ = (2 * b) ^ 8 := by ring
      _ ≤ (a + 1) ^ 8 := Nat.pow_le_pow_left hble 8
      _ ≤ 8 * 5 ^ a := shw_succ_pow_le a halarge
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq5 a)
    by_contra hlt
    have hbound := special_pow_lt_of_rows_coprime_of_le_special_pow h hq hN hqm hT hu hrow
      (le_of_not_gt hlt)
    omega

/-- If `3 ∤ N` and `m ≤ q ^ a`, then a Wieferich prime to base `q` divides `b`, as in
`exists_prime_of_not_dvd_succ_of_half_sigma`.
No published source was checked; novelty not verified. -/
theorem exists_prime_of_not_three_dvd_of_le_special_pow {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (h3 : ¬ 3 ∣ N)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hle : m ≤ q ^ a) :
    ∃ p, p.Prime ∧ p ∣ b ∧ 1 < orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a + 1 ∧
      p ^ (padicValNat p (a + 1) + 2) ∣ q ^ orderOf (q : ZMod p) - 1 ∧ p ^ 2 ∣ q ^ (p - 1) - 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  exact exists_prime_of_not_dvd_succ_of_half_sigma hq (by omega) ha hT
    (shw_odd_b h hq hN hqm hT hu) fun hb =>
      (not_lt_of_ge hle) (special_pow_lt_of_not_three_dvd_of_dvd_succ h hq hN hqm h3 hT hu hb)

/-- If no prime `p` of exponent `2` in `N` has `q ∣ p ^ 2 + p + 1` and `m ≤ q ^ a`, then a
Wieferich prime to base `q` divides `b`, as in `exists_prime_of_not_dvd_succ_of_half_sigma`.
No published source was checked; novelty not verified. -/
theorem exists_prime_of_rows_coprime_of_le_special_pow {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hrow : ∀ p, p.Prime → N.factorization p = 2 → ¬ q ∣ p ^ 2 + p + 1) (hle : m ≤ q ^ a) :
    ∃ p, p.Prime ∧ p ∣ b ∧ 1 < orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a + 1 ∧
      p ^ (padicValNat p (a + 1) + 2) ∣ q ^ orderOf (q : ZMod p) - 1 ∧ p ^ 2 ∣ q ^ (p - 1) - 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  exact exists_prime_of_not_dvd_succ_of_half_sigma hq (by omega) ha hT
    (shw_odd_b h hq hN hqm hT hu) fun hb =>
      (not_lt_of_ge hle) (special_pow_lt_of_rows_coprime_of_dvd_succ h hq hN hqm hT hu hrow hb)

end OddPerfect

#print axioms OddPerfect.exists_prime_of_not_dvd_succ_of_half_sigma
#print axioms OddPerfect.special_pow_lt_of_rows_coprime_of_dvd_succ
#print axioms OddPerfect.exists_prime_of_not_three_dvd_of_le_special_pow
#print axioms OddPerfect.exists_prime_of_rows_coprime_of_le_special_pow
