import OddPerfect.IndexCore
import OddPerfect.Valuation
import OddPerfect.EulerIndexMissingRoot

/-!
# Index core: the valuation equations

For an odd perfect number N = q^a m^2 with special prime q, the index core D keeps from every
ordinary prime power p^e the power p^(t - 1), where t is the part of e + 1 prime to q; write
C = σ(D). This file states the exponent formula of the core as a public lemma and joins it
with the transfer of valuations from σ(m^2) / q^a to C: for an odd prime r other than q that
is not 1 modulo q, v_r(σ(q^a)) + v_r(C) + 1 = (v_r(D) + 1) q^j, where q^j is the power of q
in v_r(N) + 1. Two corollaries: if 4 divides the order of q modulo r, the part of
v_r(C) + 1 prime to q is v_r(D) + 1; if r divides q + 1, the valuation of σ(q^a) is
v_r(q + 1) + v_r((a + 1) / 2). The residue condition cannot be dropped: the value at 3 of
the fifth cyclotomic polynomial is 11^2, and 11 is 1 modulo 5. Statements about a
hypothetical odd perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma cv_factorization_prod_apply (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).factorization q = ∑ p ∈ s, (f p).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ r ∈ s, f r ≠ 0 := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul (hf p (Finset.mem_insert_self p s)) (Finset.prod_ne_zero_iff.mpr hs),
      Finsupp.add_apply, ih hs]

private lemma cv_not_dvd_two {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : ¬ r ∣ 2 :=
  fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)

private lemma cv_special_mod_four {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 ∧ a % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := mod_four_special h hq (hqa ▸ ha)
  rwa [hqa] at h4

/-- Away from the distinguished index, the core exponent is one less than the part prime to
that index of the original exponent plus one.
No published source was checked; novelty not verified. -/
theorem factorization_indexCore {N q s : ℕ} (hsq : s ≠ q) :
    (indexCore N q).factorization s = ordCompl[q] (N.factorization s + 1) - 1 := by
  have hpr : ∀ p ∈ N.primeFactors.erase q, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  rw [indexCore,
    cv_factorization_prod_apply _ _ _ fun p hp => pow_ne_zero _ (hpr p hp).ne_zero]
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

/-- Away from the distinguished index, the core exponent plus one is the part prime to that
index of the original exponent plus one.
No published source was checked; novelty not verified. -/
theorem factorization_indexCore_add_one {N q s : ℕ} (hsq : s ≠ q) :
    (indexCore N q).factorization s + 1 = ordCompl[q] (N.factorization s + 1) := by
  rw [factorization_indexCore hsq]
  exact Nat.sub_add_cancel (Nat.ordCompl_pos q (Nat.succ_ne_zero (N.factorization s)))

/-- At an odd prime distinct from the special prime and with residue other than one modulo
the special prime, the sum of the special and core divisor sum valuations plus one is the
core exponent plus one times the special prime power in the original exponent plus one.
No published source was checked; novelty not verified. -/
theorem factorization_sigma_special_add_sigma_indexCore {N q a m r : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrq : r ≠ q) (hr1 : r % q ≠ 1) :
    (σ 1 (q ^ a)).factorization r + (σ 1 (indexCore N q)).factorization r + 1 =
      ((indexCore N q).factorization r + 1) * q ^ (N.factorization r + 1).factorization q := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hS0 : σ 1 (q ^ a) ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'
  have hJ0 : eulerIndex q a m ≠ 0 := by
    have := three_le_eulerIndex h hq hN hqm
    omega
  have hv := congrArg (fun n : ℕ => n.factorization r)
    (sigma_special_mul_eulerIndex h hq hN hqm)
  rw [Nat.factorization_mul hS0 hJ0, Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hm),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (cv_not_dvd_two hr hr2), zero_add,
    factorization_eulerIndex_eq_sigma_indexCore h hq hN hqm hr hrq hr1,
    ← hfac r hrq] at hv
  rw [hv, factorization_indexCore_add_one hrq, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]

/-- If four divides the order of the special prime modulo another prime with residue other than
one modulo the special prime, the part of the core divisor sum valuation plus one prime to the
special prime equals the core exponent plus one.
No published source was checked; novelty not verified. -/
theorem ordCompl_factorization_sigma_indexCore_add_one {N q a m r : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hrq : r ≠ q)
    (hr1 : r % q ≠ 1) (hord : 4 ∣ orderOf (q : ZMod r)) :
    ordCompl[q] ((σ 1 (indexCore N q)).factorization r + 1) =
      (indexCore N q).factorization r + 1 := by
  obtain ⟨hq4, ha4⟩ := cv_special_mod_four h hq hN hqm
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hc := (ZMod.natCast_eq_natCast_iff' q 1 2).mpr (by omega)
    have hcast : (q : ZMod 2) = 1 := by simpa only [Nat.cast_one] using hc
    rw [hcast, orderOf_one] at hord
    exact (by decide : ¬ (4 : ℕ) ∣ 1) hord
  have hnd : ¬ orderOf (q : ZMod r) ∣ a + 1 := by
    intro hd
    have := hord.trans hd
    omega
  have hv : (σ 1 (q ^ a)).factorization r = 0 := by
    rw [Nat.factorization_def _ hr, ← Nat.padicValNat_def]
    exact padicValNat_sigma_prime_pow_of_not_orderOf_dvd hq hr hnd
  have he := factorization_sigma_special_add_sigma_indexCore h hq hN hqm hr hr2 hrq hr1
  rw [hv, zero_add] at he
  have hC : (σ 1 (indexCore N q)).factorization r + 1 = N.factorization r + 1 := by
    rw [he, factorization_indexCore_add_one hrq, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
  rw [hC, factorization_indexCore_add_one hrq]

/-- At an odd prime dividing `q + 1`, the sum of the valuations of `q + 1`, `(a + 1) / 2`, and
the core divisor sum, plus one, equals the core exponent plus one times the power of `q` in
the original exponent plus one.
No published source was checked; novelty not verified. -/
theorem factorization_succ_add_half_add_sigma_indexCore {N q a m r : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrd : r ∣ q + 1) :
    (q + 1).factorization r + ((a + 1) / 2).factorization r +
        (σ 1 (indexCore N q)).factorization r + 1 =
      ((indexCore N q).factorization r + 1) * q ^ (N.factorization r + 1).factorization q := by
  obtain ⟨hq4, ha4⟩ := cv_special_mod_four h hq hN hqm
  have hq1 := hq.one_lt
  have hrd' : r ∣ (q + 1) / 2 := by
    rw [show q + 1 = 2 * ((q + 1) / 2) by omega] at hrd
    exact ((Nat.Prime.dvd_mul hr).mp hrd).resolve_left (cv_not_dvd_two hr hr2)
  have hrlt : r < q := by
    have := Nat.le_of_dvd (by omega : 0 < (q + 1) / 2) hrd'
    omega
  have hr1 : r % q ≠ 1 := by
    rw [Nat.mod_eq_of_lt hrlt]
    exact hr.one_lt.ne'
  have hpred : ¬ r ∣ q - 1 := by
    intro hd
    have htwo := Nat.dvd_sub hrd hd
    rw [show q + 1 - (q - 1) = 2 by omega] at htwo
    exact cv_not_dvd_two hr hr2 htwo
  have hS0 : σ 1 (q ^ a) ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'
  have hv := congrArg (fun n : ℕ => n.factorization r) (sigma_prime_pow_mul_pred hq a)
  have ha : a + 1 = 2 * ((a + 1) / 2) := by omega
  have hn : (a + 1) / 2 ≠ 0 := by omega
  rw [Nat.factorization_mul hS0 (by omega : q - 1 ≠ 0), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpred, add_zero, ha,
    factorization_pow_two_mul_sub_one_of_dvd_succ hr hr2 hrd hn] at hv
  have he := factorization_sigma_special_add_sigma_indexCore h hq hN hqm hr hr2 hrlt.ne hr1
  rwa [hv] at he

end OddPerfect

#print axioms OddPerfect.factorization_indexCore
#print axioms OddPerfect.factorization_indexCore_add_one
#print axioms OddPerfect.factorization_sigma_special_add_sigma_indexCore
#print axioms OddPerfect.ordCompl_factorization_sigma_indexCore_add_one
#print axioms OddPerfect.factorization_succ_add_half_add_sigma_indexCore
