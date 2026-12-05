import OddPerfect.IndexCoreLevels
import OddPerfect.CoreExponentWindow

/-!
# Root levels of the special exponent, read off the index core

Let N = q^a m^2 be an odd perfect number with special prime q, let D be its index core and r
an odd prime dividing q + 1. If r^t divides (a + 1)/2 then 4^t r^(t (t + 1)) < 4 D^3. The
exponent u = `rootExponent q D r`, computed from q and D alone, always qualifies, so
(∏_{j = 1}^{u} (2 r^j + 1))^2 < 4 D^3 and 4^u r^(u (u + 1)) < 4 D^3 are necessary conditions on
the pair (q, D). Example: q = 13 with 7 dividing neither D nor σ(D) gives u = 11, hence
4^11 7^132 < 4 D^3 and D > 10^39. No assumption on the size of m is used. Nothing is excluded
and cores are not bounded from above. Levels of different roots are not multiplied: their
witness primes may coincide. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma crl_special_mod_four {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 ∧ a % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := mod_four_special h hq (hqa ▸ ha)
  rwa [hqa] at h4

private lemma crl_root_side_conditions {N q a m r : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrd : r ∣ q + 1) : r % q ≠ 1 ∧ r ∣ q ^ (a + 1) - 1 := by
  obtain ⟨hq4, ha4⟩ := crl_special_mod_four h hq hN hqm
  constructor
  · have h2 : 2 ∣ q + 1 := ⟨(q + 1) / 2, by omega⟩
    have hcop := (Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm
    have hle := Nat.le_of_dvd (Nat.succ_pos q) (hcop.mul_dvd_of_dvd_of_dvd h2 hrd)
    have hrle := hr.two_le
    rw [Nat.mod_eq_of_lt (by omega : r < q)]
    omega
  · have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      have hq1 := hq.one_le
      have he : q ^ 2 = (q + 1) * (q - 1) + 1 := by
        obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
        rw [hk, show k + 1 - 1 = k by omega]
        ring
      omega
    have hrq : r ∣ q ^ 2 - 1 := by
      rw [hsq]
      exact hrd.mul_right _
    have ha : a + 1 = 2 * ((a + 1) / 2) := by omega
    have hp : q ^ (a + 1) = (q ^ 2) ^ ((a + 1) / 2) :=
      (congrArg (fun n => q ^ n) ha).trans (pow_mul q 2 ((a + 1) / 2))
    rw [hp]
    exact hrq.trans (Nat.sub_one_dvd_pow_sub_one (q ^ 2) ((a + 1) / 2))

/-- The square of the product of twice each power of `r` plus one from level one to `t` is at
least four to the power `t` times `r` to the power `t * (t + 1)`.
No published source was checked; novelty not verified. -/
theorem four_pow_mul_pow_le_prod_sq (r t : ℕ) :
    4 ^ t * r ^ (t * (t + 1)) ≤ (∏ j ∈ Finset.Icc 1 t, (2 * r ^ j + 1)) ^ 2 := by
  induction t with
  | zero =>
    calc
      4 ^ (0 : ℕ) * r ^ (0 * (0 + 1)) ≤ 1 := by simp
      _ = (∏ j ∈ Finset.Icc 1 0, (2 * r ^ j + 1)) ^ 2 := by
        rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide, Finset.prod_empty, one_pow]
  | succ t ih =>
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : t + 1 ∉ Finset.Icc 1 t := by
      intro ht
      have hle := (Finset.mem_Icc.mp ht).2
      omega
    rw [hIcc, Finset.prod_insert hnot, mul_pow]
    have he : (t + 1) * (t + 1 + 1) = t * (t + 1) + (t + 1) * 2 := by ring
    calc
      4 ^ (t + 1) * r ^ ((t + 1) * (t + 1 + 1)) =
          (2 * r ^ (t + 1)) ^ 2 * (4 ^ t * r ^ (t * (t + 1))) := by
        rw [he, pow_succ 4 t, pow_add r (t * (t + 1)) ((t + 1) * 2), pow_mul r (t + 1) 2]
        ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) 2) ih

/-- For an odd perfect number with special prime `q`, each power of an odd prime dividing
`q + 1` that divides half the successor of the special exponent gives a monomial bound
strictly below four times the cube of the index core.
No published source was checked; novelty not verified. -/
theorem four_pow_mul_pow_lt_indexCore_of_pow_dvd_half_succ {N q a m r t : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrd : r ∣ q + 1) (hd : r ^ t ∣ (a + 1) / 2) :
    4 ^ t * r ^ (t * (t + 1)) < 4 * indexCore N q ^ 3 := by
  obtain ⟨hr1, hrpow⟩ := crl_root_side_conditions h hq hN hqm hr hr2 hrd
  exact lt_of_le_of_lt (four_pow_mul_pow_le_prod_sq r t)
    (prod_two_mul_prime_pow_add_one_sq_lt_indexCore h hq hN hqm hr hr2 hr1 hrpow hd)

/-- For an odd prime `r` dividing the successor of the special prime, the square of the
product of twice each power of `r` plus one through the root exponent is strictly below
four times the cube of the index core.
No published source was checked; novelty not verified. -/
theorem prod_two_mul_pow_add_one_sq_lt_indexCore_of_dvd_succ {N q a m r : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrd : r ∣ q + 1) :
    (∏ j ∈ Finset.Icc 1 (rootExponent q (indexCore N q) r), (2 * r ^ j + 1)) ^ 2 <
      4 * indexCore N q ^ 3 := by
  obtain ⟨hr1, hrpow⟩ := crl_root_side_conditions h hq hN hqm hr hr2 hrd
  exact prod_two_mul_prime_pow_add_one_sq_lt_indexCore h hq hN hqm hr hr2 hr1 hrpow
    (pow_rootExponent_dvd_half_succ h hq hN hqm hr hr2 hrd)

/-- For an odd prime `r` dividing the successor of the special prime, four raised to the
root exponent times `r` raised to that exponent times its successor is strictly below four
times the cube of the index core.
No published source was checked; novelty not verified. -/
theorem four_pow_rootExponent_mul_pow_lt_indexCore {N q a m r : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrd : r ∣ q + 1) :
    4 ^ rootExponent q (indexCore N q) r *
        r ^ (rootExponent q (indexCore N q) r * (rootExponent q (indexCore N q) r + 1)) <
      4 * indexCore N q ^ 3 := by
  exact four_pow_mul_pow_lt_indexCore_of_pow_dvd_half_succ h hq hN hqm hr hr2 hrd
    (pow_rootExponent_dvd_half_succ h hq hN hqm hr hr2 hrd)

end OddPerfect

#print axioms OddPerfect.four_pow_mul_pow_le_prod_sq
#print axioms OddPerfect.four_pow_mul_pow_lt_indexCore_of_pow_dvd_half_succ
#print axioms OddPerfect.prod_two_mul_pow_add_one_sq_lt_indexCore_of_dvd_succ
#print axioms OddPerfect.four_pow_rootExponent_mul_pow_lt_indexCore
