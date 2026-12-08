import OddPerfect.EulerPart
import OddPerfect.EqualExponentSupport
import OddPerfect.Steuerwald

/-!
# The square part of half the special divisor sum

Setting: N = q^a m^2 odd perfect with special prime q, and T = σ(q^a)/2 written as b^2 u
with u squarefree. Then u b divides m, and the Euler index σ(m^2)/q^a equals u (m/(u b))^2.
If m ≤ q^a, then m/(u b) < 2b, because q^a < σ(q^a) = 2T. If T is squarefree, then b = 1, so
m would be squarefree and every ordinary exponent would be 2, which Steuerwald's theorem
(`steuerwald`) excludes; hence q^a < m whenever σ(q^a)/2 is squarefree. The inequality
q^a < m is not proved in general. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shs_sigma_eq_and_index {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) ∧
      (σ 1 (q ^ a) / 2) * eulerIndex q a m = m ^ 2 := by
  have hprod := sigma_special_mul_eulerIndex h hq hN hqm
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [hprod, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have he : σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by omega
  refine ⟨he, ?_⟩
  rw [he, mul_assoc] at hprod
  exact Nat.eq_of_mul_eq_mul_left two_pos hprod

private lemma shs_eq_one_of_lt_two {n : ℕ} (hlt : n < 2) (hne : n ≠ 0) : n = 1 := by
  omega

/-- Write half the special divisor sum as `b ^ 2 * u` with `u` squarefree. Then `u * b`
divides `m`, and the Euler index is `u` times the square of `m / (u * b)`.
No published source was checked; novelty not verified. -/
theorem mul_dvd_and_eulerIndex_eq_of_half_sigma_eq {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) :
    u * b ∣ m ∧ eulerIndex q a m = u * (m / (u * b)) ^ 2 := by
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hprod := (shs_sigma_eq_and_index h hq hN hqm).2
  rw [hT] at hprod
  have hT0 : b ^ 2 * u ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hprod
    exact (pow_ne_zero 2 hm) hprod.symm
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hT0 (by simp)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hT0 (mul_zero _)
  have hd : u * b ∣ m := by
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero hu0 hb0) hm).mp
    have hv : (b ^ 2 * u).factorization ≤ (m ^ 2).factorization :=
      (Nat.factorization_le_iff_dvd hT0 (pow_ne_zero 2 hm)).mpr ⟨_, hprod.symm⟩
    intro p
    have hvp := hv p
    rw [Nat.factorization_mul (pow_ne_zero 2 hb0) hu0, Nat.factorization_pow,
      Nat.factorization_pow] at hvp
    change 2 * b.factorization p + u.factorization p ≤ 2 * m.factorization p at hvp
    rw [Nat.factorization_mul hu0 hb0, Finsupp.add_apply]
    have hup := hu.natFactorization_le_one p
    omega
  have hmul : u * b * (m / (u * b)) = m := Nat.mul_div_cancel' hd
  refine ⟨hd, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hT0) ?_⟩
  calc
    (b ^ 2 * u) * eulerIndex q a m = m ^ 2 := hprod
    _ = (u * b * (m / (u * b))) ^ 2 := congrArg (fun n : ℕ => n ^ 2) hmul.symm
    _ = (b ^ 2 * u) * (u * (m / (u * b)) ^ 2) := by ring

/-- If `m ≤ q ^ a` and half the special divisor sum is `b ^ 2 * u` with `u` squarefree,
then `m / (u * b) < 2 * b`.
No published source was checked; novelty not verified. -/
theorem div_mul_lt_two_mul_of_le_special_pow {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hle : m ≤ q ^ a) :
    m / (u * b) < 2 * b := by
  have hd := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hlt : q ^ a < σ 1 (q ^ a) := by
    obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by have := ha.pos; omega⟩
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ _ (j + 1),
      ← sigma_one_apply_prime_pow hq]
    have hj := sigma_pos 1 (q ^ j) (pow_ne_zero _ hq.ne_zero)
    omega
  have hmul : u * b * (m / (u * b)) < u * b * (2 * b) := by
    calc
      u * b * (m / (u * b)) = m := Nat.mul_div_cancel' hd
      _ ≤ q ^ a := hle
      _ < σ 1 (q ^ a) := hlt
      _ = 2 * (b ^ 2 * u) := by rw [(shs_sigma_eq_and_index h hq hN hqm).1, hT]
      _ = u * b * (2 * b) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- If half the special divisor sum is squarefree, then `q ^ a < m`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_squarefree_half_sigma {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hsf : Squarefree (σ 1 (q ^ a) / 2)) : q ^ a < m := by
  by_contra hlt
  have hle : m ≤ q ^ a := le_of_not_gt hlt
  have hT : σ 1 (q ^ a) / 2 = 1 ^ 2 * (σ 1 (q ^ a) / 2) := by simp
  have hd : (σ 1 (q ^ a) / 2) ∣ m := by
    simpa only [mul_one] using
      (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hsf).1
  have hquot : m / (σ 1 (q ^ a) / 2) < 2 := by
    simpa only [mul_one] using div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hsf hle
  have hmul := Nat.mul_div_cancel' hd
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hne : m / (σ 1 (q ^ a) / 2) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    exact hm hmul.symm
  have hone := shs_eq_one_of_lt_two hquot hne
  rw [hone, mul_one] at hmul
  exact not_squarefree_of_euler_form h hq hN hqm (hmul ▸ hsf)

end OddPerfect

#print axioms OddPerfect.mul_dvd_and_eulerIndex_eq_of_half_sigma_eq
#print axioms OddPerfect.div_mul_lt_two_mul_of_le_special_pow
#print axioms OddPerfect.special_pow_lt_of_squarefree_half_sigma
