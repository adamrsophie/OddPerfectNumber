import OddPerfect.SpecialHalfSquareExcess
import OddPerfect.SpecialHalfSquareCofactor
import OddPerfect.ThreeFreeParity

/-!
# Half the special divisor sum when 3 does not divide N: the index a + 1

Setting: N = q^a m^2 odd perfect with special prime q, 3 ∤ N, σ(q^a)/2 = b^2 u with u
squarefree, h = m/(u b). Then q ≡ 1 mod 12: q ≡ 1 mod 4, and q ≡ 2 mod 3 would make the
exponent a of q even (`even_factorization_of_mod_three_eq_two_of_not_three_dvd`). A prime
p ≡ 1 mod 3 dividing u divides b h: otherwise p has exponent 2 in N, against
`factorization_mod_three_ne_two_of_not_three_dvd`; if m ≤ q^a, then p divides b or p < 2b.
If b divides a + 1, then q^a < m: b is odd and prime to 3, so for a ≤ 25 b is 1 or a prime at
most 13 (`SpecialHalfSquareExcess`), and for a ≥ 27, 13^a ≥ 1024 (a + 1)^18 contradicts
q^a < 1024 b^18 on the branch m ≤ q^a (`SpecialHalfSquareCofactor`). This last statement
is a corollary of those two modules. Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shi_m_dvd {N q a m : ℕ} (hN : N = q ^ a * m ^ 2) : m ∣ N :=
  hN ▸ (dvd_pow_self m two_ne_zero).mul_left _

private lemma shi_index_coefficient : (29 : ℕ) ^ 18 ≤ 28 ^ 18 * 13 := by norm_num

private lemma shi_index_base : 1024 * (27 + 1) ^ 18 ≤ (13 : ℕ) ^ 27 := by norm_num

private lemma shi_index_ratio (a : ℕ) (ha : 27 ≤ a) :
    (a + 1 + 1) ^ 18 ≤ 13 * (a + 1) ^ 18 := by
  have hs : 28 * (a + 1 + 1) ≤ 29 * (a + 1) := by omega
  have hmul : 28 ^ 18 * (a + 1 + 1) ^ 18 ≤ 28 ^ 18 * (13 * (a + 1) ^ 18) :=
    calc
      _ = (28 * (a + 1 + 1)) ^ 18 := (mul_pow 28 (a + 1 + 1) 18).symm
      _ ≤ (29 * (a + 1)) ^ 18 := Nat.pow_le_pow_left hs 18
      _ = 29 ^ 18 * (a + 1) ^ 18 := mul_pow 29 (a + 1) 18
      _ ≤ (28 ^ 18 * 13) * (a + 1) ^ 18 := Nat.mul_le_mul_right _ shi_index_coefficient
      _ = _ := mul_assoc _ _ _
  exact le_of_not_gt fun hlt => (not_lt_of_ge hmul)
    (mul_lt_mul_of_pos_left hlt (pow_pos (by decide : (0 : ℕ) < 28) 18))

private lemma shi_index_bound (a : ℕ) (ha : 27 ≤ a) : 1024 * (a + 1) ^ 18 ≤ 13 ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases hprev : 27 ≤ a
    · calc
        _ ≤ 1024 * (13 * (a + 1) ^ 18) := Nat.mul_le_mul_left 1024 (shi_index_ratio a hprev)
        _ = 13 * (1024 * (a + 1) ^ 18) := mul_left_comm 1024 13 ((a + 1) ^ 18)
        _ ≤ 13 * 13 ^ a := Nat.mul_le_mul_left _ (ih hprev)
        _ = 13 ^ a * 13 := mul_comm 13 (13 ^ a)
        _ = 13 ^ (a + 1) := (pow_succ (13 : ℕ) a).symm
    · obtain rfl : a = 26 := by omega
      exact shi_index_base

/-- If `3` does not divide the odd perfect number `N` with special prime `q`, then
`q % 12 = 1`.
No published source was checked; novelty not verified. -/
theorem special_mod_twelve_of_not_three_dvd {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (h3 : ¬ 3 ∣ N) :
    q % 12 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hqN : q ∣ N := hN ▸ (dvd_pow_self q ha.pos.ne').mul_right _
  have h4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hq0 : q % 3 ≠ 0 := by
    intro hz
    have he : 3 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      (Nat.dvd_of_mod_eq_zero hz)
    exact h3 (he.symm ▸ hqN)
  have hq2 : q % 3 ≠ 2 := by
    intro hz
    have he := Nat.even_iff.mp
      (even_factorization_of_mod_three_eq_two_of_not_three_dvd h h3 hq hqN hz)
    rw [hqa] at he
    have ho := Nat.odd_iff.mp ha
    omega
  have hq1 : q % 3 = 1 := by omega
  have hr3 : (q % 12) % 3 = 1 := (Nat.mod_mod_of_dvd q (by decide : 3 ∣ 12)).trans hq1
  have hr4 : (q % 12) % 4 = 1 := (Nat.mod_mod_of_dvd q (by decide : 4 ∣ 12)).trans h4
  have hlt : q % 12 < 12 := Nat.mod_lt _ (by decide)
  generalize q % 12 = r at hr3 hr4 hlt ⊢
  interval_cases r <;> omega

/-- If `3` does not divide `N` and half the special divisor sum is `b ^ 2 * u` with `u`
squarefree, then every prime `p ≡ 1 mod 3` dividing `u` divides `b * (m / (u * b))`.
No published source was checked; novelty not verified. -/
theorem prime_dvd_mul_of_not_three_dvd_of_dvd_free {N q a m b u p : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (h3 : ¬ 3 ∣ N)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hp : p.Prime) (hp1 : p % 3 = 1)
    (hpu : p ∣ u) :
    p ∣ b * (m / (u * b)) := by
  let c := b * (m / (u * b))
  change p ∣ c
  by_contra hn
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hd := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hpm : p ∣ m := (hpu.trans (dvd_mul_right u b)).trans hd
  have hpq : p ≠ q := fun he => hqm (he ▸ hpm)
  have hpN : p ∣ N := hpm.trans (shi_m_dvd hN)
  have hmul : m = u * c := (Nat.mul_div_cancel' hd).symm.trans (mul_assoc _ _ _)
  have hprod : u * c ≠ 0 := hmul ▸ hm
  obtain ⟨hu0, hc0⟩ := mul_ne_zero_iff.mp hprod
  have hval : u.factorization p = 1 := by
    have hmem : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpu, hu0⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem
    have hle := hu.natFactorization_le_one p
    omega
  have hmval : m.factorization p = 1 := by
    calc
      m.factorization p = (u * c).factorization p := congrArg (fun n => n.factorization p) hmul
      _ = 1 := by
        rw [Nat.factorization_mul hu0 hc0, Finsupp.add_apply, hval,
          Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  have hf := hfac p hpq
  rw [Nat.factorization_pow] at hf
  change N.factorization p = 2 * m.factorization p at hf
  rw [hmval, mul_one] at hf
  exact factorization_mod_three_ne_two_of_not_three_dvd h h3 hp hpN hp1 (by omega)

/-- If moreover `m ≤ q ^ a`, then such a prime divides `b` or is less than `2 * b`.
No published source was checked; novelty not verified. -/
theorem prime_dvd_or_lt_of_not_three_dvd_of_le_special_pow {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (h3 : ¬ 3 ∣ N) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hp : p.Prime)
    (hp1 : p % 3 = 1) (hpu : p ∣ u) (hle : m ≤ q ^ a) :
    p ∣ b ∨ p < 2 * b := by
  have hdvd := prime_dvd_mul_of_not_three_dvd_of_dvd_free h hq hN hqm h3 hT hu hp hp1 hpu
  rcases hp.dvd_mul.mp hdvd with hpb | hh
  · exact Or.inl hpb
  · have hm := (EqSupport.euler_frame h hq hN hqm).1
    have hd := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
    have hmul : u * b * (m / (u * b)) = m := Nat.mul_div_cancel' hd
    have hprod : u * b * (m / (u * b)) ≠ 0 := hmul.symm ▸ hm
    have hpos := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hprod).2
    exact Or.inr ((Nat.le_of_dvd hpos hh).trans_lt
      (div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle))

/-- If `3` does not divide `N`, half the special divisor sum is `b ^ 2 * u` with `u`
squarefree, and `b` divides `a + 1`, then `q ^ a < m`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_not_three_dvd_of_dvd_succ {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (h3 : ¬ 3 ∣ N)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hb : b ∣ a + 1) :
    q ^ a < m := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hao := Nat.odd_iff.mp ha
  by_cases hs : a ≤ 25
  · have hd := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
    have hbub : b ∣ u * b := dvd_mul_left _ _
    have hbN : b ∣ N := (hbub.trans hd).trans (shi_m_dvd hN)
    have hbo : Odd b := h.odd.of_dvd_nat hbN
    have hb2 := Nat.odd_iff.mp hbo
    have hb3 : b % 3 ≠ 0 := fun hz => h3 ((Nat.dvd_of_mod_eq_zero hz).trans hbN)
    have htwo : 2 ∣ a + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hcop := Nat.coprime_two_right.mpr hbo
    have hdb : 2 * b ∣ a + 1 := hcop.symm.mul_dvd_of_dvd_of_dvd htwo hb
    have hble := Nat.le_of_dvd (Nat.succ_pos a) hdb
    have hb13 : b ≤ 13 := by omega
    have hsmall : b = 1 ∨ (b.Prime ∧ b ≤ 13) := by
      have hc : b = 1 ∨ b = 5 ∨ b = 7 ∨ b = 11 ∨ b = 13 := by
        interval_cases b <;> omega
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
    exact special_pow_lt_of_half_sigma_eq_of_small h hq hN hqm hT hu hsmall
  · have ha27 : 27 ≤ a := by omega
    have hqmod := special_mod_twelve_of_not_three_dvd h hq hN hqm h3
    have hq2 := hq.two_le
    have hq13 : 13 ≤ q := by omega
    have hble := Nat.le_of_dvd (Nat.succ_pos a) hb
    apply special_pow_lt_of_not_three_dvd_of_small_square h hq hN hqm h3 hT hu
    calc
      1024 * b ^ 18 ≤ 1024 * (a + 1) ^ 18 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hble 18)
      _ ≤ 13 ^ a := shi_index_bound a ha27
      _ ≤ q ^ a := Nat.pow_le_pow_left hq13 a

end OddPerfect

#print axioms OddPerfect.special_mod_twelve_of_not_three_dvd
#print axioms OddPerfect.prime_dvd_mul_of_not_three_dvd_of_dvd_free
#print axioms OddPerfect.prime_dvd_or_lt_of_not_three_dvd_of_le_special_pow
#print axioms OddPerfect.special_pow_lt_of_not_three_dvd_of_dvd_succ
