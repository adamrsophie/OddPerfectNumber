import OddPerfect.SpecialHalfSquarePart
import OddPerfect.ExcessFour

/-!
# The square part of half the special divisor sum and the excess of m

Setting: N = q^a m^2 odd perfect with special prime q, and σ(q^a)/2 = b^2 u with u squarefree.
By `SpecialHalfSquarePart`, m = u b h with h = m/(u b). Since u is squarefree and divides m,
Ω(m) − ω(m) ≤ Ω(b) + Ω(h), and the landed bound ω(m) + 4 ≤ Ω(m) (`four_le_cardFactors_sub`)
gives Ω(b) + Ω(h) ≥ 4. If m ≤ q^a, then h < 2b and h is odd; an odd number below 27 has at
most two prime factors counted with multiplicity, so b cannot be 1 or a prime at most 13.
Hence q^a < m whenever b is 1 or a prime at most 13 (b = 1 is the squarefree case of
`SpecialHalfSquarePart`). Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shx_cardFactors_le_cardDistinctFactors {u m : ℕ} (hu : Squarefree u)
    (hd : u ∣ m) (hm : m ≠ 0) : cardFactors u ≤ cardDistinctFactors m := by
  rw [cardFactors_eq_sum_primeFactors, cardDistinctFactors_eq_card_primeFactors]
  calc
    ∑ p ∈ u.primeFactors, u.factorization p ≤ ∑ _p ∈ u.primeFactors, 1 :=
      Finset.sum_le_sum (fun p _ => hu.natFactorization_le_one p)
    _ = u.primeFactors.card := by rw [Finset.card_eq_sum_ones]
    _ ≤ m.primeFactors.card := by
      apply Finset.card_le_card
      intro p hp
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd, hm⟩

private lemma shx_three_pow_cardFactors_le (n : ℕ) : Odd n → 3 ^ cardFactors n ≤ n := by
  refine Nat.strongRecOn (motive := fun k => Odd k → 3 ^ cardFactors k ≤ k) n ?_
  intro k ih hk
  by_cases h1 : k = 1
  · subst k
    norm_num [cardFactors_eq_sum_primeFactors]
  have hmod := Nat.odd_iff.mp hk
  have hk0 : k ≠ 0 := by omega
  have hp := Nat.minFac_prime h1
  have hp3 : 3 ≤ k.minFac := by
    have hp2 := hp.two_le
    by_contra hlt
    have hpeq : k.minFac = 2 := by omega
    have hd : 2 ∣ k := hpeq ▸ Nat.minFac_dvd k
    have hzero := Nat.mod_eq_zero_of_dvd hd
    omega
  obtain ⟨t, ht⟩ := Nat.minFac_dvd k
  have ht0 : t ≠ 0 := by
    intro hz
    exact hk0 (by rw [ht, hz, mul_zero])
  have htlt : t < k := by
    calc
      t = 1 * t := (one_mul t).symm
      _ < k.minFac * t := mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero ht0)
      _ = k := ht.symm
  have hto : Odd t := hk.of_dvd_nat ⟨k.minFac, ht.trans (mul_comm _ _)⟩
  calc
    3 ^ cardFactors k = 3 ^ cardFactors (k.minFac * t) :=
      congrArg (fun x : ℕ => 3 ^ cardFactors x) ht
    _ = 3 * 3 ^ cardFactors t := by
      rw [cardFactors_mul hp.ne_zero ht0, cardFactors_apply_prime hp, pow_add, pow_one]
    _ ≤ k.minFac * t := Nat.mul_le_mul hp3 (ih t htlt hto)
    _ = k := ht.symm

private lemma shx_eq_one_of_odd_of_lt_two {n : ℕ} (ho : Odd n) (hlt : n < 2) : n = 1 := by
  obtain ⟨k, hk⟩ := ho
  omega

/-- Write half the special divisor sum as `b ^ 2 * u` with `u` squarefree. Then the number of
prime factors of `b` and of `m / (u * b)`, counted with multiplicity, is at least 4 in total.
No published source was checked; novelty not verified. -/
theorem four_le_cardFactors_add_of_half_sigma_eq {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) :
    4 ≤ ArithmeticFunction.cardFactors b + ArithmeticFunction.cardFactors (m / (u * b)) := by
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hd := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hmul : u * b * (m / (u * b)) = m := Nat.mul_div_cancel' hd
  have hp : u * b * (m / (u * b)) ≠ 0 := hmul.symm ▸ hm
  obtain ⟨hub, hh⟩ := mul_ne_zero_iff.mp hp
  obtain ⟨hu0, hb0⟩ := mul_ne_zero_iff.mp hub
  have hcount : cardFactors (u * b * (m / (u * b))) = cardFactors m :=
    congrArg (fun x : ℕ => cardFactors x) hmul
  rw [cardFactors_mul hub hh, cardFactors_mul hu0 hb0] at hcount
  have hdist := shx_cardFactors_le_cardDistinctFactors hu ((dvd_mul_right u b).trans hd) hm
  have hfour := four_le_cardFactors_sub h hq hqm hN
  omega

/-- If half the special divisor sum is `b ^ 2 * u` with `u` squarefree and `b` is 1 or a prime
at most 13, then `q ^ a < m`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_half_sigma_eq_of_small {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hb : b = 1 ∨ (b.Prime ∧ b ≤ 13)) :
    q ^ a < m := by
  by_contra hlt
  have hle : m ≤ q ^ a := le_of_not_gt hlt
  have hquot := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  have hd := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hmul : u * b * (m / (u * b)) = m := Nat.mul_div_cancel' hd
  have hmo : Odd m := h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)
  have hodd : Odd (m / (u * b)) := hmo.of_dvd_nat ⟨u * b, hmul.symm.trans (mul_comm _ _)⟩
  have hfour := four_le_cardFactors_add_of_half_sigma_eq h hq hN hqm hT hu
  rcases hb with hb | ⟨hp, hb⟩
  · have hsmall : m / (u * b) < 2 := lt_of_lt_of_eq hquot (by rw [hb, mul_one])
    have hone := shx_eq_one_of_odd_of_lt_two hodd hsmall
    rw [hone, hb] at hfour
    norm_num [cardFactors_eq_sum_primeFactors] at hfour
  · have hsmall : m / (u * b) < 27 := by
      calc
        _ < 2 * b := hquot
        _ ≤ 2 * 13 := Nat.mul_le_mul_left 2 hb
        _ < 27 := by decide
    have htwo : cardFactors (m / (u * b)) ≤ 2 := by
      have hpow := shx_three_pow_cardFactors_le _ hodd
      by_contra hnot
      have hthree : 3 ≤ cardFactors (m / (u * b)) := by omega
      have hlarge : 27 ≤ (3 : ℕ) ^ cardFactors (m / (u * b)) := by
        calc
          27 = (3 : ℕ) ^ 3 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right (by decide) hthree
      omega
    rw [cardFactors_apply_prime hp] at hfour
    omega

end OddPerfect

#print axioms OddPerfect.four_le_cardFactors_add_of_half_sigma_eq
#print axioms OddPerfect.special_pow_lt_of_half_sigma_eq_of_small
