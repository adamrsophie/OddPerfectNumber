import OddPerfect.SpecialHalfSquareSenderRows
import OddPerfect.NagellPrime
import OddPerfect.CoreExponentWindow

/-!
# Half the special divisor sum: the number of senders

Setting: N = q^a m^2 odd perfect with special prime q, σ(q^a)/2 = b^2 u with u squarefree,
h = m/(u b). A sender is a prime p of σ(q^a) with q ∣ p^2 + p + 1. Its row p^2 + p + 1 carries
at most (a + 1)/2 factors q (`SpecialHalfSquareSenderRows`), and exactly (a + 1)/2 only if
p^2 + p + 1 = q^((a + 1)/2), which Nagell's theorem (`NagellPrime`) allows only for a = 1. So for
a > 1 each sender row carries at most (a - 1)/2 factors q, and if k primes of u outside b h are
senders, then q^(a - k (a - 1)/2) < 2 (b h)^4. With at most two such senders, q < 2 (b h)^4; on
the branch m ≤ q^a, q < 32 b^8, and with at most one, q^((a + 1)/2) < 32 b^8.
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma scp_padic_eq_factorization {q n : ℕ} (hq : q.Prime) :
    padicValNat q n = n.factorization q := by
  rw [Nat.factorization_def _ hq, Nat.padicValNat_def]

private lemma scp_sigma_eq {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    σ 1 (q ^ a) = 2 * (b ^ 2 * u) := by
  have hprod := sigma_special_mul_eulerIndex h hq hN hqm
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [hprod, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have he : σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by omega
  rw [he, hT]

private lemma scp_special_mod_four_odd {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 ∧ a % 2 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  exact ⟨(mod_four_special h hq (hqa ▸ ha)).1, Nat.odd_iff.mp ha⟩

private lemma scp_quotient_bound {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) (hle : m ≤ q ^ a) :
    2 * (b * (m / (u * b))) ^ 4 ≤ 32 * b ^ 8 := by
  have hquot := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  calc
    _ ≤ 2 * (b * (2 * b)) ^ 4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left b hquot.le) 4)
    _ = 32 * b ^ 8 := by ring

/-- For `a > 1`, a sender `p` of `σ(q ^ a)` carries at most `(a - 1) / 2` factors `q` in its
row `p ^ 2 + p + 1`.
No published source was checked; novelty not verified. -/
theorem padicValNat_phi3_le_half_pred {q a p : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (ha : a % 2 = 1) (ha1 : 1 < a) (hp : p.Prime) (hpT : p ∣ σ 1 (q ^ a)) :
    padicValNat q (p ^ 2 + p + 1) ≤ (a - 1) / 2 := by
  have hle := padicValNat_phi3_le_half_succ hq hq4 ha hp hpT
  by_contra hn
  have heq : padicValNat q (p ^ 2 + p + 1) = (a + 1) / 2 := by omega
  have hrow := phi3_eq_of_padicValNat_eq_half_succ hq hq4 ha hp hpT heq
  have hj := phi3_eq_prime_pow_exponent hq hp (by omega : 1 ≤ (a + 1) / 2)
    (show phi3 p = q ^ ((a + 1) / 2) from hrow)
  omega

/-- For `a > 1`, the rows of the primes of `u` outside `b * h` carry at most
`(a - 1) / 2` factors `q` per sender.
No published source was checked; novelty not verified. -/
theorem sender_weight_le_card_mul {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (ha1 : 1 < a) :
    (∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))),
        padicValNat q (p ^ 2 + p + 1)) ≤
      (u.primeFactors.filter
      (fun p => ¬ p ∣ b * (m / (u * b)) ∧ q ∣ p ^ 2 + p + 1)).card * ((a - 1) / 2) := by
  obtain ⟨hq4, ha⟩ := scp_special_mod_four_odd h hq hN hqm
  let A := u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b)))
  let B := u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b)) ∧ q ∣ p ^ 2 + p + 1)
  let w (p : ℕ) := padicValNat q (p ^ 2 + p + 1)
  change (∑ p ∈ A, w p) ≤ B.card * ((a - 1) / 2)
  have hB : B = A.filter (fun p => q ∣ p ^ 2 + p + 1) := by
    dsimp only [A, B]
    ext p
    simp only [Finset.mem_filter, and_assoc]
  have hsum : (∑ p ∈ B, w p) = ∑ p ∈ A, w p := by
    rw [hB, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : q ∣ p ^ 2 + p + 1
    · simp [hp]
    · have hz : w p = 0 := by
        dsimp only [w]
        rw [scp_padic_eq_factorization hq, Nat.factorization_eq_zero_of_not_dvd hp]
      calc
        (if q ∣ p ^ 2 + p + 1 then w p else 0) = 0 := by simp [hp]
        _ = w p := hz.symm
  rw [← hsum]
  calc
    _ ≤ ∑ _p ∈ B, (a - 1) / 2 := by
      apply Finset.sum_le_sum
      intro p hp
      have hpu : p ∈ u.primeFactors := (Finset.mem_filter.mp hp).1
      have hd : p ∣ u := by
        rw [← Nat.prod_primeFactors_of_squarefree hu]
        exact Finset.dvd_prod_of_mem (fun r : ℕ => r) hpu
      have hpT : p ∣ σ 1 (q ^ a) := by
        rw [scp_sigma_eq h hq hN hqm hT]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd (b ^ 2)) 2
      exact padicValNat_phi3_le_half_pred hq hq4 ha ha1 (Nat.prime_of_mem_primeFactors hpu) hpT
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- For `a > 1`, if at most `k` primes of `u` outside `b * h` are senders, then
`q ^ (a - k * ((a - 1) / 2)) < 2 * (b * h) ^ 4`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_card_senders_le {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (ha1 : 1 < a) {k : ℕ}
    (hk : (u.primeFactors.filter
      (fun p => ¬ p ∣ b * (m / (u * b)) ∧ q ∣ p ^ 2 + p + 1)).card ≤ k) :
    q ^ (a - k * ((a - 1) / 2)) < 2 * (b * (m / (u * b))) ^ 4 := by
  apply special_pow_lt_of_sender_weight_add_le h hq hN hqm hT hu
  by_cases hka : k * ((a - 1) / 2) ≤ a
  · have hW := (sender_weight_le_card_mul h hq hN hqm hT hu ha1).trans
      (Nat.mul_le_mul_right ((a - 1) / 2) hk)
    omega
  · have hW := sender_weight_le h hq hN hqm hT hu
    omega

/-- For `a > 1`, if at most two primes of `u` outside `b * h` are senders, then
`q < 2 * (b * h) ^ 4`.
No published source was checked; novelty not verified. -/
theorem special_lt_of_card_senders_le_two {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (ha1 : 1 < a)
    (hk : (u.primeFactors.filter
      (fun p => ¬ p ∣ b * (m / (u * b)) ∧ q ∣ p ^ 2 + p + 1)).card ≤ 2) :
    q < 2 * (b * (m / (u * b))) ^ 4 := by
  have ha := (scp_special_mod_four_odd h hq hN hqm).2
  have hexp : a - 2 * ((a - 1) / 2) = 1 := by omega
  have hbound := special_pow_lt_of_card_senders_le h hq hN hqm hT hu ha1 hk
  simpa only [hexp, pow_one] using hbound

/-- On the branch `m ≤ q ^ a`, at most two senders outside `b * h` give `q < 32 * b ^ 8`.
No published source was checked; novelty not verified. -/
theorem special_lt_of_card_senders_le_two_of_le_special_pow {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hk : (u.primeFactors.filter
      (fun p => ¬ p ∣ b * (m / (u * b)) ∧ q ∣ p ^ 2 + p + 1)).card ≤ 2)
    (hle : m ≤ q ^ a) :
    q < 32 * b ^ 8 := by
  have ha := five_le_special_exponent_of_le_special_pow h hq hN hqm hle
  have hbound := special_lt_of_card_senders_le_two h hq hN hqm hT hu (by omega) hk
  exact hbound.trans_le (scp_quotient_bound h hq hN hqm hT hu hle)

/-- On the branch `m ≤ q ^ a`, at most one sender outside `b * h` gives
`q ^ ((a + 1) / 2) < 32 * b ^ 8`.
No published source was checked; novelty not verified. -/
theorem special_pow_half_lt_of_card_senders_le_one_of_le_special_pow {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hk : (u.primeFactors.filter
      (fun p => ¬ p ∣ b * (m / (u * b)) ∧ q ∣ p ^ 2 + p + 1)).card ≤ 1)
    (hle : m ≤ q ^ a) :
    q ^ ((a + 1) / 2) < 32 * b ^ 8 := by
  have ha := (scp_special_mod_four_odd h hq hN hqm).2
  have ha5 := five_le_special_exponent_of_le_special_pow h hq hN hqm hle
  have hexp : a - (a - 1) / 2 = (a + 1) / 2 := by omega
  have hbound := special_pow_lt_of_card_senders_le h hq hN hqm hT hu (by omega) hk
  have hhalf : q ^ ((a + 1) / 2) < 2 * (b * (m / (u * b))) ^ 4 := by
    simpa only [one_mul, hexp] using hbound
  exact hhalf.trans_le (scp_quotient_bound h hq hN hqm hT hu hle)

end OddPerfect

#print axioms OddPerfect.padicValNat_phi3_le_half_pred
#print axioms OddPerfect.sender_weight_le_card_mul
#print axioms OddPerfect.special_pow_lt_of_card_senders_le
#print axioms OddPerfect.special_lt_of_card_senders_le_two
#print axioms OddPerfect.special_lt_of_card_senders_le_two_of_le_special_pow
#print axioms OddPerfect.special_pow_half_lt_of_card_senders_le_one_of_le_special_pow
