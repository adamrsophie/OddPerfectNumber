import OddPerfect.SpecialHalfSquarePart
import OddPerfect.OrderRowCube

/-!
# Half the special divisor sum when 3 does not divide N

Setting: N = q^a m^2 odd perfect with special prime q, 3 ∤ N, and σ(q^a)/2 = b^2 u with u
squarefree; h = m/(u b), so m = u b h (`SpecialHalfSquarePart`). Every ordinary prime p with
exponent at least 4 has v_p(m) ≥ 2 and v_p(u) ≤ 1, hence divides b h, and p^(e_p) divides
(b h)^4. The cofactor bound `prod_sq_rows_le_of_not_three_dvd` (OrderRowCube) and the fact
that the valuations of q in the rows add up to a give m^2 ≤ q^a (b h)^8. Since
σ(q^a)/2 = b (u b) ≤ b m and q^a < σ(q^a), this gives q^a < 4 b^10 h^8 with no hypothesis on
the size of m. If m ≤ q^a, then h < 2b and q^a < 1024 b^18. Hence q^a < m whenever 3 ∤ N and
1024 b^18 ≤ q^a. Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shc_sigma_eq {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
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

private lemma shc_special_lt_sigma {q a : ℕ} (hq : q.Prime) (ha : Odd a) :
    q ^ a < σ 1 (q ^ a) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by have := ha.pos; omega⟩
  rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ _ (j + 1),
    ← sigma_one_apply_prime_pow hq]
  have hj := sigma_pos 1 (q ^ j) (pow_ne_zero _ hq.ne_zero)
  omega

private lemma shc_special_prod {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (∏ p ∈ N.primeFactors.erase q, q ^ (σ 1 (p ^ N.factorization p)).factorization q) =
      q ^ a := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hq2 : q ≠ 2 := by omega
  have hsum : (∑ p ∈ N.primeFactors.erase q,
      (σ 1 (p ^ N.factorization p)).factorization q) = a := by
    rw [← hqa, factorization_eq_sum_erase h.2 hq hq2]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Nat.factorization_def _ hq, ← Nat.padicValNat_def]
  rw [Finset.prod_pow_eq_pow_sum, hsum]

private lemma shc_prod_dvd_of_le_factorization {S : Finset ℕ} {e : ℕ → ℕ} {n : ℕ}
    (hn : n ≠ 0) (he : ∀ p ∈ S, 0 < e p ∧ e p ≤ n.factorization p) :
    (∏ p ∈ S, p ^ e p) ∣ n := by
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact ((he p hp).1.trans_le (he p hp).2).ne'
  calc
    _ ∣ ∏ p ∈ S, p ^ n.factorization p := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      exact pow_dvd_pow p (he p hp).2
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      rw [← Finset.prod_sdiff hsub]
      exact dvd_mul_left _ _
    _ = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn

private lemma shc_prod_large_rows_dvd {N q a m u c : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hu : Squarefree u) (hmul : m = u * c) :
    (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p ≠ 2),
      p ^ N.factorization p) ∣ c ^ 4 := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have huc : u * c ≠ 0 := hmul ▸ hm
  have hu0 : u ≠ 0 := fun hz => huc (by rw [hz, zero_mul])
  have hc0 : c ≠ 0 := fun hz => huc (by rw [hz, mul_zero])
  apply shc_prod_dvd_of_le_factorization (pow_ne_zero _ hc0)
  intro p hp
  obtain ⟨hpO, hne⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hpO
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hpN
  have hpos : 0 < N.factorization p := Nat.pos_of_ne_zero hpN
  refine ⟨hpos, ?_⟩
  have hf := hfac p hpq
  rw [Nat.factorization_pow] at hf
  change N.factorization p = 2 * m.factorization p at hf
  have hfm : m.factorization p = u.factorization p + c.factorization p := by
    rw [hmul, Nat.factorization_mul hu0 hc0, Finsupp.add_apply]
  have hup := hu.natFactorization_le_one p
  rw [Nat.factorization_pow]
  change N.factorization p ≤ 4 * c.factorization p
  omega

private lemma shc_sq_le {N q a m u c : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (h3 : ¬ 3 ∣ N) (hu : Squarefree u)
    (hmul : m = u * c) : m ^ 2 ≤ q ^ a * c ^ 8 := by
  let O := N.primeFactors.erase q
  let S2 := O.filter (fun p : ℕ => N.factorization p = 2)
  let S4 := O.filter (fun p : ℕ => N.factorization p ≠ 2)
  let x (p : ℕ) := p ^ N.factorization p
  let y (p : ℕ) := q ^ (σ 1 (x p)).factorization q
  let R := ∏ p ∈ S4, x p
  have he (g : ℕ → ℕ → ℕ) :
      (∏ p ∈ S2, g p (N.factorization p)) = ∏ p ∈ S2, g p 2 :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  have hsub : S2 ⊆ O := fun _ hp => (Finset.mem_filter.mp hp).1
  have hqrows : (∏ p ∈ S2, y p) ≤ q ^ a := by
    have hprod : (∏ p ∈ O, y p) = q ^ a := shc_special_prod h hq hN hqm
    apply Nat.le_of_dvd (pow_pos hq.pos a)
    rw [← hprod, ← Finset.prod_sdiff hsub]
    exact dvd_mul_left _ _
  have hsplit : (∏ p ∈ S2, x p) * R = ∏ p ∈ O, x p := by
    dsimp only [R, S2, S4]
    apply Finset.prod_filter_mul_prod_filter_not
  have hmass : m ^ 2 = (∏ p ∈ S2, p ^ 2) * R := calc
    _ = ∏ p ∈ O, x p := sq_eq_ordinary_prod h hq hN hqm
    _ = (∏ p ∈ S2, x p) * R := hsplit.symm
    _ = _ := congrArg (fun n : ℕ => n * R) (he (fun p e => p ^ e))
  have hsq : (∏ p ∈ S2, p ^ 2) ≤ (∏ p ∈ S2, y p) * R := calc
    _ ≤ (∏ p ∈ S2, q ^ (σ 1 (p ^ 2)).factorization q) * R :=
      prod_sq_rows_le_of_not_three_dvd h hq hN hqm h3
    _ = _ := congrArg (fun n : ℕ => n * R)
      (he (fun p e => q ^ (σ 1 (p ^ e)).factorization q)).symm
  have hc : c ≠ 0 := by
    obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
    intro hz
    rw [hz, mul_zero] at hmul
    exact hm hmul
  have hR : R ≤ c ^ 4 :=
    Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hc) _)
      (shc_prod_large_rows_dvd h hq hN hqm hu hmul)
  calc
    m ^ 2 = (∏ p ∈ S2, p ^ 2) * R := hmass
    _ ≤ ((∏ p ∈ S2, y p) * R) * R := Nat.mul_le_mul_right _ hsq
    _ = (∏ p ∈ S2, y p) * R ^ 2 := by rw [pow_two, mul_assoc]
    _ ≤ q ^ a * R ^ 2 := Nat.mul_le_mul_right _ hqrows
    _ ≤ q ^ a * (c ^ 4) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR 2)
    _ = q ^ a * c ^ 8 := by ring

/-- If `3` does not divide `N` and half the special divisor sum is `b ^ 2 * u` with `u`
squarefree, then `q ^ a < 4 * b ^ 10 * (m / (u * b)) ^ 8`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_not_three_dvd_of_half_sigma_eq {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (h3 : ¬ 3 ∣ N)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) :
    q ^ a < 4 * b ^ 10 * (m / (u * b)) ^ 8 := by
  obtain ⟨hm, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hd := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  let k := m / (u * b)
  have hmul : m = u * (b * k) := by
    rw [← mul_assoc]
    exact (Nat.mul_div_cancel' hd).symm
  have hmass := shc_sq_le h hq hN hqm h3 hu hmul
  have hub := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd
  have hlt : q ^ a < 2 * (b * m) := calc
    _ < σ 1 (q ^ a) := shc_special_lt_sigma hq ha
    _ = 2 * (b ^ 2 * u) := shc_sigma_eq h hq hN hqm hT
    _ = 2 * (b * (u * b)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hub)
  have hbound : q ^ a * q ^ a < q ^ a * (4 * b ^ 10 * k ^ 8) := calc
    _ = (q ^ a) ^ 2 := (pow_two _).symm
    _ < (2 * (b * m)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    _ = 4 * b ^ 2 * m ^ 2 := by ring
    _ ≤ 4 * b ^ 2 * (q ^ a * (b * k) ^ 8) := Nat.mul_le_mul_left _ hmass
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hbound

/-- If `3` does not divide `N`, half the special divisor sum is `b ^ 2 * u` with `u`
squarefree, and `m ≤ q ^ a`, then `q ^ a < 1024 * b ^ 18`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_not_three_dvd_of_le_special_pow {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (h3 : ¬ 3 ∣ N) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hle : m ≤ q ^ a) :
    q ^ a < 1024 * b ^ 18 := by
  have hquot := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  calc
    q ^ a < 4 * b ^ 10 * (m / (u * b)) ^ 8 :=
      special_pow_lt_of_not_three_dvd_of_half_sigma_eq h hq hN hqm h3 hT hu
    _ ≤ 4 * b ^ 10 * (2 * b) ^ 8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hquot) 8)
    _ = 1024 * b ^ 18 := by ring

/-- If `3` does not divide `N`, half the special divisor sum is `b ^ 2 * u` with `u`
squarefree, and `1024 * b ^ 18 ≤ q ^ a`, then `q ^ a < m`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_not_three_dvd_of_small_square {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (h3 : ¬ 3 ∣ N) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hsmall : 1024 * b ^ 18 ≤ q ^ a) :
    q ^ a < m := by
  by_contra hlt
  have hle : m ≤ q ^ a := le_of_not_gt hlt
  exact (not_lt_of_ge hsmall)
    (special_pow_lt_of_not_three_dvd_of_le_special_pow h hq hN hqm h3 hT hu hle)

end OddPerfect

#print axioms OddPerfect.special_pow_lt_of_not_three_dvd_of_half_sigma_eq
#print axioms OddPerfect.special_pow_lt_of_not_three_dvd_of_le_special_pow
#print axioms OddPerfect.special_pow_lt_of_not_three_dvd_of_small_square
