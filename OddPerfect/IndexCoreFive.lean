import OddPerfect.IndexCoreEvenOrder

/-!
# The index core at the special prime 5

Setting as in IndexCore with q = 5. Then 3 divides σ(D), the index core D has at least two
prime factors, and if 3 divides v_13(D) + 1 then 61 or 131 divides D. Statements about a
hypothetical odd perfect number with special prime 5; this special prime is not excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma icf_factorization_prod_apply (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).factorization q = ∑ p ∈ s, (f p).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ r ∈ s, f r ≠ 0 := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul (hf p (Finset.mem_insert_self p s)) (Finset.prod_ne_zero_iff.mpr hs),
      Finsupp.add_apply, ih hs]

/-- The valuation of the index core at a prime `s ≠ q`. -/
private lemma icf_factorization_indexCore {N q s : ℕ} (hsq : s ≠ q) :
    (indexCore N q).factorization s = ordCompl[q] (N.factorization s + 1) - 1 := by
  have hpr : ∀ p ∈ N.primeFactors.erase q, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  rw [indexCore, icf_factorization_prod_apply _ _ _ fun p hp => pow_ne_zero _ (hpr p hp).ne_zero]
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

/-- Basic facts at the special prime 5. -/
private lemma icf_facts {N a m : ℕ} (h : OddPerfect N) (hN : N = 5 ^ a * m ^ 2)
    (hm : ¬ 5 ∣ m) :
    Odd (N.factorization 5) ∧ N.factorization 5 = a ∧ a % 4 = 1 ∧
      (σ 1 (5 ^ a) / 2) * eulerIndex 5 a m = m ^ 2 ∧ eulerIndex 5 a m ≠ 0 ∧
      3 ∣ N ∧ ¬ 7 ∣ N := by
  obtain ⟨-, hfac, ha, -⟩ := EqSupport.euler_frame h Nat.prime_five hN hm
  have hodd : Odd (N.factorization 5) := by rw [hfac]; exact ha
  have h4 := special_mod_four h Nat.prime_five hodd
  rw [hfac] at h4
  have hJ3 := three_le_eulerIndex h Nat.prime_five hN hm
  have he : (σ 1 (5 ^ a) / 2) * eulerIndex 5 a m = m ^ 2 := by
    rw [sigma_special_div_two h Nat.prime_five hN hm]
    exact Nat.div_mul_cancel (eulerIndex_dvd_sq h Nat.prime_five hN hm)
  have h6 : 5 + 1 ∣ 2 * N := by
    rw [← h.sigma_eq]
    exact (succ_dvd_sigma_special Nat.prime_five hodd).trans
      (EqSupport.sigma_component_dvd' h.ne_zero Nat.prime_five)
  have h6' : 6 ∣ 2 * N := h6
  have h3 : 3 ∣ N := by omega
  have h5 : 5 ∣ N := by
    rw [hN]
    exact (dvd_pow_self 5 ha.pos.ne').mul_right _
  exact ⟨hodd, hfac, h4.2, he, by omega, h3, not_seven_dvd_of_three_five h h3 h5⟩

/-- A divisor `d` of an odd perfect number has `σ(d) ≤ 2 d`. -/
private lemma icf_not_abundant {N d : ℕ} (h : OddPerfect N) (hd : d ∣ N)
    (hσ : 2 * d < σ 1 d) : False := by
  rw [sigma_one_apply] at hσ
  have hab := (Nat.abundant_iff_sum_divisors.mpr hσ).of_dvd hd h.ne_zero
  exact ((Nat.perfect_iff_not_abundant_and_not_deficient h.pos.ne).mp h.perfect).1 hab

/-- A full row divides `2 N`. -/
private lemma icf_row_dvd {N p : ℕ} (h : OddPerfect N) (hp : p.Prime) :
    σ 1 (p ^ N.factorization p) ∣ 2 * N := by
  rw [← h.sigma_eq]
  exact EqSupport.sigma_component_dvd' h.ne_zero hp

/-- A geometric sum whose length divides the row length divides `2 N`. -/
private lemma icf_subrow {N p t k : ℕ} (h : OddPerfect N) (hp : p.Prime)
    (htk : N.factorization p + 1 = t * k) : (∑ i ∈ Finset.range t, p ^ i) ∣ 2 * N := by
  have h1 := icf_row_dvd h hp
  rw [sigma_one_apply_prime_pow hp, htk, geom_sum_mul_index] at h1
  exact (dvd_mul_right _ _).trans h1

/-- Two rows of distinct primes, both divisible by 5, give `25 ∣ N`. -/
private lemma icf_two_rows {N p r : ℕ} (h : OddPerfect N) (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hpN : p ∣ N) (hrN : r ∣ N) (h5p : 5 ∣ σ 1 (p ^ N.factorization p))
    (h5r : 5 ∣ σ 1 (r ^ N.factorization r)) : 25 ∣ N := by
  have hσ : σ 1 N = ∏ x ∈ N.primeFactors, σ 1 (x ^ N.factorization x) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self h.ne_zero]
    rw [Finsupp.prod, Nat.support_factorization]
    exact sigma_prod_prime_powers _ _ fun x hx => Nat.prime_of_mem_primeFactors hx
  have hs : {p, r} ⊆ N.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpN, h.ne_zero⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Nat.mem_primeFactors.mpr ⟨hr, hrN, h.ne_zero⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun x => σ 1 (x ^ N.factorization x)) hs
  rw [Finset.prod_pair hpr, ← hσ, h.sigma_eq] at hd
  have h25 : 5 * 5 ∣ 2 * N := (mul_dvd_mul h5p h5r).trans hd
  omega

/-- A prime of `N` outside the index core has `5 ∣ e_p + 1`. -/
private lemma icf_five_dvd_succ {N p : ℕ} (h : OddPerfect N) (hp : p.Prime) (hp5 : p ≠ 5)
    (hpN : p ∣ N) (hpD : ¬ p ∣ indexCore N 5) : 5 ∣ N.factorization p + 1 := by
  by_contra h5
  have hv := icf_factorization_indexCore (N := N) hp5
  rw [Nat.factorization_eq_zero_of_not_dvd hpD, Nat.factorization_eq_zero_of_not_dvd h5,
    pow_zero, Nat.div_one] at hv
  have := (hp.dvd_iff_one_le_factorization h.ne_zero).mp hpN
  omega

/-- A row of a prime `1` modulo 5 with length divisible by 5 is divisible by 5. -/
private lemma icf_five_dvd_sigma {p e : ℕ} (hp : p.Prime) (hp5 : p % 5 = 1) (he : 5 ∣ e + 1) :
    5 ∣ σ 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero, Finset.sum_nat_mod]
  have h1 : ∀ i ∈ Finset.range (e + 1), p ^ i % 5 = 1 := fun i _ => by
    rw [Nat.pow_mod, hp5]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

/-- `25 ∣ N` forces `5 ^ 5 ∣ N`, since the special exponent is 1 modulo 4. -/
private lemma icf_five_pow {N a m : ℕ} (h : OddPerfect N) (hN : N = 5 ^ a * m ^ 2)
    (hm : ¬ 5 ∣ m) (h25 : 25 ∣ N) : 5 ^ 5 ∣ N := by
  obtain ⟨-, hfa, ha4, -⟩ := icf_facts h hN hm
  have h25' : 5 ^ 2 ∣ N := by norm_num; exact h25
  have h2 := (Nat.prime_five.pow_dvd_iff_le_factorization h.ne_zero).mp h25'
  rw [hfa] at h2
  rw [hN]
  exact (pow_dvd_pow 5 (by omega : 5 ≤ a)).mul_right _

/-- If `9` divides a geometric sum in `5` then so does `7`. -/
private lemma icf_seven_of_nine (n : ℕ) (h9 : 9 ∣ ∑ i ∈ Finset.range n, 5 ^ i) :
    7 ∣ ∑ i ∈ Finset.range n, 5 ^ i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 6
    · interval_cases n <;> revert h9 <;> norm_num [Finset.sum_range_succ]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
      have hx : ∑ i ∈ Finset.range 6, 5 ^ (k + i) = 5 ^ k * 3906 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_add]
        ring
      rw [Finset.sum_range_add, hx] at h9 ⊢
      have h63 : 63 ∣ 5 ^ k * 3906 := ⟨5 ^ k * 62, by ring⟩
      have h9k : 9 ∣ ∑ i ∈ Finset.range k, 5 ^ i := by omega
      have := ih k (by omega) h9k
      omega

/-- A geometric sum of odd length in `p` with `p % 3 ≠ 1` is `1` modulo 3. -/
private lemma icf_sum_mod_three (p k : ℕ) (hp : p % 3 ≠ 1) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 : 3 ∣ p ^ (2 * k + 1) * (p + 1) := by
      rcases (by omega : p % 3 = 0 ∨ p % 3 = 2) with h0 | h2
      · exact (dvd_pow (Nat.dvd_of_mod_eq_zero h0) (by omega)).mul_right _
      · exact Dvd.dvd.mul_left (by omega) _
    have hs : ∑ i ∈ Finset.range (2 * (k + 1) + 1), p ^ i =
        ∑ i ∈ Finset.range (2 * k + 1), p ^ i + p ^ (2 * k + 1) * (p + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      ring
    rw [hs]
    omega

/-- For an odd perfect number `N = 5 ^ a * m ^ 2` with special prime 5 and `5 ∤ m`, 3 divides
the sum of divisors of the index core `D` at 5.
No published source was checked; novelty not verified. -/
theorem three_dvd_sigma_indexCore_five {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ a * m ^ 2) (hm : ¬ 5 ∣ m) : 3 ∣ σ 1 (indexCore N 5) := by
  obtain ⟨hodd, hfa, -, hHJ, hJ0, h3N, h7N⟩ := icf_facts h hN hm
  by_contra h3C
  have hv : (eulerIndex 5 a m).factorization 3 = 0 := by
    rw [factorization_eulerIndex_eq_sigma_indexCore h Nat.prime_five hN hm Nat.prime_three
      (by norm_num) (by norm_num)]
    exact Nat.factorization_eq_zero_of_not_dvd h3C
  have h3J : ¬ 3 ∣ eulerIndex 5 a m := fun hd => by
    have := (Nat.prime_three.dvd_iff_one_le_factorization hJ0).mp hd
    omega
  have h9N := sq_dvd_of_ne_special h Nat.prime_five hodd Nat.prime_three (by norm_num) h3N
  rw [hN] at h9N
  have h9m : 3 ^ 2 ∣ m ^ 2 :=
    Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow 2 a (by norm_num)) h9N
  rw [← hHJ] at h9m
  have h9H : 3 ^ 2 ∣ σ 1 (5 ^ a) / 2 := Nat.Coprime.dvd_of_dvd_mul_right
    (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3J)) h9m
  have h6 : 5 + 1 ∣ σ 1 (5 ^ a) := by
    have := succ_dvd_sigma_special Nat.prime_five hodd
    rwa [hfa] at this
  have h2 : 2 ∣ σ 1 (5 ^ a) := (show 2 ∣ 5 + 1 by norm_num).trans h6
  have h9S : 3 ^ 2 ∣ σ 1 (5 ^ a) := h9H.trans (Nat.div_dvd_of_dvd h2)
  have hrow := icf_row_dvd h Nat.prime_five
  rw [hfa, sigma_one_apply_prime_pow Nat.prime_five] at hrow
  rw [sigma_one_apply_prime_pow Nat.prime_five, show (3 : ℕ) ^ 2 = 9 by norm_num] at h9S
  have h7 := (icf_seven_of_nine (a + 1) h9S).trans hrow
  omega

/-- For an odd perfect number `N = 5 ^ a * m ^ 2` with special prime 5 and `5 ∤ m`, the index
core `D` at 5 has at least two distinct prime factors.
No published source was checked; novelty not verified. -/
theorem two_le_card_primeFactors_indexCore_five {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ a * m ^ 2) (hm : ¬ 5 ∣ m) : 2 ≤ (indexCore N 5).primeFactors.card := by
  obtain ⟨hodd, -, -, -, -, h3N, -⟩ := icf_facts h hN hm
  have hC := three_dvd_sigma_indexCore_five h hN hm
  rw [sigma_indexCore_rows] at hC
  obtain ⟨p, hpS, hp3⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hC
  obtain ⟨hp5, hpN'⟩ := Finset.mem_erase.mp hpS
  have hpP := Nat.prime_of_mem_primeFactors hpN'
  have ht0 := Nat.ordCompl_pos 5 (Nat.succ_ne_zero (N.factorization p))
  have htd := Nat.ordCompl_dvd (N.factorization p + 1) 5
  have hev := even_factorization_of_ne h Nat.prime_five hodd hpP hp5
  obtain ⟨k, hk⟩ : Odd (ordCompl[5] (N.factorization p + 1)) :=
    Odd.of_dvd_nat (Even.add_one hev) htd
  rw [sigma_one_apply_prime_pow hpP, Nat.sub_add_cancel ht0, hk] at hp3
  have hp1 : p % 3 = 1 := by
    by_contra hne
    have := icf_sum_mod_three p k hne
    omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hp3
  have hpD : p ∣ indexCore N 5 := by
    apply Nat.dvd_of_factorization_pos
    rw [icf_factorization_indexCore hp5, hk]
    omega
  by_contra hcard
  have hD0 := indexCore_ne_zero N 5
  have honly : ∀ x, x.Prime → x ∣ indexCore N 5 → x = p := fun x hx hxD =>
    Finset.card_le_one.mp (by omega) x (Nat.mem_primeFactors.mpr ⟨hx, hxD, hD0⟩) p
      (Nat.mem_primeFactors.mpr ⟨hpP, hpD, hD0⟩)
  have hnD : ∀ x, x.Prime → x % 3 ≠ 1 → ¬ x ∣ indexCore N 5 := fun x hx hx3 hxD =>
    hx3 (by rw [honly x hx hxD]; exact hp1)
  have p11 : Nat.Prime 11 := by norm_num
  have p3221 : Nat.Prime 3221 := by norm_num
  -- the prime 3 lies outside `D`
  obtain ⟨k3, hk3⟩ := icf_five_dvd_succ h Nat.prime_three (by norm_num) h3N
    (hnD 3 Nat.prime_three (by norm_num))
  have h121 := icf_subrow h Nat.prime_three hk3
  rw [show ∑ i ∈ Finset.range 5, 3 ^ i = 121 by norm_num [Finset.sum_range_succ]] at h121
  have h11N : 11 ∣ N := by omega
  have h11sq : 11 ^ 2 ∣ N := by norm_num; omega
  have h34 : 3 ^ 4 ∣ N := by
    have := (Nat.prime_three.dvd_iff_one_le_factorization h.ne_zero).mp h3N
    exact (Nat.prime_three.pow_dvd_iff_le_factorization h.ne_zero).mpr (by omega)
  -- the prime 11 lies outside `D`
  obtain ⟨k11, hk11⟩ := icf_five_dvd_succ h p11 (by norm_num) h11N (hnD 11 p11 (by norm_num))
  have h16105 := icf_subrow h p11 hk11
  rw [show ∑ i ∈ Finset.range 5, 11 ^ i = 16105 by norm_num [Finset.sum_range_succ]] at h16105
  have h3221N : 3221 ∣ N := Nat.Coprime.dvd_of_dvd_mul_left (by norm_num)
    ((show 3221 ∣ 16105 by norm_num).trans h16105)
  -- the prime 3221 lies outside `D`
  have h53221 := icf_five_dvd_succ h p3221 (by norm_num) h3221N
    (hnD 3221 p3221 (by norm_num))
  have h25 := icf_two_rows h p11 p3221 (by norm_num) h11N h3221N
    (icf_five_dvd_sigma p11 (by norm_num) ⟨k11, hk11⟩)
    (icf_five_dvd_sigma p3221 (by norm_num) h53221)
  have h55 := icf_five_pow h hN hm h25
  have hd : 5 ^ 5 * 3 ^ 4 * 11 ^ 2 ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h55 h34) h11sq
  apply icf_not_abundant h hd
  rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_apply_prime_pow Nat.prime_five, sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow p11]
  norm_num [Finset.sum_range_succ]

/-- For an odd perfect number `N = 5 ^ a * m ^ 2` with special prime 5 and `5 ∤ m`, if 3
divides `v_13(D) + 1`, `D` the index core at 5, then 61 or 131 divides `D`.
No published source was checked; novelty not verified. -/
theorem sixty_one_or_dvd_indexCore_five {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ a * m ^ 2) (hm : ¬ 5 ∣ m)
    (h13 : 3 ∣ (indexCore N 5).factorization 13 + 1) :
    61 ∣ indexCore N 5 ∨ 131 ∣ indexCore N 5 := by
  obtain ⟨hodd, -, -, -, -, h3N, -⟩ := icf_facts h hN hm
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h61D, h131D⟩ := hcon
  have p13 : Nat.Prime 13 := by norm_num
  have p61 : Nat.Prime 61 := by norm_num
  have p131 : Nat.Prime 131 := by norm_num
  rw [icf_factorization_indexCore (by norm_num : 13 ≠ 5),
    Nat.sub_add_cancel (Nat.ordCompl_pos 5 (Nat.succ_ne_zero _))] at h13
  obtain ⟨k13, hk13⟩ := h13.trans (Nat.ordCompl_dvd _ 5)
  have h183 := icf_subrow h p13 hk13
  rw [show ∑ i ∈ Finset.range 3, 13 ^ i = 183 by norm_num [Finset.sum_range_succ]] at h183
  have h61N : 61 ∣ N := by omega
  have h13sq : 13 ^ 2 ∣ N := (p13.pow_dvd_iff_le_factorization h.ne_zero).mpr (by omega)
  obtain ⟨k61, hk61⟩ := icf_five_dvd_succ h p61 (by norm_num) h61N h61D
  have h61r := icf_subrow h p61 hk61
  rw [show ∑ i ∈ Finset.range 5, 61 ^ i = 14076605 by norm_num [Finset.sum_range_succ]] at h61r
  have h131N : 131 ∣ N := Nat.Coprime.dvd_of_dvd_mul_left (by norm_num)
    ((show 131 ∣ 14076605 by norm_num).trans h61r)
  have h5131 := icf_five_dvd_succ h p131 (by norm_num) h131N h131D
  have h25 := icf_two_rows h p61 p131 (by norm_num) h61N h131N
    (icf_five_dvd_sigma p61 (by norm_num) ⟨k61, hk61⟩)
    (icf_five_dvd_sigma p131 (by norm_num) h5131)
  have h55 := icf_five_pow h hN hm h25
  have h3sq := sq_dvd_of_ne_special h Nat.prime_five hodd Nat.prime_three (by norm_num) h3N
  have h61sq := sq_dvd_of_ne_special h Nat.prime_five hodd p61 (by norm_num) h61N
  have h131sq := sq_dvd_of_ne_special h Nat.prime_five hodd p131 (by norm_num) h131N
  have hd : 5 ^ 5 * 3 ^ 2 * 13 ^ 2 * 61 ^ 2 * 131 ^ 2 ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
          (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h55 h3sq) h13sq) h61sq) h131sq
  apply icf_not_abundant h hd
  rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_apply_prime_pow Nat.prime_five, sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow p13, sigma_one_apply_prime_pow p61,
    sigma_one_apply_prime_pow p131]
  norm_num [Finset.sum_range_succ]

end OddPerfect

#print axioms OddPerfect.three_dvd_sigma_indexCore_five
#print axioms OddPerfect.two_le_card_primeFactors_indexCore_five
#print axioms OddPerfect.sixty_one_or_dvd_indexCore_five
