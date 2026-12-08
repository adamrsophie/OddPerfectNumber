import OddPerfect.SpecialHalfSquareExcess
import OddPerfect.SpecialHalfSquareCofactor

/-!
# Half the special divisor sum when no square row carries the special prime

Setting: N = q^a m^2 odd perfect with special prime q, σ(q^a)/2 = T = b^2 u with u squarefree,
h = m/(u b), and J = σ(m^2)/q^a, so that T J = m^2. Suppose no prime p of exponent 2 in N has
q ∣ p^2 + p + 1; this holds for every p when q ≡ 2 mod 3, since every prime factor of
y^2 + y + 1 is 3 or 1 mod 3. Let A^2 be the product of p^2 over the primes p of exponent 2
and H^2 the product of p^e over the other ordinary prime powers p^e of N. The product of the
rows p^2 + p + 1 divides σ(m^2) = q^a J and is prime to q, so it divides J, and it exceeds A^2.
Hence T A^2 ≤ T J = m^2 = A^2 H^2, and H^2 divides (b h)^4, so T ≤ (b h)^4 and
q^a < 2 (b h)^4. On the branch m ≤ q^a, h < 2b gives q^a < 32 b^8. For q ≡ 2 mod 3 this gives
q^a < m when 32 b^8 ≤ q^a, and, with `SpecialHalfSquareExcess`, when b divides a + 1 (b is
odd, so 2b divides a + 1; for a ≤ 11 b is 1, 3 or 5, and for a ≥ 13, (a + 1)^8 ≤ 8 · 5^a).
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shr_sigma_eq {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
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

private lemma shr_special_lt_sigma {q a : ℕ} (hq : q.Prime) (ha : Odd a) :
    q ^ a < σ 1 (q ^ a) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by have := ha.pos; omega⟩
  rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ _ (j + 1),
    ← sigma_one_apply_prime_pow hq]
  have hj := sigma_pos 1 (q ^ j) (pow_ne_zero _ hq.ne_zero)
  omega

private lemma shr_prod_dvd_of_le_factorization {S : Finset ℕ} {e : ℕ → ℕ} {n : ℕ}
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

private lemma shr_prod_large_rows_dvd {N q a m u c : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hu : Squarefree u) (hmul : m = u * c) :
    (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p ≠ 2),
      p ^ N.factorization p) ∣ c ^ 4 := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have huc : u * c ≠ 0 := hmul ▸ hm
  have hu0 : u ≠ 0 := fun hz => huc (by rw [hz, zero_mul])
  have hc0 : c ≠ 0 := fun hz => huc (by rw [hz, mul_zero])
  apply shr_prod_dvd_of_le_factorization (pow_ne_zero _ hc0)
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

private lemma shr_geom_three (y : ℕ) :
    (∑ i ∈ Finset.range 3, y ^ i) = y ^ 2 + y + 1 := by
  rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
    Finset.sum_range_zero]
  ring

private lemma shr_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp, shr_geom_three]

private lemma shr_cancel_right {x y z : ℕ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y :=
  le_of_not_gt fun hgt => (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right hgt hz)

private lemma shr_succ_pow_le (a : ℕ) (ha : 13 ≤ a) : (a + 1) ^ 8 ≤ 8 * 5 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    apply shr_cancel_right (z := 14 ^ 8) (by norm_num)
    calc
      (k + 1 + 1) ^ 8 * 14 ^ 8 = (14 * (k + 1 + 1)) ^ 8 := by rw [mul_pow, mul_comm]
      _ ≤ (15 * (k + 1)) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      _ = 15 ^ 8 * (k + 1) ^ 8 := mul_pow _ _ _
      _ ≤ (5 * 14 ^ 8) * (k + 1) ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (5 * 14 ^ 8) * (8 * 5 ^ k) := Nat.mul_le_mul_left _ ih
      _ = (8 * 5 ^ (k + 1)) * 14 ^ 8 := by rw [pow_succ (5 : ℕ) k]; ac_rfl

/-- If no prime `p` of exponent `2` in `N` has `q ∣ p ^ 2 + p + 1`, then half the special
divisor sum is at most `(b * (m / (u * b))) ^ 4`.
No published source was checked; novelty not verified. -/
theorem half_sigma_le_pow_four_of_rows_coprime {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hrow : ∀ p, p.Prime → N.factorization p = 2 → ¬ q ∣ p ^ 2 + p + 1) :
    σ 1 (q ^ a) / 2 ≤ (b * (m / (u * b))) ^ 4 := by
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  let c := b * (m / (u * b))
  have hdiv := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hmul : m = u * c := by
    dsimp only [c]
    rw [← mul_assoc]
    exact (Nat.mul_div_cancel' hdiv).symm
  have hcpos : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hmul
    exact hm hmul
  have hindex : (b ^ 2 * u) * eulerIndex q a m = m ^ 2 := by
    have hprod := sigma_special_mul_eulerIndex h hq hN hqm
    rw [shr_sigma_eq h hq hN hqm hT, mul_assoc] at hprod
    exact Nat.eq_of_mul_eq_mul_left two_pos hprod
  let O := N.primeFactors.erase q
  let S2 := O.filter (fun p : ℕ => N.factorization p = 2)
  let S4 := O.filter (fun p : ℕ => N.factorization p ≠ 2)
  let x (p : ℕ) := p ^ N.factorization p
  let s (p : ℕ) := σ 1 (x p)
  let A := ∏ p ∈ S2, x p
  let R := ∏ p ∈ S4, x p
  let P := ∏ p ∈ S2, s p
  have hsub : S2 ⊆ O := fun _ hp => (Finset.mem_filter.mp hp).1
  have he (p : ℕ) (hp : p ∈ S2) : N.factorization p = 2 := (Finset.mem_filter.mp hp).2
  have hpO (p : ℕ) (hp : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hmass : m ^ 2 = ∏ p ∈ O, x p := sq_eq_ordinary_prod h hq hN hqm
  have hrows : σ 1 (m ^ 2) = ∏ p ∈ O, s p := by
    rw [hmass]
    exact sigma_prod_prime_powers O N.factorization hpO
  have hdvd : P ∣ q ^ a * eulerIndex q a m := by
    rw [← sigma_sq_eq_mul_eulerIndex h hq hN hqm, hrows, ← Finset.prod_sdiff hsub]
    exact dvd_mul_left _ _
  have hcop : Nat.Coprime q P := hq.coprime_iff_not_dvd.mpr fun hqd => by
    change q ∣ ∏ p ∈ S2, s p at hqd
    obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqd
    have hpp := hpO p (hsub hp)
    change q ∣ σ 1 (p ^ N.factorization p) at hd
    rw [he p hp, shr_sigma_sq hpp] at hd
    exact hrow p hpp (he p hp) hd
  have hJpos : 0 < eulerIndex q a m := by
    have := three_le_eulerIndex h hq hN hqm
    omega
  have hPJ : P ≤ eulerIndex q a m :=
    Nat.le_of_dvd hJpos ((hcop.pow_left a).symm.dvd_of_dvd_mul_left hdvd)
  have hAP : A ≤ P := by
    apply Finset.prod_le_prod
    intro p hp
    change p ^ N.factorization p ≤ σ 1 (p ^ N.factorization p)
    rw [he p hp, shr_sigma_sq (hpO p (hsub hp))]
    omega
  have hApos : 0 < A :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (hpO p (hsub hp)).ne_zero)
  have hsplit : A * R = m ^ 2 := by
    rw [hmass]
    dsimp only [A, R, S2, S4]
    apply Finset.prod_filter_mul_prod_filter_not
  have hTle : b ^ 2 * u ≤ R := by
    apply shr_cancel_right hApos
    calc
      (b ^ 2 * u) * A ≤ (b ^ 2 * u) * eulerIndex q a m :=
        Nat.mul_le_mul_left _ (hAP.trans hPJ)
      _ = m ^ 2 := hindex
      _ = R * A := hsplit.symm.trans (mul_comm _ _)
  rw [hT]
  exact hTle.trans (Nat.le_of_dvd (pow_pos hcpos _) (shr_prod_large_rows_dvd h hq hN hqm hu hmul))

/-- Under the same hypothesis, `q ^ a < 2 * (b * (m / (u * b))) ^ 4`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_rows_coprime {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hrow : ∀ p, p.Prime → N.factorization p = 2 → ¬ q ∣ p ^ 2 + p + 1) :
    q ^ a < 2 * (b * (m / (u * b))) ^ 4 := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  calc
    q ^ a < σ 1 (q ^ a) := shr_special_lt_sigma hq ha
    _ = 2 * (σ 1 (q ^ a) / 2) := by rw [hT, shr_sigma_eq h hq hN hqm hT]
    _ ≤ _ := Nat.mul_le_mul_left _ (half_sigma_le_pow_four_of_rows_coprime h hq hN hqm hT hu hrow)

/-- Under the same hypothesis, if `m ≤ q ^ a`, then `q ^ a < 32 * b ^ 8`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_rows_coprime_of_le_special_pow {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hrow : ∀ p, p.Prime → N.factorization p = 2 → ¬ q ∣ p ^ 2 + p + 1) (hle : m ≤ q ^ a) :
    q ^ a < 32 * b ^ 8 := by
  have hquot := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  calc
    q ^ a < 2 * (b * (m / (u * b))) ^ 4 :=
      special_pow_lt_of_rows_coprime h hq hN hqm hT hu hrow
    _ ≤ 2 * (b * (2 * b)) ^ 4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left b hquot.le) 4)
    _ = 32 * b ^ 8 := by ring

/-- A prime `q` with `q % 3 = 2` divides no number `y ^ 2 + y + 1`.
No published source was checked; novelty not verified. -/
theorem not_dvd_sq_add_add_one_of_mod_three_eq_two {q y : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) :
    ¬ q ∣ y ^ 2 + y + 1 := by
  intro hd
  have hgeom : q ∣ ∑ i ∈ Finset.range (3 ^ 1), y ^ i := by
    rw [pow_one, shr_geom_three]
    exact hd
  rcases prime_dvd_geom_sum_prime_pow (j := 1) Nat.prime_three hq hgeom with heq | hmod
  · omega
  · omega

/-- If `q % 3 = 2` and `32 * b ^ 8 ≤ q ^ a`, then `q ^ a < m`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_mod_three_eq_two_of_large {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hq3 : q % 3 = 2)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hlarge : 32 * b ^ 8 ≤ q ^ a) :
    q ^ a < m := by
  by_contra hlt
  have hle : m ≤ q ^ a := le_of_not_gt hlt
  have hrow (p : ℕ) (_ : p.Prime) (_ : N.factorization p = 2) : ¬ q ∣ p ^ 2 + p + 1 :=
    not_dvd_sq_add_add_one_of_mod_three_eq_two hq hq3
  exact (not_lt_of_ge hlarge)
    (special_pow_lt_of_rows_coprime_of_le_special_pow h hq hN hqm hT hu hrow hle)

/-- If `q % 3 = 2` and `b ∣ a + 1`, then `q ^ a < m`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_mod_three_eq_two_of_dvd_succ {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hq3 : q % 3 = 2)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hb : b ∣ a + 1) :
    q ^ a < m := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hq5 : 5 ≤ q := by omega
  have hdiv := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hmo : Odd m := h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)
  have hbo : Odd b := hmo.of_dvd_nat ((dvd_mul_left b u).trans hdiv)
  have ha2 := Nat.odd_iff.mp ha
  have h2b : 2 * b ∣ a + 1 :=
    (Nat.coprime_two_right.mpr hbo).symm.mul_dvd_of_dvd_of_dvd (by omega) hb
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
      _ ≤ 8 * 5 ^ a := shr_succ_pow_le a halarge
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq5 a)
    exact special_pow_lt_of_mod_three_eq_two_of_large h hq hN hqm hq3 hT hu (by omega)

end OddPerfect

#print axioms OddPerfect.half_sigma_le_pow_four_of_rows_coprime
#print axioms OddPerfect.special_pow_lt_of_rows_coprime
#print axioms OddPerfect.special_pow_lt_of_rows_coprime_of_le_special_pow
#print axioms OddPerfect.not_dvd_sq_add_add_one_of_mod_three_eq_two
#print axioms OddPerfect.special_pow_lt_of_mod_three_eq_two_of_large
#print axioms OddPerfect.special_pow_lt_of_mod_three_eq_two_of_dvd_succ
