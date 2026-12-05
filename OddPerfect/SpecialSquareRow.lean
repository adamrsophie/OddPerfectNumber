import OddPerfect.SpecialShortRow

/-!
# Square rows when q minus 1 is three times a power of two

Setting: N = q^a m^2 odd perfect with special prime q and q - 1 = 2^k · 3 (q = 13, 97, 193,
769, ...). If m ≤ q^a, then some prime p with p^2 exactly dividing N lies below q^v, where
q^v is the exact power of q in p^2 + p + 1. For a prime q other than 3 the congruence
x^2 + x + 1 ≡ 0 modulo q^v has at most two solutions below q^v, and two solutions x, r are
equal or satisfy x + r + 1 = q^v. So at each level v at most two prime factors of N can be
such rows. The table of `SpecialThirteenRow` uses these facts at q = 13.

Statements about a hypothetical odd perfect number; no special prime is excluded and q^a < m
is not proved. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma ssq_linear_not_dvd {q r : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hr : q ∣ r ^ 2 + r + 1) : ¬ q ∣ 2 * r + 1 := by
  intro hd
  have hsum : q ∣ (2 * r + 1) ^ 2 + 3 := by
    rw [show (2 * r + 1) ^ 2 + 3 = (r ^ 2 + r + 1) * 4 by ring]
    exact dvd_mul_of_dvd_left hr 4
  have hsq : q ∣ (2 * r + 1) ^ 2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left hd _
  exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
    ((Nat.dvd_add_right hsq).mp hsum))

private lemma ssq_root_ordered {q v x r : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hv : v ≠ 0) (hrx : r ≤ x) (hr : q ^ v ∣ r ^ 2 + r + 1)
    (hx : q ^ v ∣ x ^ 2 + x + 1) (hxv : x < q ^ v) :
    x = r ∨ x + r + 1 = q ^ v := by
  let d := x - r
  have hdx : r + d = x := by dsimp [d]; omega
  have hdiv : q ^ v ∣ (r ^ 2 + r + 1) + d * (x + r + 1) := by
    have he : (r ^ 2 + r + 1) + d * (x + r + 1) = x ^ 2 + x + 1 := by
      rw [← hdx]
      ring
    rwa [he]
  have hmul := (Nat.dvd_add_right hr).mp hdiv
  by_cases hd : q ∣ d
  · have hs : ¬ q ∣ x + r + 1 := by
      intro hs
      have hds : q ∣ d + (2 * r + 1) := by
        rwa [show d + (2 * r + 1) = x + r + 1 by omega]
      exact ssq_linear_not_dvd hq hq3 ((dvd_pow_self q hv).trans hr)
        ((Nat.dvd_add_right hd).mp hds)
    have hc := ((hq.coprime_iff_not_dvd).mpr hs).pow_left v
    have hdd := hc.dvd_of_dvd_mul_left (by rwa [mul_comm] : q ^ v ∣ (x + r + 1) * d)
    left
    by_contra hne
    have hdpos : 0 < d := by omega
    have hle := Nat.le_of_dvd hdpos hdd
    omega
  · have hc := ((hq.coprime_iff_not_dvd).mpr hd).pow_left v
    obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left hmul
    have hk0 : k ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hk
      omega
    have hk2 : ¬ 2 ≤ k := by
      intro hkge
      have hle := Nat.mul_le_mul_left (q ^ v) hkge
      rw [Nat.mul_two, ← hk] at hle
      omega
    have hk1 : k = 1 := by omega
    right
    simpa only [hk1, mul_one] using hk

/-- Two roots below a power of a prime other than three are equal or sum to one less than
that power.
No published source was checked; novelty not verified. -/
theorem eq_or_add_add_one_eq_of_prime_pow_dvd {q v x r : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hr : q ^ v ∣ r ^ 2 + r + 1) (hx : q ^ v ∣ x ^ 2 + x + 1) (hrv : r < q ^ v)
    (hxv : x < q ^ v) : x = r ∨ x + r + 1 = q ^ v := by
  by_cases hv : v = 0
  · rw [hv, pow_zero] at hrv hxv
    exact Or.inl (by omega)
  · by_cases hrx : r ≤ x
    · exact ssq_root_ordered hq hq3 hv hrx hr hx hxv
    · rcases ssq_root_ordered hq hq3 hv (by omega : x ≤ r) hx hr hrv with he | he
      · exact Or.inl he.symm
      · exact Or.inr (by omega)

/-- A finite set of numbers below a fixed power of a prime other than three has at most
two elements if their quadratic row sums have that exact valuation at the prime.
No published source was checked; novelty not verified. -/
theorem card_le_two_of_factorization_eq_of_lt_pow {q v : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (s : Finset ℕ)
    (hs : ∀ p ∈ s, (p ^ 2 + p + 1).factorization q = v ∧ p < q ^ v) : s.card ≤ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp
  have hdiv (p : ℕ) (hp : p ∈ s) : q ^ v ∣ p ^ 2 + p + 1 :=
    (hq.pow_dvd_iff_le_factorization (by omega : p ^ 2 + p + 1 ≠ 0)).mpr (hs p hp).1.ge
  let c := q ^ v - 1 - r
  have hsub : s ⊆ ({r, c} : Finset ℕ) := by
    intro x hx
    rcases eq_or_add_add_one_eq_of_prime_pow_dvd hq hq3
      (hdiv r hr) (hdiv x hx) (hs r hr).2 (hs x hx).2 with he | he
    · exact Finset.mem_insert.mpr (Or.inl he)
    · have hxc : x = c := by dsimp [c]; omega
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hxc)
  refine (Finset.card_le_card hsub).trans ?_
  simpa only [Finset.card_singleton] using Finset.card_insert_le r ({c} : Finset ℕ)

private lemma ssq_ordinary {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p ∈ N.primeFactors) (hpq : p ≠ q) :
    p.Prime ∧ Even (N.factorization p) ∧ 0 < N.factorization p := by
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  refine ⟨Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩
  · rw [hfac p hpq, Nat.factorization_pow]
    exact ⟨m.factorization p, by simp [two_mul]⟩
  · rw [← Nat.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

private lemma ssq_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  calc
    (∑ i ∈ Finset.range (2 + 1), p ^ i) = 1 + p + p ^ 2 := by
      norm_num [Finset.sum_range_succ]
    _ = p ^ 2 + p + 1 := by ac_rfl

/-- If the special prime minus one is three times a power of two and the square root of
the ordinary part is at most the special prime power, some ordinary prime has exact
exponent two and lies below the exact power of the special prime dividing its divisor sum.
No published source was checked; novelty not verified. -/
theorem exists_square_row_lt_special_pow_of_le_special_pow {N q a m k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k * 3)
    (hle : m ≤ q ^ a) :
    ∃ p ∈ N.primeFactors, p ≠ q ∧ N.factorization p = 2 ∧
      p < q ^ (p ^ 2 + p + 1).factorization q := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨p, hpN, hpq, ho, hlt⟩ :=
    exists_row_index_eq_orderOf_of_le_special_pow h hq hN hqm hle
  obtain ⟨hpp, hev, hpos⟩ := ssq_ordinary h hq hN hqm hpN hpq
  have hp0 : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hpp).mp hd).symm
  have hidx : N.factorization p + 1 ∣ q - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one hp0
  rw [hk] at hidx
  have hc : Nat.Coprime (2 ^ k) (N.factorization p + 1) :=
    (Nat.coprime_two_left.mpr hev.add_one).pow_left k
  have hdiv := hc.symm.dvd_of_dvd_mul_left hidx
  have hle3 := Nat.le_of_dvd (by decide : 0 < 3) hdiv
  have he : N.factorization p = 2 := by obtain ⟨j, hj⟩ := hev; omega
  rw [he, ssq_sigma_sq hpp, pow_mul'] at hlt
  exact ⟨p, hpN, hpq, he, (Nat.pow_lt_pow_iff_left two_ne_zero).mp hlt⟩

/-- For a prime other than three, at most two prime factors of a natural number have
exact exponent two, the given row valuation, and lie below that power of the prime.
No published source was checked; novelty not verified. -/
theorem card_square_rows_lt_special_pow_le_two {N q v : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) :
    ((N.primeFactors.filter (fun p => N.factorization p = 2 ∧
      (p ^ 2 + p + 1).factorization q = v ∧ p < q ^ v)).card) ≤ 2 := by
  apply card_le_two_of_factorization_eq_of_lt_pow hq hq3
  intro p hp
  exact (Finset.mem_filter.mp hp).2.2

end OddPerfect

#print axioms OddPerfect.eq_or_add_add_one_eq_of_prime_pow_dvd
#print axioms OddPerfect.card_le_two_of_factorization_eq_of_lt_pow
#print axioms OddPerfect.exists_square_row_lt_special_pow_of_le_special_pow
#print axioms OddPerfect.card_square_rows_lt_special_pow_le_two
