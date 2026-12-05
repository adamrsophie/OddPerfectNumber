import OddPerfect.IndexCoreMass

/-!
# Index core: a penalty for ordinary primes outside the core

For an odd perfect number N = q^a m^2 with special prime q, let D be the index core,
C = σ(D), c the valuation of q in C, and let κ count the ordinary primes that do not divide
D (their index e + 1 is a power of q). Then D 3^((q - 1) κ) q^(2a) ≤ m^2 q^(2c): restoring
the removed power of q in an index never lowers the ratio p^(e/2) / q^w of a row, and a row
whose prime is outside the core has ratio at least 3^((q - 1)/2). Hence m ≤ q^a forces
D 3^((q - 1) κ) < q^(2c), and the same with κ replaced by n - ω(D) for any lower bound n on
the number of ordinary primes. The inequality q^a < m is not proved for a general special
prime. Statements about a hypothetical odd perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma csp_special_mod_four_eq_one {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  exact (special_mod_four h hq (hqa ▸ ha)).1

private lemma csp_two_mul_add_one_le_of_mod {q x : ℕ} (hq : q % 2 = 1) (hx : x % 2 = 1)
    (hx1 : 1 < x) (hm : x % q = 1) : 2 * q + 1 ≤ x := by
  have he := Nat.mod_add_div x q
  rw [hm] at he
  have hk : 2 ≤ x / q := by
    by_contra hlt
    have hsmall : x / q ≤ 1 := Nat.le_of_lt_succ (lt_of_not_ge hlt)
    rcases Nat.eq_zero_or_pos (x / q) with h0 | hpos
    · rw [h0, mul_zero] at he
      omega
    · have h1 : x / q = 1 := Nat.le_antisymm hsmall hpos
      rw [h1, mul_one] at he
      omega
  have := Nat.mul_le_mul_left q hk
  omega

private lemma csp_linear_le_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    (q - 1) * j ≤ q ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 1 ≤ q ^ j := pow_pos (by omega : 0 < q) _
    have he : q ^ (j + 1) = q ^ j + q ^ j * (q - 1) := by
      calc
        q ^ (j + 1) = q ^ j * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq, pow_succ]
        _ = _ := by ring
    have := Nat.mul_le_mul_right (q - 1) hpow
    rw [he, Nat.mul_succ]
    omega

private lemma csp_large_base {q : ℕ} (hq : 5 ≤ q) :
    3 ^ (q - 1) * q ^ 2 ≤ (2 * q + 1) ^ (q - 1) := by
  have hsq : 9 * q ≤ (2 * q + 1) ^ 2 := by
    nlinarith [Nat.mul_le_mul_left q (show 5 ≤ 4 * q by omega)]
  have hfour : 3 ^ 4 * q ^ 2 ≤ (2 * q + 1) ^ 4 := calc
    3 ^ 4 * q ^ 2 = (9 * q) ^ 2 := by ring
    _ ≤ ((2 * q + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hsq 2
    _ = (2 * q + 1) ^ 4 := (pow_mul (2 * q + 1) 2 2).symm
  have he : q - 1 = 4 + (q - 5) := by omega
  calc
    3 ^ (q - 1) * q ^ 2 = (3 ^ 4 * q ^ 2) * 3 ^ (q - 5) := by
      rw [he, pow_add]
      ac_rfl
    _ ≤ (2 * q + 1) ^ 4 * (2 * q + 1) ^ (q - 5) :=
      Nat.mul_le_mul hfour (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [he, pow_add]

private lemma csp_row_bound {q x j : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hxodd : x % 2 = 1) (hx : 1 < x) (P : Prop) [Decidable P] (hj : P → 1 ≤ j) :
    (if P then 3 ^ (q - 1) else 1) * (if x % q = 1 then q ^ (2 * j) else 1) ≤
      x ^ (q ^ j - 1) := by
  have hthree : 1 ≤ (3 : ℕ) := by decide
  have hpen : (if P then 3 ^ (q - 1) else 1) ≤ ((3 : ℕ) ^ (q - 1)) ^ j := by
    by_cases hp : P
    · rw [ite_eq_left hp]
      have hbase : 1 ≤ (3 : ℕ) ^ (q - 1) := pow_pos (by decide : 0 < (3 : ℕ)) _
      simpa only [pow_one] using (pow_le_pow_right₀ hbase (hj hp))
    · rw [ite_eq_right hp]
      exact pow_pos (pow_pos (by decide : 0 < (3 : ℕ)) _) _
  have hlin := csp_linear_le_pow_sub_one hq.one_lt.le j
  by_cases hmod : x % q = 1
  · rw [ite_eq_left hmod]
    have hq2 := hq.two_le
    have hqodd : q % 2 = 1 := by omega
    have hbig := csp_two_mul_add_one_le_of_mod hqodd hxodd hx hmod
    calc
      _ ≤ (3 ^ (q - 1)) ^ j * q ^ (2 * j) := Nat.mul_le_mul_right _ hpen
      _ = (3 ^ (q - 1) * q ^ 2) ^ j := by rw [mul_pow, pow_mul q 2 j]
      _ ≤ ((2 * q + 1) ^ (q - 1)) ^ j :=
        Nat.pow_le_pow_left (csp_large_base (q := q) (by omega)) _
      _ = (2 * q + 1) ^ ((q - 1) * j) := (pow_mul _ _ _).symm
      _ ≤ (2 * q + 1) ^ (q ^ j - 1) := pow_le_pow_right₀ (by omega) hlin
      _ ≤ _ := Nat.pow_le_pow_left hbig _
  · rw [ite_eq_right hmod, mul_one]
    calc
      _ ≤ ((3 : ℕ) ^ (q - 1)) ^ j := hpen
      _ = 3 ^ ((q - 1) * j) := (pow_mul _ _ _).symm
      _ ≤ 3 ^ (q ^ j - 1) := pow_le_pow_right₀ hthree hlin
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _

private lemma csp_index_length (q e : ℕ) :
    e + 1 = ordCompl[q] (e + 1) * q ^ (e + 1).factorization q := by
  rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]

private lemma csp_sq_split {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    m ^ 2 = indexCore N q *
      ∏ p ∈ N.primeFactors.erase q,
        (p ^ ordCompl[q] (N.factorization p + 1)) ^
          (q ^ (N.factorization p + 1).factorization q - 1) := by
  let s := N.primeFactors.erase q
  let t (p : ℕ) := ordCompl[q] (N.factorization p + 1)
  let j (p : ℕ) := (N.factorization p + 1).factorization q
  rw [sq_eq_ordinary_prod h hq hN hqm]
  unfold indexCore
  change (∏ p ∈ s, p ^ N.factorization p) =
    (∏ p ∈ s, p ^ (t p - 1)) * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hlen : N.factorization p + 1 = t p * q ^ j p :=
    csp_index_length q (N.factorization p)
  have ht : 0 < t p := Nat.ordCompl_pos q (Nat.succ_ne_zero _)
  have hsum : (t p - 1) + t p * (q ^ j p - 1) + 1 = t p * q ^ j p := by
    calc
      _ = t p * ((q ^ j p - 1) + 1) := by
        rw [mul_add, mul_one]
        omega
      _ = _ := by rw [Nat.sub_add_cancel (pow_pos hq.pos (j p))]
  have he : N.factorization p = (t p - 1) + t p * (q ^ j p - 1) := by omega
  conv_lhs => rw [he, pow_add, pow_mul]

/-- The square part times the squared special prime power in the core divisor sum bounds
the index core times the squared special power and a factor of `3 ^ (q - 1)` for each
ordinary prime outside the core.
No published source was checked; novelty not verified. -/
theorem indexCore_mul_three_pow_mul_special_pow_le {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    indexCore N q * 3 ^ ((q - 1) * ((N.primeFactors.erase q).filter
        (fun p : ℕ => ¬ p ∣ indexCore N q)).card) * q ^ (2 * a) ≤
      m ^ 2 * q ^ (2 * (σ 1 (indexCore N q)).factorization q) := by
  let s := N.primeFactors.erase q
  let t (p : ℕ) := ordCompl[q] (N.factorization p + 1)
  let j (p : ℕ) := (N.factorization p + 1).factorization q
  let k := (s.filter (fun p => ¬ p ∣ indexCore N q)).card
  let c := (σ 1 (indexCore N q)).factorization q
  let A := ∑ p ∈ activePrimes N q, j p
  have hq4 := csp_special_mod_four_eq_one h hq hN hqm
  have hprod :
      (∏ _p ∈ s.filter (fun p => ¬ p ∣ indexCore N q), (3 : ℕ) ^ (q - 1)) *
        (∏ p ∈ activePrimes N q, q ^ (2 * j p)) ≤
      ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := by
    rw [activePrimes, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun p hp => ?_
    change (if ¬ p ∣ indexCore N q then 3 ^ (q - 1) else 1) *
      (if p ^ t p % q = 1 then q ^ (2 * j p) else 1) ≤ (p ^ t p) ^ (q ^ j p - 1)
    have hpN := (Finset.mem_erase.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hpN
    have hpodd := Nat.odd_iff.mp (h.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpN))
    have hpowodd : p ^ t p % 2 = 1 := by simp [Nat.pow_mod, hpodd]
    have ht : 0 < t p := Nat.ordCompl_pos q (Nat.succ_ne_zero _)
    have hpowgt : 1 < p ^ t p := by
      simpa only [pow_zero] using (Nat.pow_lt_pow_iff_right hpp.one_lt).mpr ht
    refine csp_row_bound hq hq4 hpowodd hpowgt (¬ p ∣ indexCore N q) ?_
    intro hnp
    by_contra hj
    have hj0 : j p = 0 := by omega
    have hlen : N.factorization p + 1 = t p * q ^ j p :=
      csp_index_length q (N.factorization p)
    rw [hj0, pow_zero, mul_one] at hlen
    have he : N.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp ((Nat.support_factorization N).symm ▸ hpN)
    have hd : p ^ (t p - 1) ∣ indexCore N q := by
      unfold indexCore
      exact Finset.dvd_prod_of_mem (fun r => r ^ (t r - 1)) hp
    exact hnp ((dvd_pow_self p (by omega : t p - 1 ≠ 0)).trans hd)
  have hpen : (∏ _p ∈ s.filter (fun p => ¬ p ∣ indexCore N q), (3 : ℕ) ^ (q - 1)) =
      3 ^ ((q - 1) * k) := by
    rw [Finset.prod_const, ← pow_mul]
  have hactive : (∏ p ∈ activePrimes N q, q ^ (2 * j p)) = q ^ (2 * A) := by
    dsimp only [A]
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  rw [hpen, hactive] at hprod
  have ha : a = c + A := special_exponent_eq_add_sum h hq hN hqm
  have hsplit : m ^ 2 = indexCore N q * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) :=
    csp_sq_split h hq hN hqm
  calc
    indexCore N q * 3 ^ ((q - 1) * k) * q ^ (2 * a) =
        (indexCore N q * q ^ (2 * c)) * (3 ^ ((q - 1) * k) * q ^ (2 * A)) := by
      rw [ha, Nat.mul_add, pow_add]
      ac_rfl
    _ ≤ (indexCore N q * q ^ (2 * c)) * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) :=
      Nat.mul_le_mul_left _ hprod
    _ = m ^ 2 * q ^ (2 * c) := by rw [hsplit]; ac_rfl

/-- If the square part's root is at most the special prime power, the index core with the
penalty for every ordinary prime outside it is strictly below the squared special prime
power in the core divisor sum.
No published source was checked; novelty not verified. -/
theorem indexCore_mul_three_pow_lt_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    indexCore N q * 3 ^ ((q - 1) * ((N.primeFactors.erase q).filter
        (fun p : ℕ => ¬ p ∣ indexCore N q)).card) <
      q ^ (2 * (σ 1 (indexCore N q)).factorization q) := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hmlt : m < q ^ a := lt_of_le_of_ne hle fun he =>
    hqm (he.symm ▸ dvd_pow_self q ha.pos.ne')
  have hsq : m ^ 2 < q ^ (2 * a) := by
    rw [mul_comm 2 a, pow_mul]
    exact Nat.pow_lt_pow_left hmlt two_ne_zero
  let c := (σ 1 (indexCore N q)).factorization q
  let X := indexCore N q * 3 ^ ((q - 1) * ((N.primeFactors.erase q).filter
    (fun p : ℕ => ¬ p ∣ indexCore N q)).card)
  change X < q ^ (2 * c)
  have hlt : X * q ^ (2 * a) < q ^ (2 * c) * q ^ (2 * a) := calc
    _ ≤ m ^ 2 * q ^ (2 * c) := indexCore_mul_three_pow_mul_special_pow_le h hq hN hqm
    _ < q ^ (2 * a) * q ^ (2 * c) := mul_lt_mul_of_pos_right hsq (pow_pos hq.pos _)
    _ = _ := mul_comm _ _
  by_contra hnot
  exact (not_lt_of_ge (Nat.mul_le_mul_right _ (le_of_not_gt hnot))) hlt

/-- A lower bound on the number of ordinary primes gives the same strict upper bound
when the penalty count is that lower bound minus the number of core prime factors.
No published source was checked; novelty not verified. -/
theorem indexCore_mul_three_pow_sub_lt_of_le_special_pow {N q a m n : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a)
    (hn : n ≤ (N.primeFactors.erase q).card) :
    indexCore N q * 3 ^ ((q - 1) * (n - (indexCore N q).primeFactors.card)) <
      q ^ (2 * (σ 1 (indexCore N q)).factorization q) := by
  let s := N.primeFactors.erase q
  let D := indexCore N q
  have hsub : D.primeFactors ⊆ s := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    change p ∣ (∏ r ∈ s, r ^ (ordCompl[q] (N.factorization r + 1) - 1)) at hd
    obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hd
    have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
    have he := (Nat.prime_dvd_prime_iff_eq hpp hrp).mp (hpp.dvd_of_dvd_pow hpr)
    exact he ▸ hr
  have hfilter : s.filter (fun p => ¬ p ∣ D) = s \ D.primeFactors := by
    ext p
    rw [Finset.mem_filter, Finset.mem_sdiff]
    by_cases hp : p ∈ s
    · have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
      have hmem : p ∈ D.primeFactors ↔ p ∣ D := by
        constructor
        · exact Nat.dvd_of_mem_primeFactors
        · intro hd
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]
          have hv : 1 ≤ D.factorization p :=
            (hpp.pow_dvd_iff_le_factorization (indexCore_ne_zero N q)).mp
              (by simpa only [pow_one] using hd)
          omega
      rw [hmem]
    · simp only [hp, false_and]
  have hcard : n - D.primeFactors.card ≤ (s.filter (fun p => ¬ p ∣ D)).card := by
    have hinter : D.primeFactors ∩ s = D.primeFactors := by
      ext p
      rw [Finset.mem_inter]
      exact ⟨fun hp => hp.1, fun hp => ⟨hp, hsub hp⟩⟩
    rw [hfilter, Finset.card_sdiff, hinter]
    exact Nat.sub_le_sub_right hn _
  have hpow : 3 ^ ((q - 1) * (n - D.primeFactors.card)) ≤
      3 ^ ((q - 1) * (s.filter (fun p => ¬ p ∣ D)).card) :=
    pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 3) (Nat.mul_le_mul_left _ hcard)
  exact (Nat.mul_le_mul_left D hpow).trans_lt
    (indexCore_mul_three_pow_lt_of_le_special_pow h hq hN hqm hle)

end OddPerfect

#print axioms OddPerfect.indexCore_mul_three_pow_mul_special_pow_le
#print axioms OddPerfect.indexCore_mul_three_pow_lt_of_le_special_pow
#print axioms OddPerfect.indexCore_mul_three_pow_sub_lt_of_le_special_pow
