import OddPerfect.IndexCoreMass

/-!
# The peel of a number at a prime, and several primes at once

Setting: X a number, q a prime, Y the peel of X at q: every exponent e of X is
replaced by t − 1, where e + 1 = t q^w with t prime to q. The valuation of σ at any prime r
other than q with q not dividing r − 1 is the same for Y and X. For odd X and odd q,
Y (2q + 1)^((q − 1) d) ≤ X, where d is the drop of the valuation of σ at q from X to Y.
Peeling at several primes in an order in which no earlier prime divides a later prime minus
one (for example a decreasing order) gives X_k ∏ (2 q_i + 1)^((q_i − 1) d_i) ≤ X, where d_i
is the valuation of σ(X) at q_i minus that of σ(X_i); for an odd perfect N the first term
is the exponent of q_i in N. Equality holds at X = 7^2 11^4 with the primes 5, 3. The order
condition is needed: X = 9 with the primes 3, 13 fails. The drops d_i are not bounded
below, so nothing is excluded. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- The peel of `X` at `q`: every exponent `e` of `X` is replaced by `t − 1`, where `t` is
the part of `e + 1` prime to `q`. -/
def peel (q X : ℕ) : ℕ :=
  ∏ p ∈ X.primeFactors, p ^ (ordCompl[q] (X.factorization p + 1) - 1)

private lemma pb_geom_sum_pos (y : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < ∑ i ∈ Finset.range n, y ^ i := by
  cases n with
  | zero => omega
  | succ n => rw [Finset.sum_range_succ', pow_zero]; omega

private lemma pb_factorization_prod_apply (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).factorization q = ∑ p ∈ s, (f p).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ r ∈ s, f r ≠ 0 := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul (hf p (Finset.mem_insert_self p s)) (Finset.prod_ne_zero_iff.mpr hs),
      Finsupp.add_apply, ih hs]

private lemma pb_prod_self {X : ℕ} (hX : X ≠ 0) :
    X = ∏ p ∈ X.primeFactors, p ^ X.factorization p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hX]
  rw [Finsupp.prod, Nat.support_factorization]

private lemma pb_tail_ne_zero {q : ℕ} (hq : q.Prime) (p e : ℕ) :
    indexCoreTail q p e ≠ 0 :=
  (pb_geom_sum_pos (p ^ ordCompl[q] (e + 1)) (pow_pos hq.pos ((e + 1).factorization q))).ne'

private lemma pb_peel_ne_zero (q X : ℕ) : peel q X ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma pb_sigma_split {q X : ℕ} (hX : X ≠ 0) :
    σ 1 X = σ 1 (peel q X) * ∏ p ∈ X.primeFactors, indexCoreTail q p (X.factorization p) := by
  conv_lhs => rw [pb_prod_self hX]
  rw [sigma_prod_prime_powers X.primeFactors (X.factorization ·)
      (fun _ hp => Nat.prime_of_mem_primeFactors hp), peel,
    sigma_prod_prime_powers X.primeFactors
      (fun p => ordCompl[q] (X.factorization p + 1) - 1)
      (fun _ hp => Nat.prime_of_mem_primeFactors hp), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ hp =>
    sigma_prime_pow_eq_mul_indexCoreTail (Nat.prime_of_mem_primeFactors hp)

/-- The peel of a nonzero number divides it.
No published source was checked; novelty not verified. -/
theorem peel_dvd (q X : ℕ) (hX : X ≠ 0) : peel q X ∣ X := by
  conv_rhs => rw [pb_prod_self hX]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p ?_
  have ht := Nat.le_of_dvd (Nat.succ_pos (X.factorization p))
    (Nat.ordCompl_dvd (X.factorization p + 1) q)
  omega

/-- Peeling at `q` keeps the valuation of the divisor sum at every prime `r ≠ q` such that
`q` does not divide `r − 1`.
No published source was checked; novelty not verified. -/
theorem factorization_sigma_peel {X q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hrq : r ≠ q)
    (hqr : ¬ q ∣ r - 1) :
    (σ 1 (peel q X)).factorization r = (σ 1 X).factorization r := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [peel]
  have htail : ∀ p ∈ X.primeFactors, indexCoreTail q p (X.factorization p) ≠ 0 :=
    fun p _ => pb_tail_ne_zero hq p _
  have hC := (sigma_pos 1 _ (pb_peel_ne_zero q X)).ne'
  rw [pb_sigma_split (q := q) hX.ne', Nat.factorization_mul hC (Finset.prod_ne_zero_iff.mpr htail),
    Finsupp.add_apply, pb_factorization_prod_apply _ _ _ htail, Finset.sum_eq_zero, add_zero]
  intro p _
  refine Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
  rcases prime_dvd_geom_sum_prime_pow hq hr (show
      r ∣ ∑ i ∈ Finset.range (q ^ (X.factorization p + 1).factorization q),
        (p ^ (ordCompl[q] (X.factorization p + 1))) ^ i from hd) with he | hm
  · exact hrq he
  · have he := Nat.mod_add_div r q
    rw [hm] at he
    exact hqr ⟨r / q, by omega⟩

private lemma pb_two_mul_add_one_le_of_mod {q x : ℕ} (hq : q % 2 = 1) (hx : x % 2 = 1)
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

private lemma pb_linear_le_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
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

private lemma pb_peel_odd {q X : ℕ} (hX : Odd X) : Odd (peel q X) :=
  hX.of_dvd_nat (peel_dvd q X hX.pos.ne')

/-- For odd `X` and an odd prime `q`, the peel times `2q + 1` raised to `q − 1` times the drop
of the valuation of the divisor sum at `q` is at most `X`.
No published source was checked; novelty not verified. -/
theorem peel_mul_pow_le {X q : ℕ} (hX : Odd X) (hq : q.Prime) (hq2 : q ≠ 2) :
    peel q X * (2 * q + 1) ^ ((q - 1) *
      ((σ 1 X).factorization q - (σ 1 (peel q X)).factorization q)) ≤ X := by
  have hX0 : X ≠ 0 := hX.pos.ne'
  let s := X.primeFactors
  let t (p : ℕ) := ordCompl[q] (X.factorization p + 1)
  let j (p : ℕ) := (X.factorization p + 1).factorization q
  let b (p : ℕ) := if p ^ t p % q = 1 then j p else 0
  have ht (p : ℕ) : 0 < t p := Nat.ordCompl_pos q (Nat.succ_ne_zero _)
  have hsplit : X = peel q X * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := by
    conv_lhs => rw [pb_prod_self hX0]
    unfold peel
    change (∏ p ∈ s, p ^ X.factorization p) =
      (∏ p ∈ s, p ^ (t p - 1)) * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hlen : X.factorization p + 1 = t p * q ^ j p := by
      change X.factorization p + 1 =
        ordCompl[q] (X.factorization p + 1) * q ^ (X.factorization p + 1).factorization q
      rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
    have hsum : (t p - 1) + t p * (q ^ j p - 1) + 1 = t p * q ^ j p := by
      calc
        _ = t p * ((q ^ j p - 1) + 1) := by
          rw [mul_add, mul_one]
          have := ht p
          omega
        _ = _ := by rw [Nat.sub_add_cancel (pow_pos hq.pos (j p))]
    have he : X.factorization p = (t p - 1) + t p * (q ^ j p - 1) := by omega
    conv_lhs => rw [he, pow_add, pow_mul]
  have htail : ∀ p ∈ s, indexCoreTail q p (X.factorization p) ≠ 0 :=
    fun p _ => pb_tail_ne_zero hq p _
  have hC := (sigma_pos 1 _ (pb_peel_ne_zero q X)).ne'
  have hval : (σ 1 X).factorization q = (σ 1 (peel q X)).factorization q + ∑ p ∈ s, b p := by
    rw [pb_sigma_split (q := q) hX0, Nat.factorization_mul hC (Finset.prod_ne_zero_iff.mpr htail),
      Finsupp.add_apply, pb_factorization_prod_apply _ _ _ htail]
    congr 1
    exact Finset.sum_congr rfl fun p _ =>
      factorization_geom_sum_prime_pow hq hq2 (p ^ t p) (j p)
  have hsub : (σ 1 X).factorization q - (σ 1 (peel q X)).factorization q = ∑ p ∈ s, b p := by
    omega
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hprod : (∏ p ∈ s, (2 * q + 1) ^ ((q - 1) * b p)) ≤
      ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := by
    refine Finset.prod_le_prod fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases hpmod : p ^ t p % q = 1
    · change (2 * q + 1) ^ ((q - 1) * (if p ^ t p % q = 1 then j p else 0)) ≤ _
      rw [ite_eq_left hpmod]
      have hpodd := Nat.odd_iff.mp (hX.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
      have hpowodd : p ^ t p % 2 = 1 := by simp [Nat.pow_mod, hpodd]
      have hpowgt : 1 < p ^ t p := by
        simpa only [pow_zero] using (Nat.pow_lt_pow_iff_right hpp.one_lt).mpr (ht p)
      have hbase := pb_two_mul_add_one_le_of_mod hqodd hpowodd hpowgt hpmod
      calc
        _ ≤ (2 * q + 1) ^ (q ^ j p - 1) :=
          pow_le_pow_right₀ (by omega) (pb_linear_le_pow_sub_one hq.one_lt.le (j p))
        _ ≤ _ := Nat.pow_le_pow_left hbase _
    · change (2 * q + 1) ^ ((q - 1) * (if p ^ t p % q = 1 then j p else 0)) ≤ _
      rw [ite_eq_right hpmod, mul_zero, pow_zero]
      exact pow_pos (pow_pos hpp.pos _) _
  calc
    _ = peel q X * ∏ p ∈ s, (2 * q + 1) ^ ((q - 1) * b p) := by
      rw [hsub, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
    _ ≤ peel q X * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := Nat.mul_le_mul_left _ hprod
    _ = X := hsplit.symm

/-- Peeling successively at odd primes `q 0, q 1, ...`, where no earlier prime equals or
divides a later prime minus one, the last peel times the product of the factors
`2 q_i + 1` raised to `q_i − 1` times the drop of the valuation at `q_i` is at most `X 0`.
No published source was checked; novelty not verified. -/
theorem peel_chain_mul_prod_le {k : ℕ} (q X : ℕ → ℕ) (hX : Odd (X 0))
    (hq : ∀ i < k, (q i).Prime ∧ q i ≠ 2)
    (hcompat : ∀ i j, i < j → j < k → q i ≠ q j ∧ ¬ q i ∣ q j - 1)
    (hstep : ∀ i < k, X (i + 1) = peel (q i) (X i)) :
    X k * ∏ i ∈ Finset.range k, (2 * q i + 1) ^ ((q i - 1) *
      ((σ 1 (X 0)).factorization (q i) - (σ 1 (X (i + 1))).factorization (q i))) ≤ X 0 := by
  have hodd : ∀ i ≤ k, Odd (X i) := by
    intro i
    induction i with
    | zero => exact fun _ => hX
    | succ i ih =>
      intro hi
      rw [hstep i (by omega)]
      exact pb_peel_odd (ih (by omega))
  have hA : ∀ j < k, ∀ i ≤ j,
      (σ 1 (X i)).factorization (q j) = (σ 1 (X 0)).factorization (q j) := by
    intro j hj i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      have hc := hcompat i j (by omega) hj
      rw [hstep i (by omega),
        factorization_sigma_peel (hq i (by omega)).1 (hq j hj).1 hc.1.symm hc.2]
      exact ih (by omega)
  have key : ∀ n ≤ k, X n * ∏ i ∈ Finset.range n, (2 * q i + 1) ^ ((q i - 1) *
      ((σ 1 (X 0)).factorization (q i) - (σ 1 (X (i + 1))).factorization (q i))) ≤ X 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hs := peel_mul_pow_le (hodd n (by omega)) (hq n (by omega)).1 (hq n (by omega)).2
      rw [← hstep n (by omega), hA n (by omega) n le_rfl] at hs
      rw [Finset.prod_range_succ]
      refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul_right _ hs).trans (ih (by omega)))
      ring
  exact key k le_rfl

/-- For an odd perfect `N`, peeling successively at odd primes in decreasing order, the last
peel times the product of the factors `2 q_i + 1` raised to `q_i − 1` times the exponent of
`q_i` in `N` minus the valuation of `σ(X (i + 1))` at `q_i` is at most `N`.
No published source was checked; novelty not verified. -/
theorem peel_chain_mul_prod_le_of_oddPerfect {N k : ℕ} (h : OddPerfect N) (q X : ℕ → ℕ)
    (hX0 : X 0 = N) (hq : ∀ i < k, (q i).Prime ∧ q i ≠ 2)
    (hdec : ∀ i j, i < j → j < k → q j < q i)
    (hstep : ∀ i < k, X (i + 1) = peel (q i) (X i)) :
    X k * ∏ i ∈ Finset.range k, (2 * q i + 1) ^ ((q i - 1) *
      (N.factorization (q i) - (σ 1 (X (i + 1))).factorization (q i))) ≤ N := by
  have hcompat : ∀ i j, i < j → j < k → q i ≠ q j ∧ ¬ q i ∣ q j - 1 := by
    intro i j hij hjk
    have hlt := hdec i j hij hjk
    have h2 := (hq j hjk).1.two_le
    refine ⟨by omega, fun hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hc := peel_chain_mul_prod_le q X (by rw [hX0]; exact h.odd) hq hcompat hstep
  rw [hX0, h.sigma_eq] at hc
  refine Eq.trans_le ?_ hc
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hqi := hq i (Finset.mem_range.mp hi)
  have h2 : ¬ q i ∣ 2 := fun hd => hqi.2 ((Nat.prime_dvd_prime_iff_eq hqi.1 Nat.prime_two).mp hd)
  rw [Nat.factorization_mul two_ne_zero h.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2, zero_add]

end OddPerfect

#print axioms OddPerfect.peel_dvd
#print axioms OddPerfect.factorization_sigma_peel
#print axioms OddPerfect.peel_mul_pow_le
#print axioms OddPerfect.peel_chain_mul_prod_le
#print axioms OddPerfect.peel_chain_mul_prod_le_of_oddPerfect
