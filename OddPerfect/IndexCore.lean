import OddPerfect.PrimePowerIndexBound
import OddPerfect.EqualExponentSupport
import OddPerfect.EulerPart

/-!
# The index core.

Setting: N = q^a m^2 odd perfect with special prime q. For an ordinary prime p write
e_p + 1 = t_p q^j with t_p prime to q. The index core is D = ∏ p^(t_p − 1) over the
ordinary primes. Results: D divides m^2 and is congruent to m^2 modulo q; the part of σ(D)
prime to q is congruent to 2D modulo q; q < D; the Euler index and σ(D) have the same
valuation at every prime other than q that is not 1 modulo q. No common index is assumed.
If q divides no e_p + 1 then D = m^2. Statements about a hypothetical odd perfect number;
nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- The index core of `N` at `q`: the product over the primes `p ≠ q` of `N` of
`p` raised to the exponent `t − 1`, where `t` is the part of
`N.factorization p + 1` prime to `q`. -/
def indexCore (N q : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors.erase q, p ^ (ordCompl[q] (N.factorization p + 1) - 1)

private lemma geom_sum_add_index (x n t : ℕ) :
    ∑ k ∈ Finset.range (n + t), x ^ k =
      (∑ k ∈ Finset.range n, x ^ k) + x ^ n * ∑ k ∈ Finset.range t, x ^ k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, Finset.sum_range_succ _ (n + t), Finset.sum_range_succ _ t,
      ih, pow_add, mul_add, add_assoc]

/-- A geometric sum of composite length splits into a product of two geometric sums.
No published source was checked; novelty not verified. -/
theorem geom_sum_mul_index (x t s : ℕ) :
    ∑ k ∈ Finset.range (t * s), x ^ k =
      (∑ k ∈ Finset.range t, x ^ k) * ∑ i ∈ Finset.range s, (x ^ t) ^ i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, geom_sum_add_index, Finset.sum_range_succ _ s, mul_add, ← ih,
      ← pow_mul, mul_comm (x ^ (t * s))]

private lemma geom_sum_shift {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ i) * x + 1 =
      x ^ n + ∑ i ∈ Finset.range n, x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ x n]
    calc
      _ = ((∑ i ∈ Finset.range n, x ^ i) * x + 1) + x ^ n * x := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl

/-- A prime divisor of a geometric sum of length `q ^ j` is `q` or is 1 modulo `q`.
No published source was checked; novelty not verified. -/
theorem prime_dvd_geom_sum_prime_pow {q r y j : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hd : r ∣ ∑ i ∈ Finset.range (q ^ j), y ^ i) : r = q ∨ r % q = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hs : (∑ i ∈ Finset.range (q ^ j), (y : ZMod r) ^ i) = 0 := by
    have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simpa only [Nat.cast_sum, Nat.cast_pow] using hc
  by_cases hy : (y : ZMod r) = 1
  · have hc : ((q ^ j : ℕ) : ZMod r) = 0 := by
      simpa only [hy, one_pow, Finset.sum_const, Finset.card_range, nsmul_one] using hs
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hq).mp
      (hr.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).mp hc)))
  · have hpow : (y : ZMod r) ^ (q ^ j) = 1 := by
      simpa only [hs, zero_mul, zero_add, add_zero] using
        (geom_sum_shift (y : ZMod r) (q ^ j)).symm
    have hy0 : (y : ZMod r) ≠ 0 := by
      intro hy0
      rw [hy0, zero_pow (pow_ne_zero _ hq.ne_zero)] at hpow
      exact zero_ne_one hpow
    have hd' := orderOf_dvd_of_pow_eq_one hpow
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hq).mp hd'
    have hk0 : k ≠ 0 := by
      intro hk0
      exact hy (orderOf_eq_one_iff.mp (by simpa only [hk0, pow_zero] using hk))
    have ho := ZMod.orderOf_dvd_card_sub_one hy0
    rw [hk] at ho
    have hqr : q ∣ r - 1 := (dvd_pow_self q hk0).trans ho
    right
    have hc := (Nat.modEq_iff_dvd' hr.one_lt.le).mpr hqr
    rw [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] at hc
    exact hc.symm

private lemma geom_sum_pos (y : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < ∑ i ∈ Finset.range n, y ^ i := by
  cases n with
  | zero => omega
  | succ n => rw [Finset.sum_range_succ', pow_zero]; omega

private lemma mod_one_of_prime_divisors {q n : ℕ} (hq : 1 < q) (hn : n ≠ 0)
    (hdiv : ∀ r, r.Prime → r ∣ n → r % q = 1) : n % q = 1 := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one => exact Nat.mod_eq_of_lt hq
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.mul_mod, hdiv p hp (dvd_mul_right p a),
      ih ha (fun r hr hd => hdiv r hr (hd.mul_left p)), Nat.one_mul, Nat.mod_eq_of_lt hq]

private lemma ordCompl_mod_one_of_prime_divisors {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hdiv : ∀ r, r.Prime → r ∣ n → r = q ∨ r % q = 1) : ordCompl[q] n % q = 1 := by
  refine mod_one_of_prime_divisors hq.one_lt (Nat.ordCompl_pos q hn).ne' fun r hr hd => ?_
  rcases hdiv r hr (hd.trans (Nat.ordCompl_dvd n q)) with rfl | hmod
  · exact (Nat.not_dvd_ordCompl hq hn hd).elim
  · exact hmod

/-- Removing all factors of `q` from the geometric sum leaves a number congruent to 1.
No published source was checked; novelty not verified. -/
theorem ordCompl_geom_sum_prime_pow_mod {q : ℕ} (hq : q.Prime) (y j : ℕ) :
    ordCompl[q] (∑ i ∈ Finset.range (q ^ j), y ^ i) % q = 1 :=
  ordCompl_mod_one_of_prime_divisors hq (geom_sum_pos y (pow_pos hq.pos j)).ne'
    fun _ hr hd => prime_dvd_geom_sum_prime_pow hq hr hd

private lemma ordCompl_eq_self_of_not_dvd {q n : ℕ} (h : ¬ q ∣ n) : ordCompl[q] n = n := by
  rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero, Nat.div_one]

private lemma succ_eq_ordCompl_mul_pow (q e : ℕ) :
    e + 1 = ordCompl[q] (e + 1) * q ^ (e + 1).factorization q := by
  rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]

private lemma prime_of_mem_ordinary {N q p : ℕ} (hp : p ∈ N.primeFactors.erase q) :
    p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2

/-- The index core is not zero.
No published source was checked; novelty not verified. -/
theorem indexCore_ne_zero (N q : ℕ) : indexCore N q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (prime_of_mem_ordinary hp).ne_zero

/-- The square part of the Euler form is the product of the ordinary prime powers of `N`.
No published source was checked; novelty not verified. -/
theorem sq_eq_ordinary_prod {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    m ^ 2 = ∏ p ∈ N.primeFactors.erase q, p ^ N.factorization p := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hS : (m ^ 2).primeFactors = N.primeFactors.erase q := by
    ext p
    simp only [Finset.mem_erase, ← Nat.support_factorization, Finsupp.mem_support_iff]
    by_cases hp : p = q
    · subst p
      have hq0 := Nat.factorization_eq_zero_of_not_dvd
        (fun hd : q ∣ m ^ 2 => hqm (hq.dvd_of_dvd_pow hd))
      rw [hq0]
      simp
    · simp [hp, hfac p hp]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (pow_ne_zero 2 hm)]
  rw [Finsupp.prod, Nat.support_factorization, hS]
  exact Finset.prod_congr rfl fun p hp => by rw [hfac p (Finset.mem_erase.mp hp).1]

/-- The sum of divisors of a product of powers of distinct primes is the product of the sums of
divisors of the powers.
No published source was checked; novelty not verified. -/
theorem sigma_prod_prime_powers (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    σ 1 (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, σ 1 (p ^ e p) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, isMultiplicative_sigma.map_one]
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r ^ e r) := hpp.coprime_iff_not_dvd.mpr fun hd => by
      obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq hpp (hs' r hr)).mp (hpp.dvd_of_dvd_pow hpr)
      exact hp (he ▸ hr)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (e p)), ih hs']

/-- The sum of divisors of the index core, row by row.
No published source was checked; novelty not verified. -/
theorem sigma_indexCore_rows (N q : ℕ) :
    σ 1 (indexCore N q) =
      ∏ p ∈ N.primeFactors.erase q, σ 1 (p ^ (ordCompl[q] (N.factorization p + 1) - 1)) :=
  sigma_prod_prime_powers _ _ fun _ hp => prime_of_mem_ordinary hp

/-- The tail of a row: the geometric sum of length `q ^ j` in `p ^ t`, where
`e + 1 = t * q ^ j` with `t` prime to `q`. -/
def indexCoreTail (q p e : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (q ^ (e + 1).factorization q), (p ^ (ordCompl[q] (e + 1))) ^ i

/-- A row splits into the row of the index core and its tail.
No published source was checked; novelty not verified. -/
theorem sigma_prime_pow_eq_mul_indexCoreTail {q p e : ℕ} (hp : p.Prime) :
    σ 1 (p ^ e) = σ 1 (p ^ (ordCompl[q] (e + 1) - 1)) * indexCoreTail q p e := by
  have ht := Nat.ordCompl_pos q (Nat.succ_ne_zero e)
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Nat.sub_add_cancel ht]
  exact (congrArg (fun n => ∑ k ∈ Finset.range n, p ^ k) (succ_eq_ordCompl_mul_pow q e)).trans
    (geom_sum_mul_index p _ _)

private lemma sigma_sq_split {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    ∃ W : ℕ, W ≠ 0 ∧ σ 1 (m ^ 2) = σ 1 (indexCore N q) * W ∧
      ∀ r, r.Prime → r ∣ W → r = q ∨ r % q = 1 := by
  refine ⟨∏ p ∈ N.primeFactors.erase q, indexCoreTail q p (N.factorization p), ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun p _ =>
      (geom_sum_pos (p ^ (ordCompl[q] (N.factorization p + 1))) (pow_pos hq.pos _)).ne'
  · rw [sq_eq_ordinary_prod h hq hN hqm,
      sigma_prod_prime_powers (N.primeFactors.erase q) (N.factorization ·)
        (fun _ hp => prime_of_mem_ordinary hp),
      sigma_indexCore_rows, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ hp =>
      sigma_prime_pow_eq_mul_indexCoreTail (prime_of_mem_ordinary hp)
  · intro r hr hd
    obtain ⟨p, _, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hd
    exact prime_dvd_geom_sum_prime_pow hq hr (show
      r ∣ ∑ i ∈ Finset.range (q ^ (N.factorization p + 1).factorization q),
        (p ^ (ordCompl[q] (N.factorization p + 1))) ^ i from hrp)

/-- The index core divides the square part of the Euler decomposition.
No published source was checked; novelty not verified. -/
theorem indexCore_dvd_sq {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : indexCore N q ∣ m ^ 2 := by
  rw [indexCore, sq_eq_ordinary_prod h hq hN hqm]
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  have ht := Nat.le_of_dvd (Nat.succ_pos (N.factorization p))
    (Nat.ordCompl_dvd (N.factorization p + 1) q)
  exact pow_dvd_pow p (Nat.sub_le_sub_right ht 1)

private lemma zmod_pow_prime_pow {q : ℕ} [Fact q.Prime] (x : ZMod q) (j : ℕ) :
    x ^ (q ^ j) = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

/-- The square part and the index core are congruent modulo the special prime.
No published source was checked; novelty not verified. -/
theorem sq_modEq_indexCore {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : m ^ 2 ≡ indexCore N q [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [indexCore, sq_eq_ordinary_prod h hq hN hqm]
  simp only [Nat.cast_prod, Nat.cast_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ZMod q) ≠ 0 := fun hz =>
    (Finset.mem_erase.mp hp).1
      ((Nat.prime_dvd_prime_iff_eq hq (prime_of_mem_ordinary hp)).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp hz)).symm
  let t := ordCompl[q] (N.factorization p + 1)
  have ht : 0 < t := Nat.ordCompl_pos q (Nat.succ_ne_zero _)
  have he := succ_eq_ordCompl_mul_pow q (N.factorization p)
  have hpows : (p : ZMod q) ^ (N.factorization p + 1) = (p : ZMod q) ^ (t - 1 + 1) := by
    rw [he, pow_mul, zmod_pow_prime_pow, Nat.sub_add_cancel ht]
  exact mul_right_cancel₀ hp0 (by simpa only [pow_succ] using hpows)

/-- The Euler index and the core divisor sum have equal valuations at primes other than `q`
whose residue modulo `q` differs from 1.
No published source was checked; novelty not verified. -/
theorem factorization_eulerIndex_eq_sigma_indexCore {N q a m r : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hrq : r ≠ q)
    (hr1 : r % q ≠ 1) :
    (eulerIndex q a m).factorization r = (σ 1 (indexCore N q)).factorization r := by
  obtain ⟨W, hW0, hsplit, hdiv⟩ := sigma_sq_split h hq hN hqm
  have hrW : ¬ r ∣ W := fun hd => (hdiv r hr hd).elim hrq hr1
  have hJ0 : eulerIndex q a m ≠ 0 := by
    have := three_le_eulerIndex h hq hN hqm
    omega
  have hC0 := (sigma_pos 1 _ (indexCore_ne_zero N q)).ne'
  rw [sigma_sq_eq_mul_eulerIndex h hq hN hqm] at hsplit
  have he := congrArg (fun n : ℕ => n.factorization r) hsplit
  rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hJ0, Finsupp.add_apply,
    hq.factorization_pow, Finsupp.single_apply, ite_eq_right (Ne.symm hrq), zero_add,
    Nat.factorization_mul hC0 hW0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hrW, add_zero] at he
  exact he

/-- The part of the core divisor sum prime to `q` is congruent to twice the core.
No published source was checked; novelty not verified. -/
theorem ordCompl_sigma_indexCore_modEq {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    ordCompl[q] (σ 1 (indexCore N q)) ≡ 2 * indexCore N q [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨W, hW0, hsplit, hdiv⟩ := sigma_sq_split h hq hN hqm
  have hWmod : ordCompl[q] W ≡ 1 [MOD q] := by
    show ordCompl[q] W % q = 1 % q
    rw [Nat.mod_eq_of_lt hq.one_lt, ordCompl_mod_one_of_prime_divisors hq hW0 hdiv]
  have hqJ : ¬ q ∣ eulerIndex q a m := fun hd =>
    hqm (hq.dvd_of_dvd_pow (hd.trans (eulerIndex_dvd_sq h hq hN hqm)))
  have hJ : eulerIndex q a m = ordCompl[q] (σ 1 (indexCore N q)) * ordCompl[q] W := by
    rw [sigma_sq_eq_mul_eulerIndex h hq hN hqm] at hsplit
    have he := congrArg (fun n => ordCompl[q] n) hsplit
    simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow hq,
      ordCompl_eq_self_of_not_dvd hqJ, one_mul] using he
  have hJC : eulerIndex q a m ≡ ordCompl[q] (σ 1 (indexCore N q)) [MOD q] := by
    let C := ordCompl[q] (σ 1 (indexCore N q))
    have hc : C ≡ C [MOD q] := rfl
    rw [hJ]
    simpa only [mul_one] using hc.mul hWmod
  have hσ1 : ((σ 1 (q ^ a) : ℕ) : ZMod q) = 1 := by
    rw [sigma_one_apply_prime_pow hq, Nat.cast_sum, Finset.sum_range_succ']
    simp
  have hJ2 : eulerIndex q a m ≡ 2 * m ^ 2 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hc := congrArg (fun n : ℕ => (n : ZMod q)) (sigma_special_mul_eulerIndex h hq hN hqm)
    simpa only [Nat.cast_mul, hσ1, one_mul] using hc
  have h2 : (2 : ℕ) ≡ 2 [MOD q] := rfl
  exact hJC.symm.trans (hJ2.trans (h2.mul (sq_modEq_indexCore h hq hN hqm)))

private lemma le_sigma_of_ne_zero {n : ℕ} (hn : n ≠ 0) : n ≤ σ 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self n hn)

private lemma prime_pow_of_prime_sigma {n : ℕ} (hn : 1 < n) (hσ : (σ 1 n).Prime) :
    ∃ p k, p.Prime ∧ p ∣ n ∧ n = p ^ k := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  let U := ordCompl[p] n
  have hU0 : U ≠ 0 := (Nat.ordCompl_pos p hn0).ne'
  have hfac : p ^ n.factorization p * U = n := by
    change ordProj[p] n * ordCompl[p] n = n
    rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hmul : σ 1 (p ^ n.factorization p) * σ 1 U = σ 1 n := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_ordCompl hpp hn0).pow_left (n.factorization p)), hfac]
  have he0 : n.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  have hp_le := Nat.le_of_dvd (pow_pos hpp.pos (n.factorization p)) (dvd_pow_self p he0)
  have hpow_le := le_sigma_of_ne_zero (pow_ne_zero (n.factorization p) hpp.ne_zero)
  have hA : σ 1 (p ^ n.factorization p) = σ 1 n :=
    ((Nat.dvd_prime hσ).mp ⟨σ 1 U, hmul.symm⟩).resolve_left (by have := hpp.one_lt; omega)
  have hB : σ 1 U = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hσ.pos
    rw [mul_one]
    exact (congrArg (· * σ 1 U) hA.symm).trans hmul
  have hU : U = 1 := by
    have hle := le_sigma_of_ne_zero hU0
    rw [hB] at hle
    exact le_antisymm hle (Nat.pos_of_ne_zero hU0)
  exact ⟨p, n.factorization p, hpp, hpd, by simpa only [hU, mul_one] using hfac.symm⟩

private lemma eq_of_pos_dvd_lt_twice {q n : ℕ} (hn : 0 < n) (h : q ∣ n)
    (hlt : n < 2 * q) : n = q := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    cases k with
    | zero => simpa using hk
    | succ k =>
      have hk' : 2 ≤ k.succ.succ := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
      rw [hk, mul_comm 2 q] at hlt
      exact (not_le_of_gt hlt (Nat.mul_le_mul_left q hk')).elim

/-- The index core is strictly greater than the special prime of the Euler decomposition.
No published source was checked; novelty not verified. -/
theorem special_lt_indexCore {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q < indexCore N q := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  let D := indexCore N q
  let C := σ 1 D
  have hd : D ∣ m ^ 2 := indexCore_dvd_sq h hq hN hqm
  have hD0 : D ≠ 0 := indexCore_ne_zero N q
  have hDpos := Nat.pos_of_ne_zero hD0
  have hqD : ¬ q ∣ D := fun hd' => hqm (hq.dvd_of_dvd_pow (hd'.trans hd))
  have hqN : q ∣ N := hN ▸ (dvd_pow_self q ha.pos.ne').mul_right (m ^ 2)
  have hdN : D ∣ N := hN ▸ hd.mul_left (q ^ a)
  have hDne : D ≠ N := by
    intro he
    exact hqD (by rw [he]; exact hqN)
  have hab := abundancy_lt_of_dvd_of_ne h.ne_zero hdN hDne
  rw [(perfect_iff_abundancy_eq_two h.pos).mp h.perfect, abundancy] at hab
  have hDrat : (0 : ℚ) < D := by exact_mod_cast hDpos
  have hClt : C < 2 * D := by
    change σ 1 D < 2 * D
    exact_mod_cast (div_lt_iff₀ hDrat).mp hab
  have hCD : D ≤ C := le_sigma_of_ne_zero hD0
  have hmod : ordCompl[q] C ≡ 2 * D [MOD q] := ordCompl_sigma_indexCore_modEq h hq hN hqm
  change q < D
  by_contra hle
  have hDq : D < q := lt_of_le_of_ne (by omega) (fun he => hqD (by rw [he]))
  by_cases hqC : q ∣ C
  · have hCq : C = q := eq_of_pos_dvd_lt_twice (by omega) hqC (by omega)
    have hqcompl : ordCompl[q] q = 1 := by
      simpa only [pow_one] using
        (show ordCompl[q] (q ^ 1) = 1 by rw [Nat.ordCompl_self_pow hq])
    rw [hCq, hqcompl] at hmod
    have hd' := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 * D)).mp hmod
    have hDq' : 2 * D - 1 = q := eq_of_pos_dvd_lt_twice (by omega) hd' (by omega)
    have hCprime : C.Prime := by rw [hCq]; exact hq
    have hD1 : 1 < D := by have := hq.one_lt; omega
    obtain ⟨p, k, hp, hpd, hDp⟩ := prime_pow_of_prime_sigma hD1 hCprime
    have hp2 : p ≠ 2 := by
      intro he
      exact h.not_two_dvd (he ▸ hpd.trans hdN)
    have hp3 : (3 : ℚ) ≤ p := by
      have := hp.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    have hpbound : abundancy D < (p : ℚ) / (p - 1) := by
      rw [hDp]
      exact abundancy_prime_pow_lt hp k
    have hratio : (p : ℚ) / (p - 1) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hrat := hpbound.trans_le hratio
    rw [abundancy] at hrat
    have hCr := (div_lt_iff₀ hDrat).mp hrat
    have hbound : 2 * C < 3 * D := by
      have hmul : (2 : ℚ) * (σ 1 D : ℕ) < 3 * D := by linarith
      change 2 * σ 1 D < 3 * D
      exact_mod_cast hmul
    omega
  · rw [ordCompl_eq_self_of_not_dvd hqC] at hmod
    have hd' := (Nat.modEq_iff_dvd' hClt.le).mp hmod
    have hgap := Nat.le_of_dvd (by omega : 0 < 2 * D - C) hd'
    omega

end OddPerfect

#print axioms OddPerfect.geom_sum_mul_index
#print axioms OddPerfect.prime_dvd_geom_sum_prime_pow
#print axioms OddPerfect.ordCompl_geom_sum_prime_pow_mod
#print axioms OddPerfect.indexCore_dvd_sq
#print axioms OddPerfect.sq_modEq_indexCore
#print axioms OddPerfect.factorization_eulerIndex_eq_sigma_indexCore
#print axioms OddPerfect.ordCompl_sigma_indexCore_modEq
#print axioms OddPerfect.special_lt_indexCore
#print axioms OddPerfect.indexCore_ne_zero
#print axioms OddPerfect.sq_eq_ordinary_prod
#print axioms OddPerfect.sigma_prod_prime_powers
#print axioms OddPerfect.sigma_indexCore_rows
#print axioms OddPerfect.sigma_prime_pow_eq_mul_indexCoreTail
