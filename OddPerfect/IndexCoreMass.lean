import OddPerfect.IndexCore

/-!
# The index core: exponent identity and mass

Setting: N = q^a m^2 odd perfect with special prime q, D the index core, c the valuation
of σ(D) at q. For an ordinary prime p write e_p + 1 = t_p q^j with t_p prime to q; p is
active when p^(t_p) is 1 modulo q. Results: a equals c plus the sum of the exponents j over
the active primes; m^2 is at least D (2q + 1)^((q minus 1)(a minus c)); if q does not
divide σ(D) then q^a < m; if m ≤ q^a then (q minus 3) a ≤ (q minus 2) c. No common index is
assumed. The inequality q^a < m is not proved in general. Statements about a hypothetical
odd perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- The active primes of `N` at `q`: the primes `p ≠ q` of `N` with `p ^ t ≡ 1` modulo `q`,
where `t` is the part of `N.factorization p + 1` prime to `q`. -/
def activePrimes (N q : ℕ) : Finset ℕ :=
  (N.primeFactors.erase q).filter
    (fun p => p ^ ordCompl[q] (N.factorization p + 1) % q = 1)

private lemma geom_sum_pos (y : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < ∑ i ∈ Finset.range n, y ^ i := by
  cases n with
  | zero => omega
  | succ n => rw [Finset.sum_range_succ', pow_zero]; omega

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

private lemma zmod_pow_prime_pow {q : ℕ} [Fact q.Prime] (x : ZMod q) (j : ℕ) :
    x ^ (q ^ j) = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private lemma twice_sum_range_add (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, i) + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change 2 * ((∑ i ∈ Finset.range n, i) + n) + (n + 1) = (n + 1) * (n + 1)
    calc
      _ = (2 * (∑ i ∈ Finset.range n, i) + n) + (2 * n + 1) := by ring
      _ = _ := by rw [ih]; ring

private lemma factorization_geom_sum_length_prime {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hx : x % q = 1) : (∑ i ∈ Finset.range q, x ^ i).factorization q = 1 := by
  let T := ∑ i ∈ Finset.range q, i
  have hT : q ∣ T := by
    have hT' : 2 * T = q * q - q := by
      have hsum : 2 * T + q = q * q := twice_sum_range_add q
      omega
    have hd : q ∣ 2 * T := by
      rw [hT']
      exact Nat.dvd_sub (dvd_mul_right q q) (dvd_refl q)
    exact (hq.dvd_mul.mp hd).resolve_left
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  let R := ZMod (q ^ 2)
  have hqSq : (q : R) ^ 2 = 0 := by
    simpa only [Nat.cast_pow] using
      (show ((q ^ 2 : ℕ) : R) = 0 from (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _))
  let u : R := (q : R) * ((x / q : ℕ) : R)
  have hu : u ^ 2 = 0 := by
    dsimp only [u]
    rw [mul_pow, hqSq, zero_mul]
  have hxR : (x : R) = 1 + u := by
    have he := Nat.mod_add_div x q
    rw [hx] at he
    simpa only [u, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
      (congrArg (fun n : ℕ => (n : R)) he).symm
  have hpow (i : ℕ) : (x : R) ^ i = 1 + (i : R) * u := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ih, hxR, Nat.cast_succ]
      calc
        _ = 1 + ((i : R) + 1) * u + (i : R) * u ^ 2 := by ring
        _ = _ := by rw [hu, mul_zero, add_zero]
  have hTu : (T : R) * u = 0 := by
    obtain ⟨b, hb⟩ := hT
    rw [hb, Nat.cast_mul]
    change (q : R) * (b : R) * ((q : R) * ((x / q : ℕ) : R)) = 0
    calc
      _ = (q : R) ^ 2 * ((b : R) * ((x / q : ℕ) : R)) := by ring
      _ = _ := by rw [hqSq, zero_mul]
  let S := ∑ i ∈ Finset.range q, x ^ i
  have hS : (S : R) = (q : R) := by
    dsimp only [S]
    rw [Nat.cast_sum]
    simp_rw [Nat.cast_pow, hpow]
    have hcastT : (∑ i ∈ Finset.range q, (i : R)) = (T : R) := by
      dsimp only [T]
      rw [Nat.cast_sum]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcastT, hTu, add_zero]
    simp only [Finset.sum_const, Finset.card_range, nsmul_one]
  have hrem : S % (q ^ 2) = q := by
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp hS
    change S % (q ^ 2) = q % (q ^ 2) at hm
    have hlt : q < q ^ 2 := by
      simpa only [pow_one] using (Nat.pow_lt_pow_iff_right hq.one_lt).mpr
        (show (1 : ℕ) < 2 by decide)
    rwa [Nat.mod_eq_of_lt hlt] at hm
  have hd : q ∣ S := by
    have he := Nat.mod_add_div S (q ^ 2)
    rw [hrem] at he
    refine ⟨1 + q * (S / q ^ 2), he.symm.trans ?_⟩
    ring
  have hn : ¬ q ^ 2 ∣ S := by
    intro hd'
    have hm := Nat.mod_eq_zero_of_dvd hd'
    rw [hrem] at hm
    exact hq.ne_zero hm
  have hS0 : S ≠ 0 := (geom_sum_pos x hq.pos).ne'
  have h₁ : 1 ≤ S.factorization q :=
    (hq.pow_dvd_iff_le_factorization hS0).mp (by simpa only [pow_one] using hd)
  have h₂ : ¬ 2 ≤ S.factorization q := mt (hq.pow_dvd_iff_le_factorization hS0).mpr hn
  change S.factorization q = 1
  omega

/-- The valuation of the geometric sum is the index exponent when the base is 1 modulo `q`.
No published source was checked; novelty not verified. -/
theorem factorization_geom_sum_prime_pow {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (y j : ℕ) :
    (∑ i ∈ Finset.range (q ^ j), y ^ i).factorization q = if y % q = 1 then j else 0 := by
  by_cases hy : y % q = 1
  · rw [ite_eq_left hy]
    have hym : y ≡ 1 [MOD q] := by
      change y % q = 1 % q
      rw [hy, Nat.mod_eq_of_lt hq.one_lt]
    induction j with
    | zero => simp
    | succ j ih =>
      have hyj : y ^ (q ^ j) % q = 1 := by
        have hm := hym.pow (q ^ j)
        change y ^ (q ^ j) % q = 1 ^ (q ^ j) % q at hm
        simpa only [one_pow, Nat.mod_eq_of_lt hq.one_lt] using hm
      rw [pow_succ q j, geom_sum_mul_index,
        Nat.factorization_mul (geom_sum_pos y (pow_pos hq.pos j)).ne'
          (geom_sum_pos (y ^ (q ^ j)) hq.pos).ne',
        Finsupp.add_apply, ih, factorization_geom_sum_length_prime hq hq2 hyj]
  · rw [ite_eq_right hy]
    have : Fact q.Prime := ⟨hq⟩
    have hy' : (y : ZMod q) ≠ 1 := by
      intro hc
      have hm : y ≡ 1 [MOD q] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_one] using hc)
      change y % q = 1 % q at hm
      exact hy (hm.trans (Nat.mod_eq_of_lt hq.one_lt))
    let S := ∑ i ∈ Finset.range (q ^ j), (y : ZMod q) ^ i
    have hshift : S * (y : ZMod q) + 1 = (y : ZMod q) + S := by
      simpa only [zmod_pow_prime_pow] using geom_sum_shift (y : ZMod q) (q ^ j)
    have hprod : (S - 1) * ((y : ZMod q) - 1) = 0 := by
      calc
        _ = (S * (y : ZMod q) + 1) - ((y : ZMod q) + S) := by ring
        _ = 0 := by rw [hshift, sub_self]
    have hS : S = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hy'))
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hzero : S = 0 := by simpa only [Nat.cast_sum, Nat.cast_pow] using hcast
    exact zero_ne_one (hzero.symm.trans hS)

private lemma prime_of_mem_ordinary {N q p : ℕ} (hp : p ∈ N.primeFactors.erase q) :
    p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2

/-- The divisor sum of the square part splits into the core divisor sum and the row tails.
No published source was checked; novelty not verified. -/
theorem sigma_sq_eq_sigma_indexCore_mul {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (m ^ 2) = σ 1 (indexCore N q) *
      ∏ p ∈ N.primeFactors.erase q, indexCoreTail q p (N.factorization p) := by
  rw [sq_eq_ordinary_prod h hq hN hqm,
    sigma_prod_prime_powers (N.primeFactors.erase q) (N.factorization ·)
      (fun _ hp => prime_of_mem_ordinary hp),
    sigma_indexCore_rows, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ hp =>
    sigma_prime_pow_eq_mul_indexCoreTail (prime_of_mem_ordinary hp)

private lemma factorization_prod_apply (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).factorization q = ∑ p ∈ s, (f p).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ r ∈ s, f r ≠ 0 := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul (hf p (Finset.mem_insert_self p s)) (Finset.prod_ne_zero_iff.mpr hs),
      Finsupp.add_apply, ih hs]

private lemma special_mod_four_eq_one {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  exact (special_mod_four h hq (hqa ▸ ha)).1

/-- The special exponent is the core valuation plus the index valuations of the active rows.
No published source was checked; novelty not verified. -/
theorem special_exponent_eq_add_sum {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    a = (σ 1 (indexCore N q)).factorization q +
      ∑ p ∈ activePrimes N q, (N.factorization p + 1).factorization q := by
  have hq4 := special_mod_four_eq_one h hq hN hqm
  have hq2 : q ≠ 2 := by omega
  have hJ0 : eulerIndex q a m ≠ 0 := by
    have := three_le_eulerIndex h hq hN hqm
    omega
  have hqJ : ¬ q ∣ eulerIndex q a m := fun hd =>
    hqm (hq.dvd_of_dvd_pow (hd.trans (eulerIndex_dvd_sq h hq hN hqm)))
  have ha : (σ 1 (m ^ 2)).factorization q = a := by
    rw [sigma_sq_eq_mul_eulerIndex h hq hN hqm,
      Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hJ0, Finsupp.add_apply,
      hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hqJ, add_zero]
  have htail : ∀ p ∈ N.primeFactors.erase q, indexCoreTail q p (N.factorization p) ≠ 0 :=
    fun p _ => (geom_sum_pos (p ^ ordCompl[q] (N.factorization p + 1))
      (pow_pos hq.pos ((N.factorization p + 1).factorization q))).ne'
  have hC := (sigma_pos 1 _ (indexCore_ne_zero N q)).ne'
  rw [← ha, sigma_sq_eq_sigma_indexCore_mul h hq hN hqm,
    Nat.factorization_mul hC (Finset.prod_ne_zero_iff.mpr htail), Finsupp.add_apply,
    factorization_prod_apply _ _ _ htail, activePrimes, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl fun p _ =>
    factorization_geom_sum_prime_pow hq hq2 (p ^ ordCompl[q] (N.factorization p + 1))
      ((N.factorization p + 1).factorization q)

private lemma two_mul_add_one_le_of_mod {q x : ℕ} (hq : q % 2 = 1) (hx : x % 2 = 1)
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

private lemma linear_le_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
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

/-- The mass of the square part bounds the core times the contribution of active primes.
No published source was checked; novelty not verified. -/
theorem indexCore_mul_pow_le_sq {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    indexCore N q * (2 * q + 1) ^ ((q - 1) * (a - (σ 1 (indexCore N q)).factorization q)) ≤
      m ^ 2 := by
  let s := N.primeFactors.erase q
  let t (p : ℕ) := ordCompl[q] (N.factorization p + 1)
  let j (p : ℕ) := (N.factorization p + 1).factorization q
  have ht (p : ℕ) : 0 < t p := Nat.ordCompl_pos q (Nat.succ_ne_zero _)
  have hsplit : m ^ 2 = indexCore N q * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := by
    rw [sq_eq_ordinary_prod h hq hN hqm]
    unfold indexCore
    change (∏ p ∈ s, p ^ N.factorization p) =
      (∏ p ∈ s, p ^ (t p - 1)) * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hlen : N.factorization p + 1 = t p * q ^ j p := by
      change N.factorization p + 1 =
        ordCompl[q] (N.factorization p + 1) * q ^ (N.factorization p + 1).factorization q
      rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
    have hsum : (t p - 1) + t p * (q ^ j p - 1) + 1 = t p * q ^ j p := by
      calc
        _ = t p * ((q ^ j p - 1) + 1) := by
          rw [mul_add, mul_one]
          have := ht p
          omega
        _ = _ := by rw [Nat.sub_add_cancel (pow_pos hq.pos (j p))]
    have he : N.factorization p = (t p - 1) + t p * (q ^ j p - 1) := by omega
    conv_lhs => rw [he, pow_add, pow_mul]
  have hq4 := special_mod_four_eq_one h hq hN hqm
  have hqodd : q % 2 = 1 := by omega
  have hprod : (∏ p ∈ activePrimes N q, (2 * q + 1) ^ ((q - 1) * j p)) ≤
      ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := by
    rw [activePrimes, Finset.prod_filter]
    refine Finset.prod_le_prod fun p hp => ?_
    change (if p ^ t p % q = 1 then (2 * q + 1) ^ ((q - 1) * j p) else 1) ≤ _
    have hpp := prime_of_mem_ordinary hp
    by_cases hpmod : p ^ t p % q = 1
    · rw [ite_eq_left hpmod]
      have hpd := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hp).2
      have hpodd := Nat.odd_iff.mp (h.odd.of_dvd_nat hpd)
      have hpowodd : p ^ t p % 2 = 1 := by simp [Nat.pow_mod, hpodd]
      have hpowgt : 1 < p ^ t p := by
        simpa only [pow_zero] using (Nat.pow_lt_pow_iff_right hpp.one_lt).mpr (ht p)
      have hbase := two_mul_add_one_le_of_mod hqodd hpowodd hpowgt hpmod
      calc
        _ ≤ (2 * q + 1) ^ (q ^ j p - 1) :=
          pow_le_pow_right₀ (by omega) (linear_le_pow_sub_one hq.one_lt.le (j p))
        _ ≤ _ := Nat.pow_le_pow_left hbase _
    · rw [ite_eq_right hpmod]
      exact pow_pos (pow_pos hpp.pos _) _
  have hsub : a - (σ 1 (indexCore N q)).factorization q = ∑ p ∈ activePrimes N q, j p := by
    have he : a = (σ 1 (indexCore N q)).factorization q + ∑ p ∈ activePrimes N q, j p :=
      special_exponent_eq_add_sum h hq hN hqm
    omega
  rw [hsplit, hsub, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul_left _ hprod

/-- If `q` does not divide the core divisor sum, the special power is less than `m`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_not_dvd_sigma_indexCore {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hC : ¬ q ∣ σ 1 (indexCore N q)) : q ^ a < m := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 := special_mod_four_eq_one h hq hN hqm
  have hq2 := hq.two_le
  have hmass := indexCore_mul_pow_le_sq h hq hN hqm
  rw [Nat.factorization_eq_zero_of_not_dvd hC, Nat.sub_zero] at hmass
  have hD : 1 ≤ indexCore N q := Nat.pos_of_ne_zero (indexCore_ne_zero N q)
  have hexp : 2 * a ≤ (q - 1) * a := Nat.mul_le_mul_right a (by omega)
  have hlt : (q ^ a) ^ 2 < m ^ 2 := calc
    (q ^ a) ^ 2 = q ^ (2 * a) := by rw [mul_comm 2 a, pow_mul]
    _ < (2 * q + 1) ^ (2 * a) := Nat.pow_lt_pow_left (by omega) (by have := ha.pos; omega)
    _ ≤ (2 * q + 1) ^ ((q - 1) * a) := pow_le_pow_right₀ (by omega) hexp
    _ ≤ indexCore N q * (2 * q + 1) ^ ((q - 1) * a) := by
      simpa only [one_mul] using Nat.mul_le_mul_right ((2 * q + 1) ^ ((q - 1) * a)) hD
    _ ≤ m ^ 2 := hmass
  by_contra hle
  exact (not_le_of_gt hlt) (Nat.pow_le_pow_left (le_of_not_gt hle) _)

private lemma sigma_indexCore_lt_twice {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : σ 1 (indexCore N q) < 2 * indexCore N q := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  let D := indexCore N q
  have hd : D ∣ m ^ 2 := indexCore_dvd_sq h hq hN hqm
  have hqD : ¬ q ∣ D := fun hd' => hqm (hq.dvd_of_dvd_pow (hd'.trans hd))
  have hqN : q ∣ N := hN ▸ (dvd_pow_self q ha.pos.ne').mul_right (m ^ 2)
  have hdN : D ∣ N := hN ▸ hd.mul_left (q ^ a)
  have hDne : D ≠ N := fun he => hqD (he.symm ▸ hqN)
  have hab := abundancy_lt_of_dvd_of_ne h.ne_zero hdN hDne
  rw [(perfect_iff_abundancy_eq_two h.pos).mp h.perfect, abundancy] at hab
  have hDpos := Nat.pos_of_ne_zero (indexCore_ne_zero N q)
  have hDrat : (0 : ℚ) < D := by exact_mod_cast hDpos
  change σ 1 D < 2 * D
  exact_mod_cast (div_lt_iff₀ hDrat).mp hab

/-- If `m` is at most the special power, the core valuation must satisfy the stated bound.
No published source was checked; novelty not verified. -/
theorem special_exponent_le_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    (q - 3) * a ≤ (q - 2) * (σ 1 (indexCore N q)).factorization q := by
  let D := indexCore N q
  let c := (σ 1 D).factorization q
  let k := (q - 1) * (a - c)
  change (q - 3) * a ≤ (q - 2) * c
  have hca : c ≤ a := by
    have he : a = c + ∑ p ∈ activePrimes N q, (N.factorization p + 1).factorization q :=
      special_exponent_eq_add_sum h hq hN hqm
    omega
  have hq4 := special_mod_four_eq_one h hq hN hqm
  have hq2 := hq.two_le
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  by_contra hnot
  have hlin : (q - 3) * a + 2 * a = (q - 1) * a := by
    rw [← add_mul, show q - 3 + 2 = q - 1 by omega]
  have hlin' : c + k + (q - 2) * c = (q - 1) * a := by
    calc
      _ = (q - 2 + 1) * c + k := by ring
      _ = (q - 1) * (c + (a - c)) := by
        rw [show q - 2 + 1 = q - 1 by omega, mul_add]
      _ = _ := by rw [add_comm c (a - c), Nat.sub_add_cancel hca]
  have hexp : 2 * a ≤ c + k := by omega
  have hk : 1 ≤ k := by
    have := ha.pos
    omega
  have hCpos := sigma_pos 1 _ (indexCore_ne_zero N q)
  have hqC : q ^ c ∣ σ 1 D := (hq.pow_dvd_iff_le_factorization hCpos.ne').mpr le_rfl
  have hqD : q ^ c < 2 * D :=
    (Nat.le_of_dvd hCpos hqC).trans_lt (sigma_indexCore_lt_twice h hq hN hqm)
  have hbase : 2 * q ^ k ≤ (2 * q + 1) ^ k := calc
    _ ≤ 2 ^ k * q ^ k := Nat.mul_le_mul_right _ (by
      simpa only [pow_one] using (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hk))
    _ = (2 * q) ^ k := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hsmall : 2 * q ^ (c + k) < 2 * m ^ 2 := calc
    _ = q ^ c * (2 * q ^ k) := by rw [pow_add]; ring
    _ ≤ q ^ c * (2 * q + 1) ^ k := Nat.mul_le_mul_left _ hbase
    _ < (2 * D) * (2 * q + 1) ^ k := mul_lt_mul_of_pos_right hqD (pow_pos (by omega) _)
    _ = 2 * (D * (2 * q + 1) ^ k) := by ring
    _ ≤ 2 * m ^ 2 := Nat.mul_le_mul_left 2 (indexCore_mul_pow_le_sq h hq hN hqm)
  have hlt : q ^ (c + k) < m ^ 2 := by omega
  have hbound : m ^ 2 ≤ q ^ (2 * a) := by
    rw [mul_comm 2 a, pow_mul]
    exact Nat.pow_le_pow_left hle 2
  exact (not_lt_of_ge hbound) ((pow_le_pow_right₀ hq.one_lt.le hexp).trans_lt hlt)

end OddPerfect

#print axioms OddPerfect.factorization_geom_sum_prime_pow
#print axioms OddPerfect.sigma_sq_eq_sigma_indexCore_mul
#print axioms OddPerfect.special_exponent_eq_add_sum
#print axioms OddPerfect.indexCore_mul_pow_le_sq
#print axioms OddPerfect.special_pow_lt_of_not_dvd_sigma_indexCore
#print axioms OddPerfect.special_exponent_le_of_le_special_pow
