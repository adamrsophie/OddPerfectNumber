import OddPerfect.EulerIndexTerminalPrime

/-!
# Terminal primes of different levels are distinct: a product bound

If s^t divides L = (a+1)/2 then the levels j = 1, ..., t give t different primes r_j of odd
valuation in the Euler index J with r_j ≥ 2 s^j + 1. Hence the product of 2 s^j + 1 over
j ≤ t is at most the product of the primes of odd valuation in J, and at most J. Each level
starts a chain of primes: a prime of order 2 s^j, and while the valuation in H is even, a
prime of order twice the previous prime. A prime determines the prime before it through its
order, so chains of different levels of the same s end at different primes. The statement is
for one prime s; chains of different primes s can end at the same prime. It bounds the special
exponent only through the size of J, which is not bounded; nothing is excluded. No published
source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-! ## Helpers -/

/-- Half the order of `q` modulo `r`. -/
private noncomputable def eitq_pi (q r : ℕ) : ℕ := orderOf (q : ZMod r) / 2

/-- The chain of a level: from a prime of order `2 u ^ j` up to a prime of odd valuation in
`H`, every member prime and at least `2 u ^ j + 1`. -/
private lemma eitq_chain {q L : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (hL : Odd L) :
    ∀ n u j, L - u ^ j = n → u.Prime → 1 ≤ j → u ^ j ∣ L →
      ∃ r k, r.Prime ∧ Odd (padicValNat r (σ 1 (q ^ (2 * L - 1)) / 2)) ∧ 1 ≤ k ∧
        (eitq_pi q)^[k] r = u ^ j ∧
        ∀ i < k, ((eitq_pi q)^[i] r).Prime ∧ 2 * u ^ j + 1 ≤ (eitq_pi q)^[i] r := by
  have hL0 : 0 < L := hL.pos
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u j hn hu hj hud
    obtain ⟨r0, hr0, -, hord, hle, hodd⟩ :=
      exists_prime_orderOf_two_mul_prime_pow hq hq4 hL hu hj hud
    have hpi : eitq_pi q r0 = u ^ j := by
      unfold eitq_pi
      rw [hord]
      omega
    by_cases he : Even (padicValNat r0 L)
    · refine ⟨r0, 1, hr0, (Nat.odd_add.mp hodd).mpr he, le_rfl, by simpa using hpi, ?_⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ⟨hr0, hle⟩
    · have h0 : padicValNat r0 L ≠ 0 := fun h0 => he (by rw [h0]; exact ⟨0, rfl⟩)
      have hf0 : L.factorization r0 ≠ 0 := by
        rw [Nat.factorization_def _ hr0, ← Nat.padicValNat_def]
        exact h0
      have hrL : r0 ∣ L := Nat.dvd_of_factorization_pos hf0
      have hrLe : r0 ≤ L := Nat.le_of_dvd hL0 hrL
      obtain ⟨r, k, hr, hodd', -, hkr, hc⟩ :=
        ih (L - r0 ^ 1) (by rw [pow_one]; omega) r0 1 rfl hr0 le_rfl (by rwa [pow_one])
      simp only [pow_one] at hkr hc
      refine ⟨r, k + 1, hr, hodd', by omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hkr, hpi]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · obtain ⟨h1, h2⟩ := hc i hi
          exact ⟨h1, by omega⟩
        · rw [hkr]
          exact ⟨hr0, hle⟩

/-- Chains of two levels of the same prime `s` that start at the same prime have the same
level. -/
private lemma eitq_level_eq {g : ℕ → ℕ} {s j j' r k k' : ℕ} (hs : s.Prime) (hj : 1 ≤ j)
    (hj' : 1 ≤ j') (he : g^[k] r = s ^ j) (he' : g^[k'] r = s ^ j')
    (hc : ∀ i < k, (g^[i] r).Prime ∧ 2 * s ^ j + 1 ≤ g^[i] r)
    (hc' : ∀ i < k', (g^[i] r).Prime ∧ 2 * s ^ j' + 1 ≤ g^[i] r) : j = j' := by
  have key : ∀ {a b : ℕ}, 1 ≤ b → (s ^ a).Prime → ¬ 2 * s ^ b + 1 ≤ s ^ a := by
    intro a b hb hp hle
    have ha : a ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hp
      exact Nat.not_prime_one hp
    have hsa : s ^ a = s :=
      ((Nat.prime_dvd_prime_iff_eq hs hp).mp (dvd_pow_self s ha)).symm
    have : s ≤ s ^ b := Nat.le_self_pow (by omega) s
    omega
  rcases lt_trichotomy k k' with h | rfl | h
  · obtain ⟨hp, hle⟩ := hc' k h
    rw [he] at hp hle
    exact absurd hle (key hj' hp)
  · exact Nat.pow_right_injective hs.two_le (he.symm.trans he')
  · obtain ⟨hp, hle⟩ := hc k' h
    rw [he'] at hp hle
    exact absurd hle (key hj hp)

/-- A prime of odd valuation is a prime factor. -/
private lemma eitq_mem_of_odd {n t : ℕ} (ho : Odd (n.factorization t)) :
    t ∈ n.primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  intro h0
  rw [h0] at ho
  exact Nat.not_odd_zero ho

/-- A prime of odd `p`-adic valuation is a prime factor. -/
private lemma eitq_mem_of_odd_padic {n r : ℕ} (hr : r.Prime) (ho : Odd (padicValNat r n)) :
    r ∈ n.primeFactors := by
  apply eitq_mem_of_odd
  rw [Nat.factorization_def _ hr, ← Nat.padicValNat_def]
  exact ho

/-- The product bound from an injective choice of members of `S`. -/
private lemma eitq_prod_le {S : Finset ℕ} {s t : ℕ} {f : ℕ → ℕ}
    (hinj : Set.InjOn f ↑(Finset.Icc 1 t))
    (hf : ∀ j ∈ Finset.Icc 1 t, 2 * s ^ j + 1 ≤ f j ∧ f j ∈ S) (hS : ∀ r ∈ S, 1 ≤ r) :
    ∏ j ∈ Finset.Icc 1 t, (2 * s ^ j + 1) ≤ ∏ r ∈ S, r := by
  calc ∏ j ∈ Finset.Icc 1 t, (2 * s ^ j + 1) ≤ ∏ j ∈ Finset.Icc 1 t, f j :=
        Finset.prod_le_prod fun j hj => (hf j hj).1
    _ = ∏ r ∈ (Finset.Icc 1 t).image f, r := by rw [Finset.prod_image hinj]
    _ ≤ ∏ r ∈ S, r := Finset.prod_le_prod_of_subset_of_one_le (by
          intro r hr
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
          exact (hf j hj).2) (fun r hr _ => hS r hr)

/-- The special prime is `1 (mod 4)` and so is its exponent. -/
private lemma eitq_special_facts {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 ∧ a % 4 = 1 := by
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  have hfac : N.factorization q = a := by
    rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
      Finsupp.smul_apply, hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqm]
    simp
  have ha : Odd a := by
    rcases Nat.even_or_odd a with ⟨j, hj⟩ | ho
    · exact absurd ⟨q ^ j * m, by rw [hN, hj]; ring⟩ (not_isSquare h)
    · exact ho
  have h4 := special_mod_four h hq (hfac ▸ ha)
  rwa [hfac] at h4

/-- If `J H = M ^ 2`, then `J` and `H` have the same primes of odd valuation. -/
private lemma eitq_odd_iff {J H M t : ℕ} (hJ : J ≠ 0) (hH : H ≠ 0) (he : J * H = M ^ 2) :
    Odd (J.factorization t) ↔ Odd (H.factorization t) := by
  have h2 := congrArg (fun n => n.factorization t) he
  simp only [Nat.factorization_mul hJ hH, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at h2
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

/-! ## Main results -/

/-- Let `q` be a prime that is 1 modulo 4, `L` odd, `s` prime and `s ^ t` dividing `L`. Then
there are primes `r_j` for `j = 1, ..., t`, pairwise different, each of odd valuation in
`σ(q ^ (2 L - 1)) / 2` and with `2 s ^ j + 1 ≤ r_j`. Arithmetic only.
No published source was checked; novelty not verified. -/
theorem exists_injOn_odd_valuation_half_sigma_of_prime_pow_dvd {q L s t : ℕ} (hq : q.Prime)
    (hq4 : q % 4 = 1) (hL : Odd L) (hs : s.Prime) (hd : s ^ t ∣ L) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑(Finset.Icc 1 t) ∧ ∀ j ∈ Finset.Icc 1 t, (f j).Prime ∧
      Odd (padicValNat (f j) (σ 1 (q ^ (2 * L - 1)) / 2)) ∧ 2 * s ^ j + 1 ≤ f j := by
  have hex : ∀ j, ∃ r, j ∈ Finset.Icc 1 t → ∃ k, r.Prime ∧
      Odd (padicValNat r (σ 1 (q ^ (2 * L - 1)) / 2)) ∧ 1 ≤ k ∧
      (eitq_pi q)^[k] r = s ^ j ∧
      ∀ i < k, ((eitq_pi q)^[i] r).Prime ∧ 2 * s ^ j + 1 ≤ (eitq_pi q)^[i] r := by
    intro j
    by_cases hj : j ∈ Finset.Icc 1 t
    · have hj1 := Finset.mem_Icc.mp hj
      obtain ⟨r, k, hr, ho, hk, he, hc⟩ :=
        eitq_chain hq hq4 hL _ s j rfl hs hj1.1 ((pow_dvd_pow s hj1.2).trans hd)
      exact ⟨r, fun _ => ⟨k, hr, ho, hk, he, hc⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose f hf using hex
  refine ⟨f, ?_, fun j hj => ?_⟩
  · intro j hj j' hj' hjj
    obtain ⟨k, -, -, -, he, hc⟩ := hf j hj
    obtain ⟨k', -, -, -, he', hc'⟩ := hf j' hj'
    rw [← hjj] at he' hc'
    exact eitq_level_eq hs (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj').1 he he' hc hc'
  · obtain ⟨k, hr, ho, hk, -, hc⟩ := hf j hj
    exact ⟨hr, ho, (hc 0 (by omega)).2⟩

/-- Let `q` be a prime that is 1 modulo 4, `L` odd, `s` prime and `s ^ t` dividing `L`. Then
the product of `2 s ^ j + 1` over `j = 1, ..., t` is at most the product of the primes of odd
valuation in `σ(q ^ (2 L - 1)) / 2`. Arithmetic only.
No published source was checked; novelty not verified. -/
theorem prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_half_sigma {q L s t : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 1) (hL : Odd L) (hs : s.Prime) (hd : s ^ t ∣ L) :
    ∏ j ∈ Finset.Icc 1 t, (2 * s ^ j + 1) ≤
      ∏ r ∈ (σ 1 (q ^ (2 * L - 1)) / 2).primeFactors.filter
        (fun r => Odd (padicValNat r (σ 1 (q ^ (2 * L - 1)) / 2))), r := by
  obtain ⟨f, hinj, hf⟩ := exists_injOn_odd_valuation_half_sigma_of_prime_pow_dvd hq hq4 hL hs hd
  refine eitq_prod_le hinj (fun j hj => ⟨(hf j hj).2.2, ?_⟩)
    (fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).one_le)
  obtain ⟨hp, ho, -⟩ := hf j hj
  exact Finset.mem_filter.mpr ⟨eitq_mem_of_odd_padic hp ho, ho⟩

/-- For every odd perfect number `q ^ a * m ^ 2` with special prime `q` and `q ∤ m`, and every
prime power `s ^ t` dividing `(a + 1) / 2`, the product of `2 s ^ j + 1` over `j = 1, ..., t`
is at most the product of the primes of odd valuation in the Euler index. A necessary
condition only; nothing is excluded.
No published source was checked; novelty not verified. -/
theorem prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_eulerIndex {N q a m s t : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hs : s.Prime) (hd : s ^ t ∣ (a + 1) / 2) :
    ∏ j ∈ Finset.Icc 1 t, (2 * s ^ j + 1) ≤
      ∏ r ∈ (eulerIndex q a m).primeFactors.filter
        (fun r => Odd ((eulerIndex q a m).factorization r)), r := by
  obtain ⟨hq4, ha4⟩ := eitq_special_facts h hq hN hqm
  have hL : Odd ((a + 1) / 2) := ⟨a / 4, by omega⟩
  obtain ⟨f, hinj, hf⟩ := exists_injOn_odd_valuation_half_sigma_of_prime_pow_dvd hq hq4 hL hs hd
  rw [show 2 * ((a + 1) / 2) - 1 = a by omega] at hf
  have hJ3 := three_le_eulerIndex h hq hN hqm
  have he : eulerIndex q a m * (σ 1 (q ^ a) / 2) = m ^ 2 := by
    rw [sigma_special_div_two h hq hN hqm, mul_comm]
    exact Nat.div_mul_cancel (eulerIndex_dvd_sq h hq hN hqm)
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  have hm2 : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm) 2
  have hH : σ 1 (q ^ a) / 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at he
    omega
  have hJ : eulerIndex q a m ≠ 0 := by omega
  refine eitq_prod_le hinj (fun j hj => ⟨(hf j hj).2.2, ?_⟩)
    (fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).one_le)
  obtain ⟨hp, ho, -⟩ := hf j hj
  have hoJ : Odd ((eulerIndex q a m).factorization (f j)) := by
    refine (eitq_odd_iff hJ hH he).mpr ?_
    rw [Nat.factorization_def _ hp, ← Nat.padicValNat_def]
    exact ho
  exact Finset.mem_filter.mpr ⟨eitq_mem_of_odd hoJ, hoJ⟩

/-- For every odd perfect number `q ^ a * m ^ 2` with special prime `q` and `q ∤ m`, and every
prime power `s ^ t` dividing `(a + 1) / 2`, the product of `2 s ^ j + 1` over `j = 1, ..., t`
is at most the Euler index. A necessary condition only; nothing is excluded.
No published source was checked; novelty not verified. -/
theorem prod_two_mul_prime_pow_add_one_le_eulerIndex {N q a m s t : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hs : s.Prime)
    (hd : s ^ t ∣ (a + 1) / 2) :
    ∏ j ∈ Finset.Icc 1 t, (2 * s ^ j + 1) ≤ eulerIndex q a m := by
  calc ∏ j ∈ Finset.Icc 1 t, (2 * s ^ j + 1)
      ≤ ∏ r ∈ (eulerIndex q a m).primeFactors.filter
          (fun r => Odd ((eulerIndex q a m).factorization r)), r :=
        prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_eulerIndex h hq hN hqm hs hd
    _ ≤ ∏ r ∈ (eulerIndex q a m).primeFactors, r :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
          (fun r hr _ => (Nat.prime_of_mem_primeFactors hr).one_le)
    _ ≤ eulerIndex q a m :=
        Nat.le_of_dvd (by have := three_le_eulerIndex h hq hN hqm; omega)
          (Nat.prod_primeFactors_dvd _)

end OddPerfect

#print axioms OddPerfect.exists_injOn_odd_valuation_half_sigma_of_prime_pow_dvd
#print axioms
  OddPerfect.prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_half_sigma
#print axioms
  OddPerfect.prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_eulerIndex
#print axioms OddPerfect.prod_two_mul_prime_pow_add_one_le_eulerIndex
