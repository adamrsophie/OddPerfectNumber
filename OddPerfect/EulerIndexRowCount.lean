import OddPerfect.EulerIndexExponentBound

/-!
# The number of prime factors through the number of prime factors of the Euler index

Let `N = q ^ a * m ^ 2` be an odd perfect number in Euler's form, with `q` the special prime and
`q ∤ m`, and let `J = eulerIndex q a m`, so that `σ(m ^ 2) = q ^ a J` and `J ∣ m ^ 2`. Let `o`
be the number of prime factors of `J` of odd valuation in `J`.

* `ω(N) ≤ 1 + Ω(J) + min(a, ω(J) + o / 2)`. The ordinary primes `p` split into three classes:
  rows `σ(p ^ e_p)` with a prime factor in `J` (at most `Ω(J)`, since the rows are the
  components of `σ(m ^ 2) = q ^ a J` and each prime factor `r` of `J` is counted at most
  `v_r(J)` times), and rows that are powers of `q` with `p ∣ J` or with `p ∤ J` (together at
  most `a`, since every such row contributes at least one factor `q` to `σ(m ^ 2)`; separately
  at most `ω(J)` and `o / 2`).
* For a squarefree Euler index: `ω(N) ≤ 1 + 2 ω(J) + ω(J) / 2`.

These bound the number of prime factors of `N` by quantities of the Euler index; nothing is
excluded. Restricted result; no published source was checked; novelty not verified. The odd
perfect number conjecture remains open.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- `σ(p ^ v_p(n))` divides `σ(n)`. -/
private lemma rc_sigma_component_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    σ 1 (p ^ n.factorization p) ∣ σ 1 n := by
  have hcop := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  calc σ 1 (ordProj[p] n) ∣ σ 1 (ordProj[p] n) * σ 1 (ordCompl[p] n) := dvd_mul_right _ _
    _ = σ 1 (ordProj[p] n * ordCompl[p] n) :=
      (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
    _ = σ 1 n := by rw [Nat.ordProj_mul_ordCompl_eq_self]

/-- `σ(p ^ (j + 1)) = 1 + p σ(p ^ j)`. -/
private lemma rc_sigma_succ_mul {p : ℕ} (hp : p.Prime) (j : ℕ) :
    σ 1 (p ^ (j + 1)) = 1 + p * σ 1 (p ^ j) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
    Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

/-- The `p`-adic valuation is the exponent in the factorization. -/
private lemma rc_pv {p n : ℕ} (hp : p.Prime) : padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def _ hp]

/-- Outside the special prime, the exponent in `N` is the exponent in `m ^ 2`. -/
private lemma rc_fac_ne {N q a m p : ℕ} (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hm : m ≠ 0)
    (hpq : p ≠ q) : N.factorization p = (m ^ 2).factorization p := by
  rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm), Finsupp.add_apply,
    Nat.factorization_pow, hq.factorization]
  simp [Ne.symm hpq]

/-- The exponent of a prime `r` in `σ(n)` is the sum of its exponents in the rows. -/
private lemma rc_fac_sigma_eq_sum {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    (σ 1 n).factorization r =
      ∑ p ∈ n.primeFactors, (σ 1 (p ^ n.factorization p)).factorization r := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ hn, Finsupp.prod,
    Nat.support_factorization,
    Nat.factorization_prod (fun p hp =>
      (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'),
    Finset.sum_apply']

/-- Class (c): an ordinary prime `p` with `σ(p ^ e) = q ^ w`, `e ≥ 2` and `v_p(σ(q ^ a)) = e`
divides `L = (a + 1) / 2`, twice or without dividing `q - 1`. -/
private lemma rc_class_c {q a p e w : ℕ} (hq : q.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpq : p ≠ q) (ha : Odd a) (he : 2 ≤ e) (hv : (σ 1 (q ^ a)).factorization p = e)
    (hw : q ^ w = σ 1 (p ^ e)) :
    2 ≤ ((a + 1) / 2).factorization p ∨
      (1 ≤ ((a + 1) / 2).factorization p ∧ ¬ p ∣ q - 1) := by
  have hF : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, rfl⟩ := ha
  have hL : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  rw [hL]
  have hL2 : 2 * t + 1 + 1 = 2 * (t + 1) := by ring
  have hfL : (2 * t + 1 + 1).factorization p = (t + 1).factorization p := by
    rw [hL2, Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd
        (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)), zero_add]
  have hdvd : p ∣ σ 1 (q ^ (2 * t + 1)) := Nat.dvd_of_factorization_pos (by omega)
  have hiff := (dvd_sigma_prime_pow_iff hq hp (Ne.symm hpq)).mp hdvd
  by_cases h1 : orderOf (q : ZMod p) = 1
  · left
    have hc : (q : ZMod p) = 1 := orderOf_eq_one_iff.mp h1
    have hqp : q % p = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' q 1 p).mp (by simpa using hc)
      rwa [Nat.mod_eq_of_lt hp.one_lt] at this
    have := padicValNat_sigma_of_mod_eq_one (a := 2 * t + 1) hq hp hp2 hqp
    rw [rc_pv hp, rc_pv hp, hv, hfL] at this
    omega
  · right
    simp only [h1, ↓reduceIte] at hiff
    have hd0 : orderOf (q : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hiff
      omega
    have h1' : 1 < orderOf (q : ZMod p) := by omega
    have key := padicValNat_sigma_prime_pow_of_orderOf_dvd hq hp hp2 (Ne.symm hpq) h1' hiff
    rw [rc_pv hp, rc_pv hp, rc_pv hp, hv] at key
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 2 := ⟨e - 2, by omega⟩
    have hs1 := rc_sigma_succ_mul hp (j + 1)
    have hs2 := rc_sigma_succ_mul hp j
    have hqw : q ^ w - 1 = p * (p * σ 1 (p ^ j) + 1) := by
      rw [hw, hs1, hs2, Nat.add_sub_cancel_left]
      ring
    have hqw0 : q ^ w - 1 ≠ 0 := by
      rw [hqw]
      exact mul_ne_zero hp.ne_zero (by omega)
    have hfw : (q ^ w - 1).factorization p = 1 := by
      rw [hqw, Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
        hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd]
      intro hd
      have h0 := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hp.one_lt] at h0
      omega
    have hdw : orderOf (q : ZMod p) ∣ w := by
      apply orderOf_dvd_of_pow_eq_one
      have e1 : q ^ w = p * (p * σ 1 (p ^ j) + 1) + 1 := by omega
      have : ((q ^ w : ℕ) : ZMod p) = 1 := by
        rw [e1]
        push_cast
        rw [ZMod.natCast_self]
        ring
      exact_mod_cast this
    have hdvd2 : q ^ orderOf (q : ZMod p) - 1 ∣ q ^ w - 1 := by
      obtain ⟨c, hc⟩ := hdw
      rw [hc, pow_mul]
      simpa using Nat.sub_dvd_pow_sub_pow (q ^ orderOf (q : ZMod p)) 1 c
    have hqd0 : q ^ orderOf (q : ZMod p) - 1 ≠ 0 := by
      have := Nat.one_lt_pow hd0 hq.one_lt
      omega
    have hle := Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd hqd0 hqw0).mpr hdvd2) p
    rw [hfw] at hle
    have hpd : p ∣ 2 * t + 1 + 1 :=
      (Nat.dvd_of_factorization_pos (by omega)).trans (Nat.div_dvd_of_dvd hiff)
    refine ⟨?_, ?_⟩
    · rw [← hfL]
      exact (hp.dvd_iff_one_le_factorization (by omega)).mp hpd
    · intro hpq1
      apply h1
      apply orderOf_eq_one_iff.mpr
      have h0 : ((q - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpq1
      rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one, sub_eq_zero] at h0
      exact h0

/-- The row count with the signed count of `OddPerfect.EulerIndexOmegaSigned` as a hypothesis. -/
private lemma rc_card_le_core {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hsg : cardFactors ((a + 1) / 2) +
        ∑ p ∈ ((a + 1) / 2).primeFactors.filter (fun p => ¬ p ∣ q - 1),
          ((a + 1) / 2).factorization p ≤
      ((eulerIndex q a m).primeFactors.filter
        fun t => Odd ((eulerIndex q a m).factorization t)).card) :
    N.primeFactors.card ≤ 1 + cardFactors (eulerIndex q a m) +
      min a ((eulerIndex q a m).primeFactors.card +
        ((eulerIndex q a m).primeFactors.filter
          fun t => Odd ((eulerIndex q a m).factorization t)).card / 2) := by
  classical
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm
  have hsig : σ 1 (m ^ 2) = q ^ a * eulerIndex q a m := sigma_sq_eq_mul_eulerIndex h hq hN hqm
  have hspec : σ 1 (q ^ a) * eulerIndex q a m = 2 * m ^ 2 :=
    sigma_special_mul_eulerIndex h hq hN hqm
  have hJm : eulerIndex q a m ∣ m ^ 2 := eulerIndex_dvd_sq h hq hN hqm
  have hJ0 : eulerIndex q a m ≠ 0 := by
    intro e
    rw [e, mul_zero] at hsig
    exact (sigma_pos 1 _ hm2).ne' hsig
  have hqa0 : q ^ a ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hqJ : ¬ q ∣ eulerIndex q a m := fun hd => hqm (hq.dvd_of_dvd_pow (hd.trans hJm))
  have ha : Odd a := by
    rcases Nat.even_or_odd a with ⟨j, hj⟩ | ho
    · exact absurd ⟨q ^ j * m, by rw [hN, hj]; ring⟩ (not_isSquare h)
    · exact ho
  have hm2N : m ^ 2 ∣ N := by rw [hN]; exact dvd_mul_left _ _
  have hmN : m ∣ N := (dvd_pow_self m two_ne_zero).trans hm2N
  have hord : ∀ p ∈ m.primeFactors, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∈ N.primeFactors ∧
      N.factorization p = (m ^ 2).factorization p ∧ 2 ≤ N.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have hpq : p ≠ q := by rintro rfl; exact hqm hpm
    have hpN : p ∣ N := hpm.trans hmN
    have hp2 : p ≠ 2 := by rintro rfl; exact h.not_two_dvd hpN
    have hf := rc_fac_ne hq hN hm hpq
    have hf2 : (m ^ 2).factorization p = 2 * m.factorization p := by
      simp [Nat.factorization_pow]
    have hpos : 0 < m.factorization p := hpp.factorization_pos_of_dvd hm hpm
    exact ⟨hpp, hp2, hpq, Nat.mem_primeFactors.mpr ⟨hpp, hpN, h.ne_zero⟩, hf, by omega⟩
  have hNm : N.primeFactors.card ≤ m.primeFactors.card + 1 := by
    have hsub : N.primeFactors ⊆ insert q m.primeFactors := by
      intro x hx
      have hxp := Nat.prime_of_mem_primeFactors hx
      have hxN := Nat.dvd_of_mem_primeFactors hx
      rw [hN] at hxN
      rw [Finset.mem_insert]
      rcases (Nat.Prime.dvd_mul hxp).mp hxN with e | e
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hxp hq).mp (hxp.dvd_of_dvd_pow e))
      · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hxp, hxp.dvd_of_dvd_pow e, hm⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  -- the ledger of `σ(m ^ 2)` over the rows
  have hpf2 : (m ^ 2).primeFactors = m.primeFactors := Nat.primeFactors_pow_succ m 1
  have hledger : ∀ r, (q ^ a * eulerIndex q a m).factorization r =
      ∑ p ∈ m.primeFactors, (σ 1 (p ^ N.factorization p)).factorization r := by
    intro r
    rw [← hsig, rc_fac_sigma_eq_sum hm2 r, hpf2]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hord p hp).2.2.2.2.1]
  have hrow_dvd : ∀ p ∈ m.primeFactors, ∀ s, s ∣ σ 1 (p ^ N.factorization p) →
      s ∣ q ^ a * eulerIndex q a m := by
    intro p hp s hs
    rw [← hsig]
    rw [(hord p hp).2.2.2.2.1] at hs
    exact hs.trans (rc_sigma_component_dvd hm2 (hord p hp).1)
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = m.primeFactors.filter
      (fun p => ∃ r ∈ (eulerIndex q a m).primeFactors, r ∣ σ 1 (p ^ N.factorization p)) :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, R = m.primeFactors.filter
      (fun p => ¬ ∃ r ∈ (eulerIndex q a m).primeFactors, r ∣ σ 1 (p ^ N.factorization p)) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, B = R.filter (fun p => p ∈ (eulerIndex q a m).primeFactors) :=
    ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset ℕ, C = R.filter (fun p => p ∉ (eulerIndex q a m).primeFactors) :=
    ⟨_, rfl⟩
  have hsplit1 : A.card + R.card = m.primeFactors.card := by
    rw [hA, hR]
    exact Finset.card_filter_add_card_filter_not (s := m.primeFactors)
      (fun p => ∃ r ∈ (eulerIndex q a m).primeFactors, r ∣ σ 1 (p ^ N.factorization p))
  have hsplit2 : B.card + C.card = R.card := by
    rw [hB, hC]
    exact Finset.card_filter_add_card_filter_not (s := R)
      (fun p => p ∈ (eulerIndex q a m).primeFactors)
  -- class (a): at most `Ω(J)`
  have hAsub : A ⊆ (eulerIndex q a m).primeFactors.biUnion
      (fun r => m.primeFactors.filter (fun p => r ∣ σ 1 (p ^ N.factorization p))) := by
    intro p hp
    rw [hA, Finset.mem_filter] at hp
    obtain ⟨hpm, r, hr, hrd⟩ := hp
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hpm, hrd⟩⟩
  have hAcard : A.card ≤ cardFactors (eulerIndex q a m) := by
    refine (Finset.card_le_card hAsub).trans (Finset.card_biUnion_le.trans ?_)
    calc _ ≤ ∑ r ∈ (eulerIndex q a m).primeFactors, (eulerIndex q a m).factorization r := by
          apply Finset.sum_le_sum
          intro r hr
          have hrp := Nat.prime_of_mem_primeFactors hr
          have hrq : r ≠ q := by
            rintro rfl
            exact hqJ (Nat.dvd_of_mem_primeFactors hr)
          have hrqa : ¬ r ∣ q ^ a := fun hd =>
            hrq ((Nat.prime_dvd_prime_iff_eq hrp hq).mp (hrp.dvd_of_dvd_pow hd))
          have hJr : (eulerIndex q a m).factorization r =
              ∑ p ∈ m.primeFactors, (σ 1 (p ^ N.factorization p)).factorization r := by
            rw [← hledger r, Nat.factorization_mul hqa0 hJ0, Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hrqa, zero_add]
          rw [hJr]
          calc _ = ∑ p ∈ m.primeFactors.filter
                  (fun p => r ∣ σ 1 (p ^ N.factorization p)), 1 := Finset.card_eq_sum_ones _
            _ ≤ ∑ p ∈ m.primeFactors.filter
                  (fun p => r ∣ σ 1 (p ^ N.factorization p)),
                  (σ 1 (p ^ N.factorization p)).factorization r := by
                apply Finset.sum_le_sum
                intro p hp
                rw [Finset.mem_filter] at hp
                have hpp := Nat.prime_of_mem_primeFactors hp.1
                exact hrp.factorization_pos_of_dvd
                  (sigma_pos 1 _ (pow_ne_zero _ hpp.ne_zero)).ne' hp.2
            _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = cardFactors (eulerIndex q a m) := by
          rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  -- rows that are powers of `q`
  have hRq : ∀ p ∈ R, ∀ s, s.Prime → s ∣ σ 1 (p ^ N.factorization p) → s = q := by
    intro p hp s hs hsd
    rw [hR, Finset.mem_filter] at hp
    rcases (Nat.Prime.dvd_mul hs).mp (hrow_dvd p hp.1 s hsd) with e | e
    · exact (Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow e)
    · exact absurd ⟨s, Nat.mem_primeFactors.mpr ⟨hs, e, hJ0⟩, hsd⟩ hp.2
  -- classes (b) and (c) together: at most `a`
  have hRcard : R.card ≤ a := by
    have hRm : R ⊆ m.primeFactors := by rw [hR]; exact Finset.filter_subset _ _
    have hJq : (eulerIndex q a m).factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hqJ
    have hqa : (q ^ a * eulerIndex q a m).factorization q = a := by
      rw [Nat.factorization_mul hqa0 hJ0, Finsupp.add_apply, hJq, Nat.factorization_pow,
        hq.factorization]
      simp
    calc R.card = ∑ p ∈ R, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ p ∈ R, (σ 1 (p ^ N.factorization p)).factorization q := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpp, -, -, -, -, he⟩ := hord p (hRm hp)
          obtain ⟨j, hj⟩ : ∃ j, N.factorization p = j + 1 := ⟨N.factorization p - 1, by omega⟩
          have hrow0 : σ 1 (p ^ N.factorization p) ≠ 0 :=
            (sigma_pos 1 _ (pow_ne_zero _ hpp.ne_zero)).ne'
          have hrow1 : σ 1 (p ^ N.factorization p) ≠ 1 := by
            rw [hj, rc_sigma_succ_mul hpp j]
            have : 0 < p * σ 1 (p ^ j) :=
              Nat.mul_pos hpp.pos (sigma_pos 1 _ (pow_ne_zero j hpp.ne_zero))
            omega
          obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd hrow1
          have hsq := hRq p hp s hs hsd
          rw [← hsq]
          exact hs.factorization_pos_of_dvd hrow0 hsd
      _ ≤ ∑ p ∈ m.primeFactors, (σ 1 (p ^ N.factorization p)).factorization q :=
          Finset.sum_le_sum_of_subset hRm
      _ = a := by rw [← hledger q, hqa]
  -- class (b)
  have hBcard : B.card ≤ (eulerIndex q a m).primeFactors.card := by
    rw [hB]
    exact Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2
  -- class (c)
  have hCg : ∀ p ∈ C, p ∈ ((a + 1) / 2).primeFactors ∧
      2 ≤ ((a + 1) / 2).factorization p +
        (if ¬ p ∣ q - 1 then ((a + 1) / 2).factorization p else 0) := by
    intro p hp
    have hpR : p ∈ R := by rw [hC] at hp; exact (Finset.mem_filter.mp hp).1
    rw [hC, hR, Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨⟨hpm, -⟩, hpJ⟩ := hp
    obtain ⟨hpp, hp2, hpq, -, -, he⟩ := hord p hpm
    have hpJ' : ¬ p ∣ eulerIndex q a m := fun hd => hpJ (Nat.mem_primeFactors.mpr ⟨hpp, hd, hJ0⟩)
    have hp2' : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hd)
    have hv : (σ 1 (q ^ a)).factorization p = N.factorization p := by
      have h1 : (σ 1 (q ^ a) * eulerIndex q a m).factorization p =
          (2 * m ^ 2).factorization p := by rw [hspec]
      rw [Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne' hJ0,
        Nat.factorization_mul two_ne_zero hm2, Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpJ', Nat.factorization_eq_zero_of_not_dvd hp2'] at h1
      rw [(hord p hpm).2.2.2.2.1]
      omega
    have hrow0 : σ 1 (p ^ N.factorization p) ≠ 0 :=
      (sigma_pos 1 _ (pow_ne_zero _ hpp.ne_zero)).ne'
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hrow0 (p := q)
      (fun {s} hs hsd => hRq p hpR s hs hsd)
    have hcl := rc_class_c hq hpp hp2 hpq ha he hv hpow.symm
    have hL0 : (a + 1) / 2 ≠ 0 := by obtain ⟨t, ht⟩ := ha; omega
    refine ⟨?_, ?_⟩
    · have : 1 ≤ ((a + 1) / 2).factorization p := by rcases hcl with h' | h' <;> omega
      exact Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_of_factorization_pos (by omega), hL0⟩
    · rcases hcl with h' | ⟨h', h''⟩
      · split_ifs <;> omega
      · simp only [h'', not_false_eq_true, ↓reduceIte]
        omega
  have hC2 : 2 * C.card ≤ ((eulerIndex q a m).primeFactors.filter
      fun t => Odd ((eulerIndex q a m).factorization t)).card := by
    have hsub : C ⊆ ((a + 1) / 2).primeFactors := fun p hp => (hCg p hp).1
    calc 2 * C.card = ∑ p ∈ C, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ C, (((a + 1) / 2).factorization p +
            (if ¬ p ∣ q - 1 then ((a + 1) / 2).factorization p else 0)) :=
          Finset.sum_le_sum fun p hp => (hCg p hp).2
      _ ≤ ∑ p ∈ ((a + 1) / 2).primeFactors, (((a + 1) / 2).factorization p +
            (if ¬ p ∣ q - 1 then ((a + 1) / 2).factorization p else 0)) :=
          Finset.sum_le_sum_of_subset hsub
      _ = cardFactors ((a + 1) / 2) +
            ∑ p ∈ ((a + 1) / 2).primeFactors.filter (fun p => ¬ p ∣ q - 1),
              ((a + 1) / 2).factorization p := by
          rw [Finset.sum_add_distrib, Finset.sum_filter, cardFactors_eq_sum_factorization,
            Finsupp.sum, Nat.support_factorization]
      _ ≤ _ := hsg
  omega

/-- For every odd perfect number `N = q ^ a * m ^ 2` with special prime `q` and `q ∤ m`, with
Euler index `J` and `o` the number of prime factors of odd valuation in `J`:
`ω(N) ≤ 1 + Ω(J) + min(a, ω(J) + o / 2)`. A bound through quantities of the Euler index only;
nothing is excluded. Restricted result; no published source was checked; novelty not
verified. -/
theorem card_primeFactors_le_cardFactors_eulerIndex {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    N.primeFactors.card ≤ 1 + ArithmeticFunction.cardFactors (eulerIndex q a m) +
      min a ((eulerIndex q a m).primeFactors.card +
        ((eulerIndex q a m).primeFactors.filter
          fun t => Odd ((eulerIndex q a m).factorization t)).card / 2) :=
  rc_card_le_core h hq hN hqm
    (cardFactors_add_signed_le_card_odd_valuation_eulerIndex h hq hN hqm)

/-- For every odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, `q ∤ m` and a
squarefree Euler index `J`: `ω(N) ≤ 1 + 2 ω(J) + ω(J) / 2`. A bound through quantities of the
Euler index only; nothing is excluded. Restricted result; no published source was checked;
novelty not verified. -/
theorem card_primeFactors_le_of_squarefree_eulerIndex {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hsf : Squarefree (eulerIndex q a m)) :
    N.primeFactors.card ≤ 1 + 2 * (eulerIndex q a m).primeFactors.card +
      (eulerIndex q a m).primeFactors.card / 2 := by
  have hb := card_primeFactors_le_cardFactors_eulerIndex h hq hN hqm
  have hJ0 : eulerIndex q a m ≠ 0 := hsf.ne_zero
  have hΩ : cardFactors (eulerIndex q a m) = (eulerIndex q a m).primeFactors.card := by
    rw [← cardDistinctFactors_eq_card_primeFactors]
    exact ((cardDistinctFactors_eq_cardFactors_iff_squarefree hJ0).mpr hsf).symm
  have hfil : ((eulerIndex q a m).primeFactors.filter
      fun t => Odd ((eulerIndex q a m).factorization t)) = (eulerIndex q a m).primeFactors := by
    apply Finset.filter_true_of_mem
    intro t ht
    have hle := hsf.natFactorization_le_one t
    have hpos := (Nat.prime_of_mem_primeFactors ht).factorization_pos_of_dvd hJ0
      (Nat.dvd_of_mem_primeFactors ht)
    have h1 : (eulerIndex q a m).factorization t = 1 := by omega
    rw [h1]
    exact odd_one
  rw [hΩ, hfil] at hb
  omega

end OddPerfect

#print axioms OddPerfect.card_primeFactors_le_cardFactors_eulerIndex
#print axioms OddPerfect.card_primeFactors_le_of_squarefree_eulerIndex
