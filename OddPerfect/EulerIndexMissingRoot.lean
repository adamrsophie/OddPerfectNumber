import OddPerfect.EulerIndexOmegaSigned
import OddPerfect.EulerIndexDebit

/-!
# Valuation costs for primes absent from the Euler index

Setting: N = q^a m^2 odd perfect in Euler form, J the Euler index and H = σ(q^a)/2, so that
H J = m^2. An ordinary prime p that does not divide J has its whole power in H. When p does not
divide q - 1, lifting the exponent bounds that power by a constant plus the valuation of p in
(a + 1)/2, and the landed signed count charges that valuation twice against the number of prime
factors of J. For an odd prime r dividing q + 1 the constant is the valuation of r in q + 1. So
such a prime is in J or its absence costs twice (its exponent minus the constant) prime factors
of J; absent primes pay jointly. The constant cannot be dropped: for q = 17, a = 1 one has H = 9,
and the prime 3 has its whole even power in H at no cost. Statements about a hypothetical odd
perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma mroot_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 :=
  fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

private lemma mroot_not_dvd_pred {q r : ℕ} (hq : 1 ≤ q) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrq : r ∣ q + 1) : ¬ r ∣ q - 1 := by
  intro hd
  have htwo := Nat.dvd_sub hrq hd
  rw [show q + 1 - (q - 1) = 2 by omega] at htwo
  exact mroot_not_dvd_two hr hr2 htwo

private lemma mroot_emultiplicity_eq {p t : ℕ} (hp : p.Prime) (ht : t ≠ 0) :
    emultiplicity p t = ↑(t.factorization p) := by
  have hb (k : ℕ) : (↑k ≤ emultiplicity p t) ↔ k ≤ t.factorization p := by
    have hd : p ^ k ∣ t ↔ ↑k ≤ emultiplicity p t := pow_dvd_iff_le_emultiplicity
    exact hd.symm.trans (hp.pow_dvd_iff_le_factorization ht)
  generalize emultiplicity p t = v at hb ⊢
  induction v using ENat.recTopCoe with
  | top =>
      have hk := (hb (t.factorization p + 1)).mp le_top
      omega
  | coe k =>
      have hkt : k ≤ t.factorization p := (hb k).mp le_rfl
      have htk : t.factorization p ≤ k := by
        have hle := (hb (t.factorization p)).mpr le_rfl
        exact_mod_cast hle
      exact_mod_cast (le_antisymm hkt htk)

/-- For an odd prime dividing `q + 1`, the valuation of `q ^ (2 * n) - 1` is the valuation
of `q + 1` plus the valuation of `n`.
Restricted result; no published source was checked; novelty not verified. -/
theorem factorization_pow_two_mul_sub_one_of_dvd_succ {q r n : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hrq : r ∣ q + 1) (hn : n ≠ 0) :
    (q ^ (2 * n) - 1).factorization r = (q + 1).factorization r + n.factorization r := by
  have hq : 1 < q := by
    by_contra hq
    have hsmall : q = 0 ∨ q = 1 := by omega
    rcases hsmall with rfl | rfl
    · exact hr.one_lt.ne' (Nat.dvd_one.mp hrq)
    · exact mroot_not_dvd_two hr hr2 hrq
  have hq2 : 1 < q ^ 2 := Nat.one_lt_pow two_ne_zero hq
  have hprod : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have hq' : q - 1 + 1 = q := Nat.sub_add_cancel hq.le
    have he : q ^ 2 = (q - 1) * (q + 1) + 1 := calc
      q ^ 2 = (q - 1 + 1) ^ 2 := congrArg (fun t : ℕ => t ^ 2) hq'.symm
      _ = (q - 1) * (q - 1 + 1 + 1) + 1 := by ring
      _ = (q - 1) * (q + 1) + 1 := by rw [hq']
    omega
  have hdiv : r ∣ q ^ 2 - 1 := by
    rw [hprod]
    exact hrq.mul_left _
  have hnd : ¬ r ∣ q ^ 2 := fun hd =>
    hr.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (hr.dvd_of_dvd_pow hd)).mp hrq))
  have hOdd : Odd r := by
    have hnd : ¬ 2 ∣ r := fun hd =>
      hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd).symm
    exact Nat.odd_iff.mpr (by omega)
  have hbase : q ^ 2 - 1 ≠ 0 := by omega
  have hpower : (q ^ 2) ^ n - 1 ≠ 0 := by
    have := Nat.one_lt_pow hn hq2
    omega
  have he : emultiplicity r ((q ^ 2) ^ n - 1 ^ n) =
      emultiplicity r (q ^ 2 - 1) + emultiplicity r n := by
    apply Nat.emultiplicity_pow_sub_pow
    all_goals assumption
  rw [one_pow, mroot_emultiplicity_eq hr hpower, mroot_emultiplicity_eq hr hbase,
    mroot_emultiplicity_eq hr hn] at he
  have hval : ((q ^ 2) ^ n - 1).factorization r =
      (q ^ 2 - 1).factorization r + n.factorization r := by exact_mod_cast he
  rw [pow_mul, hval, hprod, Nat.factorization_mul (by omega : q - 1 ≠ 0) (Nat.succ_ne_zero q),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (mroot_not_dvd_pred hq.le hr hr2 hrq),
    zero_add]

private lemma mroot_odd_exponent {N q a m : ℕ} (h : OddPerfect N)
    (hN : N = q ^ a * m ^ 2) : Odd a := by
  rcases Nat.even_or_odd a with ⟨j, hj⟩ | ho
  · exact absurd ⟨q ^ j * m, by rw [hN, hj]; ring⟩ (not_isSquare h)
  · exact ho

private lemma mroot_succ_eq_twice_half {a : ℕ} (ha : Odd a) :
    a + 1 = 2 * ((a + 1) / 2) := by
  obtain ⟨j, hj⟩ := ha
  omega

private lemma mroot_factorization_at_special {N q a m : ℕ} (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : N.factorization q = a := by
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
    Finsupp.smul_apply, hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqm]
  simp

private lemma mroot_sigma_mul_pred {q : ℕ} (hq : q.Prime) (a : ℕ) :
    σ 1 (q ^ a) * (q - 1) = q ^ (a + 1) - 1 := by
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_lt.le
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, q ^ i) * (q - 1) + 1 = q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, add_right_comm, ih, pow_succ q n]
        calc
          q ^ n + q ^ n * (q - 1) = q ^ n * (q - 1 + 1) := by ring
          _ = q ^ n * q := by rw [hq1]
  rw [sigma_one_apply_prime_pow hq]
  have hs := hsum (a + 1)
  omega

private lemma mroot_factorization_le_succ_power {N q a m p : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime) (hpm : p ∣ m)
    (hpJ : ¬ p ∣ eulerIndex q a m) :
    N.factorization p ≤ (q ^ (a + 1) - 1).factorization p := by
  have htwo : 2 ∣ σ 1 (q ^ a) := by
    have hd : 2 ∣ σ 1 (q ^ a) * eulerIndex q a m := by
      rw [sigma_special_mul_eulerIndex h hq hN hqm]
      exact dvd_mul_right 2 (m ^ 2)
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with hs | hi
    · exact hs
    · obtain ⟨j, hj⟩ := odd_eulerIndex h hq hN hqm
      obtain ⟨i, hi⟩ := hi
      exfalso
      omega
  have hd := (pow_factorization_dvd_half_sigma_special h hq hN hqm hp hpm hpJ).trans
    (Nat.div_dvd_of_dvd htwo)
  have hpow : 1 < q ^ (a + 1) := Nat.one_lt_pow (Nat.succ_ne_zero a) hq.one_lt
  apply (hp.pow_dvd_iff_le_factorization (by omega : q ^ (a + 1) - 1 ≠ 0)).mp
  rw [← mroot_sigma_mul_pred hq a]
  exact hd.mul_right _

private lemma mroot_factorization_le_of_not_pow_dvd {p t c : ℕ} (hp : p.Prime)
    (ht : t ≠ 0) (hc : ¬ p ^ (c + 1) ∣ t) : t.factorization p ≤ c := by
  have hn := mt (hp.pow_dvd_iff_le_factorization ht).mpr hc
  omega

private lemma mroot_sum_counts_le_length (T : Finset ℕ) (xs : List ℕ) :
    ∑ p ∈ T, xs.count p ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hadd (p : ℕ) : (x :: xs).count p = xs.count p + (if p = x then 1 else 0) := by
        rw [List.count_cons]
        by_cases he : p = x
        · subst p
          simp +arith
        · have hne : x ≠ p := fun h => he h.symm
          simp_all
      have hone : (∑ p ∈ T, if p = x then 1 else 0) ≤ 1 := by
        by_cases hx : x ∈ T
        · have he : (∑ p ∈ T, if p = x then 1 else 0) = 1 := calc
            _ = (if x = x then 1 else 0) :=
              Finset.sum_eq_single x (fun p _ hp => by simp [hp]) (fun h => (h hx).elim)
            _ = 1 := by simp
          exact he.le
        · have he : (∑ p ∈ T, if p = x then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro p hp
            have hne : p ≠ x := fun h => hx (h ▸ hp)
            simp [hne]
          exact he.le.trans (Nat.zero_le 1)
      calc
        _ = (∑ p ∈ T, xs.count p) + (∑ p ∈ T, if p = x then 1 else 0) := by
          simp only [hadd, Finset.sum_add_distrib]
        _ ≤ (x :: xs).length := Nat.add_le_add ih hone

private lemma mroot_sum_two_mul_sub_le_card {N q a m : ℕ} {T : Finset ℕ} {c : ℕ → ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : ∀ p ∈ T, ¬ p ∣ q - 1 ∧
      N.factorization p ≤ c p + ((a + 1) / 2).factorization p) :
    ∑ p ∈ T, 2 * (N.factorization p - c p) ≤ (eulerIndex q a m).primeFactors.card := by
  let L := (a + 1) / 2
  let U := L.primeFactors.filter (fun p => ¬ p ∣ q - 1)
  have hsum : (∑ p ∈ T, (N.factorization p - c p)) ≤ ∑ p ∈ T, L.factorization p := by
    apply Finset.sum_le_sum
    intro p hp
    have hv : N.factorization p ≤ c p + L.factorization p := (hT p hp).2
    omega
  have homega : (∑ p ∈ T, L.factorization p) ≤ cardFactors L := by
    simpa only [Nat.primeFactorsList_count_eq, ArithmeticFunction.cardFactors_apply] using
      mroot_sum_counts_le_length T L.primeFactorsList
  have hsum_inter : (∑ p ∈ T ∩ U, L.factorization p) = ∑ p ∈ T, L.factorization p := by
    apply Finset.sum_subset (fun p hp => (Finset.mem_inter.mp hp).1)
    intro p hp hpu
    by_contra hval
    have hpL : p ∈ L.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hval
    have hpU : p ∈ U := Finset.mem_filter.mpr ⟨hpL, (hT p hp).1⟩
    exact hpu (Finset.mem_inter.mpr ⟨hp, hpU⟩)
  have hsigned : (∑ p ∈ T, L.factorization p) ≤ ∑ p ∈ U, L.factorization p := by
    rw [← hsum_inter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => (Finset.mem_inter.mp hp).2) (fun _ _ _ => Nat.zero_le _)
  have hcard : cardFactors L + (∑ p ∈ U, L.factorization p) ≤
      (eulerIndex q a m).primeFactors.card :=
    (cardFactors_add_signed_le_card_odd_valuation_eulerIndex h hq hN hqm).trans
      (Finset.card_filter_le _ _)
  rw [← Finset.mul_sum, two_mul]
  exact (Nat.add_le_add (hsum.trans homega) (hsum.trans hsigned)).trans hcard

/-- For a set of odd primes dividing `q + 1` and absent from the Euler index, the costs above
their valuation caps in `q + 1` add together.
Restricted result; no published source was checked; novelty not verified. -/
theorem sum_two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex {N q a m : ℕ}
    {T : Finset ℕ} {c : ℕ → ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hT : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ∣ q + 1 ∧ ¬ r ^ (c r + 1) ∣ q + 1 ∧
      ¬ r ∣ eulerIndex q a m) :
    ∑ r ∈ T, 2 * (N.factorization r - c r) ≤ (eulerIndex q a m).primeFactors.card := by
  have ha := mroot_odd_exponent h hN
  have ha' := mroot_succ_eq_twice_half ha
  have hL : (a + 1) / 2 ≠ 0 := by omega
  have hodd : Odd (N.factorization q) := (mroot_factorization_at_special hq hN hqm) ▸ ha
  apply mroot_sum_two_mul_sub_le_card h hq hN hqm
  intro r hrT
  obtain ⟨hr, hr2, hrq, hc, hrJ⟩ := hT r hrT
  obtain ⟨hrN, hrne⟩ := prime_dvd_of_dvd_succ_special h hq hodd hr hr2 hrq
  have hrm : r ∣ m := by
    rw [hN] at hrN
    rcases (Nat.Prime.dvd_mul hr).mp hrN with hd | hd
    · exact (hrne ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd))).elim
    · exact hr.dvd_of_dvd_pow hd
  have hv := mroot_factorization_le_succ_power h hq hN hqm hr hrm hrJ
  have he : (q ^ (a + 1) - 1).factorization r =
      (q + 1).factorization r + ((a + 1) / 2).factorization r :=
    (congrArg (fun k : ℕ => (q ^ k - 1).factorization r) ha').trans
      (factorization_pow_two_mul_sub_one_of_dvd_succ hr hr2 hrq hL)
  rw [he] at hv
  have hcap := mroot_factorization_le_of_not_pow_dvd hr (Nat.succ_ne_zero q) hc
  exact ⟨mroot_not_dvd_pred hq.one_lt.le hr hr2 hrq,
    hv.trans (Nat.add_le_add_right hcap _)⟩

/-- An odd prime dividing `q + 1` and absent from the Euler index costs twice the part of its
exponent in `N` above the given cap.
Restricted result; no published source was checked; novelty not verified. -/
theorem two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex {N q a m r c : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ∣ q + 1) (hc : ¬ r ^ (c + 1) ∣ q + 1)
    (hrJ : ¬ r ∣ eulerIndex q a m) :
    2 * (N.factorization r - c) ≤ (eulerIndex q a m).primeFactors.card := by
  have hb := sum_two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex
    (T := {r}) (c := fun _ => c) h hq hN hqm (by
      intro p hp
      have he : p = r := Finset.mem_singleton.mp hp
      subst p
      exact ⟨hr, hr2, hrq, hc, hrJ⟩)
  simpa only [Finset.sum_singleton] using hb

/-- Ordinary primes absent from the Euler index have a joint cost above their caps in the
Fermat power differences, provided they do not divide `q - 1`.
Restricted result; no published source was checked; novelty not verified. -/
theorem sum_two_mul_sub_le_card_of_not_dvd_eulerIndex {N q a m : ℕ} {T : Finset ℕ}
    {c : ℕ → ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : ∀ p ∈ T, p.Prime ∧ p ∣ m ∧ ¬ p ∣ q - 1 ∧
      ¬ p ^ (c p + 1) ∣ q ^ (p - 1) - 1 ∧ ¬ p ∣ eulerIndex q a m) :
    ∑ p ∈ T, 2 * (N.factorization p - c p) ≤ (eulerIndex q a m).primeFactors.card := by
  have ha := mroot_succ_eq_twice_half (mroot_odd_exponent h hN)
  have hL : (a + 1) / 2 ≠ 0 := by omega
  apply mroot_sum_two_mul_sub_le_card h hq hN hqm
  intro p hpT
  obtain ⟨hp, hpm, hpred, hc, hpJ⟩ := hT p hpT
  have hpN : p ∣ N := by
    rw [hN]
    exact (hpm.trans (dvd_pow_self m two_ne_zero)).mul_left _
  have hp2 : p ≠ 2 := fun he => h.not_two_dvd (he ▸ hpN)
  have hpq : ¬ p ∣ q := fun hd => hqm ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd ▸ hpm)
  have hv := (mroot_factorization_le_succ_power h hq hN hqm hp hpm hpJ).trans
    (factorization_pow_sub_one_le hp hp2 hpq (Nat.succ_ne_zero a))
  have hfac : (a + 1).factorization p = ((a + 1) / 2).factorization p := calc
    (a + 1).factorization p = (2 * ((a + 1) / 2)).factorization p :=
      congrArg (fun t : ℕ => t.factorization p) ha
    _ = ((a + 1) / 2).factorization p := by
      rw [Nat.factorization_mul two_ne_zero hL, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (mroot_not_dvd_two hp hp2), zero_add]
  have hF : q ^ (p - 1) - 1 ≠ 0 := by
    have hp1 := hp.one_lt
    have := Nat.one_lt_pow (by omega : p - 1 ≠ 0) hq.one_lt
    omega
  have hcap := mroot_factorization_le_of_not_pow_dvd hp hF hc
  rw [hfac] at hv
  exact ⟨hpred, hv.trans (Nat.add_le_add_right hcap _)⟩

/-- An odd prime dividing `q + 1` belongs to the Euler index if its absence would cost more
than the total number of prime factors of the index.
Restricted result; no published source was checked; novelty not verified. -/
theorem dvd_eulerIndex_of_dvd_succ_of_card_lt {N q a m r c : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrq : r ∣ q + 1) (hc : ¬ r ^ (c + 1) ∣ q + 1)
    (hlt : (eulerIndex q a m).primeFactors.card < 2 * (N.factorization r - c)) :
    r ∣ eulerIndex q a m := by
  by_contra hrJ
  exact (not_le_of_gt hlt)
    (two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex h hq hN hqm hr hr2 hrq hc hrJ)

/-- Count disjoint root primes in addition to a known subset of the Euler index, using either
their membership or the cost of a missing root.
Restricted result; no published source was checked; novelty not verified. -/
theorem add_card_le_card_primeFactors_eulerIndex_of_roots {N q a m B : ℕ} {S T : Finset ℕ}
    {c : ℕ → ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hS : S ⊆ (eulerIndex q a m).primeFactors) (hB : B ≤ S.card) (hST : Disjoint S T)
    (hT : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ∣ q + 1 ∧ ¬ r ^ (c r + 1) ∣ q + 1 ∧
      B + T.card ≤ 2 * (N.factorization r - c r)) :
    B + T.card ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hex : ∃ r ∈ T, ¬ r ∣ eulerIndex q a m
  · obtain ⟨r, hrT, hrJ⟩ := hex
    obtain ⟨hr, hr2, hrq, hc, hb⟩ := hT r hrT
    exact hb.trans (two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex
      h hq hN hqm hr hr2 hrq hc hrJ)
  · have hJ : eulerIndex q a m ≠ 0 := by
      have := three_le_eulerIndex h hq hN hqm
      omega
    have hsub : T ⊆ (eulerIndex q a m).primeFactors := by
      intro r hrT
      refine Nat.mem_primeFactors.mpr ⟨(hT r hrT).1, ?_, hJ⟩
      by_contra hrJ
      exact hex ⟨r, hrT, hrJ⟩
    have hcard := Finset.card_le_card (Finset.union_subset hS hsub)
    rw [Finset.card_union_of_disjoint hST] at hcard
    exact (Nat.add_le_add_right hB _).trans hcard

private lemma mroot_sub_one_le_of_dvd_succ {l e : ℕ} (hd : l ∣ e + 1) : l - 1 ≤ e := by
  have hle := Nat.le_of_dvd (Nat.succ_pos e) hd
  omega

/-- A divisor of the successor of the exponent gives a lower bound for the cost of omitting
an odd prime dividing `q + 1` from the Euler index.
Restricted result; no published source was checked; novelty not verified. -/
theorem two_mul_sub_le_card_of_common_index_of_dvd_succ {N q a m l r c : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ∣ q + 1) (hc : ¬ r ^ (c + 1) ∣ q + 1)
    (hdiv : l ∣ N.factorization r + 1) (hrJ : ¬ r ∣ eulerIndex q a m) :
    2 * (l - 1 - c) ≤ (eulerIndex q a m).primeFactors.card := by
  have hl := mroot_sub_one_le_of_dvd_succ hdiv
  have hb := two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex
    h hq hN hqm hr hr2 hrq hc hrJ
  omega

/-- A common divisor of the successors of the root exponents suffices to count the roots
along with a disjoint subset of prime factors of the Euler index.
Restricted result; no published source was checked; novelty not verified. -/
theorem add_card_le_card_primeFactors_eulerIndex_of_common_index_of_roots
    {N q a m l B : ℕ} {S T : Finset ℕ} {c : ℕ → ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hS : S ⊆ (eulerIndex q a m).primeFactors) (hB : B ≤ S.card) (hST : Disjoint S T)
    (hT : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ∣ q + 1 ∧ ¬ r ^ (c r + 1) ∣ q + 1 ∧
      l ∣ N.factorization r + 1 ∧ B + T.card ≤ 2 * (l - 1 - c r)) :
    B + T.card ≤ (eulerIndex q a m).primeFactors.card := by
  apply add_card_le_card_primeFactors_eulerIndex_of_roots (c := c) h hq hN hqm hS hB hST
  intro r hrT
  obtain ⟨hr, hr2, hrq, hc, hdiv, hb⟩ := hT r hrT
  have hl := mroot_sub_one_le_of_dvd_succ hdiv
  exact ⟨hr, hr2, hrq, hc, by omega⟩

end OddPerfect

#print axioms OddPerfect.factorization_pow_two_mul_sub_one_of_dvd_succ
#print axioms OddPerfect.sum_two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex
#print axioms OddPerfect.two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex
#print axioms OddPerfect.sum_two_mul_sub_le_card_of_not_dvd_eulerIndex
#print axioms OddPerfect.dvd_eulerIndex_of_dvd_succ_of_card_lt
#print axioms OddPerfect.add_card_le_card_primeFactors_eulerIndex_of_roots
#print axioms OddPerfect.two_mul_sub_le_card_of_common_index_of_dvd_succ
#print axioms OddPerfect.add_card_le_card_primeFactors_eulerIndex_of_common_index_of_roots
