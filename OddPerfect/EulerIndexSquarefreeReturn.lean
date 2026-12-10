import OddPerfect.EulerIndexSquarefreeTower
import OddPerfect.PureRowsTwoModThree

/-!
# Squarefree Euler index, special prime 2 mod 3: a common prime outside (a + 1)/2 sends to q

Setting: N = q^a m^2 odd perfect, J = σ(m^2)/q^a the Euler index, σ(q^a)/2 = b^2 u with u
squarefree, n = (a + 1)/2. Assume J squarefree and q ≡ 2 mod 3. Split the primes of u into the
primes outside b (their row is r^2 + r + 1, prime to q), the common primes of b and u whose
row is prime to q, and the common primes whose row is divisible by q (the senders). The rows
of the first two kinds are parts of u, so

  (∏ primes of u outside b) (∏ r^(e_r - 1) over common nonsenders) < ∏ common senders.

With the primitive primes of the divisors of a + 1 that are multiples of the largest prime p
of n (they exceed p, so they do not divide n) this gives

  (p + 1)^M < (p + 1)^t rad(n) X^2,

M the number of those divisors, t the number of common primes whose row is a power of q, and
X the product of the common senders outside n. Hence X > 1: some common prime r of b and u
outside n has q ∣ σ(r^(e_r)); then e_r + 1 is not prime to q (q - 1), and r^3 ∣ q^(r-1) - 1.
If 5 ∤ q - 1, then r^2 ∣ b and r^5 ∣ q^(r-1) - 1.

These are necessary conditions. A squarefree Euler index is not excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eisr_sigma_ne_zero {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) ≠ 0 :=
  (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'

private lemma eisr_sigma_special {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    σ 1 (q ^ a) = 2 * (b ^ 2 * u) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have he : σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by omega
  rw [hT] at he
  exact he

private lemma eisr_half_data {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    a + 1 = 2 * ((a + 1) / 2) ∧ Odd ((a + 1) / 2) := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd := Nat.odd_iff.mp ha
  have h4 := (mod_four_special h hq (hqa ▸ ha)).2
  rw [hqa] at h4
  exact ⟨by omega, Nat.odd_iff.mpr (by omega)⟩

private lemma eisr_ne_two_dvd {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : ¬ r ∣ 2 :=
  fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)

private lemma eisr_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma eisr_common_mem {b u r : ℕ} (hb : b ≠ 0) :
    r ∈ (Nat.gcd b u).primeFactors ↔ r.Prime ∧ r ∣ b ∧ r ∣ u := by
  constructor
  · intro hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    exact ⟨Nat.prime_of_mem_primeFactors hr, hd.trans (Nat.gcd_dvd_left b u),
      hd.trans (Nat.gcd_dvd_right b u)⟩
  · rintro ⟨hr, hrb, hru⟩
    have hg : Nat.gcd b u ≠ 0 := by
      intro hz
      exact hb (Nat.eq_zero_of_zero_dvd (hz ▸ Nat.gcd_dvd_left b u))
    exact Nat.mem_primeFactors.mpr ⟨hr, Nat.dvd_gcd hrb hru, hg⟩

private lemma eisr_gcd_filter {b u : ℕ} (hb : b ≠ 0) (hu : u ≠ 0) :
    (Nat.gcd b u).primeFactors = u.primeFactors.filter (fun r => r ∣ b) := by
  ext r
  rw [eisr_common_mem hb, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hr, hrb, hru⟩
    exact ⟨⟨hr, hru, hu⟩, hrb⟩
  · rintro ⟨⟨hr, hru, -⟩, hrb⟩
    exact ⟨hr, hrb, hru⟩

private lemma eisr_factorization_pos {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : n ≠ 0) :
    0 < n.factorization p := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
  exact Nat.pos_of_ne_zero hm

private lemma eisr_val_dvd_iff {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_dvd_iff_le hn

private lemma eisr_common_exponent {N q a m b u r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hr : r.Prime) (hrb : r ∣ b) (hru : r ∣ u) :
    N.factorization r = 2 + 2 * b.factorization r ∧ 4 ≤ N.factorization r := by
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hrm : r ∣ m := hmul.symm ▸ hru.mul_right b
  have hrq : r ≠ q := fun he => hqm (he ▸ hrm)
  have he := factorization_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hr hrq
  have hvu := eisr_factorization_pos hr hru hu0
  have hvu' := hu.natFactorization_le_one r
  have hvb := eisr_factorization_pos hr hrb hb0
  exact ⟨by omega, by omega⟩

private lemma eisr_pure_dvd_half {N q a m b u r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hr : r.Prime) (hrb : r ∣ b) (hb : b ≠ 0)
    (hc : ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1) : r ∣ (a + 1) / 2 := by
  obtain ⟨w, hw⟩ := (ordCompl_eq_one_iff_exists_eq_pow hq (eisr_sigma_ne_zero hr _)).mp hc
  have hd := pow_dvd_half_succ_of_sigma_eq_special_pow h hq hN hqm hT hr hrb hw
  have hv := eisr_factorization_pos hr hrb hb
  exact (dvd_pow_self r (by omega : 2 * b.factorization r - 1 ≠ 0)).trans hd

private lemma eisr_ordCompl_eq_self {q x : ℕ} (hq : ¬ q ∣ x) : ordCompl[q] x = x := by
  rw [Nat.factorization_eq_zero_of_not_dvd hq, pow_zero, Nat.div_one]

private lemma eisr_pow_lt_sigma {r e : ℕ} (hr : r.Prime) (he : 0 < e) :
    r ^ e < σ 1 (r ^ e) := by
  have h0 : r ^ 0 ≤ ∑ i ∈ Finset.range e, r ^ i :=
    Finset.single_le_sum (f := fun i => r ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr he)
  rw [pow_zero] at h0
  rw [sigma_one_apply_prime_pow hr, Finset.sum_range_succ]
  omega

private lemma eisr_prod_dvd {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ r ∈ S, f r) ∣ ∏ r ∈ T, f r := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma eisr_prod_pos {S : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ r ∈ S, 0 < f r) :
    0 < ∏ r ∈ S, f r :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun r hr => (hf r hr).ne')

private lemma eisr_prod_le_of_subset {S T : Finset ℕ} {f : ℕ → ℕ} (hST : S ⊆ T)
    (hf : ∀ r ∈ T, 0 < f r) : (∏ r ∈ S, f r) ≤ ∏ r ∈ T, f r :=
  Nat.le_of_dvd (eisr_prod_pos hf) (eisr_prod_dvd hST f)

private lemma eisr_prod_lt {S : Finset ℕ} {f g : ℕ → ℕ} (hS : S.Nonempty)
    (hf : ∀ r ∈ S, 0 < f r) (hfg : ∀ r ∈ S, f r < g r) :
    (∏ r ∈ S, f r) < ∏ r ∈ S, g r := by
  obtain ⟨r, hr⟩ := hS
  have hnr : r ∉ S.erase r := by simp
  have he (k : ℕ → ℕ) : (∏ x ∈ S, k x) = k r * ∏ x ∈ S.erase r, k x := by
    calc
      (∏ x ∈ S, k x) = ∏ x ∈ insert r (S.erase r), k x := by rw [Finset.insert_erase hr]
      _ = _ := Finset.prod_insert hnr
  rw [he f, he g]
  have hpos := eisr_prod_pos (S := S.erase r) (fun x hx => hf x (Finset.mem_erase.mp hx).2)
  have hle : (∏ x ∈ S.erase r, f x) ≤ ∏ x ∈ S.erase r, g x :=
    Finset.prod_le_prod fun x hx => (hfg x (Finset.mem_erase.mp hx).2).le
  exact (Nat.mul_lt_mul_of_pos_right (hfg r hr) hpos).trans_le (Nat.mul_le_mul_left _ hle)

private lemma eisr_pow_card_le_prod {S : Finset ℕ} {k : ℕ} (hk : ∀ r ∈ S, k ≤ r) :
    k ^ S.card ≤ ∏ r ∈ S, r := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod hk

private lemma eisr_disjoint_bare_common {b u : ℕ} (hb : b ≠ 0) :
    Disjoint (u.primeFactors.filter (fun r => ¬ r ∣ b)) (Nat.gcd b u).primeFactors :=
  Finset.disjoint_left.mpr fun _ ha hg =>
    (Finset.mem_filter.mp ha).2 ((eisr_common_mem hb).mp hg).2.1

/-- Squarefree Euler index, `q % 3 = 2`: the primes of `u` outside `b`, times the powers
`r ^ (e_r - 1)` of the common primes of `b` and `u` whose row is prime to `q`, are less than
the product of the common primes whose row is divisible by `q`.
No published source was checked; novelty not verified. -/
theorem bare_mul_nonsender_lt_sender_of_squarefree_eulerIndex_two_mod_three
    {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2) :
    (∏ r ∈ u.primeFactors.filter (fun r => ¬ r ∣ b), r) *
        (∏ r ∈ (Nat.gcd b u).primeFactors.filter
          (fun r => ¬ q ∣ σ 1 (r ^ N.factorization r)), r ^ (N.factorization r - 1)) <
      ∏ r ∈ (Nat.gcd b u).primeFactors.filter
        (fun r => q ∣ σ 1 (r ^ N.factorization r)), r := by
  classical
  let row (r : ℕ) := σ 1 (r ^ N.factorization r)
  let c (r : ℕ) := ordCompl[q] (row r)
  let A := u.primeFactors.filter (fun r => ¬ r ∣ b)
  let G := (Nat.gcd b u).primeFactors
  let H := G.filter (fun r => ¬ q ∣ row r)
  let S := G.filter (fun r => q ∣ row r)
  let f (r : ℕ) := r ^ (N.factorization r - 1)
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hbare {r : ℕ} (hr : r ∈ A) : r.Prime ∧ r ∣ u ∧ ¬ r ∣ b := by
    obtain ⟨hrU, hrb⟩ := Finset.mem_filter.mp hr
    exact ⟨Nat.prime_of_mem_primeFactors hrU, Nat.dvd_of_mem_primeFactors hrU, hrb⟩
  have hcommon {r : ℕ} (hr : r ∈ G) : r.Prime ∧ r ∣ b ∧ r ∣ u :=
    (eisr_common_mem hb0).mp hr
  have hg : G = u.primeFactors.filter (fun r => r ∣ b) := eisr_gcd_filter hb0 hu0
  have hU : (∏ r ∈ u.primeFactors, r) = u := by
    calc
      (∏ r ∈ u.primeFactors, r) = ∏ r ∈ u.primeFactors, r ^ u.factorization r := by
        apply Finset.prod_congr rfl
        intro r hr
        have hp := Nat.prime_of_mem_primeFactors hr
        have hv := eisr_factorization_pos hp (Nat.dvd_of_mem_primeFactors hr) hu0
        have hle := hu.natFactorization_le_one r
        rw [show u.factorization r = 1 by omega, pow_one]
      _ = u := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self hu0
  have hAG : (∏ r ∈ A, r) * (∏ r ∈ G, r) = u := by
    calc
      (∏ r ∈ A, r) * (∏ r ∈ G, r) = ∏ r ∈ u.primeFactors, r := by
        rw [mul_comm, hg]
        apply Finset.prod_filter_mul_prod_filter_not
      _ = u := hU
  have hHS : (∏ r ∈ H, r) * (∏ r ∈ S, r) = ∏ r ∈ G, r := by
    rw [mul_comm]
    apply Finset.prod_filter_mul_prod_filter_not
  rw [← hHS, ← mul_assoc] at hAG
  have hdis : Disjoint A H := Finset.disjoint_left.mpr fun _ hr hh =>
    (hbare hr).2.2 (hcommon (Finset.mem_filter.mp hh).1).2.1
  have hsub : A ∪ H ⊆ m.primeFactors := by
    intro r hr
    have hdata : r.Prime ∧ r ∣ u := by
      rcases Finset.mem_union.mp hr with hr | hr
      · exact ⟨(hbare hr).1, (hbare hr).2.1⟩
      · obtain ⟨hp, -, hu'⟩ := hcommon (Finset.mem_filter.mp hr).1
        exact ⟨hp, hu'⟩
    exact Nat.mem_primeFactors.mpr ⟨hdata.1, hmul.symm ▸ hdata.2.mul_right b, hm⟩
  have hprod := eisr_prod_dvd hsub c
  have hcU : (∏ r ∈ m.primeFactors, c r) = u :=
    (prod_ordCompl_sigma_eq_eulerIndex h hq hN hqm).trans
      (eulerIndex_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ)
  rw [Finset.prod_union hdis, hcU] at hprod
  have hle : (∏ r ∈ A, c r) * (∏ r ∈ H, c r) ≤ u :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hprod
  have hA (r : ℕ) (hr : r ∈ A) : r * r < c r := by
    obtain ⟨hp, hd, hn⟩ := hbare hr
    have hrow := (sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex
      h hq hN hqm hT hu hJ hp hd hn).2
    change r * r < ordCompl[q] (σ 1 (r ^ N.factorization r))
    rw [hrow, eisr_ordCompl_eq_self (not_dvd_sq_add_add_one_of_mod_three_eq_two hq hq3),
      pow_two]
    omega
  have hH (r : ℕ) (hr : r ∈ H) : r * f r < c r := by
    obtain ⟨hg', hn⟩ := Finset.mem_filter.mp hr
    obtain ⟨hp, hb', hu'⟩ := hcommon hg'
    have he := (eisr_common_exponent h hq hN hqm hT hu hJ hp hb' hu').2
    change r * r ^ (N.factorization r - 1) < ordCompl[q] (row r)
    rw [eisr_ordCompl_eq_self hn, mul_comm r, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ N.factorization r)]
    exact eisr_pow_lt_sigma hp (by omega)
  change (∏ r ∈ A, r) * (∏ r ∈ H, f r) < ∏ r ∈ S, r
  by_cases hne : A.Nonempty ∨ H.Nonempty
  · have hAl : (∏ r ∈ A, r * r) ≤ ∏ r ∈ A, c r :=
      Finset.prod_le_prod fun r hr => (hA r hr).le
    have hHl : (∏ r ∈ H, r * f r) ≤ ∏ r ∈ H, c r :=
      Finset.prod_le_prod fun r hr => (hH r hr).le
    have hstrict : (∏ r ∈ A, r * r) * (∏ r ∈ H, r * f r) <
        (∏ r ∈ A, c r) * (∏ r ∈ H, c r) := by
      rcases hne with ha | hh
      · have hp : 0 < ∏ r ∈ H, r * f r := eisr_prod_pos fun r hr =>
          Nat.mul_pos (hcommon (Finset.mem_filter.mp hr).1).1.pos
            (pow_pos (hcommon (Finset.mem_filter.mp hr).1).1.pos _)
        have hlt := eisr_prod_lt ha (fun r hr => Nat.mul_pos (hbare hr).1.pos (hbare hr).1.pos) hA
        exact (Nat.mul_lt_mul_of_pos_right hlt hp).trans_le (Nat.mul_le_mul_left _ hHl)
      · have hp : 0 < ∏ r ∈ A, c r := eisr_prod_pos fun r hr =>
          lt_of_le_of_lt (Nat.zero_le _) (hA r hr)
        have hlt := eisr_prod_lt hh (fun r hr =>
          have hrp := (hcommon (Finset.mem_filter.mp hr).1).1.pos
          Nat.mul_pos hrp (pow_pos hrp _)) hH
        exact (Nat.mul_le_mul_right _ hAl).trans_lt (Nat.mul_lt_mul_of_pos_left hlt hp)
    have hcross : ((∏ r ∈ A, r) * (∏ r ∈ H, r)) *
        ((∏ r ∈ A, r) * (∏ r ∈ H, f r)) <
        ((∏ r ∈ A, r) * (∏ r ∈ H, r)) * (∏ r ∈ S, r) := by
      rw [hAG]
      calc
        _ = (∏ r ∈ A, r * r) * (∏ r ∈ H, r * f r) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          ac_rfl
        _ < u := hstrict.trans_le hle
    exact Nat.lt_of_mul_lt_mul_left hcross
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun ha => hne (Or.inl ha)
    have hHe : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hh => hne (Or.inr hh)
    simp only [hAe, hHe, Finset.prod_empty, one_mul]
    obtain ⟨r, hr, hrb, hru, -, -, -, -, -, w, hw, hrow⟩ :=
      pure_common_prime_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hT hu hJ hq3
    have hd : q ∣ row r := by
      change q ∣ σ 1 (r ^ N.factorization r)
      rw [hrow]
      exact dvd_pow_self q hw.pos.ne'
    have hrS : r ∈ S :=
      Finset.mem_filter.mpr ⟨(eisr_common_mem hb0).mpr ⟨hr, hrb, hru⟩, hd⟩
    have hs : ({r} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hrS
    have hle' := eisr_prod_le_of_subset (f := fun t => t) hs fun t ht =>
      (hcommon (Finset.mem_filter.mp ht).1).1.pos
    exact hr.one_lt.trans_le (by simpa only [Finset.prod_singleton] using hle')

/-- Squarefree Euler index, `q % 3 = 2`, `p` the largest prime of `n = (a + 1) / 2`: with `M`
the number of divisors of `a + 1` that are multiples of `p`, `t` the number of common primes
of `b` and `u` whose row is a power of `q`, and `X` the product of the common primes outside
`n` whose row is divisible by `q`: `(p + 1) ^ M < (p + 1) ^ t * rad(n) * X ^ 2`.
No published source was checked; novelty not verified. -/
theorem succ_pow_card_divisors_lt_of_squarefree_eulerIndex_two_mod_three
    {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2)
    (hp : p.Prime) (hpn : p ∣ (a + 1) / 2)
    (hmax : ∀ s, s.Prime → s ∣ (a + 1) / 2 → s ≤ p) :
    (p + 1) ^ ((a + 1).divisors.filter (fun D => p ∣ D)).card <
      (p + 1) ^ ((Nat.gcd b u).primeFactors.filter
        (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card *
        (∏ s ∈ ((a + 1) / 2).primeFactors, s) *
        (∏ r ∈ (Nat.gcd b u).primeFactors.filter
        (fun r => ¬ r ∣ (a + 1) / 2 ∧ q ∣ σ 1 (r ^ N.factorization r)), r) ^ 2 := by
  classical
  let n := (a + 1) / 2
  let row (r : ℕ) := σ 1 (r ^ N.factorization r)
  let c (r : ℕ) := ordCompl[q] (row r)
  let A := u.primeFactors.filter (fun r => ¬ r ∣ b)
  let G := (Nat.gcd b u).primeFactors
  let H := G.filter (fun r => ¬ q ∣ row r)
  let S := G.filter (fun r => q ∣ row r)
  let T := G.filter (fun r => c r = 1)
  let B := G.filter (fun r => ¬ r ∣ n ∧ q ∣ row r)
  let X := ∏ r ∈ B, r
  let Dset := (a + 1).divisors.filter (fun D => p ∣ D)
  have hhalf := eisr_half_data h hq hN hqm
  have hn0 : n ≠ 0 := by
    change (a + 1) / 2 ≠ 0
    have := hhalf.1
    omega
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hσ := eisr_sigma_special h hq hN hqm hT
  have hp2 : p ≠ 2 := fun he => hhalf.2.not_two_dvd_nat (he ▸ hpn)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3' : 3 ≤ q :=
    le_trans (by decide) (forty_one_le_special_of_squarefree_eulerIndex_two_mod_three
      h hq hN hqm hJ hq3)
  have hex (D : ℕ) : ∃ r, D ∈ Dset →
      r.Prime ∧ orderOf (q : ZMod r) = D ∧ p + 1 ≤ r ∧ (r ∣ b ∨ r ∣ u) := by
    by_cases hD : D ∈ Dset
    · obtain ⟨hDa, hpD⟩ := Finset.mem_filter.mp hD
      have hd := (Nat.mem_divisors.mp hDa).1
      have hD0 : 0 < D := Nat.pos_of_ne_zero fun he =>
        Nat.succ_ne_zero a (Nat.eq_zero_of_zero_dvd (he ▸ hd))
      have hpD' := Nat.le_of_dvd hD0 hpD
      obtain ⟨r, hr, hrs, hord, hrD⟩ :=
        exists_prime_dvd_sigma_orderOf_eq hq hq3' (hp3.trans hpD') hd
      have hDr : D < r := by
        by_contra hle
        have hle' : r ≤ D := by omega
        rcases lt_or_eq_of_le hle' with hlt | he
        · rw [Nat.mod_eq_of_lt hlt] at hrD
          exact hr.ne_one hrD
        · rw [he, Nat.mod_self] at hrD
          omega
      have hr2 : r ≠ 2 := by omega
      rw [hσ] at hrs
      have hrbu := (hr.dvd_mul.mp hrs).resolve_left (eisr_ne_two_dvd hr hr2)
      exact ⟨r, fun _ => ⟨hr, hord, by omega, (hr.dvd_mul.mp hrbu).imp hr.dvd_of_dvd_pow id⟩⟩
    · exact ⟨0, fun hx => (hD hx).elim⟩
  choose r hr using hex
  let R := Dset.image r
  have hinj : Set.InjOn r (↑Dset : Set ℕ) := by
    intro D hD E hE he
    exact (hr D hD).2.1.symm.trans
      ((congrArg (fun s : ℕ => orderOf (q : ZMod s)) he).trans (hr E hE).2.1)
  have hRcard : R.card = Dset.card := Finset.card_image_iff.mpr hinj
  have hR {s : ℕ} (hs : s ∈ R) : s.Prime ∧ p + 1 ≤ s ∧ (s ∣ b ∨ s ∣ u) := by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp', -, hle, hd⟩ := hr D hD
    exact ⟨hp', hle, hd⟩
  have hRn {s : ℕ} (hs : s ∈ R) : ¬ s ∣ n := by
    intro hd
    have hle := hmax s (hR hs).1 hd
    have hge := (hR hs).2.1
    omega
  let L := R.filter (fun s => s ∣ u)
  let I := R.filter (fun s => ¬ s ∣ u)
  have hcard : L.card + I.card = Dset.card := by
    have hsplit : L.card + I.card = R.card :=
      Finset.card_filter_add_card_filter_not (fun s => s ∣ u)
    exact hsplit.trans hRcard
  have hI_sub : I ⊆ b.primeFactors.filter (fun s => ¬ s ∣ u ∧ c s ≠ 1) := by
    intro s hs
    obtain ⟨hsR, hsu⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsp, -, hsb | hsu'⟩ := hR hsR
    · refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hsp, hsb, hb0⟩, hsu, ?_⟩
      exact fun hc => hRn hsR (eisr_pure_dvd_half h hq hN hqm hT hsp hsb hb0 hc)
    · exact (hsu hsu').elim
  have hI : I.card ≤ T.card := by
    have hle := Finset.card_le_card hI_sub
    have hcnt := card_impure_add_le_card_pure_common_of_squarefree_eulerIndex_two_mod_three
      h hq hN hqm hT hu hJ hq3
    change (b.primeFactors.filter (fun s => ¬ s ∣ u ∧ c s ≠ 1)).card +
      (if 3 ∣ u then 1 else 0) ≤ T.card at hcnt
    omega
  have hsub : L ⊆ (A ∪ H) ∪ B := by
    intro s hs
    obtain ⟨hsR, hsu⟩ := Finset.mem_filter.mp hs
    have hsp := (hR hsR).1
    by_cases hsb : s ∣ b
    · have hsG : s ∈ G := (eisr_common_mem hb0).mpr ⟨hsp, hsb, hsu⟩
      by_cases hsq : q ∣ row s
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hsG, hRn hsR, hsq⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨hsG, hsq⟩))))
    · have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hsp, hsu, hu0⟩, hsb⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hsA)))
  have hAG := eisr_disjoint_bare_common (u := u) hb0
  have hAH : Disjoint A H := Finset.disjoint_left.mpr fun _ ha hh =>
    (Finset.disjoint_left.mp hAG) ha (Finset.mem_filter.mp hh).1
  have hdis : Disjoint (A ∪ H) B := by
    refine Finset.disjoint_left.mpr fun s hs hb => ?_
    obtain ⟨hg, -, hq'⟩ := Finset.mem_filter.mp hb
    rcases Finset.mem_union.mp hs with ha | hh
    · exact (Finset.disjoint_left.mp hAG) ha hg
    · exact (Finset.mem_filter.mp hh).2 hq'
  have hBpos : 0 < X := eisr_prod_pos fun s hs =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hs).1).pos
  have hL : (∏ s ∈ L, s) ≤ ((∏ s ∈ A, s) * (∏ s ∈ H, s)) * X := by
    have hprod := eisr_prod_le_of_subset (f := fun s => s) hsub (by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · rcases Finset.mem_union.mp hs with hs | hs
        · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hs).1).pos
        · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hs).1).pos
      · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hs).1).pos)
    rw [Finset.prod_union hdis, Finset.prod_union hAH] at hprod
    exact hprod
  have hH : (∏ s ∈ H, s) ≤ ∏ s ∈ H, s ^ (N.factorization s - 1) := by
    apply Finset.prod_le_prod
    intro s hs
    obtain ⟨hsp, hsb, hsu⟩ := (eisr_common_mem hb0).mp (Finset.mem_filter.mp hs).1
    have he := (eisr_common_exponent h hq hN hqm hT hu hJ hsp hsb hsu).2
    calc
      s = s ^ 1 := (pow_one s).symm
      _ ≤ _ := Nat.pow_le_pow_right hsp.pos (by omega)
  have hstrict := bare_mul_nonsender_lt_sender_of_squarefree_eulerIndex_two_mod_three
    h hq hN hqm hT hu hJ hq3
  change (∏ s ∈ A, s) * (∏ s ∈ H, s ^ (N.factorization s - 1)) < ∏ s ∈ S, s at hstrict
  have hS : (∏ s ∈ S, s) ≤ (∏ s ∈ n.primeFactors, s) * X := by
    let Y := S.filter (fun s => s ∣ n)
    have he : S.filter (fun s => ¬ s ∣ n) = B := by
      ext s
      simp only [S, B, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hg, hq'⟩, hn⟩
        exact ⟨hg, hn, hq'⟩
      · rintro ⟨hg, hn, hq'⟩
        exact ⟨⟨hg, hq'⟩, hn⟩
    have hsplit : (∏ s ∈ Y, s) * X = ∏ s ∈ S, s := by
      change (∏ s ∈ Y, s) * (∏ s ∈ B, s) = _
      rw [← he]
      apply Finset.prod_filter_mul_prod_filter_not
    have hY : Y ⊆ n.primeFactors := by
      intro s hs
      obtain ⟨hsS, hsn⟩ := Finset.mem_filter.mp hs
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hsS).1, hsn, hn0⟩
    rw [← hsplit]
    exact Nat.mul_le_mul_right X
      (eisr_prod_le_of_subset hY fun s hs => (Nat.prime_of_mem_primeFactors hs).pos)
  have hL' : (∏ s ∈ L, s) < (∏ s ∈ n.primeFactors, s) * X ^ 2 := by
    calc
      _ ≤ ((∏ s ∈ A, s) * (∏ s ∈ H, s)) * X := hL
      _ ≤ ((∏ s ∈ A, s) * (∏ s ∈ H, s ^ (N.factorization s - 1))) * X :=
        Nat.mul_le_mul_right X (Nat.mul_le_mul_left _ hH)
      _ < (∏ s ∈ S, s) * X := Nat.mul_lt_mul_of_pos_right hstrict hBpos
      _ ≤ ((∏ s ∈ n.primeFactors, s) * X) * X := Nat.mul_le_mul_right X hS
      _ = _ := by rw [pow_two, mul_assoc]
  change (p + 1) ^ Dset.card < (p + 1) ^ T.card * (∏ s ∈ n.primeFactors, s) * X ^ 2
  calc
    (p + 1) ^ Dset.card = (p + 1) ^ I.card * (p + 1) ^ L.card := by
      rw [← hcard, pow_add, mul_comm]
    _ ≤ (p + 1) ^ T.card * (∏ s ∈ L, s) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos p) hI)
        (eisr_pow_card_le_prod fun s hs => (hR (Finset.mem_filter.mp hs).1).2.1)
    _ < _ := by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hL' (pow_pos (Nat.succ_pos p) _)

/-- Squarefree Euler index, `q % 3 = 2`: some common prime `r` of `b` and `u` outside
`(a + 1) / 2` has a row divisible by `q`. For it `e_r + 1` is not prime to `q * (q - 1)` and
`r ^ 3 ∣ q ^ (r - 1) - 1`.
No published source was checked; novelty not verified. -/
theorem exists_common_sender_of_squarefree_eulerIndex_two_mod_three
    {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ b ∧ r ∣ u ∧ ¬ r ∣ (a + 1) / 2 ∧ q ∣ σ 1 (r ^ N.factorization r) ∧
      ¬ Nat.Coprime (N.factorization r + 1) (q * (q - 1)) ∧ r ^ 3 ∣ q ^ (r - 1) - 1 := by
  classical
  let n := (a + 1) / 2
  let row (r : ℕ) := σ 1 (r ^ N.factorization r)
  let G := (Nat.gcd b u).primeFactors
  let B := G.filter (fun r => ¬ r ∣ n ∧ q ∣ row r)
  obtain ⟨hhalf, hodd⟩ := eisr_half_data h hq hN hqm
  have hn0 : n ≠ 0 := by
    change (a + 1) / 2 ≠ 0
    omega
  obtain ⟨s, hs, -, hsd⟩ :=
    exists_sq_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hJ hq3
  have hs' : s ∣ n := (dvd_pow_self s two_ne_zero).trans hsd
  have hne : n.primeFactors.Nonempty := ⟨s, Nat.mem_primeFactors.mpr ⟨hs, hs', hn0⟩⟩
  let p := n.primeFactors.max' hne
  have hpMem : p ∈ n.primeFactors := Finset.max'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors hpMem
  have hpn := Nat.dvd_of_mem_primeFactors hpMem
  have hmax (r : ℕ) (hr : r.Prime) (hrn : r ∣ n) : r ≤ p :=
    Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩)
  have hB : B.Nonempty := by
    by_contra hnone
    have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    let T := G.filter (fun r => ordCompl[q] (row r) = 1)
    let Dset := (a + 1).divisors.filter (fun D => p ∣ D)
    let j := n.primeFactors.card
    have hpow := succ_pow_card_divisors_lt_of_squarefree_eulerIndex_two_mod_three
      h hq hN hqm hT hu hJ hq3 hp hpn hmax
    change (p + 1) ^ Dset.card <
      (p + 1) ^ T.card * (∏ r ∈ n.primeFactors, r) * (∏ r ∈ B, r) ^ 2 at hpow
    rw [hBe, Finset.prod_empty, one_pow, mul_one] at hpow
    have ht : T.card ≤ j := card_pure_common_le_card_primeFactors_half_succ h hq hN hqm hT
    have hr : (∏ r ∈ n.primeFactors, r) ≤ (p + 1) ^ j := by
      change (∏ r ∈ n.primeFactors, r) ≤ (p + 1) ^ n.primeFactors.card
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun r hr =>
        (hmax r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)).trans
          (Nat.le_succ p)
    have hv : 1 ≤ padicValNat p n :=
      (eisr_val_dvd_iff hp hn0).mp (by simpa only [pow_one] using hpn)
    have hdiv := two_mul_padicValNat_mul_card_le_card_divisors_filter hodd hp
    rw [← hhalf] at hdiv
    have hM : 2 * j ≤ Dset.card := by
      have hle := Nat.mul_le_mul_right j (Nat.mul_le_mul_left 2 hv)
      rw [mul_one] at hle
      exact hle.trans hdiv
    have htop : (p + 1) ^ T.card * (∏ r ∈ n.primeFactors, r) ≤ (p + 1) ^ (2 * j) := by
      calc
        _ ≤ (p + 1) ^ j * (p + 1) ^ j :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos p) ht) hr
        _ = _ := by rw [two_mul, pow_add]
    have hbot : (p + 1) ^ (2 * j) ≤ (p + 1) ^ Dset.card :=
      Nat.pow_le_pow_right (Nat.succ_pos p) hM
    exact (not_lt_of_ge (htop.trans hbot)) hpow
  obtain ⟨r, hrB⟩ := hB
  obtain ⟨hrG, hrn, hrq⟩ := Finset.mem_filter.mp hrB
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hb0 := (mul_ne_zero_iff.mp (hmul ▸ hm)).2
  obtain ⟨hr, hrb, hru⟩ := (eisr_common_mem hb0).mp hrG
  refine ⟨r, hr, hrb, hru, hrn, hrq, ?_,
    cube_dvd_fermat_of_dvd_of_dvd_of_not_dvd_half_succ h hq hN hqm hT hr hrb hru hrn⟩
  intro hc
  have hg : Nat.gcd (N.factorization r + 1) (q * (q - 1)) = 1 := hc
  have hone {d : ℕ} (he : d ∣ N.factorization r + 1) (hd : d ∣ q * (q - 1)) : d = 1 :=
    Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd he hd)
  rcases (prime_dvd_sigma_prime_pow hr hq hrq).2 with ⟨-, hd⟩ | ⟨hlt, he, hd⟩
  · exact hq.ne_one (hone hd (dvd_mul_right q (q - 1)))
  · exact hlt.ne' (hone he (hd.mul_left q))

/-- Squarefree Euler index, `q % 3 = 2`, and `5 ∤ q - 1`: some common prime `r` of `b` and `u`
outside `(a + 1) / 2` has a row divisible by `q`, `r ^ 2 ∣ b` and `r ^ 5 ∣ q ^ (r - 1) - 1`.
No published source was checked; novelty not verified. -/
theorem exists_common_sender_sq_dvd_of_squarefree_eulerIndex_two_mod_three
    {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2)
    (h5 : ¬ 5 ∣ q - 1) :
    ∃ r, r.Prime ∧ r ^ 2 ∣ b ∧ r ∣ u ∧ ¬ r ∣ (a + 1) / 2 ∧ q ∣ σ 1 (r ^ N.factorization r) ∧
      r ^ 5 ∣ q ^ (r - 1) - 1 := by
  obtain ⟨r, hr, hrb, hru, hrn, hsend, hnc, -⟩ :=
    exists_common_sender_of_squarefree_eulerIndex_two_mod_three
      h hq hN hqm hT hu hJ hq3
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hb0 := (mul_ne_zero_iff.mp (hmul ▸ hm)).2
  have hrm : r ∣ m := hmul.symm ▸ hru.mul_right b
  have hr2 : r ≠ 2 := fun he => (eisr_odd_m h hN).not_two_dvd_nat (he ▸ hrm)
  have h5p : Nat.Prime 5 := by decide
  have hqge := forty_one_le_special_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hJ hq3
  have h5q : ¬ 5 ∣ q := fun hd =>
    (by omega : (5 : ℕ) ≠ q) ((Nat.prime_dvd_prime_iff_eq h5p hq).mp hd)
  have hcop : Nat.Coprime 5 (q * (q - 1)) :=
    h5p.coprime_iff_not_dvd.mpr fun hd => (h5p.dvd_mul.mp hd).elim h5q h5
  have hexp := (eisr_common_exponent h hq hN hqm hT hu hJ hr hrb hru).1
  have hvb := eisr_factorization_pos hr hrb hb0
  have hvb2 : 2 ≤ b.factorization r := by
    by_contra hn
    have hlen : N.factorization r + 1 = 5 := by omega
    exact hnc (hlen.symm ▸ hcop)
  have hval : padicValNat r b = b.factorization r := by
    rw [Nat.factorization_def _ hr, Nat.padicValNat_def]
  have hr2b := (eisr_val_dvd_iff hr hb0).mpr (show 2 ≤ padicValNat r b from hval.symm ▸ hvb2)
  have hra : ¬ r ∣ a + 1 := by
    rw [(eisr_half_data h hq hN hqm).1]
    exact fun hd => hrn ((hr.dvd_mul.mp hd).resolve_left (eisr_ne_two_dvd hr hr2))
  refine ⟨r, hr, hr2b, hru, hrn, hsend, ?_⟩
  apply pow_dvd_fermat_of_pow_dvd_sigma_of_not_dvd_succ hq hr hr2 hra
  rw [eisr_sigma_special h hq hN hqm hT]
  have hd : r ^ 5 ∣ b ^ 2 * u := by
    have he : r ^ 5 = (r ^ 2) ^ 2 * r := by rw [← pow_mul, ← pow_succ]
    rw [he]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hr2b 2) hru
  exact hd.mul_left 2

end OddPerfect

#print axioms
  OddPerfect.bare_mul_nonsender_lt_sender_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.succ_pow_card_divisors_lt_of_squarefree_eulerIndex_two_mod_three
#print axioms
  OddPerfect.exists_common_sender_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.exists_common_sender_sq_dvd_of_squarefree_eulerIndex_two_mod_three
