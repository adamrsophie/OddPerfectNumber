import OddPerfect.CommonIndexSixBridge
import OddPerfect.PrimeMonomialCount
import OddPerfect.EulerIndexDebit

/-!
# Common index: tools for the bound seven

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime
dividing e + 1 for every ordinary exponent e. Tools for the bound seven on the number of
prime factors of J: receivers when J has at most six prime factors, a head count by receiver
powers, bounds for the special factor times a head product, and ordinary primes up to 1100
inside J. A common index prime is not known to exist for an odd perfect number; nothing is
excluded here.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem seven_three_le_of_mem {N p : ℕ} (h : OddPerfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra hlt
  have he : p = 2 := by omega
  exact h.not_two_dvd (he ▸ Nat.dvd_of_mem_primeFactors hp)

private theorem seven_lt_receiver {l p s : ℕ} (hl : l.Prime) (hs : s.Prime) (hsl : s ≠ l)
    (hd : s ∣ ∑ i ∈ Finset.range l, p ^ i) : l < s := by
  have : Fact s.Prime := ⟨hs⟩
  have hx := PrimeMonomial.pow_eq_one_of_dvd hd
  have hx1 := PrimeMonomial.ne_one_of_dvd hl hs hsl hd
  have hx0 : (p : ZMod s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hl.ne_zero] at hx
    exact zero_ne_one hx
  have hlord : orderOf (p : ZMod s) = l := by
    rcases (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hx) with ho | ho
    · exact (hx1 (orderOf_eq_one_iff.mp ho)).elim
    · exact ho
  have hdiv := ZMod.orderOf_dvd_card_sub_one hx0
  rw [hlord] at hdiv
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hs.one_lt) hdiv
  omega

/-- Construct receivers and bound their total count together with primes below the index.

Restricted result; no published source was checked; novelty not verified. -/
theorem exists_receivers_of_common_index_of_card_le_six {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl37 : 37 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 6) :
    ∃ R : Finset ℕ, R.card ≤ 6 ∧ (∀ r ∈ R, r.Prime ∧ l < r) ∧
      (∀ p ∈ N.primeFactors.erase q, p.Prime ∧ 3 ≤ p ∧ ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) ∧
      (∀ P : Finset ℕ, (∀ p ∈ P, p < l ∧ p ∣ eulerIndex q a m ∧ p.Prime) →
        P.card + R.card ≤ 6) := by
  let J := eulerIndex q a m
  let R := (insert q J.primeFactors).filter (fun s => l < s)
  have hJ0 : J ≠ 0 := by
    have hJ3 : 3 ≤ J := three_le_eulerIndex h hq hN hqm
    omega
  have hlarge {r : ℕ} (hr : r ∈ R) : l < r := (Finset.mem_filter.mp hr).2
  have hmem {r : ℕ} (hr : r ∈ R) : r = q ∨ r ∈ J.primeFactors :=
    Finset.mem_insert.mp (Finset.mem_filter.mp hr).1
  have hcount (P : Finset ℕ) (hP : ∀ p ∈ P, p < l ∧ p ∣ J ∧ p.Prime) :
      P.card + R.card ≤ 6 := by
    have hPsub : P ⊆ J.primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨(hP p hp).2.2, (hP p hp).2.1, hJ0⟩
    have hdis : Disjoint P R := by
      apply Finset.disjoint_left.mpr
      intro p hp hr
      exact (not_lt_of_ge (hP p hp).1.le) (hlarge hr)
    by_cases hlq : l < q
    · have hlJ : l ∣ J := dvd_eulerIndex_of_common_index h hq hN hqm hl hl37 hlq.ne hdiv
      have hlmem : l ∈ J.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlJ, hJ0⟩
      have hqR : q ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hlq⟩
      have hsub : P ∪ R.erase q ⊆ J.primeFactors.erase l := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact Finset.mem_erase.mpr ⟨(hP p hp).1.ne, hPsub hp⟩
        · obtain ⟨hpq, hpR⟩ := Finset.mem_erase.mp hp
          exact Finset.mem_erase.mpr ⟨(hlarge hpR).ne.symm, (hmem hpR).resolve_left hpq⟩
      have hdis' : Disjoint P (R.erase q) := by
        apply Finset.disjoint_left.mpr
        intro p hp hpR
        exact Finset.disjoint_left.mp hdis hp (Finset.mem_erase.mp hpR).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis'] at hle
      have hqcard := Finset.card_erase_add_one hqR
      have hlcard := Finset.card_erase_add_one hlmem
      change J.primeFactors.card ≤ 6 at hk
      omega
    · have hsub : P ∪ R ⊆ J.primeFactors := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact hPsub hp
        · exact (hmem hp).resolve_left fun he => hlq (he ▸ hlarge hp)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis] at hle
      exact hle.trans hk
  have hcard : R.card ≤ 6 := by
    have he := hcount ∅ (by intro p hp; simp at hp)
    simpa only [Finset.card_empty, zero_add] using he
  refine ⟨R, hcard, ?_, ?_, hcount⟩
  · intro r hr
    refine ⟨?_, hlarge hr⟩
    rcases hmem hr with rfl | hrJ
    · exact hq
    · exact Nat.prime_of_mem_primeFactors hrJ
  · intro p hp
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpN
    refine ⟨hpp, seven_three_le_of_mem h hpN, fun s hs hd => ?_⟩
    by_cases hsl : s = l
    · exact Or.inl hsl
    right
    refine Finset.mem_filter.mpr ⟨?_, seven_lt_receiver hl hs hsl hd⟩
    have hg : EqSupport.Good N q p := ⟨hpp, Nat.dvd_of_mem_primeFactors hpN, hpq⟩
    have hrow := EqSupport.row_dvd_common h hq hN hqm hl hdiv hg
    rw [sigma_one_apply_prime_pow hpp, Nat.sub_add_cancel hl.one_lt.le] at hrow
    rcases (Nat.Prime.dvd_mul hs).mp (hd.trans hrow) with hsq | hsJ
    · exact Finset.mem_insert.mpr
        (Or.inl ((Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hsq)))
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hs, hsJ, hJ0⟩)

/-- Count supported primes by assigning each one a distinct receiver with a large power.

Restricted result; no published source was checked; novelty not verified. -/
theorem card_le_card_of_receiver_powers {l f G B : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (R P : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hf : f * R.card ≤ l - 2)
    (hcount : l < ∑ j ∈ Finset.range (f / G + 1), (f - G * j + 1)) (hB : B ≤ 3 ^ G)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ B ∧
      ∀ s : ℕ, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    P.card ≤ R.card := by
  classical
  let n (p : ℕ) := ∑ i ∈ Finset.range l, p ^ i
  have hrecv : ∀ p ∈ P, ∃ r ∈ R, p ^ f < r ^ (n p).factorization r := by
    intro p hp
    obtain ⟨hpp, -, -, hsupp⟩ := hP p hp
    by_contra hno
    push Not at hno
    have hlt : p ^ (l - 1) < n p := OddPerfect.ExcUniform.pow_lt_R hl.two_le hpp.one_lt.le
    have hn0 : n p ≠ 0 := by omega
    have hvl : (n p).factorization l ≤ 1 := by
      by_contra hv
      push Not at hv
      have h2 : l ^ 2 ∣ n p := (hl.pow_dvd_iff_le_factorization hn0).mpr hv
      change l ^ 2 ∣ ∑ i ∈ Finset.range l, p ^ i at h2
      rw [OddPerfect.TwoExcGen.R_eq_sigma hl.one_lt.le hpp] at h2
      exact not_sq_dvd_sigma_pow_pred hl hl2 hpp h2
    have hsupp' : (n p).factorization.support ⊆ insert l R := by
      rw [Nat.support_factorization]
      intro s hs
      have hs' := Nat.mem_primeFactors.mp hs
      exact Finset.mem_insert.mpr (hsupp s hs'.1 hs'.2.1)
    have hprod : n p = ∏ s ∈ insert l R, s ^ (n p).factorization s :=
      (Nat.prod_factorization_pow_eq_self hn0).symm.trans
        (Finsupp.prod_of_support_subset _ hsupp' _ (fun _ _ => pow_zero _))
    have hlR : l ∉ R := fun hr => (hR l hr).2 rfl
    rw [Finset.prod_insert hlR] at hprod
    have h1 : l ^ (n p).factorization l ≤ p := by
      rcases Nat.eq_zero_or_pos ((n p).factorization l) with he | he
      · rw [he, pow_zero]
        exact hpp.one_lt.le
      · have hv : (n p).factorization l = 1 := by omega
        have hd : l ^ 1 ∣ n p := (hl.pow_dvd_iff_le_factorization hn0).mpr he
        rw [pow_one] at hd
        rw [hv, pow_one]
        exact le_of_prime_dvd_row hl hpp hd
    have h2 : ∏ s ∈ R, s ^ (n p).factorization s ≤ (p ^ f) ^ R.card :=
      Finset.prod_le_pow_card _ _ _ hno
    have h3 : (p ^ f) ^ R.card ≤ p ^ (l - 2) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hpp.one_lt.le hf
    have hl12 : l - 1 = (l - 2) + 1 := by
      have := hl.two_le
      omega
    have hnle : n p ≤ p ^ (l - 1) := by
      rw [hprod]
      calc
        _ ≤ p * p ^ (l - 2) := Nat.mul_le_mul h1 (h2.trans h3)
        _ = p ^ (l - 1) := by rw [hl12, pow_succ']
    exact (not_lt_of_ge hnle) hlt
  let S (r : ℕ) := P.filter fun p => p ^ f < r ^ (n p).factorization r
  have hfib : ∀ r ∈ R, (S r).card ≤ 1 := by
    intro r hr
    have hno {p p' : ℕ} (hp : p ∈ S r) (hp' : p' ∈ S r) (hlt : p < p') : False := by
      obtain ⟨hpP, hx⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp'P, hx'⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hpp, hp3, -, -⟩ := hP p hpP
      obtain ⟨hp'p, -, hp'B, -⟩ := hP p' hp'P
      have hgap := pow_lt_of_common_receiver_power hl (hR r hr).1 (hR r hr).2 hpp hp'p hlt
        (Nat.ordProj_dvd (n p) r) (Nat.ordProj_dvd (n p') r) hx
        ((Nat.pow_le_pow_left hlt.le f).trans_lt hx') hcount
      exact (not_lt_of_ge (hp'B.trans (hB.trans (Nat.pow_le_pow_left hp3 G)))) hgap
    apply Finset.card_le_one.mpr
    intro p hp p' hp'
    rcases lt_trichotomy p p' with hlt | he | hgt
    · exact (hno hp hp' hlt).elim
    · exact he
    · exact (hno hp' hp hgt).elim
  have hsub : P ⊆ R.biUnion S := by
    intro p hp
    obtain ⟨r, hr, hpow⟩ := hrecv p hp
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hp, hpow⟩⟩
  calc
    P.card ≤ (R.biUnion S).card := Finset.card_le_card hsub
    _ ≤ R.card * 1 := Finset.card_biUnion_le_card_mul _ _ _ hfib
    _ = R.card := Nat.mul_one _

private def sevenRatio (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem sevenRatio_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ sevenRatio p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

private theorem seven_one_le_abundancy_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    1 ≤ abundancy (p ^ e) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  unfold abundancy
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [le_div_iff₀ (pow_pos hp0 e), one_mul]
  exact Finset.single_le_sum (fun i _ => pow_nonneg hp0.le i)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private theorem seven_dvd_m {N q a m p : ℕ} (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hp : p ∈ N.primeFactors.erase q) : p ∣ m := by
  obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpN
  have hd := Nat.dvd_of_mem_primeFactors hpN
  rw [hN] at hd
  rcases (Nat.Prime.dvd_mul hpp).mp hd with hpqa | hpm2
  · exact (hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp (hpp.dvd_of_dvd_pow hpqa))).elim
  · exact hpp.dvd_of_dvd_pow hpm2

private theorem seven_primeFactors_sq {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (m ^ 2).primeFactors = N.primeFactors.erase q := by
  have hm : m ≠ 0 := fun he => hqm (he ▸ dvd_zero q)
  ext p
  constructor
  · intro hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    refine Finset.mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr ⟨hpp, ?_, h.ne_zero⟩⟩
    · rintro rfl
      exact hqm (hpp.dvd_of_dvd_pow hpd)
    · rw [hN]
      exact hpd.mul_left _
  · intro hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hpd : p ∣ m ^ 2 := (seven_dvd_m hq hN hp).trans (dvd_pow_self m (by decide))
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpd, pow_ne_zero 2 hm⟩

/-- Give a strict lower bound for the special ratio times the head product.

Restricted result; no published source was checked; novelty not verified. -/
theorem lt_special_mul_prod_head_of_supported {N q a m l w D B : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl2 : l ≠ 2) (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l)
    (hRw : R.card ≤ w) (hw1 : 1 ≤ w) (hD1 : 1 ≤ D) (hD : 2 * D * w ≤ l - 2)
    (ht : l < (1 + 1 + D).choose D) (hB : w + 2 ≤ B)
    (hsupp : ∀ p ∈ N.primeFactors.erase q, p.Prime ∧ 3 ≤ p ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    ((2 * (B - 1 - w) : ℕ) : ℚ) / ((B - 1 : ℕ) : ℚ) <
      ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
        ∏ p ∈ (N.primeFactors.erase q).filter (fun p => p ≤ B),
          ((p : ℚ) / ((p : ℚ) - 1)) := by
  let Hd := (N.primeFactors.erase q).filter (fun p => p ≤ B)
  let Tl := (N.primeFactors.erase q).filter (fun p => B < p)
  have hHd {p : ℕ} (hp : p ∈ Hd) : p ∈ N.primeFactors.erase q ∧ p ≤ B :=
    Finset.mem_filter.mp hp
  have hTl {p : ℕ} (hp : p ∈ Tl) : p ∈ N.primeFactors.erase q ∧ B < p :=
    Finset.mem_filter.mp hp
  have htail := prod_div_pred_le_of_supported_general (t := 1) (B := B)
    hl hl2 R Tl hR hRw hw1 hD1 hD ht (by omega) (by
      intro p hp
      obtain ⟨hpp, -, hrow⟩ := hsupp p (hTl hp).1
      exact ⟨hpp, (hTl hp).2, hrow⟩) (by omega)
  have htail' : (∏ p ∈ Tl, sevenRatio p) ≤ 1 / (1 - (w : ℚ) / ((B : ℚ) - 1)) := by
    change (∏ p ∈ Tl, sevenRatio p) ≤ _ at htail
    simpa only [Nat.mul_one] using htail
  have hBq : (w : ℚ) + 2 ≤ (B : ℚ) := by exact_mod_cast hB
  have hwq : (0 : ℚ) ≤ w := Nat.cast_nonneg _
  have hB1 : 0 < (B : ℚ) - 1 := by linarith
  have hBw : 0 < (B : ℚ) - 1 - w := by linarith
  have htail_eq : 1 - (w : ℚ) / ((B : ℚ) - 1) =
      ((B : ℚ) - 1 - w) / ((B : ℚ) - 1) := by
    rw [sub_div, div_self hB1.ne']
  rw [htail_eq, one_div_div] at htail'
  have hcop : Nat.Coprime (q ^ a) (m ^ 2) := (hq.coprime_iff_not_dvd.mpr hqm).pow a 2
  have hab : abundancy (q ^ a) * abundancy (m ^ 2) = 2 := by
    rw [← abundancy_mul_of_coprime hcop, ← hN]
    exact (perfect_iff_abundancy_eq_two h.pos).mp h.perfect
  have hm1 : 1 < m ^ 2 := by
    have hm0 : m ≠ 0 := fun he => hqm (he ▸ dvd_zero q)
    by_contra hle
    have he : m ^ 2 = 1 := by
      have hm2 := pow_ne_zero 2 hm0
      omega
    have ha := (abundancy_sq_bounds h hq hN hqm).1
    rw [he, abundancy] at ha
    norm_num at ha
  have hsplit : Hd ∪ Tl = N.primeFactors.erase q := by
    ext p
    simp only [Hd, Tl, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases le_or_gt p B with hle | hlt
      · exact Or.inl ⟨hp, hle⟩
      · exact Or.inr ⟨hp, hlt⟩
  have hdis : Disjoint Hd Tl := by
    apply Finset.disjoint_left.mpr
    intro p hp hpt
    exact (not_lt_of_ge (hHd hp).2) (hTl hpt).2
  have hlt := abundancy_lt_prod hm1
  change abundancy (m ^ 2) < ∏ p ∈ (m ^ 2).primeFactors, sevenRatio p at hlt
  rw [seven_primeFactors_sq h hq hN hqm, ← hsplit, Finset.prod_union hdis] at hlt
  have hspecial : 1 ≤ abundancy (q ^ a) := seven_one_le_abundancy_pow hq a
  have hhead0 : 0 ≤ ∏ p ∈ Hd, sevenRatio p :=
    Finset.prod_nonneg fun p hp => sevenRatio_nonneg (hsupp p (hHd hp).1).1.two_le
  have hstrict : (2 : ℚ) < (abundancy (q ^ a) * ∏ p ∈ Hd, sevenRatio p) *
      ∏ p ∈ Tl, sevenRatio p := by
    rw [← hab, mul_assoc]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_one.trans_le hspecial)
  have hbound := hstrict.trans_le
    (mul_le_mul_of_nonneg_left htail' (mul_nonneg (zero_le_one.trans hspecial) hhead0))
  change _ < abundancy (q ^ a) * ∏ p ∈ Hd, sevenRatio p
  calc
    _ = 2 / (((B : ℚ) - 1) / ((B : ℚ) - 1 - w)) := by
      push_cast [Nat.cast_sub (show w ≤ B - 1 by omega), Nat.cast_sub (show 1 ≤ B by omega)]
      rw [div_div_eq_mul_div]
    _ < _ := (div_lt_iff₀ (div_pos hB1 hBw)).mpr hbound

private theorem seven_not_dvd_prod {p : ℕ} (hp : p.Prime) (e : ℕ → ℕ) (S : Finset ℕ) :
    (∀ r ∈ S, r.Prime) → p ∉ S → ¬ p ∣ ∏ r ∈ S, r ^ e r := by
  induction S using Finset.induction_on with
  | empty =>
      intro _ _
      rw [Finset.prod_empty]
      exact fun hd => hp.one_lt.ne' (Nat.dvd_one.mp hd)
  | @insert r S hr ih =>
      intro hS hpS
      rw [Finset.prod_insert hr]
      intro hd
      rcases (Nat.Prime.dvd_mul hp).mp hd with hpPow | hpRest
      · have hrp := hS r (Finset.mem_insert_self r S)
        have hpr := (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow hpPow)
        subst r
        exact hpS (Finset.mem_insert_self p S)
      · exact ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))
          (fun hs => hpS (Finset.mem_insert_of_mem hs)) hpRest

private theorem seven_abundancy_prod (e : ℕ → ℕ) (S : Finset ℕ) :
    (∀ p ∈ S, p.Prime) →
      abundancy (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, abundancy (p ^ e p) := by
  induction S using Finset.induction_on with
  | empty =>
      intro _
      simp [abundancy]
  | @insert p S hpS ih =>
      intro hS
      have hpp := hS p (Finset.mem_insert_self p S)
      have hSpr : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
      have hcop := (hpp.coprime_iff_not_dvd.mpr (seven_not_dvd_prod hpp e S hSpr hpS)).pow_left
        (e p)
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS, abundancy_mul_of_coprime hcop, ih hSpr]

private theorem seven_abundancy_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) = ((p : ℚ) ^ (e + 1) - 1) / ((p : ℚ) ^ e * ((p : ℚ) - 1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  unfold abundancy
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  have hgeom : (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) =
      ((p : ℚ) ^ (e + 1) - 1) / ((p : ℚ) - 1) :=
    (eq_div_iff (sub_ne_zero.mpr hp1.ne')).mpr (geom_sum_mul (p : ℚ) (e + 1))
  rw [hgeom, div_div, mul_comm ((p : ℚ) - 1)]

private theorem seven_abundancy_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) = sevenRatio p * (1 - 1 / (p : ℚ) ^ (e + 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcorr : 1 - 1 / ((p : ℚ) ^ e * p) =
      ((p : ℚ) ^ e * p - 1) / ((p : ℚ) ^ e * p) := by
    rw [sub_div, div_self (mul_ne_zero (pow_ne_zero e hp0) hp0)]
  unfold sevenRatio
  rw [seven_abundancy_geom hp, pow_succ, hcorr, div_mul_div_comm, ← mul_assoc,
    mul_comm (p : ℚ) ((p : ℚ) ^ e * p - 1), mul_div_mul_right _ _ hp0,
    mul_comm ((p : ℚ) - 1)]

private theorem seven_abundancy_split {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    abundancy (q ^ a) * (∏ p ∈ N.primeFactors.erase q, abundancy (p ^ N.factorization p)) =
      2 := by
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have ha : a ≠ 0 := by
    obtain ⟨k, hk⟩ := hao
    omega
  have hqin : q ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, h.ne_zero⟩
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self q ha) _
  let A (p : ℕ) := abundancy (p ^ N.factorization p)
  have hprod : (∏ p ∈ N.primeFactors, A p) = 2 := by
    have hfac := Nat.prod_factorization_pow_eq_self h.ne_zero
    change (∏ p ∈ N.factorization.support, p ^ N.factorization p) = N at hfac
    rw [Nat.support_factorization] at hfac
    change (∏ p ∈ N.primeFactors, abundancy (p ^ N.factorization p)) = 2
    rw [← seven_abundancy_prod _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp), hfac]
    exact (perfect_iff_abundancy_eq_two h.pos).mp h.perfect
  rw [← Finset.mul_prod_erase N.primeFactors A hqin] at hprod
  change abundancy (q ^ N.factorization q) *
    (∏ p ∈ N.primeFactors.erase q, abundancy (p ^ N.factorization p)) = 2 at hprod
  rw [hqa] at hprod
  exact hprod

/-- Bound the special ratio times the ratio product for at most six ordinary primes.

Restricted result; no published source was checked; novelty not verified. -/
theorem special_mul_prod_div_pred_le_of_common_index {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (T : Finset ℕ) (hT : T ⊆ N.primeFactors.erase q) (hcard : T.card ≤ 6) :
    ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
      ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((2 * 2 ^ 540 : ℕ) : ℚ) / (((2 ^ 90 - 1) ^ 6 : ℕ) : ℚ) := by
  let x : ℕ := 2 ^ 90
  let c : ℚ := 1 - 1 / (x : ℚ)
  have hxNat : 2 ≤ x := calc
    2 = (2 : ℕ) ^ 1 := (pow_one _).symm
    _ ≤ x := Nat.pow_le_pow_right (by decide +kernel) (by decide +kernel : 1 ≤ 90)
  have hx : (1 : ℚ) < (x : ℚ) := by
    exact_mod_cast (show 1 < x from hxNat)
  have hx0 : (0 : ℚ) < (x : ℚ) := zero_lt_one.trans hx
  have hc : c = ((x : ℚ) - 1) / (x : ℚ) := by
    change 1 - 1 / (x : ℚ) = ((x : ℚ) - 1) / (x : ℚ)
    rw [sub_div, div_self hx0.ne']
  have hc0 : 0 < c := by
    rw [hc]
    exact div_pos (sub_pos.mpr hx) hx0
  have hc1 : c ≤ 1 := sub_le_self _ (div_nonneg zero_le_one hx0.le)
  have hprime {p : ℕ} (hp : p ∈ N.primeFactors.erase q) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hq0 : 0 ≤ abundancy (q ^ a) := zero_le_one.trans (seven_one_le_abundancy_pow hq a)
  have hTprod : abundancy (q ^ a) * (∏ p ∈ T, abundancy (p ^ N.factorization p)) ≤ 2 := by
    have hle : (∏ p ∈ T, abundancy (p ^ N.factorization p)) ≤
        ∏ p ∈ N.primeFactors.erase q, abundancy (p ^ N.factorization p) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hT
      (fun p hp => zero_le_one.trans (seven_one_le_abundancy_pow (hprime (hT hp)) _))
      (fun p hp _ => seven_one_le_abundancy_pow (hprime hp) _)
    exact (mul_le_mul_of_nonneg_left hle hq0).trans_eq (seven_abundancy_split h hq hN hqm)
  have hlocal : ∀ p ∈ T, sevenRatio p * c ≤ abundancy (p ^ N.factorization p) := by
    intro p hp
    have hpp := hprime (hT hp)
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp (hT hp)
    have he := Nat.le_of_dvd (Nat.succ_pos _) (hdiv p hpN hpq)
    have h90 : 90 ≤ N.factorization p + 1 := calc
      90 ≤ l - 1 + 1 := by omega
      _ = l := Nat.sub_add_cancel hl.one_lt.le
      _ ≤ _ := he
    have hpow : (x : ℚ) ≤ (p : ℚ) ^ (N.factorization p + 1) := by
      rw [← Nat.cast_pow]
      exact Nat.cast_le.mpr ((Nat.pow_le_pow_left hpp.two_le 90).trans
        (Nat.pow_le_pow_right hpp.one_lt.le h90))
    have hinv := one_div_le_one_div_of_le hx0 hpow
    rw [seven_abundancy_pow hpp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hinv 1) (sevenRatio_nonneg hpp.two_le)
  have hscaled : (abundancy (q ^ a) * ∏ p ∈ T, sevenRatio p) * c ^ T.card ≤ 2 := by
    have hle : (∏ p ∈ T, sevenRatio p * c) ≤ ∏ p ∈ T, abundancy (p ^ N.factorization p) :=
      Finset.prod_le_prod₀ (fun p hp =>
        mul_nonneg (sevenRatio_nonneg (hprime (hT hp)).two_le) hc0.le) hlocal
    rw [Finset.prod_mul_distrib, Finset.prod_const] at hle
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hle hq0).trans hTprod
  have hcPow : c ^ 6 ≤ c ^ T.card := by
    calc
      c ^ 6 = c ^ T.card * c ^ (6 - T.card) := by
        rw [← pow_add, show T.card + (6 - T.card) = 6 by omega]
      _ ≤ c ^ T.card * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hc0.le hc1) (pow_nonneg hc0.le _)
      _ = c ^ T.card := mul_one _
  have hratio0 : 0 ≤ abundancy (q ^ a) * ∏ p ∈ T, sevenRatio p :=
    mul_nonneg hq0 (Finset.prod_nonneg fun p hp => sevenRatio_nonneg (hprime (hT hp)).two_le)
  change abundancy (q ^ a) * (∏ p ∈ T, sevenRatio p) ≤ _
  calc
    _ ≤ 2 / c ^ 6 := (le_div_iff₀ (pow_pos hc0 6)).mpr
      ((mul_le_mul_of_nonneg_left hcPow hratio0).trans hscaled)
    _ = 2 * (x : ℚ) ^ 6 / ((x : ℚ) - 1) ^ 6 := by
      rw [hc, div_pow, div_div_eq_mul_div]
    _ = ((2 * x ^ 6 : ℕ) : ℚ) / (((x - 1) ^ 6 : ℕ) : ℚ) := by
      have hcast (n : ℕ) (hn : 1 ≤ n) :
          ((2 * n ^ 6 : ℕ) : ℚ) / (((n - 1) ^ 6 : ℕ) : ℚ) =
            2 * (n : ℚ) ^ 6 / ((n : ℚ) - 1) ^ 6 := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_ofNat, Nat.cast_one]
      exact (hcast x ((by decide +kernel : 1 ≤ 2).trans hxNat)).symm
    _ = _ := by
      have hexp : (540 : ℕ) = 90 * 6 := rfl
      have hpow (b : ℕ) : b ^ 540 = (b ^ 90) ^ 6 :=
        (congrArg (fun k : ℕ => b ^ k) hexp).trans (pow_mul b 90 6)
      exact congrArg
        (fun n : ℕ => ((2 * n : ℕ) : ℚ) / (((x - 1) ^ 6 : ℕ) : ℚ)) (hpow 2).symm

/-- Bound a special prime power ratio by the ratio of the prime to its predecessor.

Restricted result; no published source was checked; novelty not verified. -/
theorem special_ratio_lt {q a : ℕ} (hq : q.Prime) :
    ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) < (q : ℚ) / ((q : ℚ) - 1) :=
  abundancy_prime_pow_lt hq a

/-- Evaluate the special ratio when the exponent is one.

Restricted result; no published source was checked; novelty not verified. -/
theorem special_ratio_one {q : ℕ} (hq : q.Prime) :
    ((σ 1 (q ^ 1) : ℕ) : ℚ) / ((q ^ 1 : ℕ) : ℚ) = ((q + 1 : ℕ) : ℚ) / (q : ℚ) := by
  have hs : σ 1 (q ^ 1) = q + 1 := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, Nat.add_comm 1 q]
  rw [hs, pow_one]

/-- Express the special ratio at exponent five using natural number powers.

Restricted result; no published source was checked; novelty not verified. -/
theorem special_ratio_five {q : ℕ} (hq : q.Prime) :
    ((σ 1 (q ^ 5) : ℕ) : ℚ) / ((q ^ 5 : ℕ) : ℚ) =
      ((q ^ 6 - 1 : ℕ) : ℚ) / ((q ^ 5 * (q - 1) : ℕ) : ℚ) := by
  change abundancy (q ^ 5) = _
  have hq6 : 1 ≤ q ^ 6 := Nat.one_le_pow _ _ hq.pos
  simp only [seven_abundancy_geom hq, Nat.cast_sub hq6, Nat.cast_sub hq.one_lt.le,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_one]

/-- Bound the special ratio below by its value at exponent nine.

Restricted result; no published source was checked; novelty not verified. -/
theorem special_ratio_ge_nine {q a : ℕ} (hq : q.Prime) (ha : 9 ≤ a) :
    (q : ℚ) / ((q : ℚ) - 1) * (((q ^ 10 - 1 : ℕ) : ℚ) / ((q ^ 10 : ℕ) : ℚ)) ≤
      ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hp : (q : ℚ) ^ 10 ≤ (q : ℚ) ^ (a + 1) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right hq.one_lt.le (by omega))
  have hrecip := one_div_le_one_div_of_le (pow_pos hq0 10) hp
  change sevenRatio q * (((q ^ 10 - 1 : ℕ) : ℚ) / ((q ^ 10 : ℕ) : ℚ)) ≤ abundancy (q ^ a)
  have hq10 : 1 ≤ q ^ 10 := Nat.one_le_pow _ _ hq.pos
  simp only [Nat.cast_sub hq10, Nat.cast_one, Nat.cast_pow]
  rw [sub_div, div_self (pow_ne_zero 10 hq0.ne'), seven_abundancy_pow hq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hrecip 1) (sevenRatio_nonneg hq.two_le)

/-- Transfer of a closed power comparison to a special prime below `10 ^ 20`. -/
private theorem seven_pow_transfer {q p b c e : ℕ} (hq20 : q ≤ 10 ^ 20) (hpb : p - 1 ≤ b)
    (hcp : c ≤ p) (hbc : (10 ^ 20) ^ b ≤ c ^ e) : q ^ (p - 1) ≤ p ^ e :=
  (Nat.pow_le_pow_left hq20 (p - 1)).trans
    ((Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) hpb).trans
      (hbc.trans (Nat.pow_le_pow_left hcp e)))

/-- Show that ordinary primes up to 1100 divide the Euler index under the stated bounds.

Restricted result; no published source was checked; novelty not verified. -/
theorem dvd_eulerIndex_of_common_index_of_le_1100 {N q a m l p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl8000 : 8000 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 6) (hq20 : q ≤ 10 ^ 20)
    (hp : p ∈ N.primeFactors.erase q) (hp1100 : p ≤ 1100) :
    p ∣ eulerIndex q a m := by
  obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpN
  have hp3 := seven_three_le_of_mem h hpN
  have hv : l - 1 ≤ N.factorization p := by
    apply Nat.le_of_succ_le_succ
    change l - 1 + 1 ≤ N.factorization p + 1
    rw [Nat.sub_add_cancel hl.one_lt.le]
    exact Nat.le_of_dvd (Nat.succ_pos _) (hdiv p hpN hpq)
  have hlarge : q ^ (p - 1) ≤ p ^ 7993 := by
    by_cases hp185 : p ≤ 185
    · exact seven_pow_transfer hq20 (b := 184) (c := 3) (by omega) hp3 (by decide +kernel)
    by_cases hp900 : p ≤ 900
    · exact seven_pow_transfer hq20 (b := 899) (c := 186) (by omega) (by omega)
        (by decide +kernel)
    · exact seven_pow_transfer hq20 (b := 1099) (c := 901) (by omega) (by omega)
        (by decide +kernel)
  have hexp : 7993 ≤ N.factorization p - 6 := by omega
  have hmono : ∀ e : ℕ, e ≤ N.factorization p - 6 → p ^ e ≤ p ^ (N.factorization p - 6) :=
    fun _ he => Nat.pow_le_pow_right hpp.pos he
  exact dvd_eulerIndex_of_special_pow_pred_le h hq hN hqm hpp (seven_dvd_m hq hN hp) hk
    (hlarge.trans (hmono 7993 hexp))

end OddPerfect

#print axioms OddPerfect.exists_receivers_of_common_index_of_card_le_six
#print axioms OddPerfect.card_le_card_of_receiver_powers
#print axioms OddPerfect.lt_special_mul_prod_head_of_supported
#print axioms OddPerfect.special_mul_prod_div_pred_le_of_common_index
#print axioms OddPerfect.special_ratio_lt
#print axioms OddPerfect.special_ratio_one
#print axioms OddPerfect.special_ratio_five
#print axioms OddPerfect.special_ratio_ge_nine
#print axioms OddPerfect.dvd_eulerIndex_of_common_index_of_le_1100
