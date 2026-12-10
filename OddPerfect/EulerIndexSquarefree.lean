import OddPerfect.SpecialHalfSquarePureRows
import OddPerfect.SpecialHalfSquareReceivers
import OddPerfect.NagellPrime
import OddPerfect.DivisorCount
import OddPerfect.OmegaSevenFinal
import OddPerfect.Cyclotomic
import OddPerfect.Phi3

/-!
# A squarefree Euler index forces the cube of a prime in σ(q^a)

Setting: N = q^a m^2 odd perfect with special prime q, J = σ(m^2)/q^a the Euler index,
σ(q^a)/2 = b^2 u with u squarefree, so that J = u h^2 with h = m/(u b). If J is squarefree, then
h = 1, m = u b and m < q^a. If moreover b and u were coprime, the primes of u would have
exponent 2 in N and rows r^2 + r + 1, and each prime of u would occur exactly once in the rows
of the primes of m. A row r^2 + r + 1 that is a power of q equals q (Nagell's theorem for a
prime r, `NagellPrime`), so at most one prime r0 of u has such a row; every other prime of u
uses one prime of u in its own row. So the rows of the primes of b receive at most one prime of
u. The primes of u are 3, at most one prime 1 mod 3 (it puts a factor 3 into J), and primes
2 mod 3, which only the rows of b can supply. The primes of b with a row that is a power of q
divide (a + 1)/2 (`SpecialHalfSquarePureRows`), and so does r0. This gives
ω(N) ≤ ω((a + 1)/2) + 4, against ω(N) ≥ 7 and τ(a + 1) ≤ ω(N). Hence b and u have a common
prime p, and p^3 divides σ(q^a). This is a necessary condition; nothing else is excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eisf_mul_and_index {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m)) :
    m = u * b ∧ m / (u * b) = 1 ∧ eulerIndex q a m = u := by
  obtain ⟨hd, he⟩ := mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu
  have hunit : IsUnit (m / (u * b)) := by
    apply hJ
    rw [he, pow_two]
    exact dvd_mul_left _ _
  have hk : m / (u * b) = 1 := Nat.dvd_one.mp hunit.dvd
  refine ⟨?_, hk, ?_⟩
  · simpa only [hk, mul_one] using (Nat.mul_div_cancel' hd).symm
  · simpa only [hk, one_pow, mul_one] using he

private lemma eisf_even_half {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  omega

private lemma eisf_sq_mul_squarefree (n : ℕ) :
    ∃ b u : ℕ, n = b ^ 2 * u ∧ Squarefree u := by
  obtain ⟨b, u, h₁, h₂⟩ := exists_sq_mul_squarefree n
  exact ⟨b, u, by solve_by_elim only [Eq.symm, h₁, h₂], by assumption⟩

private lemma eisf_primeFactors_pow (x : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (x ^ k).primeFactors = x.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, hn⟩
    exact ⟨hp, hp.dvd_of_dvd_pow hd, fun hz => hn (by rw [hz, zero_pow hk])⟩
  · rintro ⟨hp, hd, hn⟩
    exact ⟨hp, hd.trans (dvd_pow_self x hk), pow_ne_zero k hn⟩

private lemma eisf_prod_dvd {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma eisf_factor_dvd {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    eisf_prod_dvd (Finset.singleton_subset_iff.mpr hp) f

private lemma eisf_dvd_prod_iff {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
    q ∣ (∏ p ∈ S, f p) ↔ ∃ p ∈ S, q ∣ f p := by
  constructor
  · induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact fun hd => False.elim (hq.ne_one (Nat.dvd_one.mp hd))
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp, hq.dvd_mul]
      rintro (hd | hd)
      · exact ⟨p, Finset.mem_insert_self _ _, hd⟩
      · obtain ⟨r, hr, hdr⟩ := ih hd
        exact ⟨r, Finset.mem_insert_of_mem hr, hdr⟩
  · rintro ⟨p, hp, hd⟩
    exact hd.trans (eisf_factor_dvd f hp)

private lemma eisf_sigma_prime_pow_product (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, σ 1 (p ^ e p)) = σ 1 (∏ p ∈ S, p ^ e p) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, isMultiplicative_sigma.map_one]
  | @insert p S hp ih =>
    have hpp := hS p (Finset.mem_insert_self _ _)
    have hpr : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hc : Nat.Coprime p (∏ r ∈ S, r ^ e r) := by
      apply hpp.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨r, hr, hdr⟩ := (eisf_dvd_prod_iff hpp S (fun r => r ^ e r)).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq hpp (hpr r hr)).mp (hpp.dvd_of_dvd_pow hdr)
      exact hp (he.symm ▸ hr)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, ih hpr]
    exact (isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (e p))).symm

private lemma eisf_sigma_product {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p)) = σ 1 n := by
  have hprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  exact (eisf_sigma_prime_pow_product _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)).trans
    (congrArg (fun x => σ 1 x) hprod)

private lemma eisf_coprime_of_mul_dvd {x y u : ℕ} (hu : Squarefree u) (hd : x * y ∣ u) :
    Nat.Coprime x y := by
  by_contra hc
  have hg : Nat.gcd x y ≠ 1 := hc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpx := hpg.trans (Nat.gcd_dvd_left x y)
  have hpy := hpg.trans (Nat.gcd_dvd_right x y)
  have hu' : IsUnit p := hu p ((mul_dvd_mul hpx hpy).trans hd)
  exact hp.ne_one (Nat.dvd_one.mp hu'.dvd)

private lemma eisf_card_le_product {u : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0)
    (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ S, f p ≠ 1)
    (hd : (∏ p ∈ S, f p) ∣ u) :
    S.card ≤ (∏ p ∈ S, f p).primeFactors.card := by
  induction S using Finset.induction_on with
  | empty => exact Nat.zero_le _
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp] at hd ⊢
    have hc := eisf_coprime_of_mul_dvd hu hd
    have hfp := hf p (Finset.mem_insert_self _ _)
    have hfp0 : f p ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hd
      exact hu0 (Nat.eq_zero_of_zero_dvd hd)
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hfp
    have hpos : 0 < (f p).primeFactors.card :=
      Finset.card_pos.mpr ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrd, hfp0⟩⟩
    have hle := ih (fun r hr => hf r (Finset.mem_insert_of_mem hr))
      ((dvd_mul_left _ _).trans hd)
    rw [Finset.card_insert_of_notMem hp, hc.primeFactors_mul,
      Finset.card_union_of_disjoint hc.disjoint_primeFactors]
    omega

private lemma eisf_padic_eq_factorization {q n : ℕ} (hq : q.Prime) :
    padicValNat q n = n.factorization q := by
  rw [Nat.factorization_def _ hq, Nat.padicValNat_def]

private lemma eisf_pure_square_dvd_half {r q a : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hr2 : r ≠ 2) (hrσ : r ∣ σ 1 (q ^ a)) (hrow : phi3 r = q)
    (hhalf : a + 1 = 2 * ((a + 1) / 2)) : r ∣ (a + 1) / 2 := by
  have hpred : r ∣ q - 1 := by
    rw [← hrow, phi3, Nat.add_sub_cancel]
    exact ⟨r + 1, by ring⟩
  have hlte := padicValNat_sigma_prime_pow_of_dvd_pred (a := a) hq hr hr2 hpred
  have hσ0 := (sigma_pos 1 (q ^ a) (pow_ne_zero a hq.ne_zero)).ne'
  have hv : 1 ≤ (σ 1 (q ^ a)).factorization r := by
    have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrσ, hσ0⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hrmem
    exact Nat.pos_of_ne_zero hrmem
  have hle : 1 ≤ (a + 1).factorization r := by
    rw [eisf_padic_eq_factorization hr, eisf_padic_eq_factorization hr] at hlte
    rwa [← hlte]
  have hra : r ∣ a + 1 := by
    have hrmem : r ∈ (a + 1).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    exact Nat.dvd_of_mem_primeFactors hrmem
  rw [hhalf] at hra
  exact (hr.dvd_mul.mp hra).resolve_left fun hd =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)

private lemma eisf_two_pow_le_card_divisors {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hn
  have hle : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p + 1 := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  rw [hcard, ← Finset.prod_const]
  exact Finset.prod_le_prod hle

private lemma eisf_linear_lt_two_pow {t : ℕ} (ht : 3 ≤ t) : t + 4 < 2 ^ t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 3 := ⟨t - 3, by omega⟩
  clear ht
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
    omega

private lemma eisf_primeFactors_subset {v u : ℕ} (hu : u ≠ 0) (hd : v ∣ u) :
    v.primeFactors ⊆ u.primeFactors :=
  fun _ hp => Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd, hu⟩

private lemma eisf_card_impure_le {u : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0)
    {S : Finset ℕ} {f : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hS : (∏ p ∈ S, f p) ∣ u) (hf : ∀ p ∈ S.filter P, f p ≠ 1) :
    (S.filter P).card ≤ (∏ p ∈ S, f p).primeFactors.card := by
  have hsub := eisf_prod_dvd (show S.filter P ⊆ S from
    fun _ hp => (Finset.mem_filter.mp hp).1) f
  have hS0 : (∏ p ∈ S, f p) ≠ 0 := by
    intro h0
    rw [h0] at hS
    exact hu0 (Nat.eq_zero_of_zero_dvd hS)
  exact (eisf_card_le_product hu hu0 _ f hf (hsub.trans hS)).trans
    (Finset.card_le_card (eisf_primeFactors_subset hS0 hsub))

private lemma eisf_not_coprime {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m)) :
    ¬ Nat.Coprime b u := by
  classical
  intro hcop
  obtain ⟨hm, hqa, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  obtain ⟨hmul, hk, hJu⟩ := eisf_mul_and_index h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  let R := u.primeFactors
  let E := b.primeFactors
  let n := (a + 1) / 2
  let row (p : ℕ) := σ 1 (p ^ N.factorization p)
  let c (p : ℕ) := ordCompl[q] (row p)
  let pure (p : ℕ) : Prop := row p = q ^ padicValNat q (row p)
  let Z := R.filter pure
  let B := E.filter pure
  let I := R.filter (fun p => ¬ pure p)
  let F := E.filter (fun p => ¬ pure p)
  let K := ∏ p ∈ R, c p
  let L := ∏ p ∈ E, c p
  have hdis : Disjoint R E := hcop.symm.disjoint_primeFactors
  have hmpf : m.primeFactors = R ∪ E := by
    rw [hmul, Nat.primeFactors_mul hu0 hb0]
  have hpmq {p : ℕ} (hp : p ∈ m.primeFactors) : p ≠ q :=
    fun he => hqm (he ▸ Nat.dvd_of_mem_primeFactors hp)
  have hRm : R ⊆ m.primeFactors := by
    intro r hr
    rw [hmpf]
    exact Finset.mem_union.mpr (Or.inl hr)
  have hnotb {r : ℕ} (hr : r ∈ R) : ¬ r ∣ b := by
    intro hd
    have he : r ∈ E := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, hd, hb0⟩
    exact (Finset.disjoint_left.mp hdis) hr he
  have hqs : q.primeFactors = {q} := by
    ext p
    rw [Finset.mem_singleton]
    constructor
    · intro hp
      exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hq).mp
        (Nat.dvd_of_mem_primeFactors hp)
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨hq, dvd_refl _, hq.ne_zero⟩
  have hNpf : N.primeFactors = insert q (R ∪ E) := by
    rw [hN, Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
      eisf_primeFactors_pow q ha.pos.ne', eisf_primeFactors_pow m two_ne_zero,
      hqs, hmpf]
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have hNcard : N.primeFactors.card = R.card + E.card + 1 := by
    have hqnot : q ∉ R ∪ E := fun hp => hpmq (hmpf.symm ▸ hp) rfl
    rw [hNpf, Finset.card_insert_of_notMem hqnot, Finset.card_union_of_disjoint hdis]
  have hrowR {r : ℕ} (hr : r ∈ R) : row r = phi3 r := by
    have huval : u.factorization r = 1 := by
      have hf := hu.natFactorization_le_one r
      have hr' : r ∈ u.primeFactors := hr
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hr'
      omega
    have hmval : m.factorization r = 1 := by
      rw [hmul, Nat.factorization_mul hu0 hb0, Finsupp.add_apply, huval,
        Nat.factorization_eq_zero_of_not_dvd (hnotb hr), add_zero]
    have hnval := hfac r (hpmq (hRm hr))
    rw [Nat.factorization_pow] at hnval
    change N.factorization r = 2 * m.factorization r at hnval
    rw [hmval, mul_one] at hnval
    change σ 1 (r ^ N.factorization r) = phi3 r
    rw [hnval]
    exact sigma_prime_sq (Nat.prime_of_mem_primeFactors hr)
  have hrowprod : (∏ p ∈ m.primeFactors, row p) = σ 1 (m ^ 2) := by
    rw [← eisf_sigma_product (pow_ne_zero 2 hm), eisf_primeFactors_pow m two_ne_zero]
    exact Finset.prod_congr rfl fun p hp => by
      change σ 1 (p ^ N.factorization p) = σ 1 (p ^ (m ^ 2).factorization p)
      rw [hfac p (hpmq hp)]
  have hσm : σ 1 (m ^ 2) = q ^ a * u := by
    rw [sigma_sq_eq_mul_eulerIndex h hq hN hqm, hJu]
  have hsplit (p : ℕ) : ordProj[q] (row p) * c p = row p := by
    change ordProj[q] (row p) * ordCompl[q] (row p) = row p
    rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hc_dvd (p : ℕ) : c p ∣ row p := by
    rw [← hsplit p]
    exact dvd_mul_left _ _
  have hcnonunit {p : ℕ} (hp : ¬ pure p) : c p ≠ 1 := by
    intro hc
    have hs := hsplit p
    rw [hc, mul_one] at hs
    apply hp
    change row p = q ^ padicValNat q (row p)
    rw [eisf_padic_eq_factorization hq]
    exact hs.symm
  have hKL : K * L ∣ u := by
    change (∏ p ∈ R, c p) * (∏ p ∈ E, c p) ∣ u
    rw [← Finset.prod_union hdis, ← hmpf]
    have hd : (∏ p ∈ m.primeFactors, c p) ∣ q ^ a * u := by
      rw [← hσm, ← hrowprod]
      apply Finset.prod_dvd_prod_of_dvd
      intro p _
      exact hc_dvd p
    have hcoprod : Nat.Coprime (∏ p ∈ m.primeFactors, c p) (q ^ a) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply hq.coprime_iff_not_dvd.mpr
      intro hdiv
      obtain ⟨p, hp, hpd⟩ := (eisf_dvd_prod_iff hq m.primeFactors c).mp hdiv
      have hp0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hrow0 : row p ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hp0)).ne'
      exact (hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hrow0)) hpd
    exact hcoprod.dvd_of_dvd_mul_left hd
  have hKd : K ∣ u := (dvd_mul_right K L).trans hKL
  have hLd : L ∣ u := (dvd_mul_left L K).trans hKL
  have hL0 : L ≠ 0 := fun h0 => hu0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hLd))
  have hKLcard : K.primeFactors.card + L.primeFactors.card ≤ R.card := by
    have hc := eisf_coprime_of_mul_dvd hu hKL
    rw [← Finset.card_union_of_disjoint hc.disjoint_primeFactors, ← hc.primeFactors_mul]
    exact Finset.card_le_card (eisf_primeFactors_subset hu0 hKL)
  have hIcard : I.card ≤ K.primeFactors.card :=
    eisf_card_impure_le hu hu0 (S := R) (f := c) (P := fun p => ¬ pure p) hKd
      (fun _ hp => hcnonunit (Finset.mem_filter.mp hp).2)
  have hZR : Z.card + I.card = R.card :=
    Finset.card_filter_add_card_filter_not pure
  have hLcard : L.primeFactors.card ≤ Z.card := by omega
  have hFcard : F.card ≤ Z.card :=
    (eisf_card_impure_le hu hu0 (S := E) (f := c) (P := fun p => ¬ pure p) hLd
      (fun _ hp => hcnonunit (Finset.mem_filter.mp hp).2)).trans hLcard
  have hBE : B.card + F.card = E.card :=
    Finset.card_filter_add_card_filter_not pure
  have hZrow {r : ℕ} (hr : r ∈ Z) : phi3 r = q := by
    obtain ⟨hru, hpure⟩ := Finset.mem_filter.mp hr
    have he : phi3 r = q ^ padicValNat q (row r) := (hrowR hru).symm.trans hpure
    have hpos : 1 < phi3 r := by
      have hprime := (Nat.prime_of_mem_primeFactors hru).two_le
      unfold phi3
      omega
    have hj : 1 ≤ padicValNat q (row r) := by
      by_contra hj
      rw [show padicValNat q (row r) = 0 by omega, pow_zero] at he
      omega
    rw [phi3_eq_prime_pow_exponent hq (Nat.prime_of_mem_primeFactors hru) hj he, pow_one] at he
    exact he
  have hZcard : Z.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr s hs
    exact phi3_strictMono.injective ((hZrow hr).trans (hZrow hs).symm)
  let R1 := R.filter (fun r => r % 3 = 1)
  let R2 := R.filter (fun r => r % 3 = 2)
  have hR1 : R1.card ≤ 1 := by
    have he : R.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))) = R1 := by
      apply Finset.filter_congr
      intro r hr
      simp [hk, hnotb hr]
    have hle := card_receivers_le_eulerIndex h hq hN hqm hT hu
    rw [he] at hle
    exact hle.trans (hJ.natFactorization_le_one 3)
  have hR2 : R2.card ≤ Z.card := by
    refine (Finset.card_le_card (show R2 ⊆ L.primeFactors from ?_)).trans hLcard
    intro r hr
    obtain ⟨hru, hrmod⟩ := Finset.mem_filter.mp hr
    have hrp := Nat.prime_of_mem_primeFactors hru
    have hrq := hpmq (hRm hru)
    have hd : r ∣ ∏ p ∈ m.primeFactors, row p := by
      rw [hrowprod, hσm]
      exact (Nat.dvd_of_mem_primeFactors hru).trans (dvd_mul_left _ _)
    obtain ⟨p, hpm, hpd⟩ := (eisf_dvd_prod_iff hrp m.primeFactors row).mp hd
    have hpE : p ∈ E := by
      rw [hmpf, Finset.mem_union] at hpm
      refine hpm.resolve_left fun hpR => ?_
      have h3 : r ≠ 3 := by omega
      have h1 := prime_dvd_phi3_mod_three hrp h3 ((hrowR hpR) ▸ hpd)
      omega
    have hdc : r ∣ c p := by
      rw [← hsplit p] at hpd
      refine (hrp.dvd_mul.mp hpd).resolve_left fun hdiv => ?_
      exact hrq ((Nat.prime_dvd_prime_iff_eq hrp hq).mp (hrp.dvd_of_dvd_pow hdiv))
    exact Nat.mem_primeFactors.mpr ⟨hrp, hdc.trans (eisf_factor_dvd c hpE), hL0⟩
  have hRcard : R.card ≤ Z.card + 2 := by
    have hs : R ⊆ insert 3 (R1 ∪ R2) := by
      intro r hr
      by_cases hr0 : r % 3 = 0
      · have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three
          (Nat.prime_of_mem_primeFactors hr)).mp (Nat.dvd_of_mod_eq_zero hr0)
        exact Finset.mem_insert.mpr (Or.inl he.symm)
      · apply Finset.mem_insert_of_mem
        by_cases hr1 : r % 3 = 1
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hr, hr1⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hr, by omega⟩))
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_insert_le 3 (R1 ∪ R2)
    have h3 := Finset.card_union_le R1 R2
    omega
  have hhalf : a + 1 = 2 * n := by
    have := Nat.odd_iff.mp ha
    dsimp [n]
    omega
  have hn : n ≠ 0 := by omega
  have hZB : Z.card + B.card ≤ n.primeFactors.card := by
    have hsub : Z ∪ B ⊆ n.primeFactors := by
      intro r hr
      rcases Finset.mem_union.mp hr with hr | hr
      · have hru := (Finset.mem_filter.mp hr).1
        have hrp := Nat.prime_of_mem_primeFactors hru
        have hr2 : r ≠ 2 := by
          intro he
          have hrN : r ∣ N := ((Nat.dvd_of_mem_primeFactors (hRm hru)).trans
            (dvd_pow_self m two_ne_zero)).trans (hN ▸ dvd_mul_left (m ^ 2) (q ^ a))
          exact h.not_two_dvd (he ▸ hrN)
        have hrσ : r ∣ σ 1 (q ^ a) := by
          rw [eisf_even_half h hq hN hqm, hT]
          exact ((Nat.dvd_of_mem_primeFactors hru).trans (dvd_mul_left u (b ^ 2))).mul_left 2
        exact Nat.mem_primeFactors.mpr
          ⟨hrp, eisf_pure_square_dvd_half hrp hq hr2 hrσ (hZrow hr) hhalf, hn⟩
      · obtain ⟨hrb, hpure⟩ := Finset.mem_filter.mp hr
        change r ∈ b.primeFactors at hrb
        have hrp := Nat.prime_of_mem_primeFactors hrb
        have hd := pow_dvd_half_succ_of_sigma_eq_special_pow h hq hN hqm hT hrp
          (Nat.dvd_of_mem_primeFactors hrb) hpure
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hrb
        exact Nat.mem_primeFactors.mpr
          ⟨hrp, (dvd_pow_self r (by omega : 2 * b.factorization r - 1 ≠ 0)).trans hd, hn⟩
    have hdis' : Disjoint Z B := Finset.disjoint_left.mpr fun _ hr hs =>
      (Finset.disjoint_left.mp hdis) (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hs).1
    rw [← Finset.card_union_of_disjoint hdis']
    exact Finset.card_le_card hsub
  have hupper : N.primeFactors.card ≤ n.primeFactors.card + 4 := by omega
  have ht : 3 ≤ n.primeFactors.card := by
    have := seven_le_card_primeFactors h
    omega
  have hqN : q ∈ N.primeFactors := by
    rw [hNpf]
    exact Finset.mem_insert_self _ _
  have hτ := card_divisors_succ_factorization_le h hqN
  rw [hqa] at hτ
  have hnsub := eisf_primeFactors_subset (Nat.succ_ne_zero a)
    (show n ∣ a + 1 from ⟨2, hhalf.trans (Nat.mul_comm 2 n)⟩)
  have hpow : 2 ^ n.primeFactors.card ≤ (a + 1).divisors.card :=
    (Nat.pow_le_pow_right (by decide) (Finset.card_le_card hnsub)).trans
      (eisf_two_pow_le_card_divisors (Nat.succ_ne_zero a))
  exact (not_lt_of_ge (hpow.trans (hτ.trans hupper))) (eisf_linear_lt_two_pow ht)

/-- If the Euler index is squarefree and `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, then
`m = u * b`.
No published source was checked; novelty not verified. -/
theorem eq_mul_of_squarefree_eulerIndex {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m)) :
    m = u * b :=
  (eisf_mul_and_index h hq hN hqm hT hu hJ).1

/-- If the Euler index is squarefree, then `m < q ^ a`.
No published source was checked; novelty not verified. -/
theorem lt_special_pow_of_squarefree_eulerIndex {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) :
    m < q ^ a := by
  obtain ⟨b, u, hT, hu⟩ := eisf_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hb : b ≠ 0 := fun hz => hm (by rw [hmul, hz, mul_zero])
  have hbb : b ≤ b ^ 2 := calc
    b = 1 * b := (one_mul b).symm
    _ ≤ b * b := Nat.mul_le_mul_right b (Nat.pos_of_ne_zero hb)
    _ = b ^ 2 := (pow_two b).symm
  have hle : m ≤ σ 1 (q ^ a) / 2 := by
    rw [hmul, hT, mul_comm u b]
    exact Nat.mul_le_mul_right u hbb
  have hq2 := hq.two_le
  have hprod : σ 1 (q ^ a) * (q - 1) < (2 * q ^ a) * (q - 1) := calc
    _ = q ^ (a + 1) - 1 := sigma_prime_pow_mul_pred hq a
    _ < q ^ (a + 1) := by have := pow_pos hq.pos (a + 1); omega
    _ = q ^ a * q := pow_succ q a
    _ ≤ q ^ a * (2 * (q - 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hlt : σ 1 (q ^ a) < 2 * q ^ a := by
    by_contra hn
    exact (not_le_of_gt hprod) (Nat.mul_le_mul_right (q - 1) (Nat.le_of_not_gt hn))
  omega

/-- If the Euler index is squarefree and `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, then
`b` and `u` are not coprime.
No published source was checked; novelty not verified. -/
theorem not_coprime_of_squarefree_eulerIndex {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m)) :
    ¬ Nat.Coprime b u :=
  eisf_not_coprime h hq hN hqm hT hu hJ

/-- If the Euler index is squarefree, the cube of a prime divides `σ(q ^ a)`.
No published source was checked; novelty not verified. -/
theorem exists_prime_cube_dvd_sigma_special_of_squarefree_eulerIndex {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) :
    ∃ p, p.Prime ∧ p ^ 3 ∣ σ 1 (q ^ a) := by
  obtain ⟨b, u, hT, hu⟩ := eisf_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  have hg : Nat.gcd b u ≠ 1 := not_coprime_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpb := hpg.trans (Nat.gcd_dvd_left b u)
  have hpu := hpg.trans (Nat.gcd_dvd_right b u)
  refine ⟨p, hp, ?_⟩
  have hd : p ^ 3 ∣ b ^ 2 * u := by
    rw [pow_succ p 2]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hpb 2) hpu
  rw [eisf_even_half h hq hN hqm, hT]
  exact hd.mul_left 2

end OddPerfect

#print axioms OddPerfect.eq_mul_of_squarefree_eulerIndex
#print axioms OddPerfect.lt_special_pow_of_squarefree_eulerIndex
#print axioms OddPerfect.not_coprime_of_squarefree_eulerIndex
#print axioms OddPerfect.exists_prime_cube_dvd_sigma_special_of_squarefree_eulerIndex
