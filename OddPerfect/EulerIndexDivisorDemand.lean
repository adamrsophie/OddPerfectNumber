import OddPerfect.EulerIndexExponentBound
import OddPerfect.Reciprocity

/-!
# Divisor demand of the prime factors of the Euler index

Let `N = q ^ a * m ^ 2` be an odd perfect number in Euler's form, with `q` the special prime and
`q ∤ m`, and let `J = eulerIndex q a m`, `S = primeFactors J`, `k = |S|`, and let `h` be the
number of primes of `S` that are `3 mod 4`. For `p ∈ S` write `n_p = v_p(N) + 1`.

Every divisor `d > 1` of `n_p` gets a primitive prime divisor of `σ(p ^ (n_p - 1))` of order
`d`; these primes are distinct, different from `p`, and lie in `{q} ∪ S`. A pair of distinct
primes of `S` that are both `3 mod 4` cannot divide each other's rows (quadratic reciprocity),
and at most `a` primes of `S` send a factor `q`. Hence

`∑_{p ∈ S} (τ(n_p) - 1) + h (h - 1) / 2 ≤ k (k - 1) + min a k`.

This is a bound for every odd perfect number; nothing is excluded. Restricted result; no
published source was checked; novelty not verified. The odd perfect number conjecture remains
open.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- `σ(p ^ v_p(n))` divides `σ(n)`. -/
private lemma eidd_sigma_component_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    σ 1 (p ^ n.factorization p) ∣ σ 1 n := by
  have hcop := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  calc σ 1 (ordProj[p] n) ∣ σ 1 (ordProj[p] n) * σ 1 (ordCompl[p] n) := dvd_mul_right _ _
    _ = σ 1 (ordProj[p] n * ordCompl[p] n) :=
      (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
    _ = σ 1 n := by rw [Nat.ordProj_mul_ordCompl_eq_self]

/-- The `p`-adic valuation is the exponent in the factorization. -/
private lemma eidd_pv {p n : ℕ} (hp : p.Prime) : padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def _ hp]

/-- Outside the special prime, the exponent in `N` is the exponent in `m ^ 2`. -/
private lemma eidd_fac_ne {N q a m p : ℕ} (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hm : m ≠ 0)
    (hpq : p ≠ q) : N.factorization p = (m ^ 2).factorization p := by
  rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm), Finsupp.add_apply,
    Nat.factorization_pow, hq.factorization]
  simp [Ne.symm hpq]

/-- Basic facts on a prime factor of the Euler index. -/
private lemma eidd_mem {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p ∈ (eulerIndex q a m).primeFactors) :
    p.Prime ∧ p ≠ q ∧ p ≠ 2 ∧ Even (N.factorization p) ∧
      σ 1 (p ^ N.factorization p) ∣ q ^ a * eulerIndex q a m := by
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm
  have hsig : σ 1 (m ^ 2) = q ^ a * eulerIndex q a m := sigma_sq_eq_mul_eulerIndex h hq hN hqm
  have hJm : eulerIndex q a m ∣ m ^ 2 := eulerIndex_dvd_sq h hq hN hqm
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m := hpp.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hp).trans hJm)
  have hpq : p ≠ q := by rintro rfl; exact hqm hpm
  have hpN : p ∣ N := hN ▸ (hpm.trans (dvd_pow_self m two_ne_zero)).mul_left _
  have hp2 : p ≠ 2 := by rintro rfl; exact h.not_two_dvd hpN
  have hfm := eidd_fac_ne hq hN hm hpq
  refine ⟨hpp, hpq, hp2, ⟨m.factorization p, ?_⟩, ?_⟩
  · rw [hfm, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, two_mul]
  · rw [← hsig, hfm]
    exact eidd_sigma_component_dvd hm2 hpp

/-- The special prime is not a prime factor of the Euler index. -/
private lemma eidd_q_not_mem {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q ∉ (eulerIndex q a m).primeFactors := by
  intro hmem
  have hJm : eulerIndex q a m ∣ m ^ 2 := eulerIndex_dvd_sq h hq hN hqm
  exact hqm (hq.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hmem).trans hJm))

/-- The divisors above `1` of `n_r` inject into the receivers of `r`: the prime factors of
`J` other than `r` that divide the row of `r`, and possibly `q`. -/
private lemma eidd_row_le {N q a m r : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r ∈ (eulerIndex q a m).primeFactors) :
    (N.factorization r + 1).divisors.card - 1 ≤
      (((eulerIndex q a m).primeFactors.erase r).filter
          fun t => t ∣ σ 1 (r ^ N.factorization r)).card +
        if q ∣ σ 1 (r ^ N.factorization r) then 1 else 0 := by
  classical
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm
  have hsig : σ 1 (m ^ 2) = q ^ a * eulerIndex q a m := sigma_sq_eq_mul_eulerIndex h hq hN hqm
  have hJ0 : eulerIndex q a m ≠ 0 := by
    intro e
    rw [e, mul_zero] at hsig
    exact (sigma_pos 1 _ hm2).ne' hsig
  obtain ⟨hrp, -, hr2, ⟨c, hc⟩, hrow⟩ := eidd_mem h hq hN hqm hr
  have hr3 : 3 ≤ r := by have := hrp.two_le; omega
  have hqS := eidd_q_not_mem h hq hN hqm
  obtain ⟨n, hn⟩ : ∃ n, n = N.factorization r + 1 := ⟨_, rfl⟩
  rw [← hn]
  have hn0 : n ≠ 0 := by omega
  have hnodd : n % 2 = 1 := by omega
  have hbig : (n.divisors.filter (3 ≤ ·)).card ≤
      ((insert q ((eulerIndex q a m).primeFactors.erase r)).filter
        fun t => t ∣ σ 1 (r ^ N.factorization r)).card := by
    calc _ ≤ (((insert q ((eulerIndex q a m).primeFactors.erase r)).filter
            fun t => t ∣ σ 1 (r ^ N.factorization r)).image
              fun s => orderOf (r : ZMod s)).card := by
          apply Finset.card_le_card
          intro d hd
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          have hdn : d ∣ N.factorization r + 1 := hn ▸ hd.1.1
          obtain ⟨s, hs, hsd, ho, -⟩ := exists_prime_dvd_sigma_orderOf_eq hrp hr3 hd.2 hdn
          refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨?_, hsd⟩, ho⟩
          have hsr : s ≠ r := by
            rintro rfl
            have : Fact s.Prime := ⟨hs⟩
            rw [ZMod.natCast_self, orderOf_zero] at ho
            omega
          rcases (Nat.Prime.dvd_mul hs).mp (hsd.trans hrow) with e | e
          · rw [(Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow e)]
            exact Finset.mem_insert_self q _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hsr, Nat.mem_primeFactors.mpr ⟨hs, e, hJ0⟩⟩)
      _ ≤ _ := Finset.card_image_le
  have hsmall : n.divisors ⊆ insert 1 (n.divisors.filter (3 ≤ ·)) := by
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    rw [Finset.mem_insert, Finset.mem_filter]
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hdn
      omega
    have hd2 : d ≠ 2 := by
      rintro rfl
      omega
    by_cases h3 : 3 ≤ d
    · exact Or.inr ⟨hd, h3⟩
    · left
      omega
  have hcard := (Finset.card_le_card hsmall).trans (Finset.card_insert_le _ _)
  have hins : ((insert q ((eulerIndex q a m).primeFactors.erase r)).filter
        fun t => t ∣ σ 1 (r ^ N.factorization r)).card =
      (((eulerIndex q a m).primeFactors.erase r).filter
          fun t => t ∣ σ 1 (r ^ N.factorization r)).card +
        if q ∣ σ 1 (r ^ N.factorization r) then 1 else 0 := by
    rw [Finset.filter_insert]
    split_ifs with hqd
    · rw [Finset.card_insert_of_notMem]
      intro hmem
      exact hqS (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1)
    · rfl
  omega

/-- Two prime factors of the Euler index that are both `3 mod 4` do not divide each other's
rows. -/
private lemma eidd_not_both {N q a m p t : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p ∈ (eulerIndex q a m).primeFactors)
    (ht : t ∈ (eulerIndex q a m).primeFactors) (hp4 : p % 4 = 3) (ht4 : t % 4 = 3)
    (hpt : t ∣ σ 1 (p ^ N.factorization p)) : ¬ p ∣ σ 1 (t ^ N.factorization t) := by
  intro htp
  obtain ⟨hpp, -, hp2, hpe, -⟩ := eidd_mem h hq hN hqm hp
  obtain ⟨htt, -, ht2, hte, -⟩ := eidd_mem h hq hN hqm ht
  have : Fact p.Prime := ⟨hpp⟩
  have : Fact t.Prime := ⟨htt⟩
  have h1 := legendreSym_receiver_of_dvd_sigma_even hp2 ht2 hpe hpt
  have h2 := legendreSym_eq_one_of_dvd_sigma_even (r := p) htt hte htp
  have h1' : legendreSym p t = -1 := by
    rw [h1]
    simp [hp4, ht4]
  rw [h1'] at h2
  norm_num at h2

/-- At most `a` prime factors of the Euler index have a row divisible by `q`. -/
private lemma eidd_q_sources {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    ((eulerIndex q a m).primeFactors.filter
      fun p => q ∣ σ 1 (p ^ N.factorization p)).card ≤ a := by
  classical
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  have ha : a ≠ 0 := by
    rintro rfl
    exact not_isSquare h ⟨m, by rw [hN]; ring⟩
  have hqN : q ∣ N := hN ▸ (dvd_pow_self q ha).mul_right _
  have hq2 : q ≠ 2 := by rintro rfl; exact h.not_two_dvd hqN
  have hfa : N.factorization q = a := by
    rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, hq.factorization]
    simp [Nat.factorization_eq_zero_of_not_dvd hqm]
  have hled := factorization_eq_sum_erase h.perfect hq hq2
  rw [hfa] at hled
  set F := (eulerIndex q a m).primeFactors.filter
    (fun p => q ∣ σ 1 (p ^ N.factorization p)) with hF
  have hsub : F ⊆ N.primeFactors.erase q := by
    intro p hp
    rw [hF, Finset.mem_filter] at hp
    obtain ⟨hpp, hpq, -, -, -⟩ := eidd_mem h hq hN hqm hp.1
    have hJm : eulerIndex q a m ∣ m ^ 2 := eulerIndex_dvd_sq h hq hN hqm
    have hpN : p ∣ N := hN ▸ (((Nat.dvd_of_mem_primeFactors hp.1).trans hJm).mul_left _)
    exact Finset.mem_erase.mpr ⟨hpq, Nat.mem_primeFactors.mpr ⟨hpp, hpN, h.ne_zero⟩⟩
  calc F.card = ∑ p ∈ F, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ F, padicValNat q (σ 1 (p ^ N.factorization p)) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [hF, Finset.mem_filter] at hp
        have hpp := Nat.prime_of_mem_primeFactors hp.1
        rw [eidd_pv hq]
        exact hq.factorization_pos_of_dvd (sigma_pos 1 _ (pow_ne_zero _ hpp.ne_zero)).ne' hp.2
    _ ≤ ∑ p ∈ N.primeFactors.erase q, padicValNat q (σ 1 (p ^ N.factorization p)) :=
        Finset.sum_le_sum_of_subset hsub
    _ = a := hled.symm

/-- For every odd perfect number `N = q ^ a * m ^ 2` with special prime `q` and `q ∤ m`, with
`S` the set of prime factors of the Euler index `J`, `k = |S|` and `h` the number of primes of
`S` that are `3 mod 4`: `∑_{p ∈ S} (τ(v_p(N) + 1) - 1) + h (h - 1) / 2 ≤ k (k - 1) + min a k`.
The divisors above `1` of `v_p(N) + 1` get distinct receivers in `{q} ∪ S`, two primes `3 mod 4`
of `S` do not receive from each other, and at most `a` primes of `S` send to `q`. A bound for
every odd perfect number; nothing is excluded. Restricted result; no published source was
checked; novelty not verified. -/
theorem sum_divisors_card_pred_le_of_eulerIndex {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    ∑ p ∈ (eulerIndex q a m).primeFactors, ((N.factorization p + 1).divisors.card - 1) +
        ((eulerIndex q a m).primeFactors.filter fun p => p % 4 = 3).card *
          (((eulerIndex q a m).primeFactors.filter fun p => p % 4 = 3).card - 1) / 2 ≤
      (eulerIndex q a m).primeFactors.card * ((eulerIndex q a m).primeFactors.card - 1) +
        min a (eulerIndex q a m).primeFactors.card := by
  classical
  set S := (eulerIndex q a m).primeFactors with hS
  set H := S.filter fun p => p % 4 = 3 with hH
  have hrow : ∑ p ∈ S, ((N.factorization p + 1).divisors.card - 1) ≤
      ∑ p ∈ S, ((S.erase p).filter fun t => t ∣ σ 1 (p ^ N.factorization p)).card +
        (S.filter fun p => q ∣ σ 1 (p ^ N.factorization p)).card := by
    have hc := Finset.card_filter (fun p => q ∣ σ 1 (p ^ N.factorization p)) S
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp => eidd_row_le h hq hN hqm hp
  have hAB : ∑ p ∈ S, ((S.erase p).filter fun t => t ∣ σ 1 (p ^ N.factorization p)).card +
      ∑ p ∈ S, ((S.erase p).filter fun t => ¬ t ∣ σ 1 (p ^ N.factorization p)).card =
      S.card * (S.card - 1) := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ p ∈ S, (S.card - 1) := Finset.sum_congr rfl fun p hp => by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hp]
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hcross : ∀ x ∈ H.offDiag, x.2 ∣ σ 1 (x.1 ^ N.factorization x.1) →
      ¬ x.1 ∣ σ 1 (x.2 ^ N.factorization x.2) := by
    intro x hx hd
    obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.mp hx
    have h1' : x.1 ∈ S ∧ x.1 % 4 = 3 := Finset.mem_filter.mp h1
    have h2' : x.2 ∈ S ∧ x.2 % 4 = 3 := Finset.mem_filter.mp h2
    exact eidd_not_both h hq hN hqm h1'.1 h2'.1 h1'.2 h2'.2 hd
  set NE := H.offDiag.filter fun x => ¬ x.2 ∣ σ 1 (x.1 ^ N.factorization x.1) with hNE
  have hcov : H.offDiag ⊆ NE ∪ NE.image Prod.swap := by
    intro x hx
    rw [Finset.mem_union]
    by_cases hd : x.2 ∣ σ 1 (x.1 ^ N.factorization x.1)
    · right
      refine Finset.mem_image.mpr ⟨x.swap, ?_, Prod.swap_swap x⟩
      have hx' := Finset.mem_offDiag.mp hx
      refine Finset.mem_filter.mpr ⟨?_, hcross x hx hd⟩
      exact Finset.mem_offDiag.mpr ⟨hx'.2.1, hx'.1, Ne.symm hx'.2.2⟩
    · left
      exact Finset.mem_filter.mpr ⟨hx, hd⟩
  have h2NE : H.card * (H.card - 1) ≤ 2 * NE.card := by
    rw [Nat.mul_sub_one, ← Finset.offDiag_card]
    calc H.offDiag.card ≤ (NE ∪ NE.image Prod.swap).card := Finset.card_le_card hcov
      _ ≤ NE.card + (NE.image Prod.swap).card := Finset.card_union_le _ _
      _ ≤ NE.card + NE.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * NE.card := (two_mul _).symm
  have hNEB : NE.card ≤
      ∑ p ∈ S, ((S.erase p).filter fun t => ¬ t ∣ σ 1 (p ^ N.factorization p)).card := by
    calc NE.card ≤ (S.sigma fun p =>
          (S.erase p).filter fun t => ¬ t ∣ σ 1 (p ^ N.factorization p)).card := by
          refine Finset.card_le_card_of_injOn (fun x => (⟨x.1, x.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_
          · intro x hx
            have hx' : x ∈ NE := Finset.mem_coe.mp hx
            obtain ⟨hxo, hxd⟩ := Finset.mem_filter.mp hx'
            obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hxo
            have h1S : x.1 ∈ S := (Finset.mem_filter.mp h1).1
            have h2S : x.2 ∈ S := (Finset.mem_filter.mp h2).1
            exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨h1S,
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm h12, h2S⟩, hxd⟩⟩)
          · intro x _ y _ hxy
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at hxy
            exact Prod.ext hxy.1 hxy.2
      _ = _ := Finset.card_sigma _ _
  have hP : H.card * (H.card - 1) / 2 ≤ NE.card := Nat.div_le_of_le_mul h2NE
  have hq' : (S.filter fun p => q ∣ σ 1 (p ^ N.factorization p)).card ≤ a :=
    eidd_q_sources h hq hN hqm
  have hk' : (S.filter fun p => q ∣ σ 1 (p ^ N.factorization p)).card ≤ S.card :=
    Finset.card_filter_le _ _
  generalize S.card * (S.card - 1) = KK at hAB ⊢
  generalize H.card * (H.card - 1) / 2 = P at hP ⊢
  omega

/-- For every odd perfect number `N = q ^ 1 * m ^ 2` with `q ∤ m` whose Euler index has exactly
three prime factors, all `3 mod 4`: `∑_{p ∣ J} (τ(v_p(N) + 1) - 1) ≤ 4`. A bound for every such
odd perfect number; nothing is excluded. Restricted result; no published source was checked;
novelty not verified. -/
theorem sum_divisors_card_pred_le_four_of_eulerIndex {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (ha : a = 1)
    (hk : (eulerIndex q a m).primeFactors.card = 3)
    (h3 : ∀ p ∈ (eulerIndex q a m).primeFactors, p % 4 = 3) :
    ∑ p ∈ (eulerIndex q a m).primeFactors, ((N.factorization p + 1).divisors.card - 1) ≤ 4 := by
  have key := sum_divisors_card_pred_le_of_eulerIndex h hq hN hqm
  rw [Finset.filter_true_of_mem h3, hk] at key
  omega

end OddPerfect

#print axioms OddPerfect.sum_divisors_card_pred_le_of_eulerIndex
#print axioms OddPerfect.sum_divisors_card_pred_le_four_of_eulerIndex
