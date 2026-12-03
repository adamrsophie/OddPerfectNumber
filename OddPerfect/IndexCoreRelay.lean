import OddPerfect.IndexCoreSharp
import OddPerfect.SpecialBelowAll
import OddPerfect.LowerBoundTwo

/-!
# The index core: a relay prime and the branch q ∣ σ(D)

Setting as in IndexCore. For an odd prime r dividing q + 1 and (a + 1)/2 there is a
prime s dividing D·σ(D), different from q and not 1 modulo q, such that the order of q modulo
s is divisible by 2 r^j, where r^j is the full power of r in (a + 1)/2. Hence 2 r^j < σ(D).
If q divides σ(D) then q (q + 1) < D. If m ≤ q^a then q (q + 1) < D and 10^46 < 2 D. The
inequality q^a < m is not proved for a general special prime. Statements about a
hypothetical odd perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-! ## Helpers -/

private lemma icr_geom_nat (u n : ℕ) (hu : 1 ≤ u) :
    (∑ i ∈ Finset.range n, u ^ i) * (u - 1) = u ^ n - 1 := by
  have h1 : 1 ≤ u ^ n := Nat.one_le_pow _ _ hu
  zify [hu, h1]
  exact geom_sum_mul (u : ℤ) n

private lemma icr_neg_sum {B u p : ℕ} (hp : Odd p) (hmul : B * (u + 1) = u ^ p + 1) :
    (B : ℤ) = ∑ i ∈ Finset.range p, (-(u : ℤ)) ^ i := by
  have hg := geom_sum_mul (-(u : ℤ)) p
  rw [Odd.neg_pow hp] at hg
  have hne : (u : ℤ) + 1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hne
  have h : (B : ℤ) * ((u : ℤ) + 1) = (u : ℤ) ^ p + 1 := by exact_mod_cast hmul
  rw [h]
  linear_combination hg

private lemma icr_sigma_two_mul {q L : ℕ} (hq : q.Prime) (hqo : Odd q) (hL : 1 ≤ L) :
    (q - 1) * (2 * (σ 1 (q ^ (2 * L - 1)) / 2)) = (q ^ L - 1) * (q ^ L + 1) := by
  rw [sigma_one_apply_prime_pow hq, show 2 * L - 1 + 1 = 2 * L by omega]
  have h2 : 2 ∣ ∑ i ∈ Finset.range (2 * L), q ^ i := by
    rw [Nat.dvd_iff_mod_eq_zero, Finset.sum_nat_mod]
    have : ∀ i ∈ Finset.range (2 * L), q ^ i % 2 = 1 := fun i _ => by
      simp [Nat.pow_mod, Nat.odd_iff.mp hqo]
    rw [Finset.sum_congr rfl this]
    simp
  rw [Nat.mul_div_cancel' h2, mul_comm, icr_geom_nat q _ hq.one_le]
  have hA : 1 ≤ q ^ L := Nat.one_le_pow _ _ hq.pos
  rw [two_mul, pow_add]
  generalize q ^ L = A at hA ⊢
  have hAA : 1 ≤ A * A := by nlinarith
  zify [hA, hAA]
  ring

private lemma icr_val_H {q L t : ℕ} (hq : q.Prime) (hqo : Odd q) (hL : 1 ≤ L) (ht : t.Prime)
    (ht2 : t ≠ 2) (htq : ¬ t ∣ q - 1) :
    padicValNat t (σ 1 (q ^ (2 * L - 1)) / 2) =
      padicValNat t (q ^ L - 1) + padicValNat t (q ^ L + 1) := by
  have := Fact.mk ht
  have e := icr_sigma_two_mul hq hqo hL
  have hA : 1 < q ^ L := Nat.one_lt_pow (by omega) hq.one_lt
  have hne1 : q ^ L - 1 ≠ 0 := by omega
  have hne2 : q ^ L + 1 ≠ 0 := by omega
  have hq1 : q - 1 ≠ 0 := by have := hq.two_le; omega
  have hprod : (q - 1) * (2 * (σ 1 (q ^ (2 * L - 1)) / 2)) ≠ 0 := by
    rw [e]; exact mul_ne_zero hne1 hne2
  have hH : σ 1 (q ^ (2 * L - 1)) / 2 ≠ 0 := fun h0 => hprod (by rw [h0]; simp)
  have ht2' : ¬ t ∣ 2 := fun h => ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h)
  have h := congrArg (padicValNat t) e
  simp only [Nat.padicValNat_def] at h ⊢
  rw [Nat.multiplicity_mul hq1 (mul_ne_zero two_ne_zero hH),
    Nat.multiplicity_mul two_ne_zero hH, Nat.multiplicity_mul hne1 hne2,
    multiplicity_eq_zero_of_not_dvd htq, multiplicity_eq_zero_of_not_dvd ht2'] at h
  omega

private lemma icr_val_H_minus {q L t d : ℕ} (hq : q.Prime) (hqo : Odd q) (hL : Odd L)
    (ht : t.Prime) (ht2 : t ≠ 2) (htq : ¬ t ∣ q - 1) (hdL : d ∣ L) (htd : ¬ t ∣ d)
    (hdt : t ∣ q ^ d + 1) :
    padicValNat t (σ 1 (q ^ (2 * L - 1)) / 2) =
      padicValNat t (q ^ d + 1) + padicValNat t L := by
  have := Fact.mk ht
  have hL1 : 1 ≤ L := hL.pos
  rw [icr_val_H hq hqo hL1 ht ht2 htq]
  obtain ⟨m, hm⟩ := hdL
  have hd0 : d ≠ 0 := by rintro rfl; omega
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hmo : Odd m := by rw [hm] at hL; exact (Nat.odd_mul.mp hL).2
  have hLeq : q ^ L = (q ^ d) ^ m := by rw [hm, pow_mul]
  have htL : t ∣ q ^ L + 1 := by
    rw [hLeq]; exact hdt.trans (by simpa using Odd.nat_add_dvd_pow_add_pow (q ^ d) 1 hmo)
  have htL' : ¬ t ∣ q ^ L - 1 := by
    intro h
    have h2 : t ∣ (q ^ L + 1) - (q ^ L - 1) := Nat.dvd_sub htL h
    rw [show (q ^ L + 1) - (q ^ L - 1) = 2 by have := Nat.one_le_pow L q hq.pos; omega] at h2
    exact ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2)
  have htqd : ¬ t ∣ q ^ d := by
    intro h
    have h1 : t ∣ (q ^ d + 1) - q ^ d := Nat.dvd_sub hdt h
    rw [show q ^ d + 1 - q ^ d = 1 by omega] at h1
    exact ht.one_lt.ne' (Nat.dvd_one.mp h1)
  have hlte := Nat.multiplicity_pow_add_pow (p := t) (ht.odd_of_ne_two ht2) (x := q ^ d)
    (y := 1) hdt htqd hmo
  rw [one_pow] at hlte
  simp only [Nat.padicValNat_def]
  rw [multiplicity_eq_zero_of_not_dvd htL', zero_add, hLeq, hlte, hm,
    Nat.multiplicity_mul hd0 hm0, multiplicity_eq_zero_of_not_dvd htd, zero_add]

private lemma icr_special_facts {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 ∧ a % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := special_mod_four h hq (hqa ▸ ha)
  rwa [hqa] at h4

private lemma icr_half_mul {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    eulerIndex q a m * (σ 1 (q ^ a) / 2) = m ^ 2 ∧ eulerIndex q a m ≠ 0 ∧
      σ 1 (q ^ a) / 2 ≠ 0 := by
  have hJ3 := three_le_eulerIndex h hq hN hqm
  have he : eulerIndex q a m * (σ 1 (q ^ a) / 2) = m ^ 2 := by
    rw [sigma_special_div_two h hq hN hqm, mul_comm]
    exact Nat.div_mul_cancel (eulerIndex_dvd_sq h hq hN hqm)
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  have hm2 : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm) 2
  refine ⟨he, by omega, fun h0 => ?_⟩
  rw [h0, mul_zero] at he
  omega

private lemma icr_zmod_pow_prime_pow {q : ℕ} [Fact q.Prime] (x : ZMod q) (j : ℕ) :
    x ^ (q ^ j) = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private lemma icr_le_sigma {n : ℕ} (hn : n ≠ 0) : n ≤ σ 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self n hn)

private lemma icr_sigma_lt_twice {N d : ℕ} (h : OddPerfect N) (hd : d ∣ N) (hne : d ≠ N) :
    σ 1 d < 2 * d := by
  have hd0 : d ≠ 0 := by rintro rfl; exact h.ne_zero (zero_dvd_iff.mp hd)
  have hab := abundancy_lt_of_dvd_of_ne h.ne_zero hd hne
  rw [(perfect_iff_abundancy_eq_two h.pos).mp h.perfect, abundancy] at hab
  have hDrat : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  exact_mod_cast (div_lt_iff₀ hDrat).mp hab

/-! ## The relay prime -/

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, and an odd prime `r`
dividing `q + 1` and `(a + 1) / 2`, some prime `s ≠ q` that is not 1 modulo `q` divides
`D * σ(D)` (with `D` the index core) and the order of `q` modulo `s` is divisible by
`2 r ^ j`, where `r ^ j` is the full power of `r` in `(a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem exists_prime_dvd_indexCore_mul_sigma_orderOf {N q a m r : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrq : r ∣ q + 1) (hrL : r ∣ (a + 1) / 2) :
    ∃ s, s.Prime ∧ s ≠ q ∧ s % q ≠ 1 ∧ s ∣ indexCore N q * σ 1 (indexCore N q) ∧
      2 * r ^ ((a + 1) / 2).factorization r ∣ orderOf (q : ZMod s) := by
  obtain ⟨hq4, ha4⟩ := icr_special_facts h hq hN hqm
  obtain ⟨hJH, hJ0, hH0⟩ := icr_half_mul h hq hN hqm
  obtain ⟨-, -, -, hfacN⟩ := EqSupport.euler_frame h hq hN hqm
  obtain ⟨L, hL⟩ : ∃ L, L = (a + 1) / 2 := ⟨_, rfl⟩
  rw [← hL] at hrL ⊢
  have hLodd : Odd L := ⟨a / 4, by omega⟩
  have haL : 2 * L - 1 = a := by omega
  have hqo : Odd q := Nat.odd_iff.mpr (by omega)
  have hro : Odd r := hr.odd_of_ne_two hr2
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hrq_lt : r < q := by
    have hle := Nat.le_of_dvd (by omega) hrq
    have hne1 : r ≠ q + 1 := by
      intro he; rw [he] at hro; obtain ⟨k, hk⟩ := hro; omega
    have hne2 : r ≠ q := by
      intro he
      rw [he] at hrq
      have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).mp hrq
      exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
    omega
  obtain ⟨M, hM⟩ := hrL
  have hM0 : M ≠ 0 := by rintro rfl; rw [mul_zero] at hM; omega
  have hMo : Odd M := by rw [hM] at hLodd; exact (Nat.odd_mul.mp hLodd).2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q ^ M := ⟨_, rfl⟩
  have hqL : q ^ L = Y ^ r := by rw [hM, mul_comm, pow_mul, hY]
  obtain ⟨F, hF⟩ : Y + 1 ∣ Y ^ r + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow Y 1 hro
  have hF0 : F ≠ 0 := by rintro rfl; rw [mul_zero] at hF; omega
  have : Fact q.Prime := ⟨hq⟩
  have hFq : (F : ZMod q) = 1 := by
    have h1 := congrArg (Nat.cast : ℕ → ZMod q) hF
    have hY0 : (Y : ZMod q) = 0 := by rw [hY, Nat.cast_pow, ZMod.natCast_self, zero_pow hM0]
    push_cast at h1
    simp only [hY0, zero_pow hr.ne_zero, zero_add, one_mul] at h1
    exact h1.symm
  have hrY : r ∣ Y + 1 :=
    hrq.trans (by rw [hY]; simpa using Odd.nat_add_dvd_pow_add_pow q 1 hMo)
  have hrnY : ¬ r ∣ Y := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow (hY ▸ hd))
    omega
  have hvrF : F.factorization r = 1 := by
    have : Fact r.Prime := ⟨hr⟩
    have hlte := Nat.multiplicity_pow_add_pow (p := r) hro (x := Y) (y := 1)
      (by simpa using hrY) hrnY hro
    rw [one_pow, hF, Nat.multiplicity_mul (by omega) hF0,
      Nat.multiplicity_self hr.one_lt] at hlte
    rw [Nat.factorization_def _ hr]
    omega
  have hrq1 : (r : ZMod q) ≠ 1 := by
    intro h1
    have h2 := (ZMod.natCast_eq_natCast_iff' r 1 q).mp (by rw [h1, Nat.cast_one])
    rw [Nat.mod_eq_of_lt hrq_lt, Nat.mod_eq_of_lt hq.one_lt] at h2
    omega
  obtain ⟨s, hsupp, hsr, hspow⟩ : ∃ s ∈ F.factorization.support, s ≠ r ∧
      (s : ZMod q) ^ F.factorization s ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hprod := congrArg (Nat.cast : ℕ → ZMod q) (Nat.prod_factorization_pow_eq_self hF0)
    rw [Finsupp.prod, Nat.cast_prod] at hprod
    simp only [Nat.cast_pow] at hprod
    rw [Finset.prod_eq_single r (fun b hb hbr => hcon b hb hbr) (fun hrs => by
      rw [Finsupp.notMem_support_iff.mp hrs, pow_zero]), hvrF, pow_one, hFq] at hprod
    exact hrq1 hprod
  have hFs0 : F.factorization s ≠ 0 := Finsupp.mem_support_iff.mp hsupp
  rw [Nat.support_factorization] at hsupp
  have hsp : s.Prime := Nat.prime_of_mem_primeFactors hsupp
  have hsF : s ∣ F := Nat.dvd_of_mem_primeFactors hsupp
  have hsq : s ≠ q := by
    intro he
    rw [he] at hsF
    rw [(ZMod.natCast_eq_zero_iff F q).mpr hsF] at hFq
    exact zero_ne_one hFq
  have hs1 : s % q ≠ 1 := by
    intro h1
    apply hspow
    rw [← ZMod.natCast_mod, h1, Nat.cast_one, one_pow]
  have : Fact s.Prime := ⟨hsp⟩
  have hsY : ¬ s ∣ Y + 1 := by
    intro hd
    have hsum := congrArg (Int.cast : ℤ → ZMod s)
      (icr_neg_sum hro ((mul_comm _ _).trans hF.symm))
    have hY1 : (Y : ZMod s) = -1 := by
      have h0 := (ZMod.natCast_eq_zero_iff (Y + 1) s).mpr hd
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    push_cast at hsum
    rw [hY1, neg_neg, (ZMod.natCast_eq_zero_iff F s).mpr hsF] at hsum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    exact hsr ((Nat.prime_dvd_prime_iff_eq hsp hr).mp
      ((ZMod.natCast_eq_zero_iff r s).mp hsum.symm))
  have hYodd : Odd Y := by rw [hY]; exact hqo.pow
  have hs2 : s ≠ 2 := by
    intro he
    rw [he] at hsY
    exact hsY (even_iff_two_dvd.mp hYodd.add_one)
  have hsL : s ∣ q ^ L + 1 := by rw [hqL, hF]; exact dvd_mul_of_dvd_right hsF _
  have hqL1 : (q : ZMod s) ^ L = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (q ^ L + 1) s).mpr hsL
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hs2' : (2 : ZMod s) ≠ 0 := by
    intro h0
    have h2 := (ZMod.natCast_eq_zero_iff 2 s).mp (by exact_mod_cast h0)
    exact hs2 ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_two).mp h2)
  have hneg1 : (-1 : ZMod s) ≠ 1 := fun he => hs2' (by linear_combination -he)
  have hsq1 : ¬ s ∣ q - 1 := by
    intro hd
    have h0 := (ZMod.natCast_eq_zero_iff (q - 1) s).mpr hd
    rw [Nat.cast_sub hq.one_le, Nat.cast_one, sub_eq_zero] at h0
    rw [h0, one_pow] at hqL1
    exact hneg1 hqL1.symm
  have hsLm : ¬ s ∣ q ^ L - 1 := by
    intro hd
    have h0 := (ZMod.natCast_eq_zero_iff (q ^ L - 1) s).mpr hd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos), Nat.cast_one, Nat.cast_pow, sub_eq_zero,
      hqL1] at h0
    exact hneg1 h0
  have hvH : (σ 1 (q ^ a) / 2).factorization s = F.factorization s := by
    have hv := icr_val_H hq hqo hLodd.pos hsp hs2 hsq1
    rw [haL] at hv
    simp only [Nat.padicValNat_def] at hv
    rw [multiplicity_eq_zero_of_not_dvd hsLm, zero_add, hqL, hF,
      Nat.multiplicity_mul (by omega) hF0, multiplicity_eq_zero_of_not_dvd hsY, zero_add] at hv
    rw [Nat.factorization_def _ hsp, Nat.factorization_def _ hsp]
    simpa only [Nat.padicValNat_def] using hv
  have hsm : (m ^ 2).factorization s =
      (eulerIndex q a m).factorization s + (σ 1 (q ^ a) / 2).factorization s := by
    rw [← hJH, Nat.factorization_mul hJ0 hH0, Finsupp.add_apply]
  have hJC := factorization_eulerIndex_eq_sigma_indexCore h hq hN hqm hsp hsq hs1
  refine ⟨s, hsp, hsq, hs1, ?_, ?_⟩
  · by_contra hDC
    have hsD : ¬ s ∣ indexCore N q := fun hd => hDC (dvd_mul_of_dvd_left hd _)
    have hsC : ¬ s ∣ σ 1 (indexCore N q) := fun hd => hDC (dvd_mul_of_dvd_right hd _)
    have heF : N.factorization s = F.factorization s := by
      rw [hfacN s hsq, hsm, hJC, Nat.factorization_eq_zero_of_not_dvd hsC, hvH, zero_add]
    have hsN : s ∈ N.primeFactors.erase q := by
      refine Finset.mem_erase.mpr ⟨hsq, ?_⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, heF]
      exact hFs0
    have ht : ordCompl[q] (N.factorization s + 1) = 1 := by
      by_contra ht1
      have htpos := Nat.ordCompl_pos q (by omega : N.factorization s + 1 ≠ 0)
      apply hsD
      have hdvd : s ^ (ordCompl[q] (N.factorization s + 1) - 1) ∣ indexCore N q := by
        rw [indexCore]
        exact Finset.dvd_prod_of_mem
          (fun p => p ^ (ordCompl[q] (N.factorization p + 1) - 1)) hsN
      exact (dvd_pow_self s (by omega)).trans hdvd
    have hsplit : N.factorization s + 1 = q ^ (N.factorization s + 1).factorization q := by
      have h1 := Nat.ordProj_mul_ordCompl_eq_self (N.factorization s + 1) q
      rw [ht, mul_one] at h1
      exact h1.symm
    have hs0 : (s : ZMod q) ≠ 0 := by
      intro h0
      exact hsq ((Nat.prime_dvd_prime_iff_eq hq hsp).mp
        ((ZMod.natCast_eq_zero_iff s q).mp h0)).symm
    have hpow : (s : ZMod q) ^ (N.factorization s + 1) = s := by
      rw [hsplit, icr_zmod_pow_prime_pow]
    have he1 : (s : ZMod q) ^ N.factorization s = 1 := by
      rw [pow_succ] at hpow
      exact mul_right_cancel₀ hs0 (by rw [hpow, one_mul])
    exact hspow (heF ▸ he1)
  · have hqM : (q : ZMod s) ^ M ≠ -1 := by
      intro h1
      apply hsY
      have h0 : ((Y + 1 : ℕ) : ZMod s) = 0 := by
        push_cast
        rw [hY, Nat.cast_pow, h1]
        ring
      exact (ZMod.natCast_eq_zero_iff _ _).mp h0
    have h2L : (q : ZMod s) ^ (2 * L) = 1 := by rw [pow_mul', hqL1, neg_one_sq]
    obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one h2L
    have hrk : ¬ r ∣ k := by
      rintro ⟨k', rfl⟩
      have h2M : (q : ZMod s) ^ (2 * M) = 1 := by
        apply orderOf_dvd_iff_pow_eq_one.mp
        refine ⟨k', ?_⟩
        have hmul : r * (2 * M) = r * (orderOf (q : ZMod s) * k') := by
          rw [hM] at hk
          linarith [hk]
        exact Nat.eq_of_mul_eq_mul_left hr.pos hmul
      rw [pow_mul'] at h2M
      rcases mul_self_eq_one_iff.mp
          (show (q : ZMod s) ^ M * (q : ZMod s) ^ M = 1 by rw [← sq]; exact h2M) with h1 | h1
      · rw [hM, pow_mul', h1, one_pow] at hqL1
        exact hneg1 hqL1.symm
      · exact hqM h1
    have hd0 : orderOf (q : ZMod s) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hk; omega
    have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; omega
    have hr2d : ¬ r ∣ 2 := fun hd => by have := Nat.le_of_dvd two_pos hd; omega
    have hj : (orderOf (q : ZMod s)).factorization r = L.factorization r := by
      have h1 := congrArg (fun n => n.factorization r) hk
      rw [Nat.factorization_mul two_ne_zero (by omega), Nat.factorization_mul hd0 hk0,
        Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hrk,
        Nat.factorization_eq_zero_of_not_dvd hr2d] at h1
      omega
    have hrjd : r ^ L.factorization r ∣ orderOf (q : ZMod s) :=
      hj ▸ Nat.ordProj_dvd _ r
    have h2d : 2 ∣ orderOf (q : ZMod s) := by
      by_contra h2
      have hcop : Nat.Coprime (orderOf (q : ZMod s)) 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
      have hdL : orderOf (q : ZMod s) ∣ L := hcop.dvd_of_dvd_mul_left ⟨k, hk⟩
      have h1 := orderOf_dvd_iff_pow_eq_one.mp hdL
      rw [hqL1] at h1
      exact hneg1 h1
    have hcop : Nat.Coprime 2 (r ^ L.factorization r) :=
      ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)).pow_right _
    exact hcop.mul_dvd_of_dvd_of_dvd h2d hrjd

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, an odd prime `r`
dividing `q + 1` and a power `r ^ i` dividing `(a + 1) / 2`, twice `r ^ i` is less than the
divisor sum of the index core.
No published source was checked; novelty not verified. -/
theorem two_mul_prime_pow_lt_sigma_indexCore {N q a m r i : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrq : r ∣ q + 1) (hd : r ^ i ∣ (a + 1) / 2) :
    2 * r ^ i < σ 1 (indexCore N q) := by
  obtain ⟨-, ha4⟩ := icr_special_facts h hq hN hqm
  have hqD := special_lt_indexCore h hq hN hqm
  have hD0 := indexCore_ne_zero N q
  have hDC := icr_le_sigma hD0
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have := hq.two_le
    rw [pow_zero, mul_one]
    omega
  · have hrL : r ∣ (a + 1) / 2 := (dvd_pow_self r hi.ne').trans hd
    obtain ⟨s, hs, hsq, -, hsDC, hord⟩ :=
      exists_prime_dvd_indexCore_mul_sigma_orderOf h hq hN hqm hr hr2 hrq hrL
    have hL0 : (a + 1) / 2 ≠ 0 := by omega
    have hij : i ≤ ((a + 1) / 2).factorization r :=
      (hr.pow_dvd_iff_le_factorization hL0).mp hd
    have : Fact s.Prime := ⟨hs⟩
    have hq0 : (q : ZMod s) ≠ 0 := fun h0 =>
      hsq ((Nat.prime_dvd_prime_iff_eq hs hq).mp ((ZMod.natCast_eq_zero_iff q s).mp h0))
    have hds := hord.trans (ZMod.orderOf_dvd_card_sub_one hq0)
    have hle := Nat.le_of_dvd (by have := hs.two_le; omega) hds
    have hpow := Nat.pow_le_pow_right hr.pos hij
    have hsC : s ≤ σ 1 (indexCore N q) := by
      rcases (Nat.Prime.dvd_mul hs).mp hsDC with hd' | hd'
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hd').trans hDC
      · exact Nat.le_of_dvd (sigma_pos 1 _ hD0) hd'
    have := hs.two_le
    omega

/-! ## The branch q ∣ σ(D) -/

private lemma icr_val_half {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ∣ q + 1) :
    (σ 1 (q ^ a) / 2).factorization p =
      (q + 1).factorization p + ((a + 1) / 2).factorization p := by
  obtain ⟨hq4, ha4⟩ := icr_special_facts h hq hN hqm
  have hL : Odd ((a + 1) / 2) := ⟨a / 4, by omega⟩
  have hqo : Odd q := Nat.odd_iff.mpr (by omega)
  have hpq1 : ¬ p ∣ q - 1 := by
    intro hd
    have h2 : p ∣ (q + 1) - (q - 1) := Nat.dvd_sub hpq hd
    rw [show q + 1 - (q - 1) = 2 by omega] at h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hv := icr_val_H_minus hq hqo hL hp hp2 hpq1 (one_dvd _) hp.not_dvd_one
    (by rwa [pow_one])
  rw [show 2 * ((a + 1) / 2) - 1 = a by omega, pow_one] at hv
  simp only [Nat.padicValNat_def] at hv
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  simpa only [Nat.padicValNat_def] using hv

private lemma icr_three_pow {q : ℕ} (hq : 13 ≤ q) : q ^ 2 * (q + 1) ^ 3 ≤ 3 ^ (q - 1) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have key : (n + 2) ^ 3 ≤ 3 * n ^ 2 * (n + 1) := by
      nlinarith [Nat.mul_le_mul_right (n ^ 2) hn, Nat.mul_le_mul_right n hn]
    calc (n + 1) ^ 2 * (n + 1 + 1) ^ 3 = (n + 1) ^ 2 * (n + 2) ^ 3 := by ring
      _ ≤ (n + 1) ^ 2 * (3 * n ^ 2 * (n + 1)) := Nat.mul_le_mul_left _ key
      _ = 3 * (n ^ 2 * (n + 1) ^ 3) := by ring
      _ ≤ 3 * 3 ^ (n - 1) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (n + 1 - 1) := by rw [show n + 1 - 1 = n - 1 + 1 by omega, pow_succ']

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`: if `q` divides the
divisor sum of the index core `D`, then `q (q + 1) < D`.
No published source was checked; novelty not verified. -/
theorem special_mul_succ_lt_indexCore_of_dvd_sigma {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hc : q ∣ σ 1 (indexCore N q)) :
    q * (q + 1) < indexCore N q := by
  obtain ⟨hq4, ha4⟩ := icr_special_facts h hq hN hqm
  obtain ⟨hJH, hJ0, hH0⟩ := icr_half_mul h hq hN hqm
  obtain ⟨-, -, -, hfacN⟩ := EqSupport.euler_frame h hq hN hqm
  have hD0 := indexCore_ne_zero N q
  have hC0 : σ 1 (indexCore N q) ≠ 0 := (sigma_pos 1 _ hD0).ne'
  have hdm : indexCore N q ∣ m ^ 2 := indexCore_dvd_sq h hq hN hqm
  have hdN : indexCore N q ∣ N := hN ▸ hdm.mul_left (q ^ a)
  have hqD : ¬ q ∣ indexCore N q := fun hd' => hqm (hq.dvd_of_dvd_pow (hd'.trans hdm))
  have hqN : q ∣ N := hN ▸ (dvd_pow_self q (by omega : a ≠ 0)).mul_right (m ^ 2)
  have hCD : σ 1 (indexCore N q) < 2 * indexCore N q :=
    icr_sigma_lt_twice h hdN (fun he => hqD (by rw [he]; exact hqN))
  have hq13 : 13 ≤ q := by
    have h5 : q ≠ 5 := fun h5 =>
      not_dvd_sigma_indexCore_of_pred_two_pow (k := 2) h hq hN hqm (by subst h5; norm_num) hc
    by_contra hlt
    interval_cases q <;> first | omega | norm_num at hq
  by_contra hle
  push Not at hle
  obtain ⟨g, hg⟩ : ∃ g, g = (q + 1) / 2 := ⟨_, rfl⟩
  have hqg : q + 1 = 2 * g := by omega
  have hg0 : g ≠ 0 := by omega
  have hgD : g ∣ indexCore N q := by
    refine (Nat.factorization_prime_le_iff_dvd hg0 hD0).mp fun p hp => ?_
    by_cases hpg : p ∣ g
    swap
    · rw [Nat.factorization_eq_zero_of_not_dvd hpg]
      exact Nat.zero_le _
    have hpq1 : p ∣ q + 1 := hqg ▸ dvd_mul_of_dvd_right hpg 2
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    have hpg_le : p ≤ g := Nat.le_of_dvd (by omega) hpg
    have hpq : p ≠ q := by omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp1 : p % q ≠ 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hvh : (q + 1).factorization p = g.factorization p := by
      rw [hqg, Nat.factorization_mul two_ne_zero hg0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd
          (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)), zero_add]
    have hvH := icr_val_half h hq hN hqm hp hp2 hpq1
    have hJC := factorization_eulerIndex_eq_sigma_indexCore h hq hN hqm hp hpq hp1
    have he : N.factorization p = (σ 1 (indexCore N q)).factorization p + g.factorization p +
        ((a + 1) / 2).factorization p := by
      rw [hfacN p hpq, ← hJH, Nat.factorization_mul hJ0 hH0, Finsupp.add_apply, hJC, hvH, hvh]
      omega
    have hnq : ¬ q ∣ N.factorization p + 1 := by
      intro hqe
      have hge : q - 1 ≤ N.factorization p := by
        have := Nat.le_of_dvd (Nat.succ_pos _) hqe
        omega
      have hB := two_mul_prime_pow_lt_sigma_indexCore h hq hN hqm hp hp2 hpq1
        (Nat.ordProj_dvd ((a + 1) / 2) p)
      have hA : p ^ g.factorization p ≤ g := Nat.ordProj_le p hg0
      have hCc : p ^ (σ 1 (indexCore N q)).factorization p ≤ σ 1 (indexCore N q) :=
        Nat.ordProj_le p hC0
      have h3 : 3 ^ (q - 1) ≤ p ^ N.factorization p :=
        (Nat.pow_le_pow_left hp3 _).trans (Nat.pow_le_pow_right hp.pos hge)
      have h1 : 2 * 3 ^ (q - 1) ≤ g * (σ 1 (indexCore N q) * σ 1 (indexCore N q)) := calc
        2 * 3 ^ (q - 1) ≤ 2 * p ^ N.factorization p := Nat.mul_le_mul_left 2 h3
        _ = p ^ (σ 1 (indexCore N q)).factorization p * p ^ g.factorization p *
            (2 * p ^ ((a + 1) / 2).factorization p) := by rw [he, pow_add, pow_add]; ring
        _ ≤ σ 1 (indexCore N q) * g * σ 1 (indexCore N q) :=
            Nat.mul_le_mul (Nat.mul_le_mul hCc hA) hB.le
        _ = g * (σ 1 (indexCore N q) * σ 1 (indexCore N q)) := by ring
      have hClt : σ 1 (indexCore N q) < 2 * q * (q + 1) := by linarith
      have h2 : σ 1 (indexCore N q) * σ 1 (indexCore N q) <
          (2 * q * (q + 1)) * (2 * q * (q + 1)) := Nat.mul_self_lt_mul_self hClt
      have h4 : g * (σ 1 (indexCore N q) * σ 1 (indexCore N q)) <
          g * ((2 * q * (q + 1)) * (2 * q * (q + 1))) :=
        Nat.mul_lt_mul_of_pos_left h2 (Nat.pos_of_ne_zero hg0)
      have hW : g * ((2 * q * (q + 1)) * (2 * q * (q + 1))) = 2 * (q ^ 2 * (q + 1) ^ 3) := by
        rw [hqg]; ring
      have h5 := icr_three_pow hq13
      omega
    have ht : ordCompl[q] (N.factorization p + 1) = N.factorization p + 1 := by
      rw [Nat.factorization_eq_zero_of_not_dvd hnq, pow_zero, Nat.div_one]
    have hpN : p ∈ N.primeFactors.erase q := by
      refine Finset.mem_erase.mpr ⟨hpq, ?_⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
      have : 1 ≤ g.factorization p := (hp.dvd_iff_one_le_factorization hg0).mp hpg
      omega
    have hdvd : p ^ (ordCompl[q] (N.factorization p + 1) - 1) ∣ indexCore N q := by
      rw [indexCore]
      exact Finset.dvd_prod_of_mem
        (fun p => p ^ (ordCompl[q] (N.factorization p + 1) - 1)) hpN
    rw [ht, Nat.add_sub_cancel] at hdvd
    have := (hp.pow_dvd_iff_le_factorization hD0).mp hdvd
    omega
  obtain ⟨k, hk⟩ := hgD
  have hk2 : ¬ 2 ∣ k := fun h2 => h.not_two_dvd
    ((show 2 ∣ indexCore N q by rw [hk]; exact dvd_mul_of_dvd_right h2 g).trans hdN)
  have hkq : k < 2 * q := by
    have h1 : g * k ≤ g * (2 * q) := by
      calc g * k = indexCore N q := hk.symm
        _ ≤ q * (q + 1) := hle
        _ = g * (2 * q) := by rw [hqg]; ring
    have := Nat.le_of_mul_le_mul_left h1 (Nat.pos_of_ne_zero hg0)
    omega
  have hc1 : 1 ≤ (σ 1 (indexCore N q)).factorization q :=
    (hq.dvd_iff_one_le_factorization hC0).mp hc
  obtain ⟨c, hcdef⟩ : ∃ c, c = (σ 1 (indexCore N q)).factorization q := ⟨_, rfl⟩
  rw [← hcdef] at hc1
  have hCsplit : q ^ c * ordCompl[q] (σ 1 (indexCore N q)) = σ 1 (indexCore N q) := by
    rw [hcdef]; exact Nat.ordProj_mul_ordCompl_eq_self _ q
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ordCompl[q] (σ 1 (indexCore N q)) := ⟨_, rfl⟩
  have hmodY := ordCompl_sigma_indexCore_modEq h hq hN hqm
  rw [← hY] at hmodY hCsplit
  have h2D : 2 * indexCore N q = k + q * k := by
    rw [hk, ← mul_assoc, ← hqg]; ring
  have hYk : Y ≡ k [MOD q] :=
    hmodY.trans (by rw [h2D]; exact Nat.add_mul_mod_self_left k q k)
  have hCodd : ¬ 2 ∣ σ 1 (indexCore N q) := by
    intro h2
    have hσ := odd_sigma_sq h hq hN hqm
    rw [sigma_sq_eq_sigma_indexCore_mul h hq hN hqm] at hσ
    exact (Nat.not_even_iff_odd.mpr hσ) (even_iff_two_dvd.mpr (dvd_mul_of_dvd_left h2 _))
  have hYodd : ¬ 2 ∣ Y := fun h2 =>
    hCodd (by rw [← hCsplit]; exact dvd_mul_of_dvd_right h2 _)
  have hqc : q ≤ q ^ c := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ c := Nat.pow_le_pow_right hq.pos (by omega)
  have hYle : Y ≤ k := by
    have h1 : q * Y < q * (k + 2) := by
      have : q * Y ≤ q ^ c * Y := Nat.mul_le_mul_right Y hqc
      linarith
    have := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hYeq : Y = k := by
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hYle).mp hYk
    have ht2 : t < 2 := by
      by_contra ht2
      have : q * 2 ≤ q * t := Nat.mul_le_mul_left q (by omega)
      omega
    interval_cases t
    · omega
    · omega
  rw [hYeq] at hCsplit
  have hc_eq : c = 1 := by
    have h1 : q ^ c * k < (q + 1) * k := by
      have : (q + 1) * k = 2 * indexCore N q := by rw [h2D]; ring
      rw [this, hCsplit]
      exact hCD
    have h2 := Nat.lt_of_mul_lt_mul_right h1
    by_contra hc2
    have : q ^ 2 ≤ q ^ c := Nat.pow_le_pow_right hq.pos (by omega)
    nlinarith [Nat.mul_le_mul_right q hq13]
  rw [hc_eq, pow_one] at hCsplit
  have hcop : Nat.Coprime q (indexCore N q) := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqD
  have hσq : σ 1 q = q + 1 := by
    have h1 := sigma_one_apply_prime_pow (i := 1) hq
    rw [pow_one] at h1
    rw [h1, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    omega
  have hσqD : σ 1 (q * indexCore N q) = 2 * (q * indexCore N q) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hσq, ← hCsplit, mul_left_comm 2 q,
      h2D]
    ring
  have hqDN : q * indexCore N q ∣ N := by
    exact (mul_dvd_mul (dvd_pow_self q (by omega : a ≠ 0)) hdm).trans ⟨1, by rw [hN, mul_one]⟩
  have hqDeq : q * indexCore N q = N := by
    by_contra hne
    have := icr_sigma_lt_twice h hqDN hne
    omega
  have hmD : m ^ 2 ≤ indexCore N q := by
    have h1 : q * indexCore N q = q * (q ^ (a - 1) * m ^ 2) := by
      rw [hqDeq, hN, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
    have h2 := Nat.eq_of_mul_eq_mul_left hq.pos h1
    rw [h2]
    exact Nat.le_mul_of_pos_left _ (pow_pos hq.pos _)
  have hlt := special_lt_root h hq hN hqm
  nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (Nat.succ_le_of_lt hlt)]

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`: if `m ≤ q ^ a`, then
`q (q + 1)` is less than the index core.
No published source was checked; novelty not verified. -/
theorem special_mul_succ_lt_indexCore_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    q * (q + 1) < indexCore N q :=
  special_mul_succ_lt_indexCore_of_dvd_sigma h hq hN hqm (by
    by_contra hc
    exact absurd hle (not_le_of_gt (special_pow_lt_of_not_dvd_sigma_indexCore h hq hN hqm hc)))

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q` and `m ≤ q ^ a`: if
`10 ^ B ≤ N` and `42 k ≤ 13 B`, then `10 ^ k` is less than twice the index core.
No published source was checked; novelty not verified. -/
theorem ten_pow_lt_two_mul_indexCore_of_le_special_pow_of_le {N q a m B k : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hle : m ≤ q ^ a) (hB : 10 ^ B ≤ N) (hk : 42 * k ≤ 13 * B) :
    10 ^ k < 2 * indexCore N q := by
  have h13 := pow_thirteen_lt_of_le_special_pow h hq hN hqm hle
  have h1 : (10 ^ k) ^ 42 < (2 * indexCore N q) ^ 42 := calc
    (10 ^ k) ^ 42 = 10 ^ (42 * k) := by rw [← pow_mul, mul_comm]
    _ ≤ 10 ^ (13 * B) := Nat.pow_le_pow_right (by norm_num) hk
    _ = (10 ^ B) ^ 13 := by rw [← pow_mul, mul_comm]
    _ ≤ N ^ 13 := Nat.pow_le_pow_left hB 13
    _ < _ := h13
  exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp h1

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q` and `m ≤ q ^ a`,
`10 ^ 46` is less than twice the index core.
No published source was checked; novelty not verified. -/
theorem ten_pow_lt_two_mul_indexCore_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    10 ^ 46 < 2 * indexCore N q :=
  ten_pow_lt_two_mul_indexCore_of_le_special_pow_of_le h hq hN hqm hle
    (LowerBoundTwo.lower_bound h).le (by norm_num)

end OddPerfect

#print axioms OddPerfect.exists_prime_dvd_indexCore_mul_sigma_orderOf
#print axioms OddPerfect.two_mul_prime_pow_lt_sigma_indexCore
#print axioms OddPerfect.special_mul_succ_lt_indexCore_of_dvd_sigma
#print axioms OddPerfect.special_mul_succ_lt_indexCore_of_le_special_pow
#print axioms OddPerfect.ten_pow_lt_two_mul_indexCore_of_le_special_pow_of_le
#print axioms OddPerfect.ten_pow_lt_two_mul_indexCore_of_le_special_pow
