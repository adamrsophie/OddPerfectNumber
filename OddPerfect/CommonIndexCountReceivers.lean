import OddPerfect.EqualExponentCountDivisible
import OddPerfect.EulerPart
import OddPerfect.EqualExponentCount61
import OddPerfect.EqualExponentCount71
import OddPerfect.EqualExponentCount73
import OddPerfect.EqualExponentCount79
import OddPerfect.EqualExponentCount83
import OddPerfect.EqualExponentCount89
import OddPerfect.EqualExponentCount97
import OddPerfect.EqualExponentCount101
import OddPerfect.EqualExponentCount103
import OddPerfect.EqualExponentCount107
import OddPerfect.EqualExponentCount109
import OddPerfect.EqualExponentCount113
import OddPerfect.EqualExponentCount127
import OddPerfect.EqualExponentCount131

/-!
# Counting prime factors of the Euler index

An accepted counting certificate for a common index prime `l` distinct from the special
prime gives at least `l` prime factors of the Euler index congruent to `1` modulo `l`.
The prime `l` also divides the Euler index, so the total count is at least `l + 1`.
The bound applies to the fourteen supplied certificates, and the distinctness hypothesis
is automatic for the seven certified primes congruent to `3` modulo `4`.

A common index prime is not known to exist for an odd perfect number; the family is not
excluded and the number of prime factors of the Euler index is not bounded above.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma count_odd_special_factorization {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    Odd (N.factorization q) := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hqm (dvd_zero q)
  have hfac : N.factorization q = a := by
    rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
      Finsupp.smul_apply, hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqm]
    simp
  rw [hfac]
  rcases Nat.even_or_odd a with ⟨j, hj⟩ | ha
  · exact absurd ⟨q ^ j * m, by rw [hN, hj]; ring⟩ (not_isSquare h)
  · exact ha

private lemma count_sigma_ordinary_dvd {N q a m p : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime)
    (hpq : p ≠ q) : σ 1 (p ^ N.factorization p) ∣ q ^ a * eulerIndex q a m := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hqm (dvd_zero q)
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm
  have hpd : ¬ p ∣ q ^ a := fun hd =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))
  have hfac : N.factorization p = (m ^ 2).factorization p := by
    rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm2, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpd, zero_add]
  rw [hfac, ← sigma_sq_eq_mul_eulerIndex h hq hN hqm]
  have hd : p ^ (m ^ 2).factorization p ∣ m ^ 2 :=
    (hp.pow_dvd_iff_le_factorization hm2).mpr le_rfl
  obtain ⟨t, ht⟩ := hd
  have hpt : ¬ p ∣ t := by
    rintro ⟨s, hs⟩
    have hnext : p ^ ((m ^ 2).factorization p + 1) ∣ m ^ 2 := by
      refine ⟨s, ht.trans ?_⟩
      rw [hs, pow_succ p ((m ^ 2).factorization p), mul_assoc]
    have hle := (hp.pow_dvd_iff_le_factorization hm2).mp hnext
    omega
  have hcop : Nat.Coprime (p ^ (m ^ 2).factorization p) t :=
    (hp.coprime_iff_not_dvd.mpr hpt).pow_left _
  refine ⟨σ 1 t, ?_⟩
  calc
    σ 1 (m ^ 2) = σ 1 (p ^ (m ^ 2).factorization p * t) := congrArg (σ 1) ht
    _ = σ 1 (p ^ (m ^ 2).factorization p) * σ 1 t :=
      isMultiplicative_sigma.map_mul_of_coprime hcop

private lemma count_prime_dvd_eulerIndex {q a m r : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hrq : r ≠ q) (hd : r ∣ q ^ a * eulerIndex q a m) : r ∣ eulerIndex q a m := by
  rcases (Nat.Prime.dvd_mul hr).mp hd with hdq | hdJ
  · exact (hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdq))).elim
  · exact hdJ

private lemma count_dvd_sigma_of_mod_one {l r e : ℕ} (hl : 1 < l) (hr : r.Prime)
    (hr1 : r % l = 1) (he : l ∣ e + 1) : l ∣ σ 1 (r ^ e) := by
  have hcast : (r : ZMod l) = ((1 : ℕ) : ZMod l) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
      change r % l = 1 % l
      rw [hr1, Nat.mod_eq_of_lt hl])
  have hsum : (σ 1 (r ^ e) : ZMod l) = ((e + 1 : ℕ) : ZMod l) := by
    rw [sigma_one_apply_prime_pow hr, Nat.cast_sum]
    simp [hcast]
  exact (ZMod.natCast_eq_zero_iff _ _).mp
    (hsum.trans ((ZMod.natCast_eq_zero_iff _ _).mpr he))

private lemma count_geom_order {x l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hd : r ∣ ∑ i ∈ Finset.range l, x ^ i) :
    r = l ∨ ((x : ZMod r) ≠ 0 ∧ orderOf (x : ZMod r) = l) := by
  have : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [Nat.cast_sum, Nat.cast_pow] at hz
  by_cases hx : (x : ZMod r) = 1
  · left
    have hcast : (l : ZMod r) = 0 := by simpa [hx] using hz
    exact (Nat.prime_dvd_prime_iff_eq hr hl).mp ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  · right
    have hgeom (n : ℕ) :
        (∑ i ∈ Finset.range n, (x : ZMod r) ^ i) * ((x : ZMod r) - 1) =
          (x : ZMod r) ^ n - 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
    have hpow : (x : ZMod r) ^ l = 1 := by
      have hid := hgeom l
      rw [hz, zero_mul] at hid
      exact sub_eq_zero.mp hid.symm
    refine ⟨fun hx0 => ?_, ?_⟩
    · rw [hx0, zero_pow hl.ne_zero] at hpow
      exact zero_ne_one hpow
    · rcases (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hpow) with heq | heq
      · exact (hx (orderOf_eq_one_iff.mp heq)).elim
      · exact heq

private lemma count_geom_eq_block (p t l : ℕ) :
    (∑ i ∈ Finset.range (l * t), p ^ i) =
      (∑ i ∈ Finset.range t, p ^ i) * ∑ i ∈ Finset.range l, (p ^ t) ^ i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    ac_rfl

private lemma count_eq_pow_of_only_prime {q n : ℕ} (hn : n ≠ 0)
    (honly : ∀ r, r.Prime → r ∣ n → r = q) : ∃ b, n = q ^ b := by
  revert hn honly
  refine Nat.strongRecOn n ?_
  intro n ih hn honly
  by_cases hn1 : n = 1
  · exact ⟨0, by rw [hn1, pow_zero]⟩
  · have hmin := Nat.minFac_prime hn1
    have hd := Nat.minFac_dvd n
    have heq := honly n.minFac hmin hd
    rw [heq] at hmin hd
    obtain ⟨v, hv⟩ := hd
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hn (hv.trans (mul_zero q))
    have hvn : v < n := by
      have hh := Nat.mul_le_mul_right v hmin.two_le
      omega
    obtain ⟨b, hb⟩ := ih v hvn hv0 (fun r hr hdr => honly r hr (by
      rw [hv]
      exact hdr.mul_left q))
    exact ⟨b + 1, by rw [hv, hb, pow_succ, mul_comm]⟩

private lemma count_geom_lt_pow {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) < p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    exact (Nat.add_lt_add_right ih _).trans_le
      (by simpa only [mul_two] using Nat.mul_le_mul_left (p ^ n) hp)

private lemma count_geom_mul_lt_geom_pow {p l t : ℕ} (hp : 2 ≤ p) (hl : 3 ≤ l)
    (ht : 2 ≤ t) :
    (∑ i ∈ Finset.range l, p ^ i) * t < ∑ i ∈ Finset.range l, (p ^ t) ^ i := by
  have hpow (n : ℕ) : n + 1 ≤ p ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hmul := Nat.mul_le_mul_left (p ^ n) hp
      rw [mul_two] at hmul
      omega
  have ht' : t ≤ p ^ (t - 1) := by
    have hh := hpow (t - 1)
    omega
  have hlen : l + (t - 1) ≤ t * (l - 1) := by
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, l = v + 3 := ⟨l - 3, by omega⟩
    simp only [show u + 2 - 1 = u + 1 by omega, show v + 3 - 1 = v + 2 by omega,
      Nat.add_mul, Nat.mul_add]
    omega
  calc
    (∑ i ∈ Finset.range l, p ^ i) * t < p ^ l * t :=
      Nat.mul_lt_mul_of_pos_right (count_geom_lt_pow hp l) (by omega)
    _ ≤ p ^ l * p ^ (t - 1) := Nat.mul_le_mul_left _ ht'
    _ = p ^ (l + (t - 1)) := (pow_add _ _ _).symm
    _ ≤ (p ^ t) ^ (l - 1) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) hlen
    _ ≤ ∑ i ∈ Finset.range l, (p ^ t) ^ i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

-- If `l` does not divide `N`, each geometric block of length `l` is a power of `q`.
-- Comparing its size and valuation forces every ordinary exponent to be `l - 1`.
private lemma count_common_index_dvd {N q a m l : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hodd : Odd (N.factorization q)) (hl : l.Prime) (hl2 : l ≠ 2) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) : l ∣ N := by
  by_contra hn
  have hl3 : 3 ≤ l := by have := hl.two_le; omega
  have hq2 : q ≠ 2 := by have := (special_mod_four h hq hodd).1; omega
  have hnot {r : ℕ} (hr : r.Prime) (hrN : r ∣ N) (hrq : r ≠ q) :
      r % l ≠ 1 := by
    intro hr1
    have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrN, h.ne_zero⟩
    exact hn (OPNStarter.force_prime h.perfect hr rfl hl hl2
      (count_dvd_sigma_of_mod_one hl.one_lt hr hr1 (hdiv r hrmem hrq)))
  refine not_all_exponents_eq_pred_prime h hq hodd hl hl2 hn (fun p hpN hpq => ?_)
  have hp := Nat.prime_of_mem_primeFactors hpN
  let e := N.factorization p
  obtain ⟨t, ht⟩ := hdiv p hpN hpq
  change e + 1 = l * t at ht
  have ht0 : 0 < t := by
    by_contra ht0
    have htzero : t = 0 := by omega
    simp [htzero] at ht
  have hblock {u : ℕ} (hu : 0 < u) :
      (∑ i ∈ Finset.range l, (p ^ u) ^ i) ∣ σ 1 (p ^ (l * u - 1)) := by
    rw [sigma_one_apply_prime_pow hp, Nat.sub_add_cancel (Nat.mul_pos hl.pos hu),
      count_geom_eq_block]
    exact ⟨_, Nat.mul_comm _ _⟩
  have hrow {u : ℕ} (hu : 0 < u) (hud : l * u ∣ e + 1) :
      ∃ b, (∑ i ∈ Finset.range l, (p ^ u) ^ i) = q ^ b := by
    have hrow_dvd : (∑ i ∈ Finset.range l, (p ^ u) ^ i) ∣ σ 1 (p ^ e) :=
      (hblock hu).trans (OPNExample.sigma_prime_pow_dvd hp
        (by rwa [Nat.sub_add_cancel (Nat.mul_pos hl.pos hu)]))
    refine count_eq_pow_of_only_prime ?_ (fun r hr hdr => ?_)
    · have hpos : 1 ≤ ∑ i ∈ Finset.range l, (p ^ u) ^ i := by
        simpa only [pow_zero] using
          (Finset.single_le_sum (f := fun i : ℕ => (p ^ u) ^ i)
            (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hl.pos))
      omega
    · by_contra hrq
      have hrJ := count_prime_dvd_eulerIndex hr hq hrq
        ((hdr.trans hrow_dvd).trans (count_sigma_ordinary_dvd h hq hN hqm hp hpq))
      have hrN : r ∣ N := by
        rw [hN]
        exact (hrJ.trans (eulerIndex_dvd_sq h hq hN hqm)).mul_left _
      rcases count_geom_order hl hr hdr with rfl | ⟨hx, hord⟩
      · exact hn hrN
      · have : Fact r.Prime := ⟨hr⟩
        have hd : l ∣ r - 1 := by
          rw [← hord]
          exact ZMod.orderOf_dvd_card_sub_one hx
        obtain ⟨j, hj⟩ := hd
        have hrj : r = l * j + 1 := by have := hr.two_le; omega
        apply hnot hr hrN hrq
        have hlj : l ∣ l * j := ⟨j, rfl⟩
        rw [hrj, Nat.add_mod, Nat.mod_eq_zero_of_dvd hlj, zero_add]
        simp only [Nat.mod_eq_of_lt hl.one_lt]
  obtain ⟨b, hb⟩ := hrow (u := 1) (by decide) (by simpa only [mul_one] using hdiv p hpN hpq)
  simp only [pow_one] at hb
  have hb0 : b ≠ 0 := by
    have hle : p ≤ ∑ i ∈ Finset.range l, p ^ i := by
      simpa only [pow_one] using
        (Finset.single_le_sum (f := fun i : ℕ => p ^ i)
          (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hl.one_lt))
    rintro rfl
    rw [hb, pow_zero] at hle
    have := hp.two_le
    omega
  have hqd : q ∣ ∑ i ∈ Finset.range l, p ^ i := hb ▸ dvd_pow_self q hb0
  have hord : orderOf (p : ZMod q) = l :=
    ((count_geom_order hl hq hqd).resolve_left (Ne.symm hlq)).2
  have : Fact q.Prime := ⟨hq⟩
  have hval {u : ℕ} (hu : 0 < u) :
      padicValNat q (σ 1 (p ^ (l * u - 1))) =
        padicValNat q (p ^ l - 1) + padicValNat q u := by
    have hlen := Nat.sub_add_cancel (Nat.mul_pos hl.pos hu)
    have hd : orderOf (p : ZMod q) ∣ l * u - 1 + 1 := by
      rw [hord, hlen]
      exact ⟨u, rfl⟩
    rw [padicValNat_sigma_prime_pow_of_orderOf_dvd hp hq hq2 hpq
      (by rw [hord]; omega) hd, hord, hlen, Nat.mul_div_cancel_left _ hl.pos]
  have hval1 := hval (u := 1) (by decide)
  rw [sigma_one_apply_prime_pow hp, Nat.mul_one, Nat.sub_add_cancel hl.one_lt.le, hb] at hval1
  have hval_pow (k : ℕ) : padicValNat q (q ^ k) = k := by
    rw [Nat.padicValNat_def]
    have hqk : 0 < q ^ k := pow_pos hq.pos k
    have hlower : k ≤ multiplicity q (q ^ k) :=
      (multiplicity_dvd_iff_le hqk.ne').mp (dvd_refl _)
    refine Nat.le_antisymm ?_ hlower
    by_contra hupper
    have hd : q ^ (k + 1) ∣ q ^ k := (multiplicity_dvd_iff_le hqk.ne').mpr (by omega)
    have hle := Nat.le_of_dvd hqk hd
    have hdouble := Nat.mul_le_mul_left (q ^ k) hq.two_le
    rw [pow_succ] at hle
    rw [mul_two] at hdouble
    omega
  have hval_zero : padicValNat q 1 = 0 := by
    simpa only [pow_zero] using hval_pow 0
  rw [hval_pow, hval_zero, add_zero] at hval1
  obtain ⟨B, hB⟩ := hrow ht0 (ht ▸ dvd_refl _)
  have hdB := hblock ht0
  rw [hB] at hdB
  have hB_le := (multiplicity_dvd_iff_le
    (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne').mp hdB
  rw [← Nat.padicValNat_def, hval ht0, ← hval1] at hB_le
  have ht_dvd : q ^ padicValNat q t ∣ t := by
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd q t
  have hle : (∑ i ∈ Finset.range l, (p ^ t) ^ i) ≤ (∑ i ∈ Finset.range l, p ^ i) * t := by
    rw [hB, hb]
    calc
      q ^ B ≤ q ^ (b + padicValNat q t) := Nat.pow_le_pow_right hq.pos hB_le
      _ = q ^ b * q ^ padicValNat q t := pow_add _ _ _
      _ ≤ q ^ b * t := Nat.mul_le_mul_left _ (Nat.le_of_dvd ht0 ht_dvd)
  have ht1 : t = 1 := by
    by_contra ht1
    exact (not_lt_of_ge hle) (count_geom_mul_lt_geom_pow hp.two_le hl3 (by omega))
  rw [ht1, mul_one] at ht
  change e = l - 1
  omega

namespace EqCount

open OddPerfect.EqChain (dvd_sigma_of_gm isP_sound)

private theorem run_count_receivers {l N q a m : ℕ} {pc : List (ℕ × ℕ × List ℕ)}
    (hpc : Pratt.check pc = true) (hl : l.Prime) (hl2 : l ≠ 2) (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hodd : Odd (N.factorization q))
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hlN : l ∈ N.primeFactors) (hlq : l ≠ q) {qs : Option ℕ} {ex : List ℕ}
    (hc : Ctx q qs ex) :
    ∀ (c : List (ℕ × ℕ × ℕ)) (P k : ℕ),
      run l pc qs ex P k c = true → Holds l N P k →
      (∀ r ∈ P.primeFactors, r ≠ q → r ∣ eulerIndex q a m) →
      l ≤ ((eulerIndex q a m).primeFactors.filter fun r => r % l = 1).card := by
  let J := eulerIndex q a m
  let S := J.primeFactors.filter fun r => r % l = 1
  change ∀ (c : List (ℕ × ℕ × ℕ)) (P k : ℕ), run l pc qs ex P k c = true →
    Holds l N P k → (∀ r ∈ P.primeFactors, r ≠ q → r ∣ J) → l ≤ S.card
  have hJ0 : J ≠ 0 := by
    have hmin : 3 ≤ J := three_le_eulerIndex h hq hN hqm
    omega
  have hq4 := (special_mod_four h hq hodd).1
  have hl1 := hl.one_lt
  intro c
  induction c with
  | nil =>
    intro P k hr hs hreceiver
    have hS (r : ℕ) (hrP : r ∈ P.primeFactors) (hrq : r ≠ q) : r ∈ S :=
      Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hrP, hreceiver r hrP hrq, hJ0⟩, (hs.2.1 r hrP).2⟩
    simp only [run, finalOK, Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with hr | hr
    · have hsub : P.primeFactors ⊆ insert q S := by
        intro r hrP
        by_cases hrq : r = q
        · exact Finset.mem_insert.mpr (Or.inl hrq)
        · exact Finset.mem_insert.mpr (Or.inr (hS r hrP hrq))
      have hbound := (hs.2.2.trans (Finset.card_le_card hsub)).trans (Finset.card_insert_le _ _)
      omega
    · cases hqs : qs with
      | none => rw [hqs] at hr; exact absurd hr (by simp)
      | some Q =>
        rw [hqs] at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hr
        obtain ⟨hlk, hPQ⟩ := hr
        rw [hc.1 Q hqs] at hPQ
        have hsub : P.primeFactors ⊆ S := by
          intro r hrP
          refine hS r hrP ?_
          rintro rfl
          exact hPQ (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors hrP))
        exact hlk.trans (hs.2.2.trans (Finset.card_le_card hsub))
  | cons e rest ih =>
    obtain ⟨p, b, w⟩ := e
    intro P k hr hs hreceiver
    simp only [run, Bool.and_eq_true] at hr
    obtain ⟨⟨hpar, hpiece⟩, hnext⟩ := hr
    have hparent : p.Prime ∧ p ∈ N.primeFactors ∧ p ≠ q := by
      simp only [parentOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hpar
      rcases hpar with rfl | ⟨⟨hpP, hpd⟩, hpn⟩
      · exact ⟨hl, hlN, hlq⟩
      · have hp := isP_sound hpc hpP
        exact ⟨hp, Nat.mem_primeFactors.mpr
          ⟨hp, dvdOK_sound h hq hodd hc hs hp hpd, h.ne_zero⟩, neqOK_sound hq4 hc hpn⟩
    obtain ⟨hp, hpN, hpq⟩ := hparent
    simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      beq_iff_eq] at hpiece
    obtain ⟨⟨⟨⟨hb1, hbl⟩, hgm⟩, hcop⟩, hw⟩ := hpiece
    have hbΦ0 : b ∣ σ 1 (p ^ (l - 1)) := dvd_sigma_of_gm hp hl1.le hgm
    have hbΦ : b ∣ σ 1 (p ^ N.factorization p) :=
      hbΦ0.trans (OPNExample.sigma_prime_pow_dvd hp
        (by rw [Nat.sub_add_cancel hl1.le]; exact hdiv p hpN hpq))
    have hb0 : b ≠ 0 := by omega
    have hcop' : Nat.Coprime b P := hcop
    refine ih (P * b) (k + weight w) hnext
      ⟨mul_ne_zero hs.1 hb0, ?_, ?_⟩ ?_
    · intro r hr
      rw [Nat.primeFactors_mul hs.1 hb0, Finset.mem_union] at hr
      rcases hr with hr | hr
      · exact hs.2.1 r hr
      · have hrP := Nat.prime_of_mem_primeFactors hr
        have hrb := Nat.dvd_of_mem_primeFactors hr
        have hrl : r % l = 1 := by
          rcases prime_dvd_sigma_prime_pow_of_prime_length hp hrP hl (hrb.trans hbΦ0)
            with h1 | h1
          · subst h1
            exact absurd (Nat.mod_eq_zero_of_dvd hrb) hbl
          · exact h1
        have hr2 : r ≠ 2 := by
          rintro rfl
          rw [Nat.mod_eq_of_lt (by have := hl.two_le; omega)] at hrl
          omega
        exact ⟨OPNStarter.force_prime h.perfect hp rfl hrP hr2 (hrb.trans hbΦ), hrl⟩
    · rw [Nat.Coprime.primeFactors_mul hcop'.symm, Finset.card_union_of_disjoint
        hcop'.symm.disjoint_primeFactors]
      have := weight_le hb1 hw
      have := hs.2.2
      omega
    · intro r hr hrq
      rw [Nat.primeFactors_mul hs.1 hb0, Finset.mem_union] at hr
      rcases hr with hr | hr
      · exact hreceiver r hr hrq
      · have hd := (Nat.dvd_of_mem_primeFactors hr).trans hbΦ
        exact count_prime_dvd_eulerIndex (Nat.prime_of_mem_primeFactors hr) hq hrq
          (hd.trans (count_sigma_ordinary_dvd h hq hN hqm hp hpq))

/-- An accepted certificate gives at least `l` prime factors of the Euler index that are
`1` modulo the common index prime `l`.

Restricted result; no published source was checked; novelty not verified. -/
theorem le_card_filter_eulerIndex_of_checkCert {l : ℕ} {pc : List (ℕ × ℕ × List ℕ)}
    {main : List (ℕ × ℕ × ℕ)} {cases : List (ℕ × List (ℕ × ℕ × ℕ))}
    (hc : checkCert l pc main cases = true) {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) (hlq : l ≠ q) :
    l ≤ ((eulerIndex q a m).primeFactors.filter fun r => r % l = 1).card := by
  obtain ⟨hl, hl2⟩ := checkCert_prime hc
  have hodd := count_odd_special_factorization h hq hN hqm
  have hlN : l ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨hl, count_common_index_dvd h hq hN hqm hodd hl hl2 hlq hdiv, h.ne_zero⟩
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨-, -⟩, hpc⟩, hmain⟩, hcases⟩ := hc
  have hs : Holds l N 1 0 := ⟨one_ne_zero, by simp, by simp⟩
  have hreceiver : ∀ r ∈ (1 : ℕ).primeFactors, r ≠ q → r ∣ eulerIndex q a m := by simp
  by_cases hqc : q ∈ cases.map Prod.fst
  · obtain ⟨⟨Q, c⟩, hmem, hQ⟩ := List.mem_map.mp hqc
    exact run_count_receivers hpc hl hl2 h hq hN hqm hodd hdiv hlN hlq
      ⟨fun Q' hQ' => by rw [← Option.some.inj hQ']; exact hQ, by simp⟩ c 1 0
      (hcases _ hmem) hs hreceiver
  · exact run_count_receivers hpc hl hl2 h hq hN hqm hodd hdiv hlN hlq
      ⟨by simp, fun r hr hrq => hqc (hrq ▸ hr)⟩ main 1 0 hmain hs hreceiver

/-- The common index prime divides the Euler index and gives one more prime factor
alongside the factors congruent to `1` modulo it.

Restricted result; no published source was checked; novelty not verified. -/
theorem succ_le_card_primeFactors_eulerIndex_of_checkCert {l : ℕ}
    {pc : List (ℕ × ℕ × List ℕ)} {main : List (ℕ × ℕ × ℕ)}
    {cases : List (ℕ × List (ℕ × ℕ × ℕ))}
    (hc : checkCert l pc main cases = true) {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) (hlq : l ≠ q) :
    l + 1 ≤ (eulerIndex q a m).primeFactors.card := by
  let J := eulerIndex q a m
  let S := J.primeFactors.filter fun r => r % l = 1
  have hl := (checkCert_prime hc).1
  have hcard : l ≤ S.card := le_card_filter_eulerIndex_of_checkCert hc h hq hN hqm hdiv hlq
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (hl.pos.trans_le hcard)
  have hr' : r ∈ J.primeFactors ∧ r % l = 1 := Finset.mem_filter.mp hr
  obtain ⟨hrJ, hr1⟩ := hr'
  have hrP := Nat.prime_of_mem_primeFactors hrJ
  have hrm2 := (Nat.dvd_of_mem_primeFactors hrJ).trans (eulerIndex_dvd_sq h hq hN hqm)
  have hrq : r ≠ q := by
    intro heq
    apply hqm
    rw [← heq]
    exact hrP.dvd_of_dvd_pow hrm2
  have hrN : r ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hrP, ?_, h.ne_zero⟩
    rw [hN]
    exact hrm2.mul_left _
  have hlσ := count_dvd_sigma_of_mod_one hl.one_lt hrP hr1 (hdiv r hrN hrq)
  have hlJ : l ∣ J := count_prime_dvd_eulerIndex hl hq hlq
    (hlσ.trans (count_sigma_ordinary_dvd h hq hN hqm hrP hrq))
  have hlmem : l ∈ J.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, hlJ, (Nat.mem_primeFactors.mp hrJ).2.2⟩
  have hls : l ∉ S := by
    intro hmem
    have hmod : l % l = 1 := (Finset.mem_filter.mp hmem).2
    simp at hmod
  have hsub : insert l S ⊆ J.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hlmem
    · exact (Finset.mem_filter.mp hx).1
  calc
    l + 1 ≤ S.card + 1 := Nat.add_le_add_right hcard 1
    _ = (insert l S).card := (Finset.card_insert_of_notMem hls).symm
    _ ≤ J.primeFactors.card := Finset.card_le_card hsub

end EqCount

/-- The fourteen accepted counting certificates give the Euler index bound when the
common index prime differs from the special prime.

Restricted result; no published source was checked; novelty not verified. -/
theorem succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hl : l ∈ [61, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    l + 1 ≤ (eulerIndex q a m).primeFactors.card := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check61 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check71 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check73 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check79 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check83 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check89 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check97 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check101 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check103 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check107 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check109 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check113 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check127 h hq hN hqm hdiv hlq
  · exact EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
      EqCount.check131 h hq hN hqm hdiv hlq

/-- The seven certified common index primes that are `3` modulo `4` give the Euler index
bound because the special prime is `1` modulo `4`.

Restricted result; no published source was checked; novelty not verified. -/
theorem succ_le_card_primeFactors_eulerIndex_of_common_index_of_count
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l ∈ [71, 79, 83, 103, 107, 127, 131])
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    l + 1 ≤ (eulerIndex q a m).primeFactors.card := by
  have hlist :
      l ∈ [61, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] ∧ l % 4 = 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hq4 := (special_mod_four h hq (count_odd_special_factorization h hq hN hqm)).1
  have hlq : l ≠ q := by
    intro heq
    have hl4 := hlist.2
    rw [heq] at hl4
    omega
  exact succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
    h hq hN hqm hlist.1 hlq hdiv

end OddPerfect

#print axioms OddPerfect.EqCount.le_card_filter_eulerIndex_of_checkCert
#print axioms OddPerfect.EqCount.succ_le_card_primeFactors_eulerIndex_of_checkCert
#print axioms OddPerfect.succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
#print axioms OddPerfect.succ_le_card_primeFactors_eulerIndex_of_common_index_of_count
