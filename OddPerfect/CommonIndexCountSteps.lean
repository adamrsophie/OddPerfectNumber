import OddPerfect.EqualExponentCountDivisible
import OddPerfect.EulerPart

/-!
# Steps of a common index counting certificate

Setting: N = q^a m^2 odd perfect, J the Euler index,
l an odd prime. A counting certificate is a list of entries (p, b, w): a parent prime p, a
piece b that divides 1 + p + ... + p^(l-1), is coprime to the earlier pieces and is not
divisible by l, and a weight witness w. This module checks the steps of a certificate
with no terminal test and returns the exact weight: when l divides e + 1 for the exponent
e of every parent, the prime factors of the pieces are 1 modulo l, divide N, and, except
possibly the special prime, divide J; their number is at least the total weight. With
the flag off, the parent shortcut p = l of the landed checker is refused, so the step
checker can be used when l is the special prime: parents are then odd prime divisors of
q + 1 and prime factors of earlier pieces. Conditional tools: the index hypothesis on the
parents is not known to hold for an odd perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma stp_special_factorization {N q a m : ℕ} (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : N.factorization q = a := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hqm (dvd_zero q)
  rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
    Finsupp.smul_apply, hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqm]
  simp

private lemma stp_odd_special_factorization {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    Odd (N.factorization q) := by
  rw [stp_special_factorization hq hN hqm]
  rcases Nat.even_or_odd a with ⟨j, hj⟩ | ha
  · exact absurd ⟨q ^ j * m, by rw [hN, hj]; ring⟩ (not_isSquare h)
  · exact ha

private lemma stp_sigma_ordinary_dvd {N q a m p : ℕ} (h : OddPerfect N)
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

private lemma stp_prime_dvd_eulerIndex {q a m r : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hrq : r ≠ q) (hd : r ∣ q ^ a * eulerIndex q a m) : r ∣ eulerIndex q a m := by
  rcases (Nat.Prime.dvd_mul hr).mp hd with hdq | hdJ
  · exact (hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdq))).elim
  · exact hdJ

private lemma stp_dvd_sigma_of_mod_one {l r e : ℕ} (hl : 1 < l) (hr : r.Prime)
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

private lemma stp_pv {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def _ hp]

namespace EqCount

open OddPerfect.EqChain (dvd_sigma_of_gm isP isP_sound)

/-- Steps of a counting certificate with no terminal test. With `root = false` the parent
shortcut `p = l` is refused. -/
def steps (l : ℕ) (pc : List (ℕ × ℕ × List ℕ)) (qs : Option ℕ) (ex : List ℕ)
    (root : Bool) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | P, (p, m, a) :: rest =>
    ((root && p == l) || (isP pc p && dvdOK qs P p && neqOK qs ex p)) && pieceOK l p P m a &&
      steps l pc qs ex root (P * m) rest

/-- The product of the pieces of a certificate. -/
def prodOf (c : List (ℕ × ℕ × ℕ)) : ℕ := (c.map fun e => e.2.1).prod

/-- The total weight of a certificate. -/
def weightOf (c : List (ℕ × ℕ × ℕ)) : ℕ := (c.map fun e => weight e.2.2).sum

/-- A successful run passes the step checks with the parent shortcut enabled.

Restricted result; no published source was checked; novelty not verified. -/
theorem steps_of_run {l : ℕ} {pc : List (ℕ × ℕ × List ℕ)}
    {qs : Option ℕ} {ex : List ℕ} :
    ∀ (c : List (ℕ × ℕ × ℕ)) (P k : ℕ), run l pc qs ex P k c = true →
      steps l pc qs ex true P c = true := by
  intro c
  induction c with
  | nil =>
    intros
    rfl
  | cons e rest ih =>
    obtain ⟨p, b, w⟩ := e
    intro P k hr
    simp only [run, Bool.and_eq_true] at hr
    obtain ⟨⟨hpar, hpiece⟩, hnext⟩ := hr
    change (parentOK l pc qs ex P p && pieceOK l p P b w &&
      steps l pc qs ex true (P * b) rest) = true
    simp only [Bool.and_eq_true]
    exact ⟨⟨hpar, hpiece⟩, ih (P * b) (k + weight w) hnext⟩

/-- The common index prime does not divide the product of accepted pieces.

Restricted result; no published source was checked; novelty not verified. -/
theorem not_dvd_prodOf_of_steps {l : ℕ} {pc : List (ℕ × ℕ × List ℕ)} {qs : Option ℕ}
    {ex : List ℕ} {root : Bool} (hl : l.Prime) :
    ∀ (c : List (ℕ × ℕ × ℕ)) (P : ℕ), steps l pc qs ex root P c = true →
      ¬ l ∣ prodOf c := by
  intro c
  induction c with
  | nil =>
    intro _ _ hd
    simp only [prodOf, List.map_nil, List.prod_nil] at hd
    exact hl.one_lt.ne' (Nat.dvd_one.mp hd)
  | cons e rest ih =>
    obtain ⟨p, b, w⟩ := e
    intro P hs hd
    simp only [steps, Bool.and_eq_true] at hs
    obtain ⟨⟨-, hpiece⟩, hnext⟩ := hs
    simp only [pieceOK, Bool.and_eq_true, bne_iff_ne] at hpiece
    obtain ⟨⟨⟨⟨-, hbl⟩, -⟩, -⟩, -⟩ := hpiece
    simp only [prodOf, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hl).mp hd with hb | hrest
    · exact hbl (Nat.mod_eq_zero_of_dvd hb)
    · exact ih (P * b) hnext hrest

private theorem stp_steps_invariant {l N q a m : ℕ} {pc : List (ℕ × ℕ × List ℕ)}
    (hpc : Pratt.check pc = true) (hl : l.Prime) (hl2 : l ≠ 2) (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    {qs : Option ℕ} {ex : List ℕ} (hctx : Ctx q qs ex) {root : Bool}
    (hroot : root = true → l ∈ N.primeFactors ∧ l ≠ q) :
    ∀ (c : List (ℕ × ℕ × ℕ)) (P k : ℕ),
      (∀ e ∈ c, e.1 ∈ N.primeFactors → e.1 ≠ q → l ∣ N.factorization e.1 + 1) →
      steps l pc qs ex root P c = true → Holds l N P k →
      (∀ r ∈ P.primeFactors, r ≠ q → r ∣ eulerIndex q a m) →
      Holds l N (P * prodOf c) (k + weightOf c) ∧
        (∀ r ∈ (P * prodOf c).primeFactors, r ≠ q → r ∣ eulerIndex q a m) := by
  have hodd := stp_odd_special_factorization h hq hN hqm
  have hq4 := (special_mod_four h hq hodd).1
  intro c
  induction c with
  | nil =>
    intro P k _ _ hs hreceiver
    simp only [prodOf, weightOf, List.map_nil, List.prod_nil, List.sum_nil, mul_one, add_zero]
    exact ⟨hs, hreceiver⟩
  | cons e rest ih =>
    obtain ⟨p, b, w⟩ := e
    intro P k hdiv hsteps hs hreceiver
    simp only [steps, Bool.and_eq_true] at hsteps
    obtain ⟨⟨hpar, hpiece⟩, hnext⟩ := hsteps
    have hparent : p.Prime ∧ p ∈ N.primeFactors ∧ p ≠ q := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpar
      rcases hpar with ⟨hflag, rfl⟩ | ⟨⟨hpP, hpd⟩, hpn⟩
      · exact ⟨hl, hroot hflag⟩
      · have hp := isP_sound hpc hpP
        exact ⟨hp, Nat.mem_primeFactors.mpr
          ⟨hp, dvdOK_sound h hq hodd hctx hs hp hpd, h.ne_zero⟩, neqOK_sound hq4 hctx hpn⟩
    obtain ⟨hp, hpN, hpq⟩ := hparent
    simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hpiece
    obtain ⟨⟨⟨⟨hb1, hbl⟩, hgm⟩, hcop⟩, hw⟩ := hpiece
    have hbrow : b ∣ σ 1 (p ^ (l - 1)) := dvd_sigma_of_gm hp hl.one_lt.le hgm
    have hbSigma : b ∣ σ 1 (p ^ N.factorization p) :=
      hbrow.trans (OPNExample.sigma_prime_pow_dvd hp (by
        rw [Nat.sub_add_cancel hl.one_lt.le]
        exact hdiv (p, b, w) (List.mem_cons.mpr (Or.inl rfl)) hpN hpq))
    have hb0 : b ≠ 0 := by omega
    have hcop' : Nat.Coprime b P := hcop
    have hbJ := hbSigma.trans (stp_sigma_ordinary_dvd h hq hN hqm hp hpq)
    simp only [prodOf, weightOf, List.map_cons, List.prod_cons, List.sum_cons,
      ← Nat.mul_assoc, ← Nat.add_assoc]
    refine ih (P * b) (k + weight w) (fun e he => hdiv e (List.mem_cons.mpr (Or.inr he)))
      hnext ⟨mul_ne_zero hs.1 hb0, ?_, ?_⟩ ?_
    · intro r hr
      rw [Nat.primeFactors_mul hs.1 hb0, Finset.mem_union] at hr
      rcases hr with hr | hr
      · exact hs.2.1 r hr
      · have hrP := Nat.prime_of_mem_primeFactors hr
        have hrb := Nat.dvd_of_mem_primeFactors hr
        have hrl : r % l = 1 := by
          rcases prime_dvd_sigma_prime_pow_of_prime_length hp hrP hl (hrb.trans hbrow)
            with heq | hmod
          · rw [heq] at hrb
            exact (hbl (Nat.mod_eq_zero_of_dvd hrb)).elim
          · exact hmod
        have hr2 : r ≠ 2 := by
          rintro rfl
          rw [Nat.mod_eq_of_lt (by have := hl.two_le; omega)] at hrl
          omega
        exact ⟨OPNStarter.force_prime h.perfect hp rfl hrP hr2 (hrb.trans hbSigma), hrl⟩
    · rw [Nat.Coprime.primeFactors_mul hcop'.symm, Finset.card_union_of_disjoint
        hcop'.symm.disjoint_primeFactors]
      exact Nat.add_le_add hs.2.2 (weight_le hb1 hw)
    · intro r hr hrq
      rw [Nat.primeFactors_mul hs.1 hb0, Finset.mem_union] at hr
      rcases hr with hr | hr
      · exact hreceiver r hr hrq
      · exact stp_prime_dvd_eulerIndex (Nat.prime_of_mem_primeFactors hr) hq hrq
          ((Nat.dvd_of_mem_primeFactors hr).trans hbJ)

/-- The product of accepted pieces has at least the total weight in prime factors.
Each factor is `1` modulo `l` and divides `N`. Each ordinary factor divides the Euler index.

Restricted result; no published source was checked; novelty not verified. -/
theorem steps_sound {l N q a m : ℕ} {pc : List (ℕ × ℕ × List ℕ)}
    (hpc : Pratt.check pc = true) (hl : l.Prime) (hl2 : l ≠ 2) (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) {qs : Option ℕ} {ex : List ℕ}
    (hctx : Ctx q qs ex) {root : Bool} (hroot : root = true → l ∈ N.primeFactors ∧ l ≠ q)
    {c : List (ℕ × ℕ × ℕ)}
    (hdiv : ∀ e ∈ c, e.1 ∈ N.primeFactors → e.1 ≠ q → l ∣ N.factorization e.1 + 1)
    (hs : steps l pc qs ex root 1 c = true) :
    (∀ r ∈ (prodOf c).primeFactors,
      r % l = 1 ∧ r ∣ N ∧ (r ≠ q → r ∣ eulerIndex q a m)) ∧
      weightOf c ≤ (prodOf c).primeFactors.card := by
  have hstart : Holds l N 1 0 := ⟨one_ne_zero, by simp, by simp⟩
  have hstartJ : ∀ r ∈ (1 : ℕ).primeFactors, r ≠ q → r ∣ eulerIndex q a m := by simp
  have hfinal :=
    stp_steps_invariant hpc hl hl2 h hq hN hqm hctx hroot c 1 0 hdiv hs hstart hstartJ
  simp only [one_mul, zero_add] at hfinal
  obtain ⟨⟨-, hprimes, hw⟩, hreceiver⟩ := hfinal
  exact ⟨fun r hr => ⟨(hprimes r hr).2, (hprimes r hr).1, hreceiver r hr⟩, hw⟩

/-- Accepted weight is bounded by the count of Euler index primes that are `1` modulo `l`,
with one possible extra for the special prime.

Restricted result; no published source was checked; novelty not verified. -/
theorem weightOf_le_card_filter_eulerIndex_add_one_of_steps {l N q a m : ℕ}
    {pc : List (ℕ × ℕ × List ℕ)} (hpc : Pratt.check pc = true) (hl : l.Prime)
    (hl2 : l ≠ 2) (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    {qs : Option ℕ} {ex : List ℕ} (hctx : Ctx q qs ex) {root : Bool}
    (hroot : root = true → l ∈ N.primeFactors ∧ l ≠ q) {c : List (ℕ × ℕ × ℕ)}
    (hdiv : ∀ e ∈ c, e.1 ∈ N.primeFactors → e.1 ≠ q → l ∣ N.factorization e.1 + 1)
    (hs : steps l pc qs ex root 1 c = true) :
    weightOf c ≤ ((eulerIndex q a m).primeFactors.filter fun r => r % l = 1).card + 1 := by
  obtain ⟨hprimes, hw⟩ := steps_sound hpc hl hl2 h hq hN hqm hctx hroot hdiv hs
  have hJ0 : eulerIndex q a m ≠ 0 := by
    have := three_le_eulerIndex h hq hN hqm
    omega
  have hsub : (prodOf c).primeFactors ⊆
      insert q ((eulerIndex q a m).primeFactors.filter fun r => r % l = 1) := by
    intro r hr
    by_cases hrq : r = q
    · exact Finset.mem_insert.mpr (Or.inl hrq)
    · obtain ⟨hrl, -, hrJ⟩ := hprimes r hr
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, hrJ hrq, hJ0⟩, hrl⟩))
  exact hw.trans ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _))

/-- If the special prime does not divide the product, the Euler index prime count bounds
the full weight.

Restricted result; no published source was checked; novelty not verified. -/
theorem weightOf_le_card_filter_eulerIndex_of_steps_of_not_dvd {l N q a m : ℕ}
    {pc : List (ℕ × ℕ × List ℕ)} (hpc : Pratt.check pc = true) (hl : l.Prime)
    (hl2 : l ≠ 2) (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    {qs : Option ℕ} {ex : List ℕ} (hctx : Ctx q qs ex) {root : Bool}
    (hroot : root = true → l ∈ N.primeFactors ∧ l ≠ q) {c : List (ℕ × ℕ × ℕ)}
    (hdiv : ∀ e ∈ c, e.1 ∈ N.primeFactors → e.1 ≠ q → l ∣ N.factorization e.1 + 1)
    (hs : steps l pc qs ex root 1 c = true) (hqP : ¬ q ∣ prodOf c) :
    weightOf c ≤ ((eulerIndex q a m).primeFactors.filter fun r => r % l = 1).card := by
  obtain ⟨hprimes, hw⟩ := steps_sound hpc hl hl2 h hq hN hqm hctx hroot hdiv hs
  have hJ0 : eulerIndex q a m ≠ 0 := by
    have := three_le_eulerIndex h hq hN hqm
    omega
  refine hw.trans (Finset.card_le_card ?_)
  intro r hr
  have hrq : r ≠ q := by
    rintro rfl
    exact hqP (Nat.dvd_of_mem_primeFactors hr)
  obtain ⟨hrl, -, hrJ⟩ := hprimes r hr
  exact Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, hrJ hrq, hJ0⟩, hrl⟩

end EqCount

/-- When the common index prime is the special prime, the full weight is bounded by
the number of Euler index primes that are `1` modulo that prime.

Restricted result; no published source was checked; novelty not verified. -/
theorem weightOf_le_card_filter_eulerIndex_of_steps_of_special {l N q a m : ℕ}
    {pc : List (ℕ × ℕ × List ℕ)} {c : List (ℕ × ℕ × ℕ)}
    (hpc : Pratt.check pc = true) (hl : l.Prime) (hl2 : l ≠ 2)
    (hs : EqCount.steps l pc (some l) [] false 1 c = true)
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hlq : l = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    EqCount.weightOf c ≤ ((eulerIndex q a m).primeFactors.filter fun r => r % l = 1).card := by
  subst l
  have hctx : EqCount.Ctx q (some q) [] :=
    ⟨fun Q hQ => (Option.some.inj hQ).symm, by simp⟩
  exact EqCount.weightOf_le_card_filter_eulerIndex_of_steps_of_not_dvd
    hpc hl hl2 h hq hN hqm hctx (root := false) (by simp) (fun e _ => hdiv e.1) hs
    (EqCount.not_dvd_prodOf_of_steps hl c 1 hs)

/-- Each Euler index prime that is `1` modulo the common index prime contributes at
least one to the special exponent when the two distinguished primes coincide.

Restricted result; no published source was checked; novelty not verified. -/
theorem card_filter_eulerIndex_le_special_exponent_of_common_index {l N q a m : ℕ}
    (hl : l.Prime) (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hlq : l = q) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    ((eulerIndex q a m).primeFactors.filter fun r => r % l = 1).card ≤ a := by
  subst l
  have hq2 : q ≠ 2 := by
    have := (special_mod_four h hq (stp_odd_special_factorization h hq hN hqm)).1
    omega
  have hled := factorization_eq_sum_erase h.perfect hq hq2
  rw [stp_special_factorization hq hN hqm] at hled
  have hJm := eulerIndex_dvd_sq h hq hN hqm
  set S := (eulerIndex q a m).primeFactors.filter (fun p => p % q = 1) with hS
  have hsub : S ⊆ N.primeFactors.erase q := by
    intro p hp
    rw [hS, Finset.mem_filter] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.1
    have hpm2 := (Nat.dvd_of_mem_primeFactors hp.1).trans hJm
    have hpq : p ≠ q := by
      rintro rfl
      exact hqm (hq.dvd_of_dvd_pow hpm2)
    have hpN : p ∣ N := hN ▸ hpm2.mul_left _
    exact Finset.mem_erase.mpr ⟨hpq, Nat.mem_primeFactors.mpr ⟨hpp, hpN, h.ne_zero⟩⟩
  calc
    S.card = ∑ p ∈ S, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ S, padicValNat q (σ 1 (p ^ N.factorization p)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp (hsub hp)
      have hpp := Nat.prime_of_mem_primeFactors hpN
      rw [hS, Finset.mem_filter] at hp
      have hd := stp_dvd_sigma_of_mod_one hl.one_lt hpp hp.2 (hdiv p hpN hpq)
      rw [stp_pv hq]
      exact hq.factorization_pos_of_dvd (sigma_pos 1 _ (pow_ne_zero _ hpp.ne_zero)).ne' hd
    _ ≤ ∑ p ∈ N.primeFactors.erase q, padicValNat q (σ 1 (p ^ N.factorization p)) :=
      Finset.sum_le_sum_of_subset hsub
    _ = a := hled.symm

/-- With the special prime as common index, accepted steps have total weight at most
the special exponent.

Restricted result; no published source was checked; novelty not verified. -/
theorem weightOf_le_special_exponent_of_steps_of_special {l N q a m : ℕ}
    {pc : List (ℕ × ℕ × List ℕ)} {c : List (ℕ × ℕ × ℕ)}
    (hpc : Pratt.check pc = true) (hl : l.Prime) (hl2 : l ≠ 2)
    (hs : EqCount.steps l pc (some l) [] false 1 c = true)
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hlq : l = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    EqCount.weightOf c ≤ a :=
  (weightOf_le_card_filter_eulerIndex_of_steps_of_special hpc hl hl2 hs h hq hN hqm hlq hdiv).trans
    (card_filter_eulerIndex_le_special_exponent_of_common_index hl h hq hN hqm hlq hdiv)

end OddPerfect

#print axioms OddPerfect.EqCount.steps_of_run
#print axioms OddPerfect.EqCount.not_dvd_prodOf_of_steps
#print axioms OddPerfect.EqCount.steps_sound
#print axioms OddPerfect.EqCount.weightOf_le_card_filter_eulerIndex_add_one_of_steps
#print axioms OddPerfect.EqCount.weightOf_le_card_filter_eulerIndex_of_steps_of_not_dvd
#print axioms OddPerfect.weightOf_le_card_filter_eulerIndex_of_steps_of_special
#print axioms OddPerfect.card_filter_eulerIndex_le_special_exponent_of_common_index
#print axioms OddPerfect.weightOf_le_special_exponent_of_steps_of_special
