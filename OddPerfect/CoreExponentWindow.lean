import OddPerfect.CoreValuation
import OddPerfect.IndexCoreSharp
import OddPerfect.SpecialShortRow
import OddPerfect.SpecialBelowAll

/-!
# Index core: the window and the progression of the special exponent

Setting: N = q^a m^2 odd perfect with special prime q, D the index core, C = σ(D) and
c = v_q(C). Always c ≤ a. On the branch m ≤ q^a this file collects what the landed bounds say
about the pair (a, c): a ≥ 5, c ≥ 5 and (a − c) max(q − 3, 13) < c, so a lies in the window
c ≤ a ≤ c + (c − 1) / max(q − 3, 13); the short row of full order of that branch is a
component of D itself. Without any branch hypothesis, every odd prime r dividing q + 1 forces
a power of r into (a + 1) / 2: with A = v_r(D) + 1 and B = v_r(q + 1) + v_r(C) + 1 the root
equation reads v_r((a + 1) / 2) = A q^j − B for some j, and `rootExponent q D r` is the least
value this allows. The product `rootModulus q D` of these prime powers divides (a + 1) / 2,
hence a ≡ 2 P − 1 modulo 4 P for P = `rootModulus q D`. Example: for q = 13, if 7 divides
neither D nor C then A = 1, B = 2, the exponent is 13 − 2 = 11 and 7^11 divides (a + 1) / 2.
These are necessary conditions on a hypothetical odd perfect number, stated through D, q and
C only; nothing is excluded. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- The least exponent of an odd prime `r` dividing `q + 1` in `(a + 1) / 2` that the root
equation allows for a core `D`: with `A = v_r(D) + 1` and `B = v_r(q + 1) + v_r(σ(D)) + 1`, the
value `A q^j − B` at the least `j` with `B ≤ A q^j`. -/
def rootExponent (q D r : ℕ) : ℕ :=
  (D.factorization r + 1) *
      q ^ Nat.clog q
        (((q + 1).factorization r + (σ 1 D).factorization r + D.factorization r + 1) /
          (D.factorization r + 1)) -
    ((q + 1).factorization r + (σ 1 D).factorization r + 1)

/-- The product of `r ^ rootExponent q D r` over the odd primes `r` dividing `q + 1`. -/
def rootModulus (q D : ℕ) : ℕ :=
  ∏ r ∈ (q + 1).primeFactors.erase 2, r ^ rootExponent q D r

private lemma cew_special_mod_four {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 ∧ a % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := mod_four_special h hq (hqa ▸ ha)
  rwa [hqa] at h4

/-- The valuation at the special prime of the core divisor sum is at most the special exponent.
No published source was checked; novelty not verified. -/
theorem factorization_sigma_indexCore_le_special_exponent {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (σ 1 (indexCore N q)).factorization q ≤ a := by
  let s := ∑ p ∈ activePrimes N q, (N.factorization p + 1).factorization q
  have hs : a = (σ 1 (indexCore N q)).factorization q + s :=
    special_exponent_eq_add_sum h hq hN hqm
  omega

/-- If the root of the square part is at most the special prime power, the special exponent
is at least five.
No published source was checked; novelty not verified. -/
theorem five_le_special_exponent_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) : 5 ≤ a := by
  have ha4 := (cew_special_mod_four h hq hN hqm).2
  have ha1 : a ≠ 1 := by
    intro he
    rw [he, pow_one] at hle
    exact (not_le_of_gt (special_lt_root h hq hN hqm)) hle
  omega

/-- If the root of the square part is at most the special prime power, the valuation at the
special prime of the core divisor sum is at least five.
No published source was checked; novelty not verified. -/
theorem five_le_factorization_sigma_indexCore_of_le_special_pow {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hle : m ≤ q ^ a) : 5 ≤ (σ 1 (indexCore N q)).factorization q := by
  have ha := five_le_special_exponent_of_le_special_pow h hq hN hqm hle
  have hratio := thirteen_mul_lt_of_le_special_pow h hq hN hqm hle
  omega

/-- If the root of the square part is at most the special prime power, the difference between
the special exponent and the core divisor sum valuation, multiplied by the greater of
`q - 3` and thirteen, is strictly less than that valuation.
No published source was checked; novelty not verified. -/
theorem special_exponent_sub_mul_max_lt_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    (a - (σ 1 (indexCore N q)).factorization q) * max (q - 3) 13 <
      (σ 1 (indexCore N q)).factorization q := by
  let c := (σ 1 (indexCore N q)).factorization q
  let b := a - c
  change b * max (q - 3) 13 < c
  have hca : c ≤ a := factorization_sigma_indexCore_le_special_exponent h hq hN hqm
  have hab : a = c + b := by
    change a = c + (a - c)
    omega
  have hq13 := thirteen_le_special_of_le_special_pow h hq hN hqm hle
  have hpred : (q - 2) * b < a := pred_pred_mul_sub_lt_of_le_special_pow h hq hN hqm hle
  rw [show q - 2 = (q - 3) + 1 by omega, add_mul, one_mul] at hpred
  have hratio : 13 * a < 14 * c := thirteen_mul_lt_of_le_special_pow h hq hN hqm hle
  rcases le_total (q - 3) 13 with hmax | hmax
  · rw [max_eq_right hmax, mul_comm b 13]
    omega
  · rw [max_eq_left hmax, mul_comm b (q - 3)]
    omega

/-- If the root of the square part is at most the special prime power, the special exponent
is bounded by the core divisor sum valuation plus the quotient of that valuation minus one
by the greater of `q - 3` and thirteen.
No published source was checked; novelty not verified. -/
theorem special_exponent_le_add_div_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    a ≤ (σ 1 (indexCore N q)).factorization q +
      ((σ 1 (indexCore N q)).factorization q - 1) / max (q - 3) 13 := by
  let c := (σ 1 (indexCore N q)).factorization q
  let M := max (q - 3) 13
  change a ≤ c + (c - 1) / M
  have hca : c ≤ a := factorization_sigma_indexCore_le_special_exponent h hq hN hqm
  have hM : 0 < M := lt_of_lt_of_le (by decide : 0 < 13) (le_max_right (q - 3) 13)
  have hlt : (a - c) * M < c := special_exponent_sub_mul_max_lt_of_le_special_pow h hq hN hqm hle
  have hdiv : a - c ≤ (c - 1) / M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  omega

/-- If the root of the square part is at most the special prime power, the core contains an
ordinary prime power with its original exponent, whose index is the order of the prime modulo
`q` and whose size is below `q` raised to twice the valuation at `q` of its divisor sum.
No published source was checked; novelty not verified. -/
theorem exists_indexCore_row_index_eq_orderOf_of_le_special_pow {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hle : m ≤ q ^ a) :
    ∃ p ∈ (indexCore N q).primeFactors, p ≠ q ∧
      (indexCore N q).factorization p = N.factorization p ∧
      orderOf (p : ZMod q) = (indexCore N q).factorization p + 1 ∧
      p ^ (indexCore N q).factorization p <
        q ^ (2 * (σ 1 (p ^ (indexCore N q).factorization p)).factorization q) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨p, hpN, hpq, hd, hshort⟩ :=
    exists_row_index_eq_orderOf_of_le_special_pow h hq hN hqm hle
  have hpp := Nat.prime_of_mem_primeFactors hpN
  have hp0 : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hqp => hpq ((Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp).symm
  have hdq : N.factorization p + 1 ∣ q - 1 := hd ▸ ZMod.orderOf_dvd_card_sub_one hp0
  have hq1 := hq.one_lt
  have hidx : N.factorization p + 1 < q :=
    (Nat.le_of_dvd (by omega) hdq).trans_lt (by omega)
  have hnd : ¬ q ∣ N.factorization p + 1 := Nat.not_dvd_of_pos_of_lt (by omega) hidx
  have hcore := factorization_indexCore_add_one (N := N) hpq
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero, Nat.div_one] at hcore
  have hv : (indexCore N q).factorization p = N.factorization p := by omega
  have hpD : p ∈ (indexCore N q).primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hv]
    rw [← Nat.support_factorization] at hpN
    exact Finsupp.mem_support_iff.mp hpN
  refine ⟨p, hpD, hpq, hv, ?_, ?_⟩
  · rwa [hv]
  · rwa [hv]

/-- For each odd prime dividing `q + 1`, its power specified by the root exponent divides
half the successor of the special exponent.
No published source was checked; novelty not verified. -/
theorem pow_rootExponent_dvd_half_succ {N q a m r : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ q + 1) :
    r ^ rootExponent q (indexCore N q) r ∣ (a + 1) / 2 := by
  have ha4 := (cew_special_mod_four h hq hN hqm).2
  have hL : (a + 1) / 2 ≠ 0 := by omega
  apply (Nat.Prime.pow_dvd_iff_le_factorization hr hL).mpr
  unfold rootExponent
  let x := (q + 1).factorization r
  let y := (σ 1 (indexCore N q)).factorization r
  let d := (indexCore N q).factorization r
  let j := (N.factorization r + 1).factorization q
  let v := ((a + 1) / 2).factorization r
  let k := (x + y + d + 1) / (d + 1)
  change (d + 1) * q ^ Nat.clog q k - (x + y + 1) ≤ v
  have he := factorization_succ_add_half_add_sigma_indexCore h hq hN hqm hr hr2 hrd
  change x + v + y + 1 = (d + 1) * q ^ j at he
  have hk : k ≤ q ^ j := by
    apply Nat.le_of_lt_succ
    change (x + y + d + 1) / (d + 1) < q ^ j + 1
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mpr
    rw [add_mul, one_mul, mul_comm (q ^ j) (d + 1)]
    omega
  have hj : Nat.clog q k ≤ j := Nat.clog_le_of_le_pow hk
  have hmul := Nat.mul_le_mul_left (d + 1) (Nat.pow_le_pow_right hq.pos hj)
  omega

private lemma cew_prod_prime_pow_dvd (s : Finset ℕ) (u : ℕ → ℕ) (n : ℕ)
    (hprime : ∀ r ∈ s, r.Prime) (hdvd : ∀ r ∈ s, r ^ u r ∣ n) :
    (∏ r ∈ s, r ^ u r) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hrs ih =>
    have hr := hprime r (Finset.mem_insert_self r s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
    have hpowers : ∀ p ∈ s, Nat.Coprime (r ^ u r) (p ^ u p) := by
      intro p hp
      have hne : r ≠ p := fun he => hrs (he.symm ▸ hp)
      exact (((Nat.coprime_primes hr (hs p hp)).mpr hne).pow_left (u r)).pow_right (u p)
    have hcop : Nat.Coprime (r ^ u r) (∏ p ∈ s, p ^ u p) := by
      apply Nat.Coprime.prod_right
      exact hpowers
    rw [Finset.prod_insert hrs]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd r (Finset.mem_insert_self r s))
      (ih hs fun p hp => hdvd p (Finset.mem_insert_of_mem hp))

/-- The product of the prime powers specified by the root modulus divides half the successor
of the special exponent.
No published source was checked; novelty not verified. -/
theorem rootModulus_dvd_half_succ {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    rootModulus q (indexCore N q) ∣ (a + 1) / 2 := by
  simp only [rootModulus]
  apply cew_prod_prime_pow_dvd
  · intro r hr
    exact Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
  · intro r hr
    obtain ⟨hr2, hrmem⟩ := Finset.mem_erase.mp hr
    exact pow_rootExponent_dvd_half_succ h hq hN hqm (Nat.prime_of_mem_primeFactors hrmem)
      hr2 (Nat.dvd_of_mem_primeFactors hrmem)

/-- The special exponent modulo four times the root modulus is twice the root modulus minus one.
No published source was checked; novelty not verified. -/
theorem special_exponent_mod_four_mul_rootModulus {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    a % (4 * rootModulus q (indexCore N q)) = 2 * rootModulus q (indexCore N q) - 1 := by
  let P := rootModulus q (indexCore N q)
  let L := (a + 1) / 2
  change a % (4 * P) = 2 * P - 1
  have ha4 := (cew_special_mod_four h hq hN hqm).2
  have hL : Odd L := Nat.odd_iff.mpr (show ((a + 1) / 2) % 2 = 1 by omega)
  have hd : P ∣ L := rootModulus_dvd_half_succ h hq hN hqm
  have hP : 0 < P := (hL.of_dvd_nat hd).pos
  obtain ⟨s, hs⟩ := hd
  have hprod : Odd (P * s) := hs ▸ hL
  obtain ⟨w, hw⟩ := (Nat.odd_mul.mp hprod).2
  have hdouble : a + 1 = 2 * L := by
    change a + 1 = 2 * ((a + 1) / 2)
    omega
  have hexpand : 2 * (P * s) = 4 * P * w + 2 * P := by
    rw [hw]
    ring
  rw [hs, hexpand] at hdouble
  have ha : a = (2 * P - 1) + (4 * P) * w := by omega
  have hrem : 2 * P - 1 < 4 * P := by omega
  rw [ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]

/-- If the root of the square part is at most the special prime power, twice the root modulus
is at most one more than the upper bound on the special exponent from the core valuation.
No published source was checked; novelty not verified. -/
theorem two_mul_rootModulus_le_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    2 * rootModulus q (indexCore N q) ≤ (σ 1 (indexCore N q)).factorization q +
      ((σ 1 (indexCore N q)).factorization q - 1) / max (q - 3) 13 + 1 := by
  have ha4 := (cew_special_mod_four h hq hN hqm).2
  have hL : 0 < (a + 1) / 2 := by omega
  have hP := Nat.le_of_dvd hL (rootModulus_dvd_half_succ h hq hN hqm)
  have ha := special_exponent_le_add_div_of_le_special_pow h hq hN hqm hle
  omega

end OddPerfect

#print axioms OddPerfect.factorization_sigma_indexCore_le_special_exponent
#print axioms OddPerfect.five_le_special_exponent_of_le_special_pow
#print axioms OddPerfect.five_le_factorization_sigma_indexCore_of_le_special_pow
#print axioms OddPerfect.special_exponent_sub_mul_max_lt_of_le_special_pow
#print axioms OddPerfect.special_exponent_le_add_div_of_le_special_pow
#print axioms OddPerfect.exists_indexCore_row_index_eq_orderOf_of_le_special_pow
#print axioms OddPerfect.pow_rootExponent_dvd_half_succ
#print axioms OddPerfect.rootModulus_dvd_half_succ
#print axioms OddPerfect.special_exponent_mod_four_mul_rootModulus
#print axioms OddPerfect.two_mul_rootModulus_le_of_le_special_pow
