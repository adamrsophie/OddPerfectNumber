import OddPerfect.SpecialShortRow
import OddPerfect.SpecialRankThreeAux

/-!
# Short rows: a totient condition on the index

A short row σ(p^e) for the prime q (q^(2w) > p^e, w the valuation of q in the row) whose index
d = e + 1 is the order of p modulo q has d - 1 ≤ 2 φ(d): the whole power of q sits in the
value at p of the d-th cyclotomic polynomial, which is at most 2 p^φ(d). The indices 105,
165, 195 fail the condition; every odd prime index passes. Hence if m ≤ q^a for an odd
perfect number N = q^a m^2, some ordinary prime p has a short row whose index d is the order
of p modulo q, with 4d dividing q minus 1 and d - 1 ≤ 2 φ(d). The inequality q^a < m is not
proved for a general special prime. Statements about a hypothetical odd perfect number;
nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

open Polynomial

private theorem srt_pow_dvd_cyclotomic_of_order {p q e k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (he0 : 0 < e) (hord : orderOf (p : ZMod q) = e + 1)
    (hk : q ^ k ∣ σ 1 (p ^ e)) :
    (q : ℤ) ^ k ∣ (cyclotomic (e + 1) ℤ).eval (p : ℤ) := by
  have : Fact q.Prime := ⟨hq⟩
  have hp0 : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hqp => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
  have hdq : e + 1 ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hp0
  have hqd : ¬ q ∣ e + 1 := by
    intro hd
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hle := Nat.le_of_dvd (show 0 < q - 1 by omega) (hd.trans hdq)
    omega
  have hmem : e + 1 ∈ (e + 1).divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.succ_ne_zero e⟩⟩
  have hz : (q : ℤ) ^ k ∣ ((σ 1 (p ^ e) : ℕ) : ℤ) := by exact_mod_cast hk
  rw [sigma_prime_pow_eq_prod_cyclotomic hp e,
    ← Finset.mul_prod_erase _ (fun t => (cyclotomic t ℤ).eval (p : ℤ)) hmem] at hz
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hcop : ¬ (q : ℤ) ∣
      ∏ t ∈ ((e + 1).divisors.erase 1).erase (e + 1), (cyclotomic t ℤ).eval (p : ℤ) := by
    rw [hqz.dvd_finsetProd_iff]
    rintro ⟨t, ht, hdiv⟩
    obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
    have htd := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp ht).2
    have htord := (orderOf_eq_of_dvd_cyclotomic_eval hq hdiv fun h => hqd (h.trans htd)).1
    exact hne (htord.symm.trans hord)
  exact (((hqz.coprime_iff_not_dvd).mpr hcop).pow_left).dvd_of_dvd_mul_right hz

/-- For distinct odd primes `p` and `q`, suppose the row of `p^e` is short for `q`, the
exponent `e` is positive and even, and the index is the order of `p` modulo `q`. Then
`e` is at most twice the totient of the index.
No published source was checked; novelty not verified. -/
theorem le_two_mul_totient_of_short_row {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (he : Even e) (he0 : 0 < e)
    (hord : orderOf (p : ZMod q) = e + 1)
    (hshort : p ^ e < q ^ (2 * (σ 1 (p ^ e)).factorization q)) :
    e ≤ 2 * (e + 1).totient := by
  have : Fact q.Prime := ⟨hq⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set w := (σ 1 (p ^ e)).factorization q
  have hw : q ^ w ∣ σ 1 (p ^ e) := by
    change q ^ (σ 1 (p ^ e)).factorization q ∣ σ 1 (p ^ e)
    rw [Nat.factorization_def _ hq, ← Nat.padicValNat_def]
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd _ _
  have hdiv := srt_pow_dvd_cyclotomic_of_order hp hq hq2 hpq he0 hord hw
  have hpos : 0 < (cyclotomic (e + 1) ℤ).eval (p : ℤ) :=
    cyclotomic_pos' (e + 1) (by exact_mod_cast hp.one_lt)
  have hleInt := Int.le_of_dvd hpos hdiv
  have hleReal : (q : ℝ) ^ w ≤
      (((cyclotomic (e + 1) ℤ).eval (p : ℤ) : ℤ) : ℝ) := by exact_mod_cast hleInt
  have hmap : (cyclotomic (e + 1) ℝ).eval (p : ℝ) =
      (((cyclotomic (e + 1) ℤ).eval (p : ℤ) : ℤ) : ℝ) := by
    have := cyclotomic.eval_apply (p : ℤ) (e + 1) (Int.castRingHom ℝ)
    simpa using this
  rw [← hmap] at hleReal
  have hp3Real : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpSub : 0 < (p : ℝ) - 2 := by linarith
  have hcoef : (p : ℝ) - 1 ≤ 2 * ((p : ℝ) - 2) := by linarith
  have hscaled :
      ((p : ℝ) - 2) * (q : ℝ) ^ w ≤ ((p : ℝ) - 2) * (2 * (p : ℝ) ^ (e + 1).totient) := by
    calc
      ((p : ℝ) - 2) * (q : ℝ) ^ w ≤
          ((p : ℝ) - 2) * (cyclotomic (e + 1) ℝ).eval (p : ℝ) :=
        mul_le_mul_of_nonneg_left hleReal hpSub.le
      _ ≤ ((p : ℝ) - 1) * (p : ℝ) ^ (e + 1).totient :=
        sub_two_mul_cyclotomic_eval_le (Nat.succ_pos e) (sub_pos.mp hpSub)
      _ ≤ (2 * ((p : ℝ) - 2)) * (p : ℝ) ^ (e + 1).totient :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = ((p : ℝ) - 2) * (2 * (p : ℝ) ^ (e + 1).totient) := by ring
  have hsizeReal : (q : ℝ) ^ w ≤ 2 * (p : ℝ) ^ (e + 1).totient :=
    le_of_not_gt fun hlt => (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left hlt hpSub)
  have hsize : q ^ w ≤ 2 * p ^ (e + 1).totient := by exact_mod_cast hsizeReal
  by_contra! hnot
  have hgap : 2 * (e + 1).totient + 2 ≤ e := by
    obtain ⟨j, hj⟩ := he
    omega
  have hpSq : 4 < p ^ 2 :=
    calc 4 < (3 : ℕ) ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
  have hlarge : q ^ (2 * w) < p ^ e := by
    calc
      q ^ (2 * w) = (q ^ w) ^ 2 := by rw [pow_mul']
      _ ≤ (2 * p ^ (e + 1).totient) ^ 2 := Nat.pow_le_pow_left hsize 2
      _ = 4 * p ^ (2 * (e + 1).totient) := by rw [pow_mul']; ring
      _ < p ^ (2 * (e + 1).totient + 2) := by
        rw [pow_add, mul_comm (p ^ (2 * (e + 1).totient)) (p ^ 2)]
        exact Nat.mul_lt_mul_of_pos_right hpSq (pow_pos hp.pos _)
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos hgap
  exact (not_lt_of_ge hlarge.le) hshort

private theorem srt_ordinary {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p ∈ N.primeFactors) (hpq : p ≠ q) :
    p.Prime ∧ p ≠ 2 ∧ Even (N.factorization p) ∧ 0 < N.factorization p := by
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hpp := Nat.prime_of_mem_primeFactors hp
  refine ⟨hpp, fun h2 => h.not_two_dvd (h2 ▸ Nat.dvd_of_mem_primeFactors hp), ?_, ?_⟩
  · rw [hfac p hpq, Nat.factorization_pow]
    exact ⟨m.factorization p, by simp [two_mul]⟩
  · rw [← Nat.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

private theorem srt_special_ne_two {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q ≠ 2 := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  rintro rfl
  apply h.not_two_dvd
  rw [hN]
  exact Dvd.dvd.mul_right (dvd_pow_self 2 (by obtain ⟨j, hj⟩ := ha; omega)) _

/-- If an odd perfect number is `q^a m^2` for a prime `q` not dividing `m), and
`m ≤ q^a`, some ordinary prime has a short row whose index is its order modulo `q`.
Four times the index divides `q - 1`, and the exponent is at most twice the index's totient.
No published source was checked; novelty not verified. -/
theorem exists_short_row_le_two_mul_totient_of_le_special_pow {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hle : m ≤ q ^ a) :
    ∃ p ∈ N.primeFactors, p ≠ q ∧ orderOf (p : ZMod q) = N.factorization p + 1 ∧
      p ^ N.factorization p < q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q) ∧
      4 * (N.factorization p + 1) ∣ q - 1 ∧
      N.factorization p ≤ 2 * (N.factorization p + 1).totient := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨p, hpN, hpq, hd, hshort⟩ :=
    exists_row_index_eq_orderOf_of_le_special_pow h hq hN hqm hle
  obtain ⟨hpp, hp2, hev, hpos⟩ := srt_ordinary h hq hN hqm hpN hpq
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hp0 : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hqp => hpq ((Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp).symm
  have hdq : N.factorization p + 1 ∣ q - 1 := hd ▸ ZMod.orderOf_dvd_card_sub_one hp0
  have hcop : Nat.Coprime (2 ^ 2) (N.factorization p + 1) :=
    (Nat.coprime_two_left.mpr hev.add_one).pow_left 2
  refine ⟨p, hpN, hpq, hd, hshort, hcop.mul_dvd_of_dvd_of_dvd ?_ hdq, ?_⟩
  · exact Nat.dvd_of_mod_eq_zero (by omega)
  · exact le_two_mul_totient_of_short_row hpp hq hp2 (srt_special_ne_two h hq hN hqm)
      hpq hev hpos hd hshort

end OddPerfect

#print axioms OddPerfect.le_two_mul_totient_of_short_row
#print axioms OddPerfect.exists_short_row_le_two_mul_totient_of_le_special_pow
