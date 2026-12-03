import OddPerfect.IndexCore
import OddPerfect.Valuation

/-!
# Short rows: where q^a < m can fail

A row σ(p^e) of an odd perfect number N = q^a m^2 with q^(2v) > p^e, v the valuation of q in
the row, has e + 1 equal to the order of p modulo q. Hence if m ≤ q^a there is an ordinary
prime p whose index e + 1 is the order of p modulo q; then 4 (e + 1) divides q minus 1. The
inequality q^a < m is not proved for a general special prime. Statements about a
hypothetical odd perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma ssr_dvd_sub_one_iff {q x : ℕ} (hx : 1 ≤ x) :
    q ∣ x - 1 ↔ (x : ZMod q) = 1 := by
  rw [← Nat.modEq_iff_dvd' hx, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]

private lemma ssr_sq_lt_four_pow (e : ℕ) (he : 2 ≤ e) : (e + 1) ^ 2 < 4 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [pow_succ 4 k]; nlinarith

private lemma ssr_sq_le_nine_pow (s : ℕ) : (s + 3) ^ 2 ≤ 9 ^ (s + 1) := by
  induction s with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ 9 (k + 1)]
    have h9 : (k + 1 + 3) ^ 2 ≤ 9 * (k + 3) ^ 2 :=
      calc (k + 1 + 3) ^ 2 ≤ (3 * (k + 3)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 9 * (k + 3) ^ 2 := by ring
    linarith

private lemma ssr_exp {d t e : ℕ} (hd : 3 ≤ d) (ht : 3 ≤ t) (h : e + 1 = d * t) :
    2 * d + 2 * (t - 2) ≤ e := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 3 := ⟨t - 3, by omega⟩
  have h2 : t' + 3 - 2 = t' + 1 := by omega
  rw [h2]
  nlinarith [Nat.zero_le (d' * t')]

/-- If the order of `p` modulo `q` is not `e + 1`, then the row `σ(p^e)` is long: `q`
raised to twice its valuation in the row is below `p^e`.
No published source was checked; novelty not verified. -/
theorem pow_two_mul_factorization_sigma_prime_pow_lt {p q e : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (he : Even e) (he0 : 0 < e)
    (hne : orderOf (p : ZMod q) ≠ e + 1) :
    q ^ (2 * (σ 1 (p ^ e)).factorization q) < p ^ e := by
  have : Fact q.Prime := ⟨hq⟩
  rw [Nat.factorization_def _ hq, ← Nat.padicValNat_def]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have he2 : 2 ≤ e := by obtain ⟨k, hk⟩ := he; omega
  by_cases hdp : q ∣ p - 1
  · rw [padicValNat_sigma_prime_pow_of_dvd_pred hp hq hq2 hdp]
    have hp4 : 4 ≤ p := by have := Nat.le_of_dvd (by omega) hdp; omega
    have hle : q ^ padicValNat q (e + 1) ≤ e + 1 :=
      Nat.le_of_dvd (by omega) (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _)
    calc q ^ (2 * padicValNat q (e + 1)) = (q ^ padicValNat q (e + 1)) ^ 2 := by ring
      _ ≤ (e + 1) ^ 2 := Nat.pow_le_pow_left hle 2
      _ < 4 ^ e := ssr_sq_lt_four_pow e he2
      _ ≤ p ^ e := Nat.pow_le_pow_left hp4 e
  set d := orderOf (p : ZMod q) with hdd
  by_cases hdv : d ∣ e + 1
  swap
  · rw [padicValNat_sigma_prime_pow_of_not_orderOf_dvd hp hq hdv, mul_zero, pow_zero]
    exact Nat.one_lt_pow (by omega) hp.one_lt
  have hd1 : d ≠ 1 := by
    intro h1
    apply hdp
    rw [ssr_dvd_sub_one_iff hp.one_lt.le]
    exact orderOf_eq_one_iff.mp h1
  have hd0 : d ≠ 0 := by rintro h0; rw [h0] at hdv; simp at hdv
  rw [padicValNat_sigma_prime_pow_of_orderOf_dvd hp hq hq2 hpq (by omega) hdv]
  obtain ⟨t, ht⟩ := hdv
  rw [ht, Nat.mul_div_cancel_left _ (by omega)]
  have hodd : Odd (d * t) := by rw [← ht]; exact he.add_one
  have hdo := (Nat.odd_mul.mp hodd).1
  have hto := (Nat.odd_mul.mp hodd).2
  have ht1 : t ≠ 1 := by rintro rfl; exact hne (by rw [ht, mul_one])
  have ht3 : 3 ≤ t := by obtain ⟨k, hk⟩ := hto; omega
  have hd3 : 3 ≤ d := by obtain ⟨k, hk⟩ := hdo; omega
  set w := padicValNat q (p ^ d - 1)
  set u := padicValNat q t
  have hpd : 1 < p ^ d := Nat.one_lt_pow hd0 hp.one_lt
  have hX : q ^ w * (p - 1) ∣ p ^ d - 1 := by
    have hcop : Nat.Coprime (q ^ w) (p - 1) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hdp)
    refine hcop.mul_dvd_of_dvd_of_dvd
      (show q ^ padicValNat q (p ^ d - 1) ∣ p ^ d - 1 by
        rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _) ?_
    simpa using Nat.sub_dvd_pow_sub_pow p 1 d
  have hA : q ^ w * (p - 1) < p ^ d := by
    have := Nat.le_of_dvd (by omega) hX; omega
  have hY : q ^ u ≤ t := Nat.le_of_dvd (by omega) (show q ^ padicValNat q t ∣ t by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _)
  have hexp : 2 * d + 2 * (t - 2) ≤ e := ssr_exp hd3 ht3 ht
  have hT : t ^ 2 ≤ p ^ (2 * (t - 2)) := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
    calc (s + 3) ^ 2 ≤ 9 ^ (s + 1) := ssr_sq_le_nine_pow s
      _ = 3 ^ (2 * (s + 3 - 2)) := by rw [pow_mul]; norm_num
      _ ≤ p ^ (2 * (s + 3 - 2)) := Nat.pow_le_pow_left hp3 _
  calc q ^ (2 * (w + u)) = (q ^ w * q ^ u) ^ 2 := by ring
    _ ≤ (q ^ w * q ^ u * (p - 1)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2
    _ = (q ^ w * (p - 1) * q ^ u) ^ 2 := by ring
    _ ≤ (q ^ w * (p - 1) * t) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hY) 2
    _ < (p ^ d * t) ^ 2 :=
        Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_right hA (by omega)) (by norm_num)
    _ = p ^ (2 * d) * t ^ 2 := by ring
    _ ≤ p ^ (2 * d) * p ^ (2 * (t - 2)) := Nat.mul_le_mul_left _ hT
    _ = p ^ (2 * d + 2 * (t - 2)) := by rw [pow_add]
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos hexp

private lemma ssr_ordinary {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p ∈ N.primeFactors) (hpq : p ≠ q) :
    p.Prime ∧ p ≠ 2 ∧ Even (N.factorization p) ∧ 0 < N.factorization p := by
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hpp := Nat.prime_of_mem_primeFactors hp
  refine ⟨hpp, fun h2 => h.not_two_dvd (h2 ▸ Nat.dvd_of_mem_primeFactors hp), ?_, ?_⟩
  · rw [hfac p hpq, Nat.factorization_pow]
    exact ⟨m.factorization p, by simp [two_mul]⟩
  · rw [← Nat.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

private lemma ssr_special_ne_two {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q ≠ 2 := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  rintro rfl
  apply h.not_two_dvd
  rw [hN]
  exact Dvd.dvd.mul_right (dvd_pow_self 2 (by obtain ⟨k, hk⟩ := ha; omega)) _

/-- If `m ≤ q^a` for an odd perfect number `N = q^a m^2`, then some ordinary prime `p`
has index `v_p(N) + 1` equal to the order of `p` modulo `q`, and its row is short:
`p^(v_p(N))` is below `q` raised to twice the valuation of `q` in `σ(p^(v_p(N)))`.
No published source was checked; novelty not verified. -/
theorem exists_row_index_eq_orderOf_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    ∃ p ∈ N.primeFactors, p ≠ q ∧ orderOf (p : ZMod q) = N.factorization p + 1 ∧
      p ^ N.factorization p < q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q) := by
  by_contra H
  push Not at H
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq2 := ssr_special_ne_two h hq hN hqm
  have hrow : ∀ p ∈ N.primeFactors.erase q,
      q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q) ≤ p ^ N.factorization p := by
    intro p hp
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
    by_cases hd : orderOf (p : ZMod q) = N.factorization p + 1
    · exact H p hpN hpq hd
    · obtain ⟨hpp, hp2, hev, hpos⟩ := ssr_ordinary h hq hN hqm hpN hpq
      exact (pow_two_mul_factorization_sigma_prime_pow_lt hpp hq hp2 hq2 hpq hev hpos hd).le
  have hsum : ∑ p ∈ N.primeFactors.erase q, (σ 1 (p ^ N.factorization p)).factorization q =
      a := by
    rw [← hqa, factorization_eq_sum_erase h.2 hq hq2]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Nat.factorization_def _ hq, ← Nat.padicValNat_def]
  have hprod := Finset.prod_le_prod hrow
  rw [← sq_eq_ordinary_prod h hq hN hqm, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum,
    pow_mul', Nat.pow_le_pow_iff_left two_ne_zero] at hprod
  have hm : m = q ^ a := le_antisymm hle hprod
  exact hqm (hm ▸ dvd_pow_self q (by obtain ⟨k, hk⟩ := ha; omega))

/-- If `m ≤ q^a` for an odd perfect number `N = q^a m^2`, then some ordinary prime `p`
has `4 (v_p(N) + 1)` dividing `q - 1`.
No published source was checked; novelty not verified. -/
theorem exists_row_four_mul_index_dvd_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    ∃ p ∈ N.primeFactors, p ≠ q ∧ 4 * (N.factorization p + 1) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨p, hpN, hpq, hd, -⟩ := exists_row_index_eq_orderOf_of_le_special_pow h hq hN hqm hle
  obtain ⟨hpp, -, hev, -⟩ := ssr_ordinary h hq hN hqm hpN hpq
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hp0 : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hqp => hpq ((Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp).symm
  have hdq : N.factorization p + 1 ∣ q - 1 := hd ▸ ZMod.orderOf_dvd_card_sub_one hp0
  have hcop : Nat.Coprime (2 ^ 2) (N.factorization p + 1) :=
    (Nat.coprime_two_left.mpr hev.add_one).pow_left 2
  refine ⟨p, hpN, hpq, hcop.mul_dvd_of_dvd_of_dvd ?_ hdq⟩
  exact Nat.dvd_of_mod_eq_zero (by omega)

end OddPerfect

#print axioms OddPerfect.pow_two_mul_factorization_sigma_prime_pow_lt
#print axioms OddPerfect.exists_row_index_eq_orderOf_of_le_special_pow
#print axioms OddPerfect.exists_row_four_mul_index_dvd_of_le_special_pow
