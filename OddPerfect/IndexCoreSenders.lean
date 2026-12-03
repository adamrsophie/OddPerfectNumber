import OddPerfect.IndexCoreSharp
import OddPerfect.Valuation

/-!
# The index core: the senders of the special prime

Setting: N a number, q an odd prime, D the index core of N at q. A prime p ≠ q of N is a
sender when the order d of p modulo q is not 1 and divides e_p + 1. The valuation of σ(D) at
q is the sum over the senders of the valuation of p^d − 1 at q: primes that are 1 modulo q,
and primes whose order does not divide their index, contribute nothing. For an odd perfect
N = 13^a m^2 the senders are the ordinary primes p that are 3 or 9 modulo 13 with 3 dividing
e_p + 1, each with weight v_13(p^2 + p + 1). If m ≤ q^a then 13 a is less than 14 times the
sum over the senders. The inequality q^a < m is not proved for a general special prime, and
nothing is excluded. The row formula is lifting the exponent; no published source was
checked for the column form; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma ics_factorization_prod_apply (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).factorization q = ∑ p ∈ s, (f p).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ r ∈ s, f r ≠ 0 := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul (hf p (Finset.mem_insert_self p s)) (Finset.prod_ne_zero_iff.mpr hs),
      Finsupp.add_apply, ih hs]

/-- One row of the index core: its valuation at `q` is `v_q(p ^ d - 1)` for a sender and
0 otherwise. -/
private lemma ics_row {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    (σ 1 (p ^ (ordCompl[q] (e + 1) - 1))).factorization q =
      if orderOf (p : ZMod q) ≠ 1 ∧ orderOf (p : ZMod q) ∣ e + 1 then
        (p ^ orderOf (p : ZMod q) - 1).factorization q else 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have ht : 0 < ordCompl[q] (e + 1) := Nat.ordCompl_pos q (Nat.succ_ne_zero e)
  have hnt : ¬ q ∣ ordCompl[q] (e + 1) := Nat.not_dvd_ordCompl hq (Nat.succ_ne_zero e)
  have htd : ordCompl[q] (e + 1) ∣ e + 1 := Nat.ordCompl_dvd (e + 1) q
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self (e + 1) q
  generalize ordCompl[q] (e + 1) = t at ht hnt htd hsplit
  generalize (e + 1).factorization q = j at hsplit
  have hs : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have hp0 : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
  have hdq := ZMod.orderOf_dvd_card_sub_one hp0
  obtain ⟨d, hdef⟩ : ∃ d, orderOf (p : ZMod q) = d := ⟨_, rfl⟩
  rw [hdef] at hdq ⊢
  have hq1 : q - 1 ≠ 0 := by have := hq.two_le; omega
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq (Nat.pos_of_ne_zero hq1)
  have hcop : d.Coprime q := (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr
    fun hqd => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hq1) (hqd.trans hdq); omega)
  have hiff : d ∣ e + 1 ↔ d ∣ t := by
    constructor
    · intro hd
      rw [← hsplit] at hd
      exact (hcop.pow_right j).dvd_of_dvd_mul_left hd
    · intro hd
      exact hd.trans htd
  by_cases h1 : d = 1
  · rw [ite_eq_right (fun hc => hc.1 h1)]
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [dvd_sigma_prime_pow_iff hp hq hpq, hdef, ite_eq_left h1, hs]
    exact hnt
  by_cases hde : d ∣ e + 1
  · rw [ite_eq_left ⟨h1, hde⟩, Nat.factorization_def _ hq, Nat.factorization_def _ hq,
      ← Nat.padicValNat_def, ← Nat.padicValNat_def]
    have h1' : 1 < orderOf (p : ZMod q) := by rw [hdef]; omega
    have hdt : orderOf (p : ZMod q) ∣ t - 1 + 1 := by rw [hdef, hs]; exact hiff.mp hde
    rw [padicValNat_sigma_prime_pow_of_orderOf_dvd hp hq hq2 hpq h1' hdt, hdef, hs,
      Nat.padicValNat_def (p := q) (n := t / d), multiplicity_eq_zero_of_not_dvd
        (fun hqd => hnt (hqd.trans (Nat.div_dvd_of_dvd (hiff.mp hde)))), add_zero]
  · rw [ite_eq_right (fun hc => hde hc.2), Nat.factorization_def _ hq, ← Nat.padicValNat_def]
    exact padicValNat_sigma_prime_pow_of_not_orderOf_dvd hp hq
      (by rw [hdef, hs]; exact fun hd => hde (hiff.mpr hd))

/-- The valuation at an odd prime `q` of the divisor sum of the index core is the sum, over
the primes `p ≠ q` of `N` whose order `d` modulo `q` is not 1 and divides the index
`N.factorization p + 1`, of the valuation of `p ^ d - 1` at `q`.
No published source was checked; novelty not verified. -/
theorem factorization_sigma_indexCore_eq_sum_senders {N q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (σ 1 (indexCore N q)).factorization q =
      ∑ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => orderOf (p : ZMod q) ≠ 1 ∧
          orderOf (p : ZMod q) ∣ N.factorization p + 1),
        (p ^ orderOf (p : ZMod q) - 1).factorization q := by
  rw [sigma_indexCore_rows, Finset.sum_filter]
  refine (ics_factorization_prod_apply _
    (fun p => σ 1 (p ^ (ordCompl[q] (N.factorization p + 1) - 1))) q ?_).trans
    (Finset.sum_congr rfl fun p hp => ?_)
  · intro p hp
    exact (sigma_pos 1 _ (pow_ne_zero _
      (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).ne_zero)).ne'
  · exact ics_row (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2) hq hq2
      (Finset.mem_erase.mp hp).1

/-- If `m` is at most the special prime power, then `13 a` is less than 14 times the sum over
the senders of the valuation of `p ^ d - 1` at `q`.
No published source was checked; novelty not verified. -/
theorem thirteen_mul_lt_sum_senders_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    13 * a < 14 * ∑ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ =>
        orderOf (p : ZMod q) ≠ 1 ∧ orderOf (p : ZMod q) ∣ N.factorization p + 1),
      (p ^ orderOf (p : ZMod q) - 1).factorization q := by
  have hq4 : q % 4 = 1 := by
    obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
    exact (special_mod_four h hq (hqa ▸ ha)).1
  rw [← factorization_sigma_indexCore_eq_sum_senders hq (by omega)]
  exact thirteen_mul_lt_of_le_special_pow h hq hN hqm hle

private lemma ics_zmod13_cube : ∀ x : ZMod 13, x ^ 3 = 1 → x ≠ 1 → x = 3 ∨ x = 9 := by
  decide

private lemma ics_orderOf_eq_three {p : ℕ} (h : p % 13 = 3 ∨ p % 13 = 9) :
    orderOf (p : ZMod 13) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← ZMod.natCast_mod]
  rcases h with h | h <;> rw [h] <;> exact orderOf_eq_prime (by decide) (by decide)

private lemma ics_mod_of_orderOf_eq_three {p : ℕ} (h : orderOf (p : ZMod 13) = 3) :
    p % 13 = 3 ∨ p % 13 = 9 := by
  have h3 : (p : ZMod 13) ^ 3 = 1 := by rw [← h]; exact pow_orderOf_eq_one _
  have h1 : (p : ZMod 13) ≠ 1 := fun h1 => by rw [h1, orderOf_one] at h; omega
  rcases ics_zmod13_cube _ h3 h1 with hx | hx
  · left
    rw [← ZMod.val_natCast, hx]
    rfl
  · right
    rw [← ZMod.val_natCast, hx]
    rfl

private lemma ics_orderOf_eq_three_of {p e : ℕ} (hp : p.Prime) (hpq : p ≠ 13) (hev : Even e)
    (h1 : orderOf (p : ZMod 13) ≠ 1) (hd : orderOf (p : ZMod 13) ∣ e + 1) :
    orderOf (p : ZMod 13) = 3 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hp0 : (p : ZMod 13) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h).symm
  have h12 := ZMod.orderOf_dvd_card_sub_one hp0
  generalize orderOf (p : ZMod 13) = d at h1 hd h12 ⊢
  obtain ⟨k, rfl⟩ := hev
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos h12 (by norm_num)
  have hd12 : d ≤ 12 := Nat.le_of_dvd (by norm_num) h12
  interval_cases d <;> omega

private lemma ics_cube_sub_one {p : ℕ} (h : p % 13 = 3 ∨ p % 13 = 9) :
    (p ^ 3 - 1).factorization 13 = (p ^ 2 + p + 1).factorization 13 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have he : (k + 1) ^ 3 - 1 = k * ((k + 1) ^ 2 + (k + 1) + 1) := by
    have : (k + 1) ^ 3 = k * ((k + 1) ^ 2 + (k + 1) + 1) + 1 := by ring
    omega
  have hk : k ≠ 0 := by omega
  rw [he, Nat.factorization_mul hk (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by omega), zero_add]

/-- For an odd perfect `N = 13 ^ a * m ^ 2`, the valuation at 13 of the divisor sum of the
index core is the sum, over the primes `p` of `N` that are 3 or 9 modulo 13 with 3 dividing
`N.factorization p + 1`, of the valuation of `p ^ 2 + p + 1` at 13.
No published source was checked; novelty not verified. -/
theorem factorization_sigma_indexCore_thirteen {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hm : ¬ 13 ∣ m) :
    (σ 1 (indexCore N 13)).factorization 13 =
      ∑ p ∈ (N.primeFactors.erase 13).filter (fun p => (p % 13 = 3 ∨ p % 13 = 9) ∧
          3 ∣ N.factorization p + 1),
        (p ^ 2 + p + 1).factorization 13 := by
  have h13 : Nat.Prime 13 := by norm_num
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h h13 hN hm
  rw [factorization_sigma_indexCore_eq_sum_senders h13 (by norm_num)]
  have key : ∀ p ∈ N.primeFactors.erase 13, (orderOf (p : ZMod 13) ≠ 1 ∧
      orderOf (p : ZMod 13) ∣ N.factorization p + 1) ↔
      ((p % 13 = 3 ∨ p % 13 = 9) ∧ 3 ∣ N.factorization p + 1) := by
    intro p hp
    have hpq := (Finset.mem_erase.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hev : Even (N.factorization p) := by
      rw [hfac p hpq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact even_two_mul _
    constructor
    · rintro ⟨h1, hd⟩
      have h3 := ics_orderOf_eq_three_of hpp hpq hev h1 hd
      exact ⟨ics_mod_of_orderOf_eq_three h3, h3 ▸ hd⟩
    · rintro ⟨hr, hd⟩
      rw [ics_orderOf_eq_three hr]
      exact ⟨by norm_num, hd⟩
  refine Finset.sum_congr (Finset.filter_congr key) fun p hp => ?_
  rw [ics_orderOf_eq_three (Finset.mem_filter.mp hp).2.1]
  exact ics_cube_sub_one (Finset.mem_filter.mp hp).2.1

/-- For an odd perfect `N = 13 ^ a * m ^ 2` with `m ≤ 13 ^ a`, `13 a` is less than 14 times
the sum over the senders of the valuation of `p ^ 2 + p + 1` at 13.
No published source was checked; novelty not verified. -/
theorem thirteen_mul_lt_sum_senders_thirteen {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hm : ¬ 13 ∣ m) (hle : m ≤ 13 ^ a) :
    13 * a < 14 * ∑ p ∈ (N.primeFactors.erase 13).filter (fun p =>
        (p % 13 = 3 ∨ p % 13 = 9) ∧ 3 ∣ N.factorization p + 1),
      (p ^ 2 + p + 1).factorization 13 := by
  rw [← factorization_sigma_indexCore_thirteen h hN hm]
  exact thirteen_mul_lt_of_le_special_pow h (by norm_num) hN hm hle

end OddPerfect

#print axioms OddPerfect.factorization_sigma_indexCore_eq_sum_senders
#print axioms OddPerfect.thirteen_mul_lt_sum_senders_of_le_special_pow
#print axioms OddPerfect.factorization_sigma_indexCore_thirteen
#print axioms OddPerfect.thirteen_mul_lt_sum_senders_thirteen
