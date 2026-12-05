import OddPerfect.SpecialShortRow

/-!
# Rows whose index is not the order cost a factor nine

For distinct odd primes p and q with q at least 5 and an even e > 0, let w be the valuation of
q in σ(p^e). If e + 1 is not the order of p modulo q, then 9 q^(2w) ≤ p^e. Equality holds at
p = 3, q = 5, e = 2; at q = 3 the statement fails (p = 7, e = 2). For an odd perfect number
N = q^a m^2 with m ≤ q^a, the rows whose index is the order of p modulo q must make up for a
factor 9 for every other ordinary prime. The inequality q^a < m is not proved for a general
special prime. Statements about a hypothetical odd perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma rcn_dvd_sub_one_iff {q x : ℕ} (hx : 1 ≤ x) :
    q ∣ x - 1 ↔ (x : ZMod q) = 1 := by
  rw [← Nat.modEq_iff_dvd' hx, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]

private lemma rcn_nine_mul_sq_lt_eleven_pow (e : ℕ) (he : 2 ≤ e) :
    9 * (e + 1) ^ 2 < 11 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ 11 k]
    have hs : (k + 1 + 1) ^ 2 ≤ 11 * (k + 1) ^ 2 :=
      calc (k + 1 + 1) ^ 2 ≤ (3 * (k + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 9 * (k + 1) ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    calc 9 * (k + 1 + 1) ^ 2 ≤ 9 * (11 * (k + 1) ^ 2) := Nat.mul_le_mul_left 9 hs
      _ = (9 * (k + 1) ^ 2) * 11 := by ring
      _ < 11 ^ k * 11 := Nat.mul_lt_mul_of_pos_right ih (by decide)

private lemma rcn_sq_le_nine_pow (s : ℕ) : (s + 3) ^ 2 ≤ 9 ^ (s + 1) := by
  induction s with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ 9 (k + 1)]
    have h9 : (k + 1 + 3) ^ 2 ≤ 9 * (k + 3) ^ 2 :=
      calc (k + 1 + 3) ^ 2 ≤ (3 * (k + 3)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 9 * (k + 3) ^ 2 := by ring
    linarith

private lemma rcn_exp {d t e : ℕ} (hd : 3 ≤ d) (ht : 3 ≤ t) (h : e + 1 = d * t) :
    2 * d + 2 * (t - 2) + (d - 3) + (t - 3) ≤ e := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 3 := ⟨t - 3, by omega⟩
  rw [show t' + 3 - 2 = t' + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (d' * t')]

/-- For distinct odd primes with `q` at least five and a positive even exponent `e`,
if the order of `p` modulo `q` differs from `e + 1`, then `p^e` is at least nine times
`q` raised to twice its valuation in the divisor sum of `p^e`.
No published source was checked; novelty not verified. -/
theorem nine_mul_pow_two_mul_factorization_sigma_prime_pow_le {p q e : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hq5 : 5 ≤ q) (hpq : p ≠ q) (he : Even e) (he0 : 0 < e)
    (hne : orderOf (p : ZMod q) ≠ e + 1) :
    9 * q ^ (2 * (σ 1 (p ^ e)).factorization q) ≤ p ^ e := by
  have : Fact q.Prime := ⟨hq⟩
  rw [Nat.factorization_def _ hq, ← Nat.padicValNat_def]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq2 : q ≠ 2 := by omega
  have he2 : 2 ≤ e := by obtain ⟨k, hk⟩ := he; omega
  by_cases hdp : q ∣ p - 1
  · rw [padicValNat_sigma_prime_pow_of_dvd_pred hp hq hq2 hdp]
    have hp11 : 11 ≤ p := by
      obtain ⟨k, hk⟩ := hdp
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hk
        omega
      have hk1 : k ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hk
        have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
        have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
        omega
      have hmul : q * 2 ≤ q * k := Nat.mul_le_mul_left q (by omega)
      omega
    have hle : q ^ padicValNat q (e + 1) ≤ e + 1 :=
      Nat.le_of_dvd (by omega) (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _)
    calc 9 * q ^ (2 * padicValNat q (e + 1)) = 9 * (q ^ padicValNat q (e + 1)) ^ 2 := by
          rw [pow_mul']
      _ ≤ 9 * (e + 1) ^ 2 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hle 2)
      _ ≤ 11 ^ e := (rcn_nine_mul_sq_lt_eleven_pow e he2).le
      _ ≤ p ^ e := Nat.pow_le_pow_left hp11 e
  set d := orderOf (p : ZMod q)
  by_cases hdv : d ∣ e + 1
  swap
  · rw [padicValNat_sigma_prime_pow_of_not_orderOf_dvd hp hq hdv, mul_zero, pow_zero, mul_one]
    calc 9 = 3 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
  have hd1 : d ≠ 1 := by
    intro h1
    apply hdp
    rw [rcn_dvd_sub_one_iff hp.one_lt.le]
    exact orderOf_eq_one_iff.mp h1
  have hd0 : d ≠ 0 := by rintro h0; rw [h0] at hdv; simp at hdv
  rw [padicValNat_sigma_prime_pow_of_orderOf_dvd hp hq hq2 hpq (by omega) hdv]
  obtain ⟨t, ht⟩ := hdv
  rw [ht, Nat.mul_div_cancel_left _ (by omega)]
  have hodd : Odd (d * t) := by rw [← ht]; exact he.add_one
  have hdo := (Nat.odd_mul.mp hodd).1
  have hto := (Nat.odd_mul.mp hodd).2
  have ht1 : t ≠ 1 := by rintro rfl; exact hne (by rw [ht, mul_one])
  have hd3 : 3 ≤ d := by obtain ⟨k, hk⟩ := hdo; omega
  have ht3 : 3 ≤ t := by obtain ⟨k, hk⟩ := hto; omega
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
    have := Nat.le_of_dvd (by omega) hX
    omega
  have hY : q ^ u ≤ t := Nat.le_of_dvd (by omega) (show q ^ padicValNat q t ∣ t by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _)
  have hexp := rcn_exp hd3 ht3 ht
  let b := 2 * d + 2 * (t - 2)
  have hT : t ^ 2 ≤ p ^ (2 * (t - 2)) := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
    calc (s + 3) ^ 2 ≤ 9 ^ (s + 1) := rcn_sq_le_nine_pow s
      _ = 3 ^ (2 * (s + 3 - 2)) := by rw [pow_mul]; norm_num
      _ ≤ p ^ (2 * (s + 3 - 2)) := Nat.pow_le_pow_left hp3 _
  have hbound : (p - 1) ^ 2 * q ^ (2 * (w + u)) < p ^ b := by
    calc (p - 1) ^ 2 * q ^ (2 * (w + u)) = (q ^ w * (p - 1) * q ^ u) ^ 2 := by ring
      _ ≤ (q ^ w * (p - 1) * t) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hY) 2
      _ < (p ^ d * t) ^ 2 :=
        Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_right hA (by omega)) (by decide)
      _ = p ^ (2 * d) * t ^ 2 := by ring
      _ ≤ p ^ (2 * d) * p ^ (2 * (t - 2)) := Nat.mul_le_mul_left _ hT
      _ = p ^ b := (pow_add p (2 * d) (2 * (t - 2))).symm
  by_cases hp4 : 4 ≤ p
  · have h9 : 9 ≤ (p - 1) ^ 2 := Nat.pow_le_pow_left (by omega : 3 ≤ p - 1) 2
    have hbe : b ≤ e := by dsimp only [b]; omega
    calc 9 * q ^ (2 * (w + u)) ≤ (p - 1) ^ 2 * q ^ (2 * (w + u)) :=
          Nat.mul_le_mul_right _ h9
      _ ≤ p ^ b := hbound.le
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos hbe
  have hp' : p = 3 := by omega
  rw [hp']
  by_cases hgap : b + 1 ≤ e
  · have hfour : 4 * q ^ (2 * (w + u)) < 3 ^ b := by
      rw [hp'] at hbound
      exact hbound
    calc 9 * q ^ (2 * (w + u)) ≤ 3 * (4 * q ^ (2 * (w + u))) := by omega
      _ ≤ 3 * 3 ^ b := Nat.mul_le_mul_left 3 hfour.le
      _ = 3 ^ (b + 1) := by rw [pow_succ, mul_comm]
      _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) hgap
  dsimp only [b] at hgap
  have hd' : d = 3 := by omega
  have ht' : t = 3 := by omega
  have he' : e = 8 := by rw [hd', ht'] at ht; omega
  have hw : q ^ w ≤ 13 := by
    rw [hp', hd'] at hA
    norm_num at hA
    omega
  have hu : u = 0 := by
    by_contra h0
    have hqu := Nat.le_of_dvd (pow_pos hq.pos u) (dvd_pow_self q h0)
    omega
  rw [hu, add_zero, he', pow_mul']
  exact (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hw 2)).trans (by decide)

private lemma rcn_ordinary {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p ∈ N.primeFactors) (hpq : p ≠ q) :
    p.Prime ∧ p ≠ 2 ∧ Even (N.factorization p) ∧ 0 < N.factorization p := by
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hpp := Nat.prime_of_mem_primeFactors hp
  refine ⟨hpp, fun h2 => h.not_two_dvd (h2 ▸ Nat.dvd_of_mem_primeFactors hp), ?_, ?_⟩
  · rw [hfac p hpq, Nat.factorization_pow]
    exact ⟨m.factorization p, by simp [two_mul]⟩
  · rw [← Nat.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

/-- If the square root of the ordinary part of an odd perfect number is at most the special
prime power, take the rows whose indices equal their orders. The product of `q` raised to
twice its valuation in each of these rows exceeds the product of their ordinary prime powers
times nine for each remaining ordinary prime.
No published source was checked; novelty not verified. -/
theorem nine_pow_card_mul_prod_full_rows_lt {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    9 ^ ((N.primeFactors.erase q).filter
        (fun p : ℕ => orderOf (p : ZMod q) ≠ N.factorization p + 1)).card *
      ∏ p ∈ (N.primeFactors.erase q).filter
        (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1), p ^ N.factorization p <
    ∏ p ∈ (N.primeFactors.erase q).filter
        (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1),
      q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q) := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  have hq2 : q ≠ 2 := by omega
  have ha0 : a ≠ 0 := by obtain ⟨k, hk⟩ := ha; omega
  have hm : m < q ^ a := lt_of_le_of_ne hle fun hm => hqm (hm ▸ dvd_pow_self q ha0)
  let O := N.primeFactors.erase q
  let F := O.filter (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1)
  let G := O.filter (fun p : ℕ => orderOf (p : ZMod q) ≠ N.factorization p + 1)
  let x (p : ℕ) := p ^ N.factorization p
  let w (p : ℕ) := (σ 1 (x p)).factorization q
  let y (p : ℕ) := q ^ (2 * w p)
  have hsplit (f : ℕ → ℕ) :
      (∏ p ∈ F, f p) * (∏ p ∈ G, f p) = ∏ p ∈ O, f p := by
    dsimp only [F, G]
    apply Finset.prod_filter_mul_prod_filter_not
  have hsum : ∑ p ∈ O, w p = a := by
    rw [← hqa, factorization_eq_sum_erase h.2 hq hq2]
    exact Finset.sum_congr rfl fun p _ => by
      dsimp only [w, x]
      rw [Nat.factorization_def _ hq, ← Nat.padicValNat_def]
  have hy : (∏ p ∈ O, y p) = (q ^ a) ^ 2 := by
    dsimp only [y]
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum, pow_mul']
  have hlt : m ^ 2 < (∏ p ∈ F, y p) * (∏ p ∈ G, y p) :=
    calc m ^ 2 < (q ^ a) ^ 2 := Nat.pow_lt_pow_left hm two_ne_zero
      _ = ∏ p ∈ O, y p := hy.symm
      _ = _ := (hsplit y).symm
  have hrow : ∀ p ∈ G, 9 * y p ≤ x p := by
    intro p hp
    obtain ⟨hpO, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hpO
    obtain ⟨hpp, hp2, hev, hpos⟩ := rcn_ordinary h hq hN hqm hpN hpq
    exact nine_mul_pow_two_mul_factorization_sigma_prime_pow_le hpp hq hp2 hq5 hpq hev hpos hne
  have hcost : 9 ^ G.card * (∏ p ∈ G, y p) ≤ ∏ p ∈ G, x p :=
    calc 9 ^ G.card * (∏ p ∈ G, y p) = ∏ p ∈ G, 9 * y p := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ _ := Finset.prod_le_prod hrow
  change 9 ^ G.card * (∏ p ∈ F, x p) < ∏ p ∈ F, y p
  exact Nat.lt_of_mul_lt_mul_right (calc
    (9 ^ G.card * (∏ p ∈ F, x p)) * (∏ p ∈ G, y p) =
        (∏ p ∈ F, x p) * (9 ^ G.card * (∏ p ∈ G, y p)) := by ac_rfl
    _ ≤ (∏ p ∈ F, x p) * (∏ p ∈ G, x p) := Nat.mul_le_mul_left _ hcost
    _ = ∏ p ∈ O, x p := hsplit x
    _ = m ^ 2 := (sq_eq_ordinary_prod h hq hN hqm).symm
    _ < _ := hlt)

end OddPerfect

#print axioms OddPerfect.nine_mul_pow_two_mul_factorization_sigma_prime_pow_le
#print axioms OddPerfect.nine_pow_card_mul_prod_full_rows_lt
