import OddPerfect.EulerIndexSupportTransfer
import OddPerfect.EulerIndexOmega

/-!
# Valuation bounds from the Euler index

Setting: N = q^a m^2 odd perfect in Euler form, J the Euler index.
Statements about a hypothetical odd perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma deb_one_lt_pow_pred {p q : ℕ} (hp : p.Prime) (hq : 1 < q) :
    1 < q ^ (p - 1) :=
  Nat.one_lt_pow (by have := hp.one_lt; omega) hq

private lemma deb_emultiplicity_eq {p t : ℕ} (hp : p.Prime) (ht : t ≠ 0) :
    emultiplicity p t = ↑(t.factorization p) := by
  have hb (k : ℕ) : (↑k ≤ emultiplicity p t) ↔ k ≤ t.factorization p := by
    have hd : p ^ k ∣ t ↔ ↑k ≤ emultiplicity p t := pow_dvd_iff_le_emultiplicity
    exact hd.symm.trans (hp.pow_dvd_iff_le_factorization ht)
  generalize emultiplicity p t = v at hb ⊢
  induction v using ENat.recTopCoe with
  | top =>
      have hk := (hb (t.factorization p + 1)).mp le_top
      omega
  | coe k =>
      have hkt : k ≤ t.factorization p := (hb k).mp le_rfl
      have htk : t.factorization p ≤ k := by
        have hle := (hb (t.factorization p)).mpr le_rfl
        exact_mod_cast hle
      exact_mod_cast (le_antisymm hkt htk)

/-- Bound the valuation of the difference between `q ^ n` and one by the sum of the valuations
of the Fermat power difference and `n`.
Restricted result; no published source was checked; novelty not verified. -/
theorem factorization_pow_sub_one_le {p q n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : ¬ p ∣ q)
    (hn : n ≠ 0) :
    (q ^ n - 1).factorization p ≤ (q ^ (p - 1) - 1).factorization p + n.factorization p := by
  by_cases hq0 : q = 0
  · subst q
    exact (hpq (dvd_zero p)).elim
  by_cases hq1 : q = 1
  · subst q
    simp
  have hq : 1 < q := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hqZ : (q : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hFermat : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hqZ
  let x := q ^ (p - 1)
  have hx : 1 < x := deb_one_lt_pow_pred hp hq
  have hxp : ¬ p ∣ x := fun hd => hpq (hp.dvd_of_dvd_pow hd)
  have hdiv : p ∣ x - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx.le, Nat.cast_one]
    change (↑(q ^ (p - 1)) : ZMod p) - 1 = 0
    rw [Nat.cast_pow, hFermat, sub_self]
  have hOdd : Odd p := by
    have hnd : ¬ 2 ∣ p := fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
    exact Nat.odd_iff.mpr (by omega)
  have hqn : q ^ n - 1 ≠ 0 := by
    have := Nat.one_lt_pow hn hq
    omega
  have hxn : x ^ n - 1 ≠ 0 := by
    have := Nat.one_lt_pow hn hx
    omega
  have hx0 : x - 1 ≠ 0 := by omega
  have hLTE : (x ^ n - 1).factorization p = (x - 1).factorization p + n.factorization p := by
    have he : emultiplicity p (x ^ n - 1 ^ n) =
        emultiplicity p (x - 1) + emultiplicity p n := by
      apply Nat.emultiplicity_pow_sub_pow
      all_goals assumption
    rw [one_pow, deb_emultiplicity_eq hp hxn, deb_emultiplicity_eq hp hx0,
      deb_emultiplicity_eq hp hn] at he
    exact_mod_cast he
  have hdvd : q ^ n - 1 ∣ x ^ n - 1 := by
    have hpow : (q ^ n) ^ (p - 1) = x ^ n := by
      change (q ^ n) ^ (p - 1) = (q ^ (p - 1)) ^ n
      rw [← pow_mul q n (p - 1), ← pow_mul q (p - 1) n, Nat.mul_comm n (p - 1)]
    rw [← hpow]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  have hpw := (hp.pow_dvd_iff_le_factorization hqn).mpr
    (le_refl ((q ^ n - 1).factorization p))
  change (q ^ n - 1).factorization p ≤ (x - 1).factorization p + n.factorization p
  rw [← hLTE]
  exact (hp.pow_dvd_iff_le_factorization hxn).mp (hpw.trans hdvd)

private lemma deb_odd_exponent {N q a m : ℕ} (h : OddPerfect N)
    (hN : N = q ^ a * m ^ 2) : Odd a := by
  rcases Nat.even_or_odd a with ⟨j, hj⟩ | ho
  · exact absurd ⟨q ^ j * m, by rw [hN, hj]; ring⟩ (not_isSquare h)
  · exact ho

private lemma deb_sigma_mul_pred {q : ℕ} (hq : q.Prime) (a : ℕ) :
    σ 1 (q ^ a) * (q - 1) = q ^ (a + 1) - 1 := by
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_lt.le
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, q ^ i) * (q - 1) + 1 = q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, add_right_comm, ih, pow_succ q n]
        calc
          q ^ n + q ^ n * (q - 1) = q ^ n * (q - 1 + 1) := by ring
          _ = q ^ n * q := by rw [hq1]
  rw [sigma_one_apply_prime_pow hq]
  have hs := hsum (a + 1)
  omega

private lemma deb_factorization_le_cardFactors (p t : ℕ) :
    t.factorization p ≤ cardFactors t := by
  rw [ArithmeticFunction.cardFactors_apply]
  rw [← Nat.primeFactorsList_count_eq]
  apply List.count_le_length

/-- For an ordinary prime absent from the Euler index, removing at most `k` from its exponent
in `N` leaves a prime power dividing the Fermat power difference of the special prime.
Restricted result; no published source was checked; novelty not verified. -/
theorem pow_dvd_special_pow_pred_sub_one_of_not_dvd_eulerIndex {N q a m p k : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime)
    (hpm : p ∣ m) (hpJ : ¬ p ∣ eulerIndex q a m)
    (hk : (eulerIndex q a m).primeFactors.card ≤ k) :
    p ^ (N.factorization p - k) ∣ q ^ (p - 1) - 1 := by
  have hpN : p ∣ N := by
    rw [hN]
    exact (hpm.trans (dvd_pow_self m two_ne_zero)).mul_left _
  have hp2 : p ≠ 2 := fun he => h.not_two_dvd (he ▸ hpN)
  have hpq : ¬ p ∣ q := fun hd => hqm ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd ▸ hpm)
  have ha := deb_odd_exponent h hN
  have htwo : 2 ∣ σ 1 (q ^ a) := by
    have hd : 2 ∣ σ 1 (q ^ a) * eulerIndex q a m := by
      rw [sigma_special_mul_eulerIndex h hq hN hqm]
      exact dvd_mul_right 2 (m ^ 2)
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with hs | hi
    · exact hs
    · obtain ⟨j, hj⟩ := odd_eulerIndex h hq hN hqm
      obtain ⟨i, hi⟩ := hi
      exfalso
      omega
  have hd := (pow_factorization_dvd_half_sigma_special h hq hN hqm hp hpm hpJ).trans
    (Nat.div_dvd_of_dvd htwo)
  have hd' : p ^ N.factorization p ∣ q ^ (a + 1) - 1 := by
    rw [← deb_sigma_mul_pred hq a]
    exact hd.mul_right _
  have hqpow : 1 < q ^ (a + 1) := Nat.one_lt_pow (Nat.succ_ne_zero a) hq.one_lt
  have hqsub : q ^ (a + 1) - 1 ≠ 0 := ne_of_gt (Nat.sub_pos_of_lt hqpow)
  have hval := (hp.pow_dvd_iff_le_factorization hqsub).mp hd'
  have hfer := factorization_pow_sub_one_le (n := a + 1) hp hp2 hpq (Nat.succ_ne_zero a)
  have hhalf : a + 1 = 2 * ((a + 1) / 2) := by
    obtain ⟨j, hj⟩ := ha
    omega
  have hhalf0 : (a + 1) / 2 ≠ 0 := by omega
  have hpnd : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hfac : (a + 1).factorization p = ((a + 1) / 2).factorization p := by
    calc
      (a + 1).factorization p = (2 * ((a + 1) / 2)).factorization p :=
        congrArg (fun t : ℕ => t.factorization p) hhalf
      _ = ((a + 1) / 2).factorization p := by
        rw [Nat.factorization_mul two_ne_zero hhalf0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpnd, zero_add]
  have hbound : (a + 1).factorization p ≤ k := by
    rw [hfac]
    exact (deb_factorization_le_cardFactors p _).trans
      ((cardFactors_half_succ_le_card_primeFactors_eulerIndex h hq hN hqm).trans hk)
  have hF0 : q ^ (p - 1) - 1 ≠ 0 := by
    have := deb_one_lt_pow_pred hp hq.one_lt
    omega
  have htotal : N.factorization p ≤ (q ^ (p - 1) - 1).factorization p + k :=
    hval.trans (hfer.trans (Nat.add_le_add_left hbound _))
  exact (hp.pow_dvd_iff_le_factorization hF0).mpr (by omega)

/-- For an ordinary prime absent from the Euler index, the prime power with exponent reduced
by `k` is strictly below `q^(p-1)`.
Restricted result; no published source was checked; novelty not verified. -/
theorem pow_lt_special_pow_pred_of_not_dvd_eulerIndex {N q a m p k : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime)
    (hpm : p ∣ m) (hpJ : ¬ p ∣ eulerIndex q a m)
    (hk : (eulerIndex q a m).primeFactors.card ≤ k) :
    p ^ (N.factorization p - k) < q ^ (p - 1) := by
  have hqpow := deb_one_lt_pow_pred hp hq.one_lt
  have hd := pow_dvd_special_pow_pred_sub_one_of_not_dvd_eulerIndex h hq hN hqm hp hpm hpJ hk
  have hle := Nat.le_of_dvd (by omega : 0 < q ^ (p - 1) - 1) hd
  omega

/-- An ordinary prime divides the Euler index when its prime power with exponent reduced by
`k` reaches `q^(p-1)`.
Restricted result; no published source was checked; novelty not verified. -/
theorem dvd_eulerIndex_of_special_pow_pred_le {N q a m p k : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime)
    (hpm : p ∣ m) (hk : (eulerIndex q a m).primeFactors.card ≤ k)
    (hle : q ^ (p - 1) ≤ p ^ (N.factorization p - k)) :
    p ∣ eulerIndex q a m := by
  by_contra hpJ
  exact (not_lt_of_ge hle) (pow_lt_special_pow_pred_of_not_dvd_eulerIndex h hq hN hqm hp hpm hpJ hk)

end OddPerfect

#print axioms OddPerfect.factorization_pow_sub_one_le
#print axioms OddPerfect.pow_dvd_special_pow_pred_sub_one_of_not_dvd_eulerIndex
#print axioms OddPerfect.pow_lt_special_pow_pred_of_not_dvd_eulerIndex
#print axioms OddPerfect.dvd_eulerIndex_of_special_pow_pred_le
