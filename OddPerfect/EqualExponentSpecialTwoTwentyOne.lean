import OddPerfect.EqualExponentSupportRange
import OddPerfect.EqualExponentOrderedMass
import OddPerfect.EqualExponentReceiverSign
import OddPerfect.EqualExponentFullRows
import OddPerfect.AbundancyAllowedData
import OddPerfect.EqualExponentFreeSupportData

/-!
# Equal exponents, special exponent at most 221: six prime factors in the Euler index

Let `N = q ^ a * m ^ 2` be an odd perfect number in Euler's form, with every ordinary exponent
equal to `l - 1` for an odd prime `l`, and let `J = eulerIndex q a m`. For `a ≤ 221` the index
`J` has at least six prime factors, for every `l`
(`six_le_card_primeFactors_eulerIndex_of_special_le_221`).

The range theorem `six_le_card_primeFactors_eulerIndex_or_of_special_le_221` leaves the index
primes 179, 223, 263 and 271. At each of them assume that `J` has at most five prime factors.
Then `l` does not divide `a + 1`, since `a` is odd and `a + 1 ≤ 222 < 2 * l`.

* Size: the ordered mass bound gives `q > 10 ^ 500` at 179, `q > 10 ^ 900` at 223 and 263,
  and `q > 10 ^ 1000` at 271.
* At 271 the free support certificate `false_of_index_271` is a contradiction.
* At 179, 223, 263 the seed row is below `q` and has two prime factors, so every ordinary
  prime is `3` mod `4` or `1` mod `4 * l`; the full row count bounds the number of ordinary
  primes by 287, 331, 371; the abundancy over the allowed primes then forces `3 ∣ N` or
  `7 ∣ N`.
* At 179 both are refuted by free support certificates. At 263 the prime 3 is refuted, and
  for 7 every other ordinary prime below 2000 is excluded, so the abundancy is below 2. At
  223 the same saturation argument applies to 3 and to 7.

Restricted result for this family with `a ≤ 221`: for larger special exponents the four index
primes and every `l` above 331 stay open, the special exponent and the number of prime
factors of `J` are not bounded, and the family is not excluded. No published source was
checked; novelty not verified.
-/

namespace OddPerfect

namespace EqClosure

private lemma index_not_dvd_successor {l a : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (hao : Odd a) (ha : a + 1 < 2 * l) : ¬ l ∣ a + 1 := by
  rintro ⟨k, hk⟩
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · interval_cases k <;> omega
    · have hmul := Nat.mul_le_mul_left l hge
      omega
  subst k
  obtain ⟨j, hj⟩ := hao
  obtain ⟨i, hi⟩ := hl.odd_of_ne_two hl2
  omega

private lemma special_gt_of_small_index {N q a m l B t e : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (ha : a ≤ 221)
    (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1)
    (hla : ¬ l ∣ a + 1) (hJ : (eulerIndex q a m).primeFactors.card ≤ 5)
    (he : l - 1 = e) (hcap : 5 + t ≤ e) (hB2 : 2 ≤ B)
    (hord : B ^ 222 ≤ ordProd l t ^ e) : B < q := by
  have hval : padicValNat l (a + 1) = 0 := by
    have : Fact l.Prime := ⟨hl⟩
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hla
  have hcapacity : (eulerIndex q a m).primeFactors.card + padicValNat l (a + 1) + t ≤ l - 1 := by
    rw [hval, add_zero, he]
    exact (Nat.add_le_add_right hJ t).trans hcap
  have hord' : B ^ 222 ≤ ordProd l t ^ (l - 1) := by
    rw [he]
    exact hord
  exact special_gt_of_small_eulerIndex_ordered (A := 221) h hq hN hqm hl hl2 hexp
    hcapacity ha hB2 hord'

private lemma seed_lt_179 : (∑ i ∈ Finset.range 179, 179 ^ i) < 10 ^ 500 := by
  rw [Nat.geomSum_eq (m := 179) (by norm_num) 179]
  decide +kernel

private lemma seed_lt_223 : (∑ i ∈ Finset.range 223, 223 ^ i) < 10 ^ 900 := by
  rw [Nat.geomSum_eq (m := 223) (by norm_num) 223]
  decide +kernel

private lemma seed_lt_263 : (∑ i ∈ Finset.range 263, 263 ^ i) < 10 ^ 900 := by
  rw [Nat.geomSum_eq (m := 263) (by norm_num) 263]
  decide +kernel

end EqClosure

/-- Equal exponents `l - 1` at every ordinary prime, special exponent at most 221: the Euler
index has at least six prime factors, for every odd prime `l`. Restricted result for this
family only; the special exponent and the number of primes of the Euler index are not bounded
in general. No published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_special_le_221 {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (ha : a ≤ 221)
    (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  rcases six_le_card_primeFactors_eulerIndex_or_of_special_le_221 h hq hN hqm ha hl hl2 hexp
    with hlarge | hcases
  · exact hlarge
  by_contra hsmall
  have hJ : (eulerIndex q a m).primeFactors.card ≤ 5 := by omega
  have hao : Odd a := (EqSupport.euler_frame h hq hN hqm).2.2.1
  have hlbound : a + 1 < 2 * l := by
    rcases hcases with rfl | rfl | rfl | rfl <;> omega
  have hla := EqClosure.index_not_dvd_successor hl hl2 hao hlbound
  rcases hcases with rfl | rfl | rfl | rfl
  · have hB : 10 ^ 500 < q :=
      EqClosure.special_gt_of_small_index (B := 10 ^ 500) (t := 172) (e := 178)
        h hq hN hqm ha hl hl2 hexp hla hJ
        (by decide +kernel) (by decide +kernel) (by decide +kernel) ordProd_179
    have hql := lt_trans EqClosure.seed_lt_179 hB
    have hmod := ordinary_mod_four_of_free_seed h hq hN hqm hl hl2 hexp (by norm_num)
      hla hJ two_le_card_primeFactors_seed_179 hql
    have hcount := card_primeFactors_le_of_small_eulerIndex h hq hN hqm hl hl2 hexp hJ
    have hcard : N.primeFactors.card - 1 ≤ 287 := by omega
    have hq100 : 100 < q := lt_trans (by decide +kernel) hB
    rcases three_dvd_or_seven_dvd_of_mod_four_179 h hq hN hqm hq100 hmod hcard with h3 | h7
    · exact not_three_dvd_of_index_179 h hq hN hqm hl hl2 hexp hla hJ hB h3
    · exact not_seven_dvd_of_index_179 h hq hN hqm hl hl2 hexp hla hJ hB h7
  · have hB : 10 ^ 900 < q :=
      EqClosure.special_gt_of_small_index (B := 10 ^ 900) (t := 216) (e := 222)
        h hq hN hqm ha hl hl2 hexp hla hJ
        (by decide +kernel) (by decide +kernel) (by decide +kernel) ordProd_223
    have hql := lt_trans EqClosure.seed_lt_223 hB
    have hmod := ordinary_mod_four_of_free_seed h hq hN hqm hl hl2 hexp (by norm_num)
      hla hJ two_le_card_primeFactors_seed_223 hql
    have hcount := card_primeFactors_le_of_small_eulerIndex h hq hN hqm hl hl2 hexp hJ
    have hcard : N.primeFactors.card - 1 ≤ 331 := by omega
    have hq100 : 100 < q := lt_trans (by decide +kernel) hB
    rcases three_dvd_or_seven_dvd_of_mod_four_223 h hq hN hqm hq100 hmod hcard with h3 | h7
    · have hsmallPrimes := ordinary_small_of_index_223_three h hq hN hqm hl hl2 hexp hla hJ hB h3
      exact false_of_two_small (s1 := 3) (s2 := 223) (X := 2000) (c := 329) h hq hN hqm hq100
        (by norm_num) (by norm_num) (by norm_num) hsmallPrimes hcard two_small_bound_3_223
    · have hsmallPrimes := ordinary_small_of_index_223_seven h hq hN hqm hl hl2 hexp hla hJ hB h7
      exact false_of_two_small (s1 := 7) (s2 := 223) (X := 2000) (c := 329) h hq hN hqm hq100
        (by norm_num) (by norm_num) (by norm_num) hsmallPrimes hcard two_small_bound_7_223
  · have hB : 10 ^ 900 < q :=
      EqClosure.special_gt_of_small_index (B := 10 ^ 900) (t := 256) (e := 262)
        h hq hN hqm ha hl hl2 hexp hla hJ
        (by decide +kernel) (by decide +kernel) (by decide +kernel) ordProd_263
    have hql := lt_trans EqClosure.seed_lt_263 hB
    have hmod := ordinary_mod_four_of_free_seed h hq hN hqm hl hl2 hexp (by norm_num)
      hla hJ two_le_card_primeFactors_seed_263 hql
    have hcount := card_primeFactors_le_of_small_eulerIndex h hq hN hqm hl hl2 hexp hJ
    have hcard : N.primeFactors.card - 1 ≤ 371 := by omega
    have hq100 : 100 < q := lt_trans (by decide +kernel) hB
    rcases three_dvd_or_seven_dvd_of_mod_four_263 h hq hN hqm hq100 hmod hcard with h3 | h7
    · exact not_three_dvd_of_index_263 h hq hN hqm hl hl2 hexp hla hJ hB h3
    · have hsmallPrimes := ordinary_small_of_index_263_seven h hq hN hqm hl hl2 hexp hla hJ hB h7
      exact false_of_two_small (s1 := 7) (s2 := 263) (X := 2000) (c := 369) h hq hN hqm hq100
        (by norm_num) (by norm_num) (by norm_num) hsmallPrimes hcard two_small_bound_7_263
  · have hB : 10 ^ 1000 < q :=
      EqClosure.special_gt_of_small_index (B := 10 ^ 1000) (t := 264) (e := 270)
        h hq hN hqm ha hl hl2 hexp hla hJ
        (by decide +kernel) (by decide +kernel) (by decide +kernel) ordProd_271
    exact false_of_index_271 h hq hN hqm hl hl2 hexp hla hJ hB

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_le_221
