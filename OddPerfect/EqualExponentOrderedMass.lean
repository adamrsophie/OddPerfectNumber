import OddPerfect.EqualExponentSpecialLowerPow

/-!
# The special prime against the ordered product of the congruent primes outside the index

Let `N = q ^ a * m ^ 2` be an odd perfect number with special prime `q`, `q ∤ m`, and suppose
every ordinary exponent equals `l - 1` for an odd prime `l`. Write `J = eulerIndex q a m`. The
ordinary primes `p ≡ 1 mod l` with `p ∤ J` are distinct, each is `1` modulo `2 l`, and each
satisfies `p ^ (l - 1) ∣ σ(q ^ a)`. If `t` of them are taken in increasing order, the `i`th is
at least `2 l i + 1`, so their product is at least `ordProd l t = ∏_{i = 1..t} (2 l i + 1)`
(`prod_succ_mul_le_prod_of_modEq_one`). Hence `ordProd l t ^ (l - 1) ≤ σ(q ^ a)` whenever
`ω(J) + v_l(a + 1) + t ≤ l - 1` (`ordProd_pow_le_sigma_special`), and `q` exceeds every
`B ≥ 2` with `B ^ (A + 1) ≤ ordProd l t ^ (l - 1)` when `a ≤ A`
(`special_gt_of_small_eulerIndex_ordered`). Five closed numeric comparisons for the lengths
`179, 223, 263, 271` are checked by the kernel.

These are restricted results for the family where all ordinary exponents equal `l - 1`: the
special exponent and the number of prime factors of the Euler index stay unbounded in general,
and the family is not excluded. The odd perfect number conjecture remains open. Restricted
result; no published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- `∏_{i = 1..t} (2 l i + 1)`, by recursion (kernel friendly). -/
def ordProd (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => ordProd l t * (2 * l * (t + 1) + 1)

namespace EqExpOrdMass

/-- Two numbers that are `1` modulo `d` and in increasing order differ by at least `d`. -/
private lemma add_le_of_mod_eq_one {d x y : ℕ} (hd : 2 ≤ d) (hx : x % d = 1) (hy : y % d = 1)
    (hxy : x < y) : x + d ≤ y := by
  have h1 : (y - x) % d = 0 := Nat.sub_mod_eq_zero_of_mod_eq (hy.trans hx.symm)
  have h2 : d ∣ y - x := Nat.dvd_of_mod_eq_zero h1
  have h3 := Nat.le_of_dvd (by omega) h2
  omega

/-- The recursion for `ordProd` as a product over a range. -/
private lemma ordProd_eq_prod (l t : ℕ) :
    ordProd l t = ∏ i ∈ Finset.range t, (2 * l * (i + 1) + 1) := by
  induction t with
  | zero => simp [ordProd]
  | succ t ih => rw [ordProd, ih, Finset.prod_range_succ]

/-- The Euler frame: `m ≠ 0`, `v_q(N) = a`, `a` odd, and `v_p(N) = v_p(m ^ 2)` for `p ≠ q`. -/
private lemma frameOrd {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) :
    m ≠ 0 ∧ N.factorization q = a ∧ Odd a ∧
      ∀ p, p ≠ q → N.factorization p = (m ^ 2).factorization p := by
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  have hfac : ∀ p, N.factorization p = (q ^ a).factorization p + (m ^ 2).factorization p := by
    intro p
    rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
      Finsupp.add_apply]
  have hqa : N.factorization q = a := by
    rw [hfac, hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (fun hd => hqm (hq.dvd_of_dvd_pow hd)), add_zero]
  refine ⟨hm, hqa, ?_, fun p hp => ?_⟩
  · rcases Nat.even_or_odd a with ⟨j, hj⟩ | ho
    · exact absurd ⟨q ^ j * m, by rw [hN, hj]; ring⟩ (not_isSquare h)
    · exact ho
  · rw [hfac, hq.factorization_pow, Finsupp.single_apply, ite_eq_right (Ne.symm hp), zero_add]

/-- Members of `S` are above `1` and are `1` modulo `2 l`. -/
private lemma mod_two_mul_eq_one {N q l s : ℕ} (h : OddPerfect N) (hl : l.Prime)
    (hl2 : l ≠ 2) (hs : s ∈ congrPrimes N q l) : 1 < s ∧ s % (2 * l) = 1 := by
  obtain ⟨hsN, -, hs1⟩ := Finset.mem_filter.mp hs
  have hsp := Nat.prime_of_mem_primeFactors hsN
  have hs2 : s ≠ 2 := fun h2 => h.not_two_dvd (h2 ▸ Nat.dvd_of_mem_primeFactors hsN)
  have hsodd : s % 2 = 1 := Nat.odd_iff.mp (hsp.odd_of_ne_two hs2)
  have h1 : 1 ≤ s := hsp.one_lt.le
  have hld : l ∣ s - 1 := (Nat.modEq_iff_dvd' h1).mp
    (by rw [Nat.ModEq, hs1, Nat.mod_eq_of_lt hl.one_lt])
  have h2d : 2 ∣ s - 1 := by omega
  have hd : 2 * l ∣ s - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes Nat.prime_two hl).mpr (Ne.symm hl2)) h2d hld
  obtain ⟨k, hk⟩ := hd
  have hl1 := hl.two_le
  refine ⟨hsp.one_lt, ?_⟩
  rw [show s = 1 + 2 * l * k by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]

/-- Powers of distinct primes that each divide `n` have a product dividing `n`. -/
private lemma prod_prime_pow_dvd_ord {e n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hd : ∀ p ∈ s, p ^ e ∣ n) : ∏ p ∈ s, p ^ e ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hxp : x.Prime := hs x (Finset.mem_insert_self _ _)
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hd x (Finset.mem_insert_self _ _))
      (ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
        (fun p hp => hd p (Finset.mem_insert_of_mem hp)))
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpp : p.Prime := hs p (Finset.mem_insert_of_mem hp)
    have hne : x ≠ p := by rintro rfl; exact hx hp
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hxp hpp).mpr hne)

end EqExpOrdMass

open EqExpOrdMass in
/-- Generic: `t` distinct numbers that are `1 mod d` and above 1 have product at least
`∏_{i = 1..t} (d i + 1)`. -/
theorem prod_succ_mul_le_prod_of_modEq_one {d : ℕ} (T : Finset ℕ)
    (hT : ∀ p ∈ T, 1 < p ∧ p % d = 1) (hd : 2 ≤ d) :
    ∏ i ∈ Finset.range T.card, (d * (i + 1) + 1) ≤ ∏ p ∈ T, p := by
  have key : ∀ S : Finset ℕ, (∀ p ∈ S, 1 < p ∧ p % d = 1) →
      ∏ i ∈ Finset.range S.card, (d * (i + 1) + 1) ≤ ∏ p ∈ S, p ∧
      ∀ y, (∀ x ∈ S, x < y) → 1 < y → y % d = 1 → d * (S.card + 1) + 1 ≤ y := by
    intro S
    induction S using Finset.induction_on_max with
    | empty =>
      intro _
      refine ⟨by simp, fun y _ hy1 hyd => ?_⟩
      have h1d : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
      have := add_le_of_mod_eq_one hd h1d hyd hy1
      simp only [Finset.card_empty, zero_add, mul_one]
      omega
    | insert a s ha ih =>
      intro hS
      have has : a ∉ s := fun h => lt_irrefl a (ha a h)
      obtain ⟨hprod, hbd⟩ := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
      obtain ⟨ha1, had⟩ := hS a (Finset.mem_insert_self a s)
      have hab := hbd a ha ha1 had
      rw [Finset.card_insert_of_notMem has]
      refine ⟨?_, fun y hy hy1 hyd => ?_⟩
      · rw [Finset.prod_range_succ, Finset.prod_insert has]
        exact (Nat.mul_le_mul hprod hab).trans_eq (mul_comm _ _)
      · have hay : a < y := hy a (Finset.mem_insert_self a s)
        have := add_le_of_mod_eq_one hd had hyd hay
        have he : d * (s.card + 1 + 1) = d * (s.card + 1) + d := by ring
        omega
  exact (key T hT).1

open EqExpOrdMass in
/-- Equal exponents, ordered product of the congruent primes outside the Euler index. Let
`N = q ^ a * m ^ 2` be an odd perfect number with special prime `q`, `q ∤ m`, and every
ordinary exponent equal to `l - 1` for an odd prime `l`. With `J = eulerIndex q a m`, if
`ω(J) + v_l(a + 1) + t ≤ l - 1` then `(∏_{i = 1..t} (2 l i + 1)) ^ (l - 1) ≤ σ(q ^ a)`.
Restricted to the family where every ordinary exponent equals `l - 1`; the special exponent and
the number of prime factors of the Euler index stay unbounded in general; the family is not
excluded. Restricted result; no published source was checked; novelty not verified. -/
theorem ordProd_pow_le_sigma_special {N q a m l t : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1)
    (hJ : (eulerIndex q a m).primeFactors.card + padicValNat l (a + 1) + t ≤ l - 1) :
    ordProd l t ^ (l - 1) ≤ σ 1 (q ^ a) := by
  obtain ⟨hm, hqa, hao, hfm⟩ := frameOrd h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl.one_lt.le
  have hidx' : ∀ p ∈ N.primeFactors, p ≠ q → ∃ γ, N.factorization p + 1 = l ^ γ :=
    fun p hp hpq => ⟨1, by rw [hexp p hp hpq, hl1, pow_one]⟩
  have hlq := LCol.ne_of_prime_pow_index h hl hodd hidx'
  have hcomp : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1 :=
    fun p hp hpq => by rw [hexp p hp hpq, hl1]
  have hlN : l ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hl,
    (dvd_pow_self l (by norm_num : (4 : ℕ) ≠ 0)).trans (pow_four_dvd_of_dvd_succ h hq hodd hcomp),
    h.ne_zero⟩
  have hcard := card_congrPrimes_add_padicValNat h hq hodd hl hexp hlN hlq
  rw [hqa] at hcard
  set J := eulerIndex q a m with hJdef
  set S' := (congrPrimes N q l).filter (fun p => p ∉ J.primeFactors)
  have hsub : congrPrimes N q l ⊆ S' ∪ J.primeFactors := by
    intro p hp
    by_cases hpJ : p ∈ J.primeFactors
    · exact Finset.mem_union_right _ hpJ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpJ⟩)
  have hcS : (congrPrimes N q l).card ≤ S'.card + J.primeFactors.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hJ0 : J ≠ 0 := by
    have := three_le_eulerIndex h hq hN hqm
    omega
  have hmem : ∀ p ∈ S', (p.Prime ∧ 1 < p ∧ p % (2 * l) = 1) ∧ p ^ (l - 1) ∣ σ 1 (q ^ a) := by
    intro p hp
    obtain ⟨hpS, hpJ⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpN, hpq, -⟩ := Finset.mem_filter.mp hpS
    have hpp := Nat.prime_of_mem_primeFactors hpN
    have hpJ' : ¬ p ∣ J := fun hd => hpJ (Nat.mem_primeFactors.mpr ⟨hpp, hd, hJ0⟩)
    have hpm : p ^ (l - 1) ∣ m ^ 2 := by
      have he : (m ^ 2).factorization p = l - 1 := by rw [← hfm p hpq, hexp p hpN hpq]
      exact he ▸ Nat.ordProj_dvd (m ^ 2) p
    have hdiv : p ^ (l - 1) ∣ σ 1 (q ^ a) * J := by
      rw [hJdef, sigma_special_mul_eulerIndex h hq hN hqm]
      exact hpm.mul_left 2
    refine ⟨⟨hpp, mod_two_mul_eq_one h hl hl2 hpS⟩, ?_⟩
    exact Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpJ')) hdiv
  have htS : t ≤ S'.card := by omega
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq htS
  have hσ0 : 0 < σ 1 (q ^ a) := sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)
  have hprod : ∏ p ∈ T, p ^ (l - 1) ≤ σ 1 (q ^ a) :=
    Nat.le_of_dvd hσ0 (prod_prime_pow_dvd_ord T (fun p hp => (hmem p (hTS hp)).1.1)
      (fun p hp => (hmem p (hTS hp)).2))
  have hlow : ordProd l t ≤ ∏ p ∈ T, p := by
    rw [ordProd_eq_prod, ← hTc]
    exact prod_succ_mul_le_prod_of_modEq_one (d := 2 * l) T
      (fun p hp => (hmem p (hTS hp)).1.2) (by have := hl.two_le; omega)
  calc ordProd l t ^ (l - 1) ≤ (∏ p ∈ T, p) ^ (l - 1) := Nat.pow_le_pow_left hlow _
    _ = ∏ p ∈ T, p ^ (l - 1) := (Finset.prod_pow T (l - 1) fun p => p).symm
    _ ≤ σ 1 (q ^ a) := hprod

/-- Equal exponents, size of the special prime from the ordered product. Under the hypotheses
of `ordProd_pow_le_sigma_special`, if `ω(J) + v_l(a + 1) + t ≤ l - 1`, `a ≤ A`, `2 ≤ B` and
`B ^ (A + 1) ≤ (∏_{i = 1..t} (2 l i + 1)) ^ (l - 1)`, then `B < q`. Restricted to the family
where every ordinary exponent equals `l - 1`; the special exponent and the number of prime
factors of the Euler index stay unbounded in general; the family is not excluded. Restricted
result; no published source was checked; novelty not verified. -/
theorem special_gt_of_small_eulerIndex_ordered {N q a m l A B t : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1)
    (hJ : (eulerIndex q a m).primeFactors.card + padicValNat l (a + 1) + t ≤ l - 1)
    (haA : a ≤ A) (hB2 : 2 ≤ B) (hB : B ^ (A + 1) ≤ ordProd l t ^ (l - 1)) : B < q := by
  have hmain := ordProd_pow_le_sigma_special h hq hN hqm hl hl2 hexp hJ
  by_contra hqB
  push Not at hqB
  have h1 : σ 1 (q ^ a) < q ^ (a + 1) := by
    rw [sigma_one_apply_prime_pow hq]
    exact Nat.geomSum_lt hq.two_le (fun k hk => Finset.mem_range.mp hk)
  have h2 : q ^ (a + 1) ≤ B ^ (A + 1) :=
    (Nat.pow_le_pow_left hqB _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  omega

/-- Closed check: `(10 ^ 500) ^ 222 ≤ ordProd 179 172 ^ 178`. -/
theorem ordProd_179 : (10 ^ 500) ^ 222 ≤ ordProd 179 172 ^ 178 := by decide +kernel

/-- Closed check: `(10 ^ 900) ^ 222 ≤ ordProd 223 216 ^ 222`. -/
theorem ordProd_223 : (10 ^ 900) ^ 222 ≤ ordProd 223 216 ^ 222 := by decide +kernel

/-- Closed check: `(10 ^ 900) ^ 222 ≤ ordProd 263 256 ^ 262`. -/
theorem ordProd_263 : (10 ^ 900) ^ 222 ≤ ordProd 263 256 ^ 262 := by decide +kernel

/-- Closed check: `(10 ^ 1000) ^ 222 ≤ ordProd 271 264 ^ 270`. -/
theorem ordProd_271 : (10 ^ 1000) ^ 222 ≤ ordProd 271 264 ^ 270 := by decide +kernel

/-- Closed check: `(10 ^ 1000) ^ 334 ≤ ordProd 271 264 ^ 270`. -/
theorem ordProd_271_wide : (10 ^ 1000) ^ 334 ≤ ordProd 271 264 ^ 270 := by decide +kernel

end OddPerfect

#print axioms OddPerfect.prod_succ_mul_le_prod_of_modEq_one
#print axioms OddPerfect.ordProd_pow_le_sigma_special
#print axioms OddPerfect.special_gt_of_small_eulerIndex_ordered
#print axioms OddPerfect.ordProd_179
#print axioms OddPerfect.ordProd_223
#print axioms OddPerfect.ordProd_263
#print axioms OddPerfect.ordProd_271
#print axioms OddPerfect.ordProd_271_wide
