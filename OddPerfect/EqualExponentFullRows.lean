import OddPerfect.EqualExponentEulerIndex

/-!
# Capacity of all rows of the ordinary primes for equal exponents

Let `N = q ^ a * m ^ 2` be an odd perfect number with special prime `q`, `q ∤ m`, and suppose
every ordinary exponent equals `l - 1` for an odd prime `l`. Write `J = eulerIndex q a m`.
The rows `σ(p ^ (l - 1))` of the ordinary primes `p` are `ω(N) - 1` distinct numbers above `1`
(the row grows with the prime), supported on `q` and the prime factors of `J`, and their product
divides `σ(m ^ 2) = q ^ a J`. So the valuations at `q` add up to at most `a`, and the valuations
at a prime `t ∣ J` add up to at most `v_t(J) ≤ v_t(m ^ 2) = l - 1`. The weighted row capacity
then gives `T (ω(N) - 1) ≤ w a + r (l - 1) + capDeficit w T r` whenever `J` has at most `r`
prime factors (`equal_exponents_full_row_capacity`).

The closed value `capDeficit 1 5 5 = 325` is evaluated by the kernel, and for an Euler index
with at most five prime factors `5 (ω(N) - 1) ≤ a + 5 (l - 1) + 325`
(`card_primeFactors_le_of_small_eulerIndex`).

These are restricted results for the family where every ordinary exponent equals `l - 1`. The
special exponent and the number of prime factors of the Euler index stay unbounded in general,
and the family is not excluded. The odd perfect number conjecture remains open.

Restricted result; no published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

namespace EqExpFullRows

/-- The Euler frame: `m ≠ 0`, `v_q(N) = a`, `a` odd, and `v_p(N) = v_p(m ^ 2)` for `p ≠ q`. -/
private lemma frame {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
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

/-- `1 < σ(p ^ e)` for a prime `p` and `e ≠ 0`. -/
private lemma one_lt_sigma_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) : 1 < σ 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
  have : p ^ 0 ≤ ∑ i ∈ Finset.range e, p ^ i :=
    Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.pos_of_ne_zero he))
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  simp only [pow_zero] at this
  omega

/-- Rows grow with the prime: `σ(p ^ k) < σ(p' ^ k)` for `p < p'` and `k ≥ 1`. -/
private lemma row_lt_row {p p' k : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hk : 1 ≤ k)
    (h : p < p') : σ 1 (p ^ k) < σ 1 (p' ^ k) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp']
  exact Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left h.le i)
    ⟨1, Finset.mem_range.mpr (by omega), by simpa using h⟩

end EqExpFullRows

/-- Capacity of all rows of the ordinary primes, for equal exponents. Let `N = q ^ a * m ^ 2`
be an odd perfect number with special prime `q`, `q ∤ m`, and every ordinary exponent equal to
`l - 1` for an odd prime `l` (restricted to this family). If the Euler index has at most `r`
prime factors, then for every weight `w > 0` and threshold `T`,
`T (ω(N) - 1) ≤ w a + r (l - 1) + capDeficit w T r`. The special exponent and the number of
prime factors of the Euler index stay unbounded in general, and the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem equal_exponents_full_row_capacity {N q a m l w T r : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1) (hw : 0 < w)
    (hr : (eulerIndex q a m).primeFactors.card ≤ r) :
    T * (N.primeFactors.card - 1) ≤ w * a + r * (l - 1) + capDeficit w T r := by
  -- The oddness of `l` is not needed; the hypothesis keeps the family statement uniform.
  clear hl2
  obtain ⟨hm, -, hao, hfm⟩ := EqExpFullRows.frame h hq hN hqm
  have hl1 : 1 ≤ l - 1 := by have := hl.two_le; omega
  set J := eulerIndex q a m with hJ
  have hσ : σ 1 (m ^ 2) = q ^ a * J := sigma_sq_eq_mul_eulerIndex h hq hN hqm
  have hJm : J ∣ m ^ 2 := eulerIndex_dvd_sq h hq hN hqm
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm
  have hJ0 : J ≠ 0 := fun h0 => hm2 (Nat.eq_zero_of_zero_dvd (h0 ▸ hJm))
  have hqJ : ¬ q ∣ J := fun hd => hqm (hq.dvd_of_dvd_pow (hd.trans hJm))
  have hqN : q ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, h.ne_zero⟩
    obtain ⟨k, hk⟩ := hao
    rw [hN, hk]
    exact (dvd_pow_self q (by omega)).mul_right _
  -- The ordinary primes and their rows.
  set F := N.primeFactors.erase q with hF
  have hFN : ∀ p ∈ F, p ∈ N.primeFactors ∧ p ≠ q := fun p hp =>
    ⟨Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp⟩
  have hFm : ∀ p ∈ F, (m ^ 2).factorization p = l - 1 := fun p hp => by
    rw [← hfm p (hFN p hp).2, hexp p (hFN p hp).1 (hFN p hp).2]
  have hFprime : ∀ p ∈ F, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hFN p hp).1
  have hFdvd : ∏ p ∈ F, σ 1 (p ^ (l - 1)) ∣ σ 1 (m ^ 2) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2, Finsupp.prod,
      Nat.support_factorization]
    have hsub : F ⊆ (m ^ 2).primeFactors := fun p hp => by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hFm p hp]
      omega
    calc ∏ p ∈ F, σ 1 (p ^ (l - 1)) = ∏ p ∈ F, σ 1 (p ^ (m ^ 2).factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [hFm p hp]
      _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hinj : Set.InjOn (fun p => σ 1 (p ^ (l - 1))) F := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    have e : σ 1 (x ^ (l - 1)) = σ 1 (y ^ (l - 1)) := hxy
    have hxp := hFprime x hx
    have hyp := hFprime y hy
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (EqExpFullRows.row_lt_row hxp hyp hl1 hlt).ne e
    · exact (EqExpFullRows.row_lt_row hyp hxp hl1 hlt).ne e.symm
  set V := F.image (fun p => σ 1 (p ^ (l - 1))) with hV
  have hVcard : V.card = N.primeFactors.card - 1 := by
    rw [hV, Finset.card_image_of_injOn hinj, hF, Finset.card_erase_of_mem hqN]
  have hVdvd : ∏ n ∈ V, n ∣ q ^ a * J := by
    rw [hV, Finset.prod_image hinj, ← hσ]
    exact hFdvd
  have hn_dvd : ∀ n ∈ V, n ∣ q ^ a * J := fun n hn =>
    (Finset.dvd_prod_of_mem (fun n => n) hn).trans hVdvd
  have hqP : q ∉ J.primeFactors := fun hm' => hqJ (Nat.dvd_of_mem_primeFactors hm')
  have hVsupp : ∀ n ∈ V, 1 < n ∧ ∀ p ∈ n.primeFactors, p = q ∨ p ∈ J.primeFactors := by
    intro n hn
    obtain ⟨x, hx, hxn⟩ := Finset.mem_image.mp hn
    refine ⟨?_, fun t ht => ?_⟩
    · rw [← hxn]
      exact EqExpFullRows.one_lt_sigma_pow (hFprime x hx) (by omega)
    have htp := Nat.prime_of_mem_primeFactors ht
    have htd := Nat.dvd_of_mem_primeFactors ht
    rcases (Nat.Prime.dvd_mul htp).mp (htd.trans (hn_dvd n hn)) with h' | h'
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq htp hq).mp (htp.dvd_of_dvd_pow h'))
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨htp, h', hJ0⟩)
  -- Budgets.
  have hM0 : q ^ a * J ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.ne_zero) hJ0
  have hD0 : ∏ n ∈ V, n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n hn => by
    have := (hVsupp n hn).1
    omega
  have hbud : ∀ t, ∑ n ∈ V, n.factorization t ≤ (q ^ a * J).factorization t := by
    intro t
    have hle := (Nat.factorization_le_iff_dvd hD0 hM0).mpr hVdvd t
    rw [Nat.factorization_prod (fun n hn => by have := (hVsupp n hn).1; omega),
      Finset.sum_apply'] at hle
    exact hle
  have hMq : (q ^ a * J).factorization q = a := by
    rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hJ0, Finsupp.add_apply,
      hq.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hqJ,
      add_zero]
  have hMt : ∀ t ∈ J.primeFactors, (q ^ a * J).factorization t ≤ l - 1 := by
    intro t htJ
    have htq : t ≠ q := fun e => hqP (e ▸ htJ)
    have htp := Nat.prime_of_mem_primeFactors htJ
    have htm2 : t ∣ m ^ 2 := (Nat.dvd_of_mem_primeFactors htJ).trans hJm
    have htN : t ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨htp,
      by rw [hN]; exact htm2.mul_left _, h.ne_zero⟩
    rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hJ0, Finsupp.add_apply,
      hq.factorization_pow, Finsupp.single_apply, ite_eq_right (Ne.symm htq), zero_add]
    calc J.factorization t ≤ (m ^ 2).factorization t :=
          (Nat.factorization_le_iff_dvd hJ0 hm2).mpr hJm t
      _ = l - 1 := by rw [← hfm t htq, hexp t htN htq]
  have hsum : ∑ n ∈ V, (w * n.factorization q + ∑ p ∈ J.primeFactors, n.factorization p) ≤
      w * a + r * (l - 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have h1 : w * ∑ n ∈ V, n.factorization q ≤ w * a :=
      Nat.mul_le_mul_left _ ((hbud q).trans hMq.le)
    have h2 : ∑ p ∈ J.primeFactors, ∑ n ∈ V, n.factorization p ≤
        ∑ _p ∈ J.primeFactors, (l - 1) :=
      Finset.sum_le_sum fun p hp => (hbud p).trans (hMt p hp)
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 : J.primeFactors.card * (l - 1) ≤ r * (l - 1) := Nat.mul_le_mul_right _ hr
    omega
  have hcapV := weighted_row_capacity (q := q) (w := w) (T := T) (r := r) hw hqP hr hVsupp
  rw [← hVcard]
  exact le_trans hcapV (Nat.add_le_add_right hsum _)

/-- Closed value of `capDeficit 1 5 5`. -/
theorem capDeficit_one_five_five : capDeficit 1 5 5 = 325 := by decide +kernel

/-- For equal ordinary exponents `l - 1` (`l` an odd prime; restricted to this family), an
Euler index with at most five prime factors gives `5 (ω(N) - 1) ≤ a + 5 (l - 1) + 325`. The
special exponent and the number of prime factors of the Euler index stay unbounded in general,
and the family is not excluded. Restricted result; no published source was checked; novelty
not verified. -/
theorem card_primeFactors_le_of_small_eulerIndex {N q a m l : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1)
    (hJ : (eulerIndex q a m).primeFactors.card ≤ 5) :
    5 * (N.primeFactors.card - 1) ≤ a + 5 * (l - 1) + 325 := by
  have hb := equal_exponents_full_row_capacity (w := 1) (T := 5) (r := 5) h hq hN hqm hl hl2
    hexp (by norm_num) hJ
  rw [capDeficit_one_five_five, one_mul] at hb
  exact hb

end OddPerfect

#print axioms OddPerfect.equal_exponents_full_row_capacity
#print axioms OddPerfect.capDeficit_one_five_five
#print axioms OddPerfect.card_primeFactors_le_of_small_eulerIndex
