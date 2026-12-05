import OddPerfect.ExceptionIndexBound
import OddPerfect.CoreValuation
import OddPerfect.IndexCoreMass

/-!
# The special prime as an index prime

Setting: N = q^a m^2 odd perfect with special prime q, D the index core (it keeps from every
ordinary prime power p^e the power p^(t − 1), t the part of e + 1 prime to q), C = σ(D) and
c the valuation of C at q, so c ≤ a. Suppose q divides e + 1 for at least one ordinary
exponent e. Then q is bounded in terms of ω(D) and a − c: with d ≥ ω(D) and
w ≥ max(1, ω(D) + (a − c)), q < 4 w^2 (2d + w + 3) 2^(2d + w + 2) + 2. Read the other way: if
q is at least this number, then no ordinary index is divisible by q, D = m^2 and c = a.
The proof applies the bound on an index prime of `ExceptionIndexBound` at l = q: an ordinary
prime whose index is prime to q divides D, and a prime factor of N that is 1 modulo q
either divides D or adds at least 1 to a − c. Neither ω(D) nor a − c is bounded here; a
necessary condition only, nothing is excluded. No published source was checked; novelty not
verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma sib_ordCompl_eq_self_of_factorization_eq_zero {q n : ℕ}
    (hq : q.Prime) (hz : n.factorization q = 0) : ordCompl[q] n = n := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos (n.factorization q))
  calc
    _ = n := Nat.ordProj_mul_ordCompl_eq_self n q
    _ = _ := by rw [hz, pow_zero, one_mul]

/-- The number of ordinary primes whose index is not divisible by `q` is at most the number
of prime factors of the index core.
No published source was checked; novelty not verified. -/
theorem card_filter_not_special_dvd_le_card_primeFactors_indexCore {N q : ℕ} (hq : q.Prime) :
    ((N.primeFactors.erase q).filter (fun p => ¬ q ∣ N.factorization p + 1)).card ≤
      (indexCore N q).primeFactors.card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp', hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp'
  have he : N.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hpN
  have hD := factorization_indexCore_add_one (N := N) hpq
  rw [sib_ordCompl_eq_self_of_factorization_eq_zero hq
    (Nat.factorization_eq_zero_of_not_dvd hn)] at hD
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  omega

/-- The number of prime factors of `N` that are one modulo `q` is at most the number of
prime factors of the index core plus the sum of the active index valuations at `q`.
No published source was checked; novelty not verified. -/
theorem card_filter_mod_special_le_card_primeFactors_indexCore_add_sum {N q : ℕ}
    (hq : q.Prime) :
    (N.primeFactors.filter (fun s => s % q = 1)).card ≤
      (indexCore N q).primeFactors.card +
        ∑ p ∈ activePrimes N q, (N.factorization p + 1).factorization q := by
  let A := (activePrimes N q).filter (fun p => 1 ≤ (N.factorization p + 1).factorization q)
  have hsub : N.primeFactors.filter (fun s => s % q = 1) ⊆
      (indexCore N q).primeFactors ∪ A := by
    intro s hs
    obtain ⟨hsN, hsmod⟩ := Finset.mem_filter.mp hs
    by_cases hsD : s ∈ (indexCore N q).primeFactors
    · exact Finset.mem_union.mpr (Or.inl hsD)
    · have hsq : s ≠ q := by
        rintro rfl
        simp at hsmod
      have hf : (indexCore N q).factorization s = 0 := by
        by_contra hne
        apply hsD
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hne
      have ht : ordCompl[q] (N.factorization s + 1) = 1 := by
        rw [← factorization_indexCore_add_one (N := N) hsq, hf]
      have hj : 1 ≤ (N.factorization s + 1).factorization q := by
        by_contra hn
        have he := sib_ordCompl_eq_self_of_factorization_eq_zero hq
          (show (N.factorization s + 1).factorization q = 0 by omega)
        have hs0 : N.factorization s ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]
          exact hsN
        omega
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨?_, hj⟩))
      unfold activePrimes
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hsq, hsN⟩, ?_⟩
      rwa [ht, pow_one]
  have hA : A.card ≤ ∑ p ∈ activePrimes N q, (N.factorization p + 1).factorization q := by
    calc
      A.card = ∑ _p ∈ A, (1 : ℕ) := by rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ p ∈ A, (N.factorization p + 1).factorization q :=
        Finset.sum_le_sum fun _ hp => (Finset.mem_filter.mp hp).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  calc
    (N.primeFactors.filter (fun s => s % q = 1)).card
        ≤ ((indexCore N q).primeFactors ∪ A).card := Finset.card_le_card hsub
    _ ≤ (indexCore N q).primeFactors.card + A.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left hA _

/-- If the special prime divides an ordinary index, it is strictly below the stated bound
in terms of upper bounds on the size of the core support and the remaining valuation.
No published source was checked; novelty not verified. -/
theorem special_lt_of_special_dvd_index {N q a m d w : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hcov : ∃ p ∈ N.primeFactors, p ≠ q ∧ q ∣ N.factorization p + 1)
    (hd : (indexCore N q).primeFactors.card ≤ d)
    (hw : (indexCore N q).primeFactors.card + (a - (σ 1 (indexCore N q)).factorization q) ≤ w)
    (hw1 : 1 ≤ w) :
    q < 4 * w ^ 2 * ((2 * d + w + 3) * 2 ^ (2 * d + w + 2)) + 2 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 := (special_mod_four h hq (hqa ▸ ha)).1
  have hq2 : q ≠ 2 := by omega
  have hsum : (∑ p ∈ activePrimes N q, (N.factorization p + 1).factorization q) =
      a - (σ 1 (indexCore N q)).factorization q := by
    have hmass := special_exponent_eq_add_sum h hq hN hqm
    omega
  have hW := card_filter_mod_special_le_card_primeFactors_indexCore_add_sum (N := N) hq
  rw [hsum] at hW
  exact index_lt_of_exceptions_of_receivers_explicit h hq hN hqm hq hq2
    ((card_filter_not_special_dvd_le_card_primeFactors_indexCore (N := N) hq).trans hd)
    (hW.trans hw) hw1 hcov

/-- At or above the stated bound, the index core equals the square part and its divisor sum
has valuation at the special prime equal to the special exponent.
No published source was checked; novelty not verified. -/
theorem indexCore_eq_sq_of_le_special {N q a m d w : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hd : (indexCore N q).primeFactors.card ≤ d)
    (hw : (indexCore N q).primeFactors.card + (a - (σ 1 (indexCore N q)).factorization q) ≤ w)
    (hw1 : 1 ≤ w)
    (hbig : 4 * w ^ 2 * ((2 * d + w + 3) * 2 ^ (2 * d + w + 2)) + 2 ≤ q) :
    indexCore N q = m ^ 2 ∧ (σ 1 (indexCore N q)).factorization q = a := by
  have hno : ∀ p ∈ N.primeFactors.erase q, ¬ q ∣ N.factorization p + 1 := by
    intro p hp hpdiv
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
    exact (not_lt_of_ge hbig)
      (special_lt_of_special_dvd_index h hq hN hqm ⟨p, hpN, hpq, hpdiv⟩ hd hw hw1)
  constructor
  · rw [indexCore, sq_eq_ordinary_prod h hq hN hqm]
    refine Finset.prod_congr rfl fun p hp => ?_
    have ht := sib_ordCompl_eq_self_of_factorization_eq_zero hq
      (Nat.factorization_eq_zero_of_not_dvd (hno p hp))
    simp [ht]
  · have hs : (∑ p ∈ activePrimes N q, (N.factorization p + 1).factorization q) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hp' : p ∈ N.primeFactors.erase q := (Finset.mem_filter.mp hp).1
      exact Nat.factorization_eq_zero_of_not_dvd (hno p hp')
    have ha := special_exponent_eq_add_sum h hq hN hqm
    rw [hs, add_zero] at ha
    exact ha.symm

end OddPerfect

#print axioms OddPerfect.card_filter_not_special_dvd_le_card_primeFactors_indexCore
#print axioms OddPerfect.card_filter_mod_special_le_card_primeFactors_indexCore_add_sum
#print axioms OddPerfect.special_lt_of_special_dvd_index
#print axioms OddPerfect.indexCore_eq_sq_of_le_special
