import OddPerfect.EulerPart
import OddPerfect.OmegaSevenFinal
import OddPerfect.MixedRowsThirteen

/-!
# Prime support of the Euler index

An ordinary prime missing from the Euler index contributes its full power to half the divisor
sum of the special component. This gives product and support bounds and shows that a small
enough half divisor sum forces the Euler index to contain all ordinary prime factors. In
particular, the index has at least six prime factors when the special component is `5 ^ 1`,
including under the row hypotheses at `13` and `131`.

These are statements about a hypothetical odd perfect number; nothing is excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma square_part_ne_zero {q m : ℕ} (hqm : ¬ q ∣ m) : m ≠ 0 := by
  rintro rfl
  exact hqm (dvd_zero q)

private lemma special_exponent_ne_zero {N q a m : ℕ} (h : OddPerfect N)
    (hN : N = q ^ a * m ^ 2) : a ≠ 0 := by
  rintro rfl
  exact not_isSquare h ⟨m, by simp [hN, pow_two]⟩

private lemma factorization_at_special {N q a m : ℕ} (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : N.factorization q = a := by
  have hm := square_part_ne_zero hqm
  rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
    Finsupp.smul_apply, hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqm]
  simp

private lemma factorization_at_ordinary_prime {N q a m p : ℕ} (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime) (hpq : p ≠ q) :
    N.factorization p = 2 * m.factorization p := by
  have hm := square_part_ne_zero hqm
  have hpd : ¬ p ∣ q ^ a := fun hd =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))
  rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpd, zero_add,
    pow_two, Nat.factorization_mul hm hm, Finsupp.add_apply, two_mul]

private lemma dvd_of_dvd_square_part {N q a m p : ℕ} (hN : N = q ^ a * m ^ 2)
    (hpm : p ∣ m) : p ∣ N := by
  rw [hN]
  exact (hpm.trans (dvd_pow_self m two_ne_zero)).mul_left _

private lemma primeFactors_euler_form {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    N.primeFactors = insert q m.primeFactors := by
  have hqN : q ∣ N := by
    rw [hN]
    exact (dvd_pow_self q (special_exponent_ne_zero h hN)).mul_right _
  ext p
  rw [Finset.mem_insert]
  constructor
  · intro hpN
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpN
    rw [hN] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with hpq | hpm
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpq))
    · exact Or.inr (Nat.mem_primeFactors.mpr
        ⟨hp, hp.dvd_of_dvd_pow hpm, square_part_ne_zero hqm⟩)
  · rintro (rfl | hpm)
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqN, h.ne_zero⟩
    · obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpm
      exact Nat.mem_primeFactors.mpr ⟨hp, dvd_of_dvd_square_part hN hd, h.ne_zero⟩

private lemma card_primeFactors_euler_form {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    N.primeFactors.card = 1 + m.primeFactors.card := by
  have hqmem : q ∉ m.primeFactors := fun hp => hqm (Nat.dvd_of_mem_primeFactors hp)
  rw [primeFactors_euler_form h hq hN hqm, Finset.card_insert_of_notMem hqmem, Nat.add_comm]

private lemma half_sigma_mul_euler_index {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (σ 1 (q ^ a) / 2) * eulerIndex q a m = m ^ 2 := by
  rw [sigma_special_div_two h hq hN hqm]
  exact (mul_comm _ _).trans (Nat.mul_div_cancel' (eulerIndex_dvd_sq h hq hN hqm))

private lemma half_sigma_ne_zero {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : σ 1 (q ^ a) / 2 ≠ 0 := by
  intro hz
  have he := half_sigma_mul_euler_index h hq hN hqm
  rw [hz, zero_mul] at he
  exact (pow_ne_zero 2 (square_part_ne_zero hqm)) he.symm

private lemma euler_index_ne_zero {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : eulerIndex q a m ≠ 0 := by
  intro hz
  have he := half_sigma_mul_euler_index h hq hN hqm
  rw [hz, mul_zero] at he
  exact (pow_ne_zero 2 (square_part_ne_zero hqm)) he.symm

private lemma factorization_half_sigma_of_not_dvd_index {N q a m p : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime) (hpq : p ≠ q)
    (hpJ : ¬ p ∣ eulerIndex q a m) : (σ 1 (q ^ a) / 2).factorization p = N.factorization p := by
  have hm := square_part_ne_zero hqm
  have he := congrArg (fun n : ℕ => n.factorization p) (half_sigma_mul_euler_index h hq hN hqm)
  change ((σ 1 (q ^ a) / 2) * eulerIndex q a m).factorization p = (m ^ 2).factorization p at he
  rw [Nat.factorization_mul (half_sigma_ne_zero h hq hN hqm) (euler_index_ne_zero h hq hN hqm),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpJ, add_zero,
    pow_two, Nat.factorization_mul hm hm, Finsupp.add_apply, ← two_mul] at he
  exact he.trans (factorization_at_ordinary_prime hq hN hqm hp hpq).symm

/-- An ordinary prime absent from the Euler index contributes its full power to half the special
divisor sum. -/
theorem pow_factorization_dvd_half_sigma_special {N q a m p : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime) (hpm : p ∣ m)
    (hpJ : ¬ p ∣ eulerIndex q a m) : p ^ N.factorization p ∣ σ 1 (q ^ a) / 2 := by
  have hpq : p ≠ q := fun he => hqm (he ▸ hpm)
  rw [hp.pow_dvd_iff_le_factorization (half_sigma_ne_zero h hq hN hqm),
    factorization_half_sigma_of_not_dvd_index h hq hN hqm hp hpq hpJ]

private lemma coprime_finset_prod {s : Finset ℕ} {f : ℕ → ℕ} {x : ℕ}
    (hc : ∀ i ∈ s, Nat.Coprime x (f i)) : Nat.Coprime x (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (hc i (Finset.mem_insert_self i s)).mul_right
        (ih fun j hj => hc j (Finset.mem_insert_of_mem hj))

private lemma finset_prod_dvd_of_pairwise_coprime {s : Finset ℕ} {f : ℕ → ℕ} {b : ℕ}
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hd : ∀ i ∈ s, f i ∣ b) : (∏ i ∈ s, f i) ∣ b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hci := Finset.mem_insert_self i s
      have hcop : Nat.Coprime (f i) (∏ j ∈ s, f j) := by
        apply coprime_finset_prod
        intro j hj
        exact hc i hci j (Finset.mem_insert_of_mem hj) (fun hij => hi (hij.symm ▸ hj))
      rw [Finset.prod_insert hi]
      exact hcop.mul_dvd_of_dvd_of_dvd (hd i hci)
        (ih (fun j hj k hk hjk => hc j (Finset.mem_insert_of_mem hj)
          k (Finset.mem_insert_of_mem hk) hjk) (fun j hj => hd j (Finset.mem_insert_of_mem hj)))

/-- The product of the full powers of ordinary primes absent from the Euler index divides half
the special divisor sum. -/
theorem prod_pow_factorization_dvd_half_sigma_special {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    ∏ p ∈ m.primeFactors \ (eulerIndex q a m).primeFactors, p ^ N.factorization p ∣
      σ 1 (q ^ a) / 2 := by
  apply finset_prod_dvd_of_pairwise_coprime
  · intro p hp r hr hpr
    have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have hr' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
    have hc : Nat.Coprime p r := hp'.coprime_iff_not_dvd.mpr fun hd =>
      hpr ((Nat.prime_dvd_prime_iff_eq hp' hr').mp hd)
    exact hc.pow _ _
  · intro p hp
    obtain ⟨hpm, hpJ⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hpm
    exact pow_factorization_dvd_half_sigma_special h hq hN hqm hp' hd fun hdJ =>
      hpJ (Nat.mem_primeFactors.mpr ⟨hp', hdJ, euler_index_ne_zero h hq hN hqm⟩)

/-- The Euler index and the prime factors with even exponents in half the special divisor sum
account for all ordinary prime factors. -/
theorem card_primeFactors_le_eulerIndex_add_half_sigma {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    N.primeFactors.card ≤ 1 + (eulerIndex q a m).primeFactors.card +
      ((σ 1 (q ^ a) / 2).primeFactors.filter
        fun p => Even ((σ 1 (q ^ a) / 2).factorization p)).card := by
  let H := σ 1 (q ^ a) / 2
  let J := eulerIndex q a m
  let F := H.primeFactors.filter fun p => Even (H.factorization p)
  have hH0 : H ≠ 0 := half_sigma_ne_zero h hq hN hqm
  have hJ0 : J ≠ 0 := euler_index_ne_zero h hq hN hqm
  have hsub : m.primeFactors ⊆ J.primeFactors ∪ F := by
    intro p hpm
    by_cases hpJ : p ∈ J.primeFactors
    · exact Finset.mem_union.mpr (Or.inl hpJ)
    · obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.mp hpm
      have hpq : p ≠ q := fun he => hqm (he ▸ hd)
      have hdJ : ¬ p ∣ J := fun hdJ => hpJ (Nat.mem_primeFactors.mpr ⟨hp, hdJ, hJ0⟩)
      have hval : H.factorization p = 2 * m.factorization p :=
        (factorization_half_sigma_of_not_dvd_index h hq hN hqm hp hpq hdJ).trans
          (factorization_at_ordinary_prime hq hN hqm hp hpq)
      have he := (hp.dvd_iff_one_le_factorization hm).mp hd
      have hpH := (hp.dvd_iff_one_le_factorization hH0).mpr (by rw [hval]; omega)
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨?_, ?_⟩))
      · exact Nat.mem_primeFactors.mpr ⟨hp, hpH, hH0⟩
      · exact ⟨m.factorization p, by rw [hval, two_mul]⟩
  change N.primeFactors.card ≤ 1 + J.primeFactors.card + F.card
  rw [card_primeFactors_euler_form h hq hN hqm, add_assoc]
  exact Nat.add_le_add_left ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)) 1

/-- If half the special divisor sum is below `3 ^ E` and every ordinary exponent is at least
`E`, the Euler index contains every ordinary prime factor. -/
theorem primeFactors_eulerIndex_eq_of_half_sigma_lt {N q a m E : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hE : ∀ p ∈ N.primeFactors, p ≠ q → E ≤ N.factorization p)
    (hH : σ 1 (q ^ a) / 2 < 3 ^ E) : (eulerIndex q a m).primeFactors = m.primeFactors := by
  apply le_antisymm
  · intro p hpJ
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpJ
    have hpm := hp.dvd_of_dvd_pow (hd.trans (eulerIndex_dvd_sq h hq hN hqm))
    exact Nat.mem_primeFactors.mpr ⟨hp, hpm, square_part_ne_zero hqm⟩
  · intro p hpm
    by_contra hpJ
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpm
    have hpq : p ≠ q := fun he => hqm (he ▸ hd)
    have hdJ : ¬ p ∣ eulerIndex q a m := fun hdJ =>
      hpJ (Nat.mem_primeFactors.mpr ⟨hp, hdJ, euler_index_ne_zero h hq hN hqm⟩)
    have hdN := dvd_of_dvd_square_part hN hd
    have hpN := Nat.mem_primeFactors.mpr ⟨hp, hdN, h.ne_zero⟩
    have hp2 : p ≠ 2 := fun he => h.not_two_dvd (he ▸ hdN)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hle : 3 ^ E ≤ σ 1 (q ^ a) / 2 := calc
      3 ^ E ≤ p ^ E := Nat.pow_le_pow_left hp3 E
      _ ≤ p ^ N.factorization p := Nat.pow_le_pow_right hp.pos (hE p hpN hpq)
      _ ≤ σ 1 (q ^ a) / 2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (half_sigma_ne_zero h hq hN hqm))
        (pow_factorization_dvd_half_sigma_special h hq hN hqm hp hd hdJ)
    exact (not_le_of_gt hH) hle

/-- The small half divisor sum criterion forces at least six prime factors in the Euler index. -/
theorem six_le_card_primeFactors_eulerIndex_of_half_sigma_lt {N q a m E : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hE : ∀ p ∈ N.primeFactors, p ≠ q → E ≤ N.factorization p)
    (hH : σ 1 (q ^ a) / 2 < 3 ^ E) : 6 ≤ (eulerIndex q a m).primeFactors.card := by
  rw [primeFactors_eulerIndex_eq_of_half_sigma_lt h hq hN hqm hE hH]
  have hcard := seven_le_card_primeFactors h
  rw [card_primeFactors_euler_form h hq hN hqm] at hcard
  omega

private lemma two_le_ordinary_exponent {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    ∀ p ∈ N.primeFactors, p ≠ q → 2 ≤ N.factorization p := by
  intro p hpN hpq
  rw [primeFactors_euler_form h hq hN hqm, Finset.mem_insert] at hpN
  obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.mp (hpN.resolve_left hpq)
  have he := (hp.dvd_iff_one_le_factorization hm).mp hd
  rw [factorization_at_ordinary_prime hq hN hqm hp hpq]
  omega

private lemma half_sigma_five_lt : σ 1 ((5 : ℕ) ^ 1) / 2 < 3 ^ 2 := by
  rw [sigma_one_apply_prime_pow Nat.prime_five]
  decide

/-- With special component `5 ^ 1`, the Euler index contains every ordinary prime factor. -/
theorem primeFactors_eulerIndex_eq_of_special_five_one {N m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ 1 * m ^ 2) (hm : ¬ 5 ∣ m) :
    (eulerIndex 5 1 m).primeFactors = m.primeFactors := by
  exact primeFactors_eulerIndex_eq_of_half_sigma_lt h Nat.prime_five hN hm
    (two_le_ordinary_exponent h Nat.prime_five hN hm) half_sigma_five_lt

/-- With special component `5 ^ 1`, the Euler index has at least six prime factors. -/
theorem six_le_card_primeFactors_eulerIndex_of_special_five_one {N m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ 1 * m ^ 2) (hm : ¬ 5 ∣ m) : 6 ≤ (eulerIndex 5 1 m).primeFactors.card := by
  exact six_le_card_primeFactors_eulerIndex_of_half_sigma_lt h Nat.prime_five hN hm
    (two_le_ordinary_exponent h Nat.prime_five hN hm) half_sigma_five_lt

/-- Under the row hypotheses at `13` and `131`, the Euler index has at least six prime factors. -/
theorem six_le_card_primeFactors_eulerIndex_of_rows_thirteen {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (h13 : 3 ∣ N.factorization 13 + 1) (h131 : 5 ∣ N.factorization 131 + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  have h5 := factorization_five_eq_one_of_rows_thirteen h h13 h131
  have hq5 : q = 5 := by
    by_contra hq5
    have hfac := factorization_at_ordinary_prime hq hN hqm Nat.prime_five (Ne.symm hq5)
    omega
  subst q
  have ha : a = 1 := (factorization_at_special hq hN hqm).symm.trans h5
  subst a
  exact six_le_card_primeFactors_eulerIndex_of_special_five_one h hN hqm

end OddPerfect

#print axioms OddPerfect.pow_factorization_dvd_half_sigma_special
#print axioms OddPerfect.prod_pow_factorization_dvd_half_sigma_special
#print axioms OddPerfect.card_primeFactors_le_eulerIndex_add_half_sigma
#print axioms OddPerfect.primeFactors_eulerIndex_eq_of_half_sigma_lt
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_half_sigma_lt
#print axioms OddPerfect.primeFactors_eulerIndex_eq_of_special_five_one
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_five_one
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_rows_thirteen
