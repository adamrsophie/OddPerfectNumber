import OddPerfect.CommonIndexUniform
import OddPerfect.EulerIndexDebit

/-!
# Four prime factors in the Euler index

Setting: N = q^a m^2 odd perfect and a prime l that
divides e + 1 for every ordinary exponent e. A common index prime is not known to exist for
an odd perfect number; the number of prime factors of the Euler index stays unbounded above
and the family is not excluded. Not covered by the bound four: q = l and q = 1 modulo l.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem unf_small_special_witness {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hq29 : q < 29) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ 7 ∧ p ∣ q + 1 ∧ q ^ (p - 1) ≤ 17 ^ 6 := by
  have hqcases : q = 5 ∨ q = 13 ∨ q = 17 := by
    have hq2 := hq.two_le
    interval_cases q
    all_goals
      first
      | decide
      | omega
      | exfalso
        revert hq
        decide
  rcases hqcases with rfl | rfl | rfl
  · exact ⟨3, Nat.prime_three, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, Nat.prime_three, by decide, by decide, by decide, by norm_num⟩

private theorem unf_false_of_two_nonreceivers {N q a m l p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl37 : 37 ≤ l) (hlq : l ≠ q) (hq1 : q % l ≠ 1)
    (hdiv : ∀ t ∈ N.primeFactors, t ≠ q → l ∣ N.factorization t + 1)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpl : p < l) (hpJ : p ∣ eulerIndex q a m)
    (hk : (eulerIndex q a m).primeFactors.card ≤ 3) : False := by
  let J := eulerIndex q a m
  let R := J.primeFactors.filter (fun r => r % l = 1)
  change J.primeFactors.card ≤ 3 at hk
  have hJ3 : 3 ≤ J := three_le_eulerIndex h hq hN hqm
  have hJ0 : J ≠ 0 := by omega
  have hlJ : l ∣ J := dvd_eulerIndex_of_common_index h hq hN hqm hl hl37 hlq hdiv
  have hlmem : l ∈ J.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlJ, hJ0⟩
  have hpmem : p ∈ J.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpJ, hJ0⟩
  have hperase : p ∈ J.primeFactors.erase l := Finset.mem_erase.mpr ⟨ne_of_lt hpl, hpmem⟩
  have hR : ∀ r ∈ R, r.Prime ∧ r ≠ l := by
    intro r hr
    obtain ⟨hrJ, hrmod⟩ := Finset.mem_filter.mp hr
    refine ⟨Nat.prime_of_mem_primeFactors hrJ, ?_⟩
    intro he
    rw [he, Nat.mod_self] at hrmod
    exact (by decide : (0 : ℕ) ≠ 1) hrmod
  have hRsub : R ⊆ (J.primeFactors.erase l).erase p := by
    intro r hr
    obtain ⟨hrJ, hrmod⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨(hR r hr).2, hrJ⟩⟩
    intro he
    rw [he, Nat.mod_eq_of_lt hpl] at hrmod
    omega
  have hRw : R.card ≤ 1 := by
    have hsub := Finset.card_le_card hRsub
    have hlcard := Finset.card_erase_add_one hlmem
    have hpcard := Finset.card_erase_add_one hperase
    omega
  obtain ⟨D, hD1, hD, ht⟩ := exists_shell_parameter_one hl37
  refine false_of_receivers_of_head_tail (w := 1) h hq hN hqm hl (by omega) R hR hRw
    (by decide) (by decide) hD1 hD ht ?_ (by omega)
  intro t htN htq s hs hd
  by_cases hsl : s = l
  · exact Or.inl hsl
  have hg : EqSupport.Good N q t :=
    ⟨Nat.prime_of_mem_primeFactors htN, Nat.dvd_of_mem_primeFactors htN, htq⟩
  have hσ : s ∣ σ 1 (t ^ (l - 1)) := by
    rwa [sigma_one_apply_prime_pow hg.1, Nat.sub_add_cancel hl.one_lt.le]
  have hmod := (prime_dvd_sigma_prime_pow_of_prime_length hg.1 hs hl hσ).resolve_left hsl
  have hsq : s ≠ q := fun he => hq1 (he ▸ hmod)
  have hrow := EqSupport.row_dvd_common h hq hN hqm hl hdiv hg
  have hsplit := (Nat.Prime.dvd_mul hs).mp (hσ.trans hrow)
  have hsJ : s ∣ J := hsplit.resolve_left fun hpow =>
    hsq ((Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hpow))
  exact Or.inr (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hs, hsJ, hJ0⟩, hmod⟩)

/-- A common index prime `l ≥ 137` distinct from the special prime `q` forces at least four
prime factors in the Euler index when `q % l ≠ 1`.

Restricted result; no published source was checked; novelty not verified. -/
theorem four_le_card_primeFactors_eulerIndex_of_common_index_of_mod_ne_one
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl137 : 137 ≤ l) (hlq : l ≠ q) (hq1 : q % l ≠ 1)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    4 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hq29 : 29 ≤ q
  · exact four_le_card_primeFactors_eulerIndex_of_common_index_of_special_mod_ne_one
      h hq hN hqm hl hl137 hlq hq1 hq29 hdiv
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hq4 := (special_mod_four h hq hodd).1
  obtain ⟨p, hp, hp3, hp7, hpq1, hpbound⟩ := unf_small_special_witness hq hq4 (by omega)
  obtain ⟨hpN, hpq⟩ := mem_primeFactors_of_dvd_special_succ h hq hodd hp (by omega) hpq1
  have hpm : p ∣ m := by
    have hd := Nat.dvd_of_mem_primeFactors hpN
    rw [hN] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with hpqa | hpm2
    · exact (hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpqa))).elim
    · exact hp.dvd_of_dvd_pow hpm2
  have hv : 136 ≤ N.factorization p := by
    have hle := Nat.le_of_dvd (Nat.succ_pos _) (hdiv p hpN hpq)
    omega
  by_contra hcard
  have hk : (eulerIndex q a m).primeFactors.card ≤ 3 := by omega
  have hpow : q ^ (p - 1) ≤ p ^ (N.factorization p - 3) := calc
    q ^ (p - 1) ≤ 17 ^ 6 := hpbound
    _ ≤ 3 ^ 16 := by norm_num
    _ ≤ 3 ^ (N.factorization p - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ p ^ (N.factorization p - 3) := Nat.pow_le_pow_left hp3 _
  have hpJ := dvd_eulerIndex_of_special_pow_pred_le h hq hN hqm hp hpm hk hpow
  exact unf_false_of_two_nonreceivers h hq hN hqm hl (by omega) hlq hq1 hdiv
    hp hp3 (by omega) hpJ hk

/-- A common index prime `l ≥ 137` larger than the special prime forces at least four prime
factors in the Euler index.

Restricted result; no published source was checked; novelty not verified. -/
theorem four_le_card_primeFactors_eulerIndex_of_common_index_of_special_lt
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl137 : 137 ≤ l) (hql : q < l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    4 ≤ (eulerIndex q a m).primeFactors.card := by
  have hq1 : q % l ≠ 1 := by
    rw [Nat.mod_eq_of_lt hql]
    exact hq.ne_one
  exact four_le_card_primeFactors_eulerIndex_of_common_index_of_mod_ne_one
    h hq hN hqm hl hl137 (ne_of_gt hql) hq1 hdiv

end OddPerfect

#print axioms
  OddPerfect.four_le_card_primeFactors_eulerIndex_of_common_index_of_mod_ne_one
#print axioms OddPerfect.four_le_card_primeFactors_eulerIndex_of_common_index_of_special_lt
