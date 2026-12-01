import OddPerfect.CommonIndexCountReceivers

/-!
# Size bounds from common index counting certificates

Size statements inside the common index family. A common index prime is not known to exist
for an odd perfect number; these are not lower bounds for odd perfect numbers in general and
the family is not excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect.EqCount

private lemma two_mul_add_one_le_of_prime_mod {l r : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (hr : r.Prime) (hodd : Odd r) (hmod : r % l = 1) : 2 * l + 1 ≤ r := by
  have hquot (t : ℕ) (ht : l * t + 1 = r) : 2 ≤ t := by
    by_contra hsmall
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with hzero | hone
    · rw [hzero, mul_zero] at ht
      have := hr.two_le
      omega
    · rw [hone, mul_one] at ht
      have hrem := Nat.odd_iff.mp hodd
      have hd : 2 ∣ l := ⟨l / 2, by omega⟩
      exact hl2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp hd).symm
  have hsplit := Nat.div_add_mod r l
  rw [hmod] at hsplit
  calc
    2 * l + 1 = l * 2 + 1 := by rw [Nat.mul_comm 2 l]
    _ ≤ l * (r / l) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left l (hquot _ hsplit)) 1
    _ = r := hsplit

private lemma size_coprime_prod {s : Finset ℕ} {f : ℕ → ℕ} {x : ℕ}
    (hc : ∀ i ∈ s, Nat.Coprime x (f i)) : Nat.Coprime x (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hc i (Finset.mem_insert_self i s)).mul_right
      (ih fun j hj => hc j (Finset.mem_insert_of_mem hj))

private lemma size_prod_dvd_of_pairwise_coprime {s : Finset ℕ} {f : ℕ → ℕ} {b : ℕ}
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hd : ∀ i ∈ s, f i ∣ b) : (∏ i ∈ s, f i) ∣ b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hci := Finset.mem_insert_self i s
    have hcop : Nat.Coprime (f i) (∏ j ∈ s, f j) := by
      apply size_coprime_prod
      intro j hj
      exact hc i hci j (Finset.mem_insert_of_mem hj) (fun hij => hi (hij.symm ▸ hj))
    rw [Finset.prod_insert hi]
    exact hcop.mul_dvd_of_dvd_of_dvd (hd i hci)
      (ih (fun j hj k hk hjk => hc j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk) hjk) (fun j hj => hd j (Finset.mem_insert_of_mem hj)))

/-- An accepted certificate bounds the size of `N` through the ordinary prime powers
arising from Euler index primes congruent to `1` modulo `l`.

Restricted result; no published source was checked; novelty not verified. -/
theorem pow_le_of_checkCert {l : ℕ} {pc : List (ℕ × ℕ × List ℕ)}
    {main : List (ℕ × ℕ × ℕ)} {cases : List (ℕ × List (ℕ × ℕ × ℕ))}
    (hc : checkCert l pc main cases = true) {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) (hlq : l ≠ q) :
    (2 * l + 1) ^ (l * (l - 1)) ≤ N := by
  let F := (eulerIndex q a m).primeFactors.filter fun r => r % l = 1
  obtain ⟨hl, hl2⟩ := checkCert_prime hc
  have hcard : l ≤ F.card := le_card_filter_eulerIndex_of_checkCert hc h hq hN hqm hdiv hlq
  have hdata (r : ℕ) (hr : r ∈ F) : r.Prime ∧ r ∈ N.primeFactors ∧ r ≠ q := by
    have hrJ := (Finset.mem_filter.mp hr).1
    have hrP := Nat.prime_of_mem_primeFactors hrJ
    have hrm2 := (Nat.dvd_of_mem_primeFactors hrJ).trans (eulerIndex_dvd_sq h hq hN hqm)
    have hrN : r ∣ N := by
      rw [hN]
      exact hrm2.mul_left _
    have hrq : r ≠ q := by
      intro heq
      apply hqm
      rw [← heq]
      exact hrP.dvd_of_dvd_pow hrm2
    exact ⟨hrP, Nat.mem_primeFactors.mpr ⟨hrP, hrN, h.ne_zero⟩, hrq⟩
  have hfactor (r : ℕ) (hr : r ∈ F) :
      (2 * l + 1) ^ (l - 1) ≤ r ^ N.factorization r := by
    obtain ⟨hrP, hrN, hrq⟩ := hdata r hr
    have hodd := h.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrN)
    have hbase := two_mul_add_one_le_of_prime_mod hl hl2 hrP hodd (Finset.mem_filter.mp hr).2
    have hexp := Nat.le_of_dvd (Nat.succ_pos _) (hdiv r hrN hrq)
    exact (Nat.pow_le_pow_left hbase (l - 1)).trans
      (Nat.pow_le_pow_right hrP.pos (by omega))
  have hprod : (∏ r ∈ F, r ^ N.factorization r) ∣ N := by
    apply size_prod_dvd_of_pairwise_coprime
    · intro r hr s hs hrs
      have hrP := (hdata r hr).1
      have hsP := (hdata s hs).1
      have hcop : Nat.Coprime r s := hrP.coprime_iff_not_dvd.mpr fun hd =>
        hrs ((Nat.prime_dvd_prime_iff_eq hrP hsP).mp hd)
      exact hcop.pow _ _
    · intro r hr
      have hrP := (hdata r hr).1
      exact (hrP.pow_dvd_iff_le_factorization h.ne_zero).mpr le_rfl
  calc
    (2 * l + 1) ^ (l * (l - 1)) = ((2 * l + 1) ^ (l - 1)) ^ l := by
      rw [Nat.mul_comm l (l - 1), pow_mul]
    _ ≤ ((2 * l + 1) ^ (l - 1)) ^ F.card :=
      Nat.pow_le_pow_right (pow_pos (by omega) _) hcard
    _ = ∏ _r ∈ F, (2 * l + 1) ^ (l - 1) := by rw [Finset.prod_const]
    _ ≤ ∏ r ∈ F, r ^ N.factorization r := Finset.prod_le_prod hfactor
    _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero h.ne_zero) hprod

end OddPerfect.EqCount

namespace OddPerfect

/-- Each of the fourteen counting certificates gives the size bound when the common index
prime differs from the special prime.

Restricted result; no published source was checked; novelty not verified. -/
theorem pow_le_of_common_index_of_count_of_ne {N q a m l : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l ∈ [61, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    (2 * l + 1) ^ (l * (l - 1)) ≤ N := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EqCount.pow_le_of_checkCert EqCount.check61 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check71 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check73 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check79 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check83 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check89 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check97 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check101 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check103 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check107 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check109 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check113 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check127 h hq hN hqm hdiv hlq
  · exact EqCount.pow_le_of_checkCert EqCount.check131 h hq hN hqm hdiv hlq

end OddPerfect

#print axioms OddPerfect.EqCount.pow_le_of_checkCert
#print axioms OddPerfect.pow_le_of_common_index_of_count_of_ne
