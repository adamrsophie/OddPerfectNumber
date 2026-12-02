import OddPerfect.CommonIndexSixBridge
import OddPerfect.IntervalSearch

/-!
Setting: N = q^a m^2 odd perfect, J the Euler index, l a
prime at least 337 dividing e + 1 for every ordinary exponent e. A checker for single primes
l and a theorem for every l from 24092: J has at least six prime factors. A common index
prime is not known to exist for an odd perfect number; nothing is excluded here.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

open OddPerfect.IntervalSearch

/-- The head test for one prime `l` with shell parameter `D`, cutoff `B = 3 ^ e` and a lower
bound `Qb` for the special prime. -/
def headCheck (l D e Qb : ℕ) : Bool :=
  decide (1 ≤ D) && decide (10 * D ≤ l - 2) && decide (l < (D + 2) * (D + 1) / 2) &&
    decide ((3 ^ e) ^ (5 * D) ≤ 3 ^ (l - 2)) && decide (Qb ^ 78 ≤ 79 ^ (l - 6)) &&
    decide (7 ≤ 3 ^ e) && decide (2 ≤ Qb) &&
    (if l ≤ 3 ^ e then
      search (2 * (3 ^ e - 6) * (Qb - 1)) ((3 ^ e - 1) * Qb) (2 * 2 ^ 540) ((2 ^ 90 - 1) ^ 6)
        (3 ^ e) l 5000 true 4 3 l (l - 1)
    else
      search (2 * (3 ^ e - 6) * (Qb - 1)) ((3 ^ e - 1) * Qb) (2 * 2 ^ 540 * (l - 1))
        ((2 ^ 90 - 1) ^ 6 * l) (3 ^ e) l 5000 true 5 3 1 1)

private theorem shell_choose (D : ℕ) : (D + 2).choose D = (D + 2) * (D + 1) / 2 := by
  have hsym : (D + 2).choose D = (D + 2).choose 2 := by
    apply Nat.choose_symm_add
  rw [hsym, Nat.choose_two_right, show D + 2 - 1 = D + 1 by omega]

private theorem head_admissible {N q B skip t : ℕ} (h2 : 2 ∉ N.primeFactors.erase q)
    (ht : t ∈ (N.primeFactors.erase q).filter (fun p => p ≤ B)) (hne : t ≠ skip) :
    3 ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true := by
  obtain ⟨hord, hB⟩ := Finset.mem_filter.mp ht
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hord).2
  have ht2 : t ≠ 2 := fun he => h2 (he ▸ hord)
  have ht3 : 3 ≤ t := by
    have := hp.two_le
    omega
  have hnd : ¬ 2 ∣ t := fun hd =>
    ht2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  exact ⟨ht3, hB, Nat.odd_iff.mpr (by omega), adm_of_prime hp hne⟩

private theorem upper_den_pos : 0 < ((2 ^ 90 - 1) ^ 6 : ℕ) := by
  have hpow : (2 : ℕ) ^ 1 ≤ 2 ^ 90 :=
    Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by decide : 1 ≤ (90 : ℕ))
  rw [pow_one] at hpow
  exact pow_pos (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hpow)) 6

private theorem two_mul_upper_den_le : 2 * ((2 ^ 90 - 1) ^ 6) ≤ (2 * 2 ^ 540 : ℕ) := calc
  _ ≤ 2 * ((2 : ℕ) ^ 90) ^ 6 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.sub_le _ _) 6)
  _ = 2 * 2 ^ 540 := congrArg (fun x : ℕ => 2 * x) <|
    (pow_mul (2 : ℕ) 90 6).symm.trans
      (congrArg (fun k : ℕ => (2 : ℕ) ^ k) (show 90 * 6 = 540 by decide))

/-- A successful head check forces at least six prime factors of the Euler index.

Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_headCheck {N q a m l D e Qb : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hc : headCheck l D e Qb = true) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hnot
  have hk : (eulerIndex q a m).primeFactors.card ≤ 5 := by omega
  let B : ℕ := 3 ^ e
  let Ln := 2 * (B - 6) * (Qb - 1)
  let Ld := (B - 1) * Qb
  let UN : ℕ := 2 * 2 ^ 540
  let UD : ℕ := (2 ^ 90 - 1) ^ 6
  unfold headCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hchecks : 1 ≤ D ∧ 10 * D ≤ l - 2 ∧ l < (D + 2) * (D + 1) / 2 ∧
      B ^ (5 * D) ≤ 3 ^ (l - 2) ∧ Qb ^ 78 ≤ 79 ^ (l - 6) ∧ 7 ≤ B ∧ 2 ≤ Qb ∧
      (if l ≤ B then search Ln Ld UN UD B l 5000 true 4 3 l (l - 1)
        else search Ln Ld (UN * (l - 1)) (UD * l) B l 5000 true 5 3 1 1) = true := by
    tauto
  obtain ⟨hD1, hD, ht, hpow, hQb, hB, hQ2, hs⟩ := hchecks
  have ht' : l < (D + 2).choose D := (shell_choose D).symm ▸ ht
  let ord := N.primeFactors.erase q
  let head := ord.filter (fun p => p ≤ B)
  obtain ⟨_, _, _, hlord, htwo, _, _⟩ :=
    exists_receivers_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk
  have hsub : head ⊆ ord := Finset.filter_subset _ _
  have hcard : head.card ≤ 5 :=
    card_head_le_five_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk hD1 hpow ht'
  have hlo : (Ln : ℚ) / Ld < ∏ p ∈ head, (p : ℚ) / ((p : ℚ) - 1) :=
    lt_prod_head_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk
      hB hD1 hD ht' hQ2 hQb
  have hLd : 0 < Ld := Nat.mul_pos (by omega) (by omega)
  have hlpos : 0 < l := by omega
  have hlpred : 0 < l - 1 := by omega
  have hlcast : ((l - 1 : ℕ) : ℚ) = (l : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  have hUN : 2 * UD ≤ UN := two_mul_upper_den_le
  have hinv : l * UD ≤ UN * (l - 1) := calc
    l * UD ≤ (2 * (l - 1)) * UD := Nat.mul_le_mul_right _ (by omega)
    _ = (2 * UD) * (l - 1) := mul_right_comm _ _ _
    _ ≤ UN * (l - 1) := Nat.mul_le_mul_right _ hUN
  by_cases hlB : l ≤ B
  · rw [ite_eq_left hlB] at hs
    have hlhead : l ∈ head := Finset.mem_filter.mpr ⟨hlord, hlB⟩
    let T := head.erase l
    have hTcard : T.card ≤ 4 := by
      change (head.erase l).card ≤ 4
      rw [Finset.card_erase_of_mem hlhead]
      omega
    have hT : ∀ t ∈ T, 3 ≤ t ∧ t ≤ B ∧ Odd t ∧ adm l t = true := by
      intro t htT
      obtain ⟨hne, htHead⟩ := Finset.mem_erase.mp htT
      exact head_admissible htwo htHead hne
    have hprod : (l : ℚ) / ((l - 1 : ℕ) : ℚ) *
          (∏ t ∈ T, (t : ℚ) / ((t : ℚ) - 1)) =
        ∏ p ∈ head, (p : ℚ) / ((p : ℚ) - 1) := by
      rw [hlcast]
      exact Finset.mul_prod_erase head (fun p => (p : ℚ) / ((p : ℚ) - 1)) hlhead
    have hhi : (∏ p ∈ head, (p : ℚ) / ((p : ℚ) - 1)) ≤ (UN : ℚ) / UD :=
      prod_div_pred_le_of_common_index_of_card_le_six h hq hN hqm hl hl337 hdiv
        head hsub (hcard.trans (by decide))
    apply not_mem_interval_of_search hLd upper_den_pos hlpred hlpos (by decide) ⟨1, rfl⟩
      hinv hs T hT hTcard
    rw [hprod]
    exact ⟨hlo, hhi⟩
  · rw [ite_eq_right hlB] at hs
    have hlnot : l ∉ head := fun hm => hlB (Finset.mem_filter.mp hm).2
    have hT : ∀ t ∈ head, 3 ≤ t ∧ t ≤ B ∧ Odd t ∧ adm l t = true := by
      intro t htHead
      exact head_admissible htwo htHead (fun he => hlnot (he ▸ htHead))
    have hins : insert l head ⊆ ord := by
      intro t htIns
      rcases Finset.mem_insert.mp htIns with he | htHead
      · exact he.symm ▸ hlord
      · exact hsub htHead
    have hinsCard : (insert l head).card ≤ 6 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard)
    have hupper : (∏ p ∈ insert l head, (p : ℚ) / ((p : ℚ) - 1)) ≤ (UN : ℚ) / UD :=
      prod_div_pred_le_of_common_index_of_card_le_six h hq hN hqm hl hl337 hdiv
        (insert l head) hins hinsCard
    have hlq : 0 < (l : ℚ) := by exact_mod_cast hlpos
    have hpredq : 0 < ((l - 1 : ℕ) : ℚ) := by exact_mod_cast hlpred
    have hhi : (∏ p ∈ head, (p : ℚ) / ((p : ℚ) - 1)) ≤
        ((UN * (l - 1) : ℕ) : ℚ) / ((UD * l : ℕ) : ℚ) := by
      rw [Finset.prod_insert hlnot, ← hlcast] at hupper
      calc
        _ ≤ (UN : ℚ) / UD / ((l : ℚ) / ((l - 1 : ℕ) : ℚ)) :=
          (le_div_iff₀ (div_pos hlq hpredq)).2 (by simpa only [mul_comm] using hupper)
        _ = _ := by
          rw [div_eq_mul_inv, inv_div, div_mul_div_comm,
            Nat.cast_mul UN (l - 1), Nat.cast_mul UD l]
    have hinv' : 1 * (UD * l) ≤ (UN * (l - 1)) * 1 := by
      simpa only [one_mul, mul_one, mul_comm UD l] using hinv
    apply not_mem_interval_of_search hLd (Nat.mul_pos upper_den_pos hlpos) Nat.one_pos
      Nat.one_pos (by decide) ⟨1, rfl⟩ hinv' hs head hT hcard
    rw [Nat.cast_one, div_one, one_mul]
    exact ⟨hlo, hhi⟩

private theorem fixed_head_search :
    search (2 * (3 ^ 22 - 6) * (2 ^ 50 - 1)) ((3 ^ 22 - 1) * 2 ^ 50)
      (2 * 2 ^ 540) ((2 ^ 90 - 1) ^ 6) (3 ^ 22) 0 5000 true 5 3 1 1 = true := by
  decide +kernel

private theorem nested_pow_le {a b i j k : ℕ} (hab : a ≤ b) (hb : 1 ≤ b)
    (hk : i * j ≤ k) : (a ^ i) ^ j ≤ b ^ k := calc
  _ ≤ (b ^ i) ^ j := Nat.pow_le_pow_left (Nat.pow_le_pow_left hab i) j
  _ = b ^ (i * j) := (pow_mul b i j).symm
  _ ≤ _ := Nat.pow_le_pow_right hb hk

/-- Common index primes at least `24092` force at least six prime factors of the Euler index.

Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_24092 {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl24092 : 24092 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hnot
  have hk : (eulerIndex q a m).primeFactors.card ≤ 5 := by omega
  have hl337 : 337 ≤ l := by omega
  let D := (l - 2) / 110
  have hD219 : 219 ≤ D := by
    dsimp [D]
    omega
  have hfloor : 110 * D ≤ l - 2 := by
    dsimp [D]
    omega
  have hceil : l - 2 < 110 * D + 110 := by
    dsimp [D]
    omega
  have hD1 : 1 ≤ D := by omega
  have hD : 10 * D ≤ l - 2 := by omega
  have hprod : 2 * (110 * D + 112) ≤ (D + 2) * (D + 1) := by
    have hmul := Nat.mul_le_mul_left D hD219
    nlinarith only [hmul, hD219]
  have ht : l < (D + 2).choose D := by
    rw [shell_choose]
    omega
  have hpow : (3 ^ 22 : ℕ) ^ (5 * D) ≤ 3 ^ (l - 2) :=
    nested_pow_le (le_refl 3) (by decide) (by omega)
  have hQbExp : 50 * 78 ≤ l - 6 := by omega
  have hQb : (2 ^ 50 : ℕ) ^ 78 ≤ 79 ^ (l - 6) :=
    nested_pow_le (by decide) (by decide) hQbExp
  let ord := N.primeFactors.erase q
  let head := ord.filter (fun p => p ≤ 3 ^ 22)
  obtain ⟨_, _, _, _, htwo, _, _⟩ :=
    exists_receivers_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk
  have hT : ∀ t ∈ head, 3 ≤ t ∧ t ≤ 3 ^ 22 ∧ Odd t ∧ adm 0 t = true := by
    intro t htHead
    have hprime := Nat.prime_of_mem_primeFactors
      (Finset.mem_erase.mp (Finset.mem_filter.mp htHead).1).2
    exact head_admissible htwo htHead hprime.ne_zero
  have hcard : head.card ≤ 5 :=
    card_head_le_five_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk hD1 hpow ht
  let Ln : ℕ := 2 * (3 ^ 22 - 6) * (2 ^ 50 - 1)
  let Ld : ℕ := (3 ^ 22 - 1) * 2 ^ 50
  let UN : ℕ := 2 * 2 ^ 540
  let UD : ℕ := (2 ^ 90 - 1) ^ 6
  have hlo : (Ln : ℚ) / Ld < ∏ p ∈ head, (p : ℚ) / ((p : ℚ) - 1) :=
    lt_prod_head_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk
      (B := 3 ^ 22) (Qb := 2 ^ 50) (by decide) hD1 hD ht (by decide) hQb
  have hhi : (∏ p ∈ head, (p : ℚ) / ((p : ℚ) - 1)) ≤ (UN : ℚ) / UD :=
    prod_div_pred_le_of_common_index_of_card_le_six h hq hN hqm hl hl337 hdiv
      head (Finset.filter_subset _ _) (hcard.trans (by decide))
  have hLd : 0 < Ld := Nat.mul_pos (by decide : 0 < (3 ^ 22 - 1 : ℕ))
    (pow_pos (by decide : 0 < (2 : ℕ)) 50)
  have hUN : 2 * UD ≤ UN := two_mul_upper_den_le
  have hinv : 1 * UD ≤ UN * 1 :=
    (Nat.mul_le_mul_right UD (by decide : (1 : ℕ) ≤ 2)).trans
      (hUN.trans (le_of_eq (mul_one UN).symm))
  apply not_mem_interval_of_search (Ln := Ln) (Hn := UN) (Hd := UD) hLd upper_den_pos
    Nat.one_pos Nat.one_pos (by decide) ⟨1, rfl⟩ hinv fixed_head_search head hT hcard
  rw [Nat.cast_one, div_one, one_mul]
  exact ⟨hlo, hhi⟩

example : headCheck 6203 110 11 (2 ^ 50) = true := by decide +kernel

example : headCheck 337 25 2 (10 ^ 8) = false := by decide +kernel

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_headCheck
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_24092
