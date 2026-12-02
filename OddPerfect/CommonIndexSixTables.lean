import OddPerfect.CommonIndexSixHead
import OddPerfect.CommonIndexRowEngine

/-!
Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime at least 337 dividing e + 1
for every ordinary exponent e. Table checkers: a table of head tests, tables of row tests,
and a cover test for an interval of l; they give at least six prime factors of J for every
prime l of the interval. A common index prime is not known to exist for an odd perfect
number; nothing is excluded here.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- Every entry `(l, D, e, Qb)` passes the head test. -/
def headTableCheck (tbl : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  tbl.all fun t => headCheck t.1 t.2.1 t.2.2.1 t.2.2.2

/-- Every entry `(l, rows, edges)` passes the row test with the bound `Qb`. -/
def rowTableCheck (Qb : ℕ) (tbl : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ))) : Bool :=
  tbl.all fun t =>
    decide (Qb ^ 78 ≤ 79 ^ (t.1 - 6)) && RowEngine.rowCheck3F t.1 Qb t.2.1 t.2.2

/-- The empty row table passes the check. Tool for generated data. -/
theorem rowTableCheck_nil (Qb : ℕ) : rowTableCheck Qb [] = true := by
  rfl

/-- A passing singleton row table can be joined to a passing row table. Tool for generated
data. -/
theorem rowTableCheck_cons_of {Qb : ℕ} {a : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)}
    {t : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ))}
    (ha : rowTableCheck Qb [a] = true) (ht : rowTableCheck Qb t = true) :
    rowTableCheck Qb (a :: t) = true := by
  unfold rowTableCheck at ha ht ⊢
  rw [List.all_cons, Bool.and_eq_true] at ha
  rw [List.all_cons, Bool.and_eq_true]
  exact ⟨ha.1, ht⟩

/-- Trial division upward: some `d` with `start ≤ d < start + fuel`, `d < n` and `d ∣ n`. -/
def hasDivUp (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => (decide (d < n) && n % d == 0) || hasDivUp n f (d + 1)

/-- For `k` consecutive numbers from `n`: each is the head of one of the two lists (which is
then advanced) or has a divisor `d` with `2 ≤ d < 156`, `d < n`. -/
def cover2 : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, n, as, bs =>
    if as.head? = some n then cover2 k (n + 1) as.tail bs
    else if bs.head? = some n then cover2 k (n + 1) as bs.tail
    else hasDivUp n 155 2 && cover2 k (n + 1) as bs

private theorem hasDivUp_sound {p : ℕ} (hp : p.Prime) (f d : ℕ) (hd : 2 ≤ d) :
    hasDivUp p f d = true → False := by
  induction f generalizing d with
  | zero => simp [hasDivUp]
  | succ f ih =>
    intro h
    simp only [hasDivUp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · have hone := (Nat.prime_def_lt.mp hp).2 d hlt (Nat.dvd_of_mod_eq_zero hmod)
      omega
    · exact ih (d + 1) (by omega) hrest

private theorem cons_of_head?_eq_some {xs : List ℕ} {n : ℕ}
    (hn : xs.head? = some n) : xs = n :: xs.tail := by
  cases xs with
  | nil => simp at hn
  | cons a xs =>
    have ha : a = n := Option.some.inj hn
    cases ha
    rfl

private theorem mem_of_cover2 {k n p : ℕ} {as bs : List ℕ}
    (hc : cover2 k n as bs = true) (hp : p.Prime) (hlo : n ≤ p) (hhi : p < n + k) :
    p ∈ as ∨ p ∈ bs := by
  induction k generalizing n as bs with
  | zero => omega
  | succ k ih =>
    rw [cover2] at hc
    by_cases ha : as.head? = some n
    · simp only [ha, ↓reduceIte] at hc
      have has := cons_of_head?_eq_some ha
      by_cases hpn : p = n
      · left
        rw [has, List.mem_cons]
        exact Or.inl hpn
      · rcases ih hc (by omega) (by omega) with hpa | hpb
        · left
          rw [has, List.mem_cons]
          exact Or.inr hpa
        · exact Or.inr hpb
    · simp only [ha, ↓reduceIte] at hc
      by_cases hb : bs.head? = some n
      · simp only [hb, ↓reduceIte] at hc
        have hbs := cons_of_head?_eq_some hb
        by_cases hpn : p = n
        · right
          rw [hbs, List.mem_cons]
          exact Or.inl hpn
        · rcases ih hc (by omega) (by omega) with hpa | hpb
          · exact Or.inl hpa
          · right
            rw [hbs, List.mem_cons]
            exact Or.inr hpb
      · simp only [hb, ↓reduceIte, Bool.and_eq_true] at hc
        obtain ⟨hd, hrest⟩ := hc
        have hnp : n < p := by
          by_contra hlt
          have hpn : p = n := by omega
          subst p
          exact hasDivUp_sound hp 155 2 (by decide) hd
        exact ih hrest (by omega) (by omega)

/-- A passing row test with the certified bound forces at least six prime factors of the
Euler index under the common index hypotheses.

Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_rowCheck3 {N q a m l Qb : ℕ}
    {rows : List (ℕ × ℕ × ℕ)} {edges : List (ℕ × ℕ)}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl337 : 337 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hQb : Qb ^ 78 ≤ 79 ^ (l - 6)) (hc : RowEngine.rowCheck3 l Qb rows edges = true) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hn
  have hk : (eulerIndex q a m).primeFactors.card ≤ 5 := by omega
  obtain ⟨R, hR, _, hlO, h2, hO, hbelow⟩ :=
    exists_receivers_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk
  let O := N.primeFactors.erase q
  have hQq : Qb < q := by
    apply lt_of_not_ge
    intro hqQ
    have hpow := pow_lt_special_pow_of_common_index_of_card_le_five h hq hN hqm hl hl337 hdiv hk
    exact (not_lt_of_ge (Nat.pow_le_pow_left hqQ 78)) (hQb.trans_lt hpow)
  have hchecks := hc
  simp only [RowEngine.rowCheck3, Bool.and_eq_true, decide_eq_true_eq] at hchecks
  obtain ⟨⟨⟨⟨⟨⟨hlt, hQ100⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hchecks
  have hQ2 : 2 ≤ Qb := by omega
  obtain ⟨D, hD1, hD, ht⟩ := exists_shell_parameter_five hl337
  change l < (2 + D).choose D at ht
  rw [Nat.add_comm 2 D] at ht
  have hlo : ((2 * 91 * (Qb - 1) : ℕ) : ℚ) / ((96 * Qb : ℕ) : ℚ) <
      ∏ p ∈ O.filter (fun p => p ≤ 97), ((p : ℚ) / ((p : ℚ) - 1)) :=
    lt_prod_head_of_common_index_of_card_le_five (B := 97)
      h hq hN hqm hl hl337 hdiv hk (by decide) hD1 hD ht hQ2 hQb
  refine RowEngine.false_of_rowCheck3 hc R O hR hO hlO h2 ?_ hlo ?_
  · intro p hp r hr hrl hrQ hrd
    exact hbelow p hp r hr hrl (hrQ.trans hQq) hrd
  · intro hS
    let S := O.filter (fun p => p ≤ 97)
    change S.card ≤ 4 at hS
    have hlS : l ∉ S := by
      intro hm
      exact (not_le_of_gt hlt) (Finset.mem_filter.mp hm).2
    have hsub : insert l S ⊆ O := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hlO
      · exact (Finset.mem_filter.mp hp).1
    have hcard : (insert l S).card ≤ 6 := by
      rw [Finset.card_insert_of_notMem hlS]
      omega
    have hup := prod_div_pred_le_of_common_index_of_card_le_six
      h hq hN hqm hl hl337 hdiv (insert l S) hsub hcard
    rw [Finset.prod_insert hlS] at hup
    rw [mul_comm]
    unfold RowEngine.UN RowEngine.UD
    exact hup

/-- Passing head and row tables and an interval cover force at least six prime factors of
the Euler index for each prime common index in the interval.

Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_tables {N q a m l lo k : ℕ}
    {heads : List (ℕ × ℕ × ℕ × ℕ)}
    {tabs : List (ℕ × List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)))}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hlo : 337 ≤ lo) (hl1 : lo ≤ l) (hl2 : l < lo + k)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hh : headTableCheck heads = true) (hr : ∀ c ∈ tabs, rowTableCheck c.1 c.2 = true)
    (hcov : cover2 k lo (heads.map Prod.fst)
      (tabs.flatMap fun c => c.2.map Prod.fst) = true) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  have hl337 := hlo.trans hl1
  rcases mem_of_cover2 hcov hl hl1 hl2 with hhead | hrow
  · obtain ⟨t, ht, htl⟩ := List.mem_map.mp hhead
    unfold headTableCheck at hh
    have htcheck : headCheck t.1 t.2.1 t.2.2.1 t.2.2.2 = true :=
      List.all_eq_true.mp hh t ht
    rw [htl] at htcheck
    exact six_le_card_primeFactors_eulerIndex_of_common_index_of_headCheck
      h hq hN hqm hl hl337 hdiv htcheck
  · obtain ⟨c, hc, hlc⟩ := List.mem_flatMap.mp hrow
    obtain ⟨t, ht, htl⟩ := List.mem_map.mp hlc
    have hccheck := hr c hc
    unfold rowTableCheck at hccheck
    have htcheck : (decide (c.1 ^ 78 ≤ 79 ^ (t.1 - 6)) &&
        RowEngine.rowCheck3F t.1 c.1 t.2.1 t.2.2) = true :=
      List.all_eq_true.mp hccheck t ht
    rw [htl] at htcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htcheck
    exact six_le_card_primeFactors_eulerIndex_of_common_index_of_rowCheck3
      h hq hN hqm hl hl337 hdiv htcheck.1 (RowEngine.rowCheck3_of_rowCheck3F htcheck.2)

end OddPerfect

#print axioms OddPerfect.rowTableCheck_nil
#print axioms OddPerfect.rowTableCheck_cons_of
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_rowCheck3
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_tables
