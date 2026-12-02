import OddPerfect.IntervalSearch

/-!
# Interval search by ranges

Range pieces for the interval search. A set of distinct admissible
odd integers is split by its least element: `scanTo` treats the sets whose least element
lies in a range, and the lemmas join such pieces. No odd perfect number appears in this
module.
-/

namespace OddPerfect.IntervalSearch

open scoped BigOperators

/-- Scan of the candidates from `p` up to `stop` for the least element of the set. -/
def scanTo (Ln Ld Hn Hd B skip F slots stop n d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, p =>
    decide (stop ≤ p) ||
      ((!adm skip p || decide (Hn * (d * (p - 1)) < n * p * Hd) ||
          (slots != 0 &&
            search Ln Ld Hn Hd B skip F true (slots - 1) (p + 2) (n * p) (d * (p - 1)))) &&
        scanTo Ln Ld Hn Hd B skip F slots stop n d f (p + 2))

/-- Exclusion for sets of at most `slots` admissible odd integers in `[start, B]`. -/
def Excl (Ln Ld Hn Hd B skip slots start n d : ℕ) : Prop :=
  ∀ T : Finset ℕ, (∀ t ∈ T, start ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true) → T.card ≤ slots →
    ¬ ((Ln : ℚ) / Ld < (n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ∧
      (n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤ (Hn : ℚ) / Hd)

/-- The same for the sets that have an element below `stop`. -/
def ExclMin (Ln Ld Hn Hd B skip slots start stop n d : ℕ) : Prop :=
  ∀ T : Finset ℕ, (∀ t ∈ T, start ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true) → T.card ≤ slots →
    (∃ t ∈ T, t < stop) →
    ¬ ((Ln : ℚ) / Ld < (n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ∧
      (n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤ (Hn : ℚ) / Hd)

private theorem odd_gap {p t : ℕ} (hp : Odd p) (ht : Odd t) (hlt : p < t) : p + 2 ≤ t := by
  have hpm := Nat.odd_iff.mp hp
  have htm := Nat.odd_iff.mp ht
  omega

private theorem odd_add_two {p : ℕ} (hp : Odd p) : Odd (p + 2) := by
  have hpm := Nat.odd_iff.mp hp
  exact Nat.odd_iff.mpr (by omega)

private theorem one_le_prod_rat {T : Finset ℕ} {f : ℕ → ℚ}
    (h : ∀ t ∈ T, 1 ≤ f t) : 1 ≤ ∏ t ∈ T, f t := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have ha1 := h a (Finset.mem_insert_self a T)
    have hT1 := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    rw [Finset.prod_insert ha]
    simpa only [one_mul] using mul_le_mul ha1 hT1 zero_le_one (zero_le_one.trans ha1)

private theorem peel_least {Hn Hd B skip slots p n d : ℕ} {T : Finset ℕ}
    (hHd : 0 < Hd) (hd : 0 < d) (hp : 3 ≤ p) (hodd : Odd p) (hslots : 1 ≤ slots)
    (hmem : p ∈ T) (hT : ∀ t ∈ T, p ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true)
    (hcard : T.card ≤ slots)
    (hhi : (n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤ (Hn : ℚ) / Hd) :
    (∀ t ∈ T.erase p, p + 2 ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true) ∧
    (T.erase p).card ≤ slots - 1 ∧
    ((n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))) =
      ((n * p : ℕ) : ℚ) / ((d * (p - 1) : ℕ) : ℚ) *
        (∏ t ∈ T.erase p, ((t : ℚ) / ((t : ℚ) - 1))) ∧
    n * p * Hd ≤ Hn * (d * (p - 1)) := by
  have htail : ∀ t ∈ T.erase p, p + 2 ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true := by
    intro t ht
    obtain ⟨hne, htT⟩ := Finset.mem_erase.mp ht
    obtain ⟨hpt, htB, hto, hta⟩ := hT t htT
    exact ⟨odd_gap hodd hto (lt_of_le_of_ne hpt hne.symm), htB, hto, hta⟩
  have htailcard : (T.erase p).card ≤ slots - 1 := by
    rw [Finset.card_erase_of_mem hmem]
    rw [← Nat.sub_add_cancel hslots] at hcard
    omega
  have hratio : (n : ℚ) / d * ((p : ℚ) / ((p : ℚ) - 1)) =
      ((n * p : ℕ) : ℚ) / ((d * (p - 1) : ℕ) : ℚ) := by
    have hp1 : 1 ≤ p := by omega
    simp only [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
    exact div_mul_div_comm _ _ _ _
  have hprod : (∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))) =
      ((p : ℚ) / ((p : ℚ) - 1)) * ∏ t ∈ T.erase p, ((t : ℚ) / ((t : ℚ) - 1)) := by
    exact (Finset.mul_prod_erase T (fun t => (t : ℚ) / ((t : ℚ) - 1)) hmem).symm
  have hsplit : ((n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))) =
      ((n * p : ℕ) : ℚ) / ((d * (p - 1) : ℕ) : ℚ) *
        (∏ t ∈ T.erase p, ((t : ℚ) / ((t : ℚ) - 1))) := by
    rw [hprod, ← mul_assoc, hratio]
  have hone : 1 ≤ ∏ t ∈ T.erase p, ((t : ℚ) / ((t : ℚ) - 1)) := by
    apply one_le_prod_rat
    intro t ht
    have ht3 : 3 ≤ t := hp.trans (hT t (Finset.mem_erase.mp ht).2).1
    have ht3q : (3 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht3
    apply le_of_lt
    apply (lt_div_iff₀ (show 0 < (t : ℚ) - 1 by linarith)).2
    linarith
  have hbase : ((n * p : ℕ) : ℚ) / ((d * (p - 1) : ℕ) : ℚ) ≤
      (n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) := by
    rw [hsplit]
    calc
      _ = (((n * p : ℕ) : ℚ) / ((d * (p - 1) : ℕ) : ℚ)) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hone (by positivity)
  have hden : 0 < d * (p - 1) := Nat.mul_pos hd (by omega)
  have hdenq : (0 : ℚ) < ((d * (p - 1) : ℕ) : ℚ) := by exact_mod_cast hden
  have hHdq : (0 : ℚ) < (Hd : ℚ) := by exact_mod_cast hHd
  have hcross := (div_le_div_iff₀ hdenq hHdq).1 (hbase.trans hhi)
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le] at hcross
  exact ⟨htail, htailcard, hsplit, hcross⟩

/-- A successful search excludes every set satisfying its input bounds.
Tool for generated data; no published source was checked; novelty not verified. -/
theorem excl_of_search {Ln Ld Hn Hd B skip fuel slots start n d : ℕ}
    (hLd : 0 < Ld) (hHd : 0 < Hd) (hd : 0 < d) (hn : 0 < n) (h3 : 3 ≤ start)
    (hodd : Odd start) (hinv : n * Hd ≤ Hn * d)
    (hs : search Ln Ld Hn Hd B skip fuel true slots start n d = true) :
    Excl Ln Ld Hn Hd B skip slots start n d := by
  intro T hT hcard
  exact not_mem_interval_of_search hLd hHd hd hn h3 hodd hinv hs T hT hcard

/-- Exclusion below `stop` and exclusion starting at `stop` give exclusion for the whole range.
Tool for generated data; no published source was checked; novelty not verified. -/
theorem excl_of_exclMin {Ln Ld Hn Hd B skip slots start stop n d : ℕ}
    (hmin : ExclMin Ln Ld Hn Hd B skip slots start stop n d)
    (hrest : Excl Ln Ld Hn Hd B skip slots stop n d) :
    Excl Ln Ld Hn Hd B skip slots start n d := by
  intro T hT hcard
  by_cases hbelow : ∃ t ∈ T, t < stop
  · exact hmin T hT hcard hbelow
  refine hrest T ?_ hcard
  intro t ht
  exact ⟨le_of_not_gt (fun hlt => hbelow ⟨t, ht, hlt⟩), (hT t ht).2⟩

/-- A successful scan excludes sets with a least element below `stop`.
Tool for generated data; no published source was checked; novelty not verified. -/
theorem exclMin_of_scanTo {Ln Ld Hn Hd B skip F fuel slots start stop n d : ℕ}
    (hLd : 0 < Ld) (hHd : 0 < Hd) (hd : 0 < d) (hn : 0 < n) (h3 : 3 ≤ start)
    (hodd : Odd start)
    (hs : scanTo Ln Ld Hn Hd B skip F slots stop n d fuel start = true) :
    ExclMin Ln Ld Hn Hd B skip slots start stop n d := by
  rintro T hT hcard ⟨t, ht, htstop⟩ ⟨hlo, hhi⟩
  have hne : T.Nonempty := ⟨t, ht⟩
  let least := T.min' hne
  have hmem : least ∈ T := Finset.min'_mem T hne
  have hleast (u : ℕ) (hu : u ∈ T) : least ≤ u := Finset.min'_le T u hu
  obtain ⟨hstart, _, hleastOdd, hadm⟩ := hT least hmem
  have hstop := (hleast t ht).trans_lt htstop
  have hleast3 := h3.trans hstart
  have hslots : 1 ≤ slots := (Finset.card_pos.mpr hne).trans_le hcard
  obtain ⟨htail, htailcard, hsplit, hinv⟩ := peel_least hHd hd hleast3 hleastOdd hslots hmem
    (fun u hu => ⟨hleast u hu, (hT u hu).2⟩) hcard hhi
  rw [hsplit] at hlo hhi
  have hscan : ∀ (f p : ℕ), 3 ≤ p → Odd p → p ≤ least →
      scanTo Ln Ld Hn Hd B skip F slots stop n d f p = true → False := by
    intro f
    induction f with
    | zero =>
      intro _ _ _ _ hscan
      simp [scanTo] at hscan
    | succ f ih =>
      intro p hp hpodd hple hscan
      simp only [scanTo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hscan
      rcases hscan with hpstop | ⟨hstep, hnext⟩
      · omega
      by_cases hlt : p < least
      · exact ih (p + 2) (by omega) (odd_add_two hpodd) (odd_gap hpodd hleastOdd hlt) hnext
      have heq : p = least := by omega
      subst p
      have hchild : (slots != 0) = true ∧
          search Ln Ld Hn Hd B skip F true (slots - 1) (least + 2) (n * least)
            (d * (least - 1)) = true := by
        simpa [hadm, not_lt_of_ge hinv] using hstep
      exact not_mem_interval_of_search hLd hHd (Nat.mul_pos hd (by omega))
        (Nat.mul_pos hn (by omega)) (by omega) (odd_add_two hleastOdd) hinv
        hchild.2 (T.erase least) htail htailcard ⟨hlo, hhi⟩
  exact hscan fuel start h3 hodd hstart hs

/-- Exclusion after selecting `start` excludes all sets whose least element is `start`.
Tool for generated data; no published source was checked; novelty not verified. -/
theorem exclMin_of_peel {Ln Ld Hn Hd B skip slots start n d : ℕ}
    (hHd : 0 < Hd) (hd : 0 < d) (h3 : 3 ≤ start) (hodd : Odd start) (hslots : 1 ≤ slots)
    (hchild : Excl Ln Ld Hn Hd B skip (slots - 1) (start + 2) (n * start) (d * (start - 1))) :
    ExclMin Ln Ld Hn Hd B skip slots start (start + 2) n d := by
  rintro T hT hcard ⟨t, ht, htstop⟩ ⟨hlo, hhi⟩
  obtain ⟨hst, _, hto, _⟩ := hT t ht
  have heq : t = start := by
    by_contra hne
    exact (not_lt_of_ge (odd_gap hodd hto (lt_of_le_of_ne hst (fun h => hne h.symm)))) htstop
  subst t
  obtain ⟨htail, htailcard, hsplit, _⟩ := peel_least hHd hd h3 hodd hslots ht hT hcard hhi
  rw [hsplit] at hlo hhi
  exact hchild (T.erase start) htail htailcard ⟨hlo, hhi⟩

end OddPerfect.IntervalSearch

#print axioms OddPerfect.IntervalSearch.excl_of_search
#print axioms OddPerfect.IntervalSearch.excl_of_exclMin
#print axioms OddPerfect.IntervalSearch.exclMin_of_scanTo
#print axioms OddPerfect.IntervalSearch.exclMin_of_peel
