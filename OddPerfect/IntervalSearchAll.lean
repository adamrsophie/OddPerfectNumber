import OddPerfect.IntervalSearch

/-!
# Interval search without a cutoff; the five factor gap

The search of IntervalSearch without the test against a largest candidate. A
successful run implies a successful run of the search with every cutoff, so it excludes
every admissible set of odd numbers with product in the interval, with no bound on the
members. One run shows: a product of t/(t − 1) over at most five admissible odd numbers
t ≥ 3 that is at most 2 · 2^540/(2^90 − 1)^6 is at most 2 − 2^(−31). The value 2 − 2^(−31)
is attained by 3, 5, 17, 257, 65537. With six numbers the statement is false: 3, 5, 17,
257, 65537, 4294967311 are primes with product 2 − 1/614891471127969792. Tool lemmas about
finite sets of integers; no statement about odd perfect numbers is made here.
-/

namespace OddPerfect.IntervalSearch

open scoped BigOperators

/-- The search of `search` without the test `B < p`. It returns `false` when the fuel runs
out. -/
def searchAll (Ln Ld Hn Hd skip : ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, true, slots, p, n, d =>
    !decide (Ln * d < n * Ld) &&
      (slots == 0 || n * Hd == Hn * d ||
        searchAll Ln Ld Hn Hd skip f false slots (jump (Hn * d) (n * Hd) p) n d)
  | f + 1, false, slots, p, n, d =>
    decide (n * p ^ slots * Ld ≤ Ln * (d * (p - 1) ^ slots)) ||
      ((!adm skip p ||
          (slots != 1 && searchAll Ln Ld Hn Hd skip f true (slots - 1) (p + 2) (n * p)
            (d * (p - 1)))) &&
        searchAll Ln Ld Hn Hd skip f false slots (p + 2) n d)

/-- A successful run of `searchAll` is a successful run of `search` with any cutoff `B`.
Tool for generated data; no published source was checked; novelty not verified. -/
theorem search_of_searchAll {Ln Ld Hn Hd skip : ℕ} (B : ℕ) :
    ∀ (fuel : ℕ) (node : Bool) (slots p n d : ℕ),
      searchAll Ln Ld Hn Hd skip fuel node slots p n d = true →
        search Ln Ld Hn Hd B skip fuel node slots p n d = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro node slots p n d h
    simp [searchAll] at h
  | succ f ih =>
    intro node slots p n d h
    cases node with
    | true =>
      simp only [searchAll, search, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      exact ⟨h.1, h.2.imp_right (ih _ _ _ _ _)⟩
    | false =>
      simp only [searchAll, search, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h1.imp_right (fun h => ⟨h.1, ih _ _ _ _ _ h.2⟩), ih _ _ _ _ _ h2⟩

/-- A successful run of `searchAll` excludes every admissible set of odd numbers at least
`start`, of size at most `slots`, whose product times `n / d` lies in the interval from
`Ln / Ld` (excluded) to `Hn / Hd` (included); the members are not bounded.
Tool for generated data; no published source was checked; novelty not verified. -/
theorem not_mem_interval_of_searchAll {Ln Ld Hn Hd skip fuel slots start n d : ℕ}
    (hLd : 0 < Ld) (hHd : 0 < Hd) (hd : 0 < d) (hn : 0 < n) (h3 : 3 ≤ start)
    (hodd : Odd start) (hinv : n * Hd ≤ Hn * d)
    (hs : searchAll Ln Ld Hn Hd skip fuel true slots start n d = true)
    (T : Finset ℕ) (hT : ∀ t ∈ T, start ≤ t ∧ Odd t ∧ adm skip t = true)
    (hcard : T.card ≤ slots) :
    ¬ ((Ln : ℚ) / Ld < (n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ∧
      (n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤ (Hn : ℚ) / Hd) :=
  not_mem_interval_of_search (B := T.sup id) hLd hHd hd hn h3 hodd hinv
    (search_of_searchAll (T.sup id) _ _ _ _ _ _ hs) T
    (fun t ht => ⟨(hT t ht).1, Finset.le_sup (f := id) ht, (hT t ht).2.1, (hT t ht).2.2⟩)
    hcard

private theorem isa_key :
    searchAll (2 ^ 32 - 1) (2 ^ 31) (2 * 2 ^ 540) ((2 ^ 90 - 1) ^ 6) 0 256 true 5 3 1 1 =
      true := by
  decide +kernel

/-- A product of `t / (t - 1)` over at most five admissible odd numbers `t ≥ 3` that is at
most `2 · 2 ^ 540 / (2 ^ 90 - 1) ^ 6` is at most `2 - 2 ^ (-31)`.
No published source was checked; novelty not verified. -/
theorem prod_le_of_card_le_five {T : Finset ℕ}
    (hT : ∀ t ∈ T, 3 ≤ t ∧ Odd t ∧ adm 0 t = true) (hcard : T.card ≤ 5)
    (hle : ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤
      ((2 * 2 ^ 540 : ℕ) : ℚ) / (((2 ^ 90 - 1) ^ 6 : ℕ) : ℚ)) :
    ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤ ((2 ^ 32 - 1 : ℕ) : ℚ) / ((2 ^ 31 : ℕ) : ℚ) := by
  have h := not_mem_interval_of_searchAll (Ln := 2 ^ 32 - 1) (Ld := 2 ^ 31)
    (Hn := 2 * 2 ^ 540) (Hd := (2 ^ 90 - 1) ^ 6) (by decide +kernel) (by decide +kernel)
    one_pos one_pos le_rfl ⟨1, rfl⟩ (by decide +kernel) isa_key T hT hcard
  simp only [Nat.cast_one, div_one, one_mul] at h
  exact not_lt.1 (fun hlt => h ⟨hlt, hle⟩)

/-- A product of `t / (t - 1)` over at most five odd primes `t` that is at most
`2 · 2 ^ 540 / (2 ^ 90 - 1) ^ 6` is at most `2 - 2 ^ (-31)`.
No published source was checked; novelty not verified. -/
theorem prod_primes_le_of_card_le_five {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime ∧ t ≠ 2)
    (hcard : T.card ≤ 5)
    (hle : ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤
      ((2 * 2 ^ 540 : ℕ) : ℚ) / (((2 ^ 90 - 1) ^ 6 : ℕ) : ℚ)) :
    ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤ ((2 ^ 32 - 1 : ℕ) : ℚ) / ((2 ^ 31 : ℕ) : ℚ) := by
  refine prod_le_of_card_le_five (fun t ht => ?_) hcard hle
  obtain ⟨hp, h2⟩ := hT t ht
  have ht2 := hp.two_le
  exact ⟨by omega, hp.odd_of_ne_two h2, adm_of_prime hp (by omega)⟩

/-- The product of `t / (t - 1)` over the five Fermat primes 3, 5, 17, 257, 65537 equals
`2 - 2 ^ (-31)`. No published source was checked; novelty not verified. -/
theorem prod_fermat_primes_eq :
    ∏ t ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), ((t : ℚ) / ((t : ℚ) - 1)) =
      ((2 ^ 32 - 1 : ℕ) : ℚ) / ((2 ^ 31 : ℕ) : ℚ) := by
  rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_singleton]
  norm_num

/-- The product of `t / (t - 1)` over 3, 5, 17, 257, 65537, 4294967311 lies above
`2 - 2 ^ (-31)` and at most at `2 · 2 ^ 540 / (2 ^ 90 - 1) ^ 6`. This shows that the bound for
five numbers does not extend to six numbers with the same interval. The primality of
4294967311 is not part of the statement. No published source was checked; novelty not
verified. -/
theorem prod_six_primes_mem_interval :
    ((2 ^ 32 - 1 : ℕ) : ℚ) / ((2 ^ 31 : ℕ) : ℚ) <
        ∏ t ∈ ({3, 5, 17, 257, 65537, 4294967311} : Finset ℕ), ((t : ℚ) / ((t : ℚ) - 1)) ∧
      ∏ t ∈ ({3, 5, 17, 257, 65537, 4294967311} : Finset ℕ), ((t : ℚ) / ((t : ℚ) - 1)) ≤
        ((2 * 2 ^ 540 : ℕ) : ℚ) / (((2 ^ 90 - 1) ^ 6 : ℕ) : ℚ) := by
  have hP : ∏ t ∈ ({3, 5, 17, 257, 65537, 4294967311} : Finset ℕ),
      ((t : ℚ) / ((t : ℚ) - 1)) =
        ((1229782942255939583 : ℕ) : ℚ) / ((614891471127969792 : ℕ) : ℚ) := by
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp), Finset.prod_singleton]
    norm_num
  rw [hP]
  constructor
  · rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (by decide +kernel))
      (Nat.cast_pos.mpr (by decide +kernel)), ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_lt]
    decide +kernel
  · rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by decide +kernel))
      (Nat.cast_pos.mpr (by decide +kernel)), ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
    decide +kernel

end OddPerfect.IntervalSearch

namespace OddPerfect

export IntervalSearch (search_of_searchAll not_mem_interval_of_searchAll
  prod_le_of_card_le_five prod_primes_le_of_card_le_five prod_fermat_primes_eq
  prod_six_primes_mem_interval)

end OddPerfect

#print axioms OddPerfect.search_of_searchAll
#print axioms OddPerfect.not_mem_interval_of_searchAll
#print axioms OddPerfect.prod_le_of_card_le_five
#print axioms OddPerfect.prod_primes_le_of_card_le_five
#print axioms OddPerfect.prod_fermat_primes_eq
#print axioms OddPerfect.prod_six_primes_mem_interval
