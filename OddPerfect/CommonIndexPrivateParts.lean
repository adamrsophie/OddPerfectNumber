import OddPerfect.EqualExponentFreeSupport
import OddPerfect.ShellCapacity

/-!
# Private parts of common index rows

Let the ordinary primes have geometric rows of prime length whose factors lie in a fixed
finite support together with the index prime. An accepted walk bounds the selected private
weights and charges one extra slot when a selected shared part exceeds one. A list knapsack
bounds the selected abundancy product at that cost. Combining it with the supported tail
bound gives a contradiction when the cap test passes. The walk counts disjoint prime factors,
and the knapsack scans each budget table with a second cursor delayed by the row weight.

Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect.PrivParts

open OddPerfect.EqCount (weight witnessOK weight_le)
open OddPerfect.EqChain (gm gm_eq)
open OddPerfect.FreeSupport (rowE hasDiv hasDiv_sound)

/-- The private part named by a row: kernel hint. -/
def priv (l p b : ℕ) : ℕ := (bif p % l == 1 then rowE l p / l else rowE l p) / b

/-- One row test against the product `P` of the earlier private parts. -/
def rowOK (l P p b w : ℕ) : Bool :=
  decide (1 < priv l p b) && priv l p b % l != 0 && gm p (priv l p b) l == 0 &&
    Nat.gcd (priv l p b) P == 1 && witnessOK (priv l p b) w &&
    decide (0 < b) && b % l != 0 && gm p b l == 0

/-- The walk over the rows; `P`, `Q`: products of the private and of the shared parts. -/
def walk (l : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | P, Q, [] => Nat.gcd P Q == 1
  | P, Q, (p, b, w) :: rest => rowOK l P p b w && walk l (P * priv l p b) (Q * b) rest

/-- The rows whose first entry lies in `A`. -/
def sel (rows : List (ℕ × ℕ × ℕ)) (A : Finset ℕ) : List (ℕ × ℕ × ℕ) :=
  rows.filter fun r => decide (r.1 ∈ A)

/-- Weight sum of the selected rows. -/
def wsum (rows : List (ℕ × ℕ × ℕ)) (A : Finset ℕ) : ℕ :=
  ((sel rows A).map fun r => weight r.2.2).sum

/-- Some selected row has a shared part above `1`. -/
def shared (rows : List (ℕ × ℕ × ℕ)) (A : Finset ℕ) : Bool :=
  (sel rows A).any fun r => decide (1 < r.2.1)

/-- `p / (p - 1)`. -/
def H (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private def tableAt : List ℚ → ℕ → ℚ
  | [], _ => 1
  | x :: _, 0 => x
  | _ :: xs, j + 1 => tableAt xs j

private def zipMax (a : ℚ) : List ℚ → List ℚ → List ℚ
  | x :: xs, y :: ys => max x (a * y) :: zipMax a xs ys
  | xs, _ => xs

private def shiftMax (a : ℚ) (ys : List ℚ) : ℕ → List ℚ → List ℚ
  | 0, xs => zipMax a xs ys
  | _ + 1, [] => []
  | v + 1, x :: xs => x :: shiftMax a ys v xs

private def table (c : ℕ) (allow : Bool) : List (ℕ × ℕ × ℕ) → List ℚ
  | [] => List.replicate (c + 1) 1
  | (p, b, w) :: rest =>
    let t := table c allow rest
    if allow = true ∨ ¬ 1 < b then shiftMax (H p) t (weight w) t else t

/-- Bound the selected product at budget `c`, with the shared slot already paid if `s0`. -/
def dpBound (rows : List (ℕ × ℕ × ℕ)) (c : ℕ) (s0 : Bool) : ℚ :=
  if s0 = true then tableAt (table c true rows) c
  else if c = 0 then tableAt (table c false rows) c
  else max (tableAt (table c false rows) c) (tableAt (table c true rows) (c - 1))

private def ascFrom (p : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => decide (p < q) && ascFrom q qs

private def asc : List ℕ → Bool
  | [] => true
  | p :: ps => ascFrom p ps

private def coverFrom : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, [] => hasDiv n 40 && coverFrom k (n + 1) []
  | k + 1, n, p :: ps =>
    if n = p then coverFrom k (n + 1) ps
    else hasDiv n 40 && coverFrom k (n + 1) (p :: ps)

/-- Check increasing first entries and cover every integer from `3` through `B`. -/
def coverOK (B : ℕ) (rows : List (ℕ × ℕ × ℕ)) : Bool :=
  let ps := rows.map Prod.fst
  asc ps && coverFrom (B - 2) 3 (ps.filter fun p => decide (3 ≤ p))

private def mandRows (rows : List (ℕ × ℕ × ℕ)) (mand : List ℕ) :
    List (ℕ × ℕ × ℕ) :=
  rows.filter fun r => mand.contains r.1

private def mandWeight (rows : List (ℕ × ℕ × ℕ)) (mand : List ℕ) : ℕ :=
  ((mandRows rows mand).map fun r => weight r.2.2).sum

private def mandShared (rows : List (ℕ × ℕ × ℕ)) (mand : List ℕ) : Bool :=
  (mandRows rows mand).any fun r => decide (1 < r.2.1)

/-- The cap test: with the mandatory primes `mand` charged first, the bound is at most `2`. -/
def capOK (B w : ℕ) (rows : List (ℕ × ℕ × ℕ)) (mand : List ℕ) (hq' : ℚ) : Bool :=
  let used := mandWeight rows mand + (if mandShared rows mand then 1 else 0)
  decide (w < used) ||
    decide (hq' * (mand.map H).prod *
      dpBound (rows.filter fun r => !mand.contains r.1) (w - used) (mandShared rows mand) *
      (1 / (1 - ((w * 2 : ℕ) : ℚ) / ((B : ℚ) - 1))) ≤ 2)

example : dpBound
    [(3, 2, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
      (19, 1, 0), (23, 1, 0), (29, 1, 1), (31, 1, 0), (37, 1, 0), (41, 1, 0)]
    4 false = 35 / 16 := by decide +kernel

private theorem wsum_cons (p b w : ℕ) (rows : List (ℕ × ℕ × ℕ)) (A : Finset ℕ) :
    wsum ((p, b, w) :: rows) A = (if p ∈ A then weight w else 0) + wsum rows A := by
  by_cases hp : p ∈ A <;> simp [wsum, sel, hp]

private theorem shared_cons (p b w : ℕ) (rows : List (ℕ × ℕ × ℕ)) (A : Finset ℕ) :
    shared ((p, b, w) :: rows) A = if p ∈ A ∧ 1 < b then true else shared rows A := by
  by_cases hp : p ∈ A <;> by_cases hb : 1 < b <;> simp [shared, sel, hp, hb]

private theorem coprime_of_dvd_parts {x y X Y : ℕ} (hx : x ∣ X) (hy : y ∣ Y)
    (hc : Nat.Coprime X Y) : Nat.Coprime x y := by
  change Nat.gcd X Y = 1 at hc
  change Nat.gcd x y = 1
  apply Nat.dvd_antisymm
  · rw [← hc]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hx) ((Nat.gcd_dvd_right _ _).trans hy)
  · exact one_dvd _

private theorem mem_support_of_dvd {l p x t : ℕ} {R : Finset ℕ}
    (hsupp : ∀ s, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hmod : x % l ≠ 0) (hgm : gm p x l = 0) (ht : t.Prime) (hd : t ∣ x) :
    t ∈ R := by
  rw [gm_eq] at hgm
  rcases hsupp t ht (hd.trans (Nat.dvd_of_mod_eq_zero hgm)) with rfl | hm
  · exact (hmod (Nat.mod_eq_zero_of_dvd hd)).elim
  · exact hm

private theorem walk_count {l : ℕ} (R A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (rows : List (ℕ × ℕ × ℕ)) (P Q U : ℕ) (hw : walk l P Q rows = true)
    (hU : U ≠ 0) (hUP : U ∣ P) (hs : U.primeFactors ⊆ R) :
    ∃ V : ℕ, V.primeFactors ⊆ R ∧
      U.primeFactors.card + wsum rows A ≤ V.primeFactors.card ∧
      Nat.Coprime V Q ∧ (shared rows A = true → ∃ t ∈ R, t ∉ V.primeFactors) := by
  induction rows generalizing P Q U with
  | nil =>
    have hc : Nat.Coprime P Q := by simpa only [walk, beq_iff_eq] using hw
    refine ⟨U, hs, by simp [wsum, sel], coprime_of_dvd_parts hUP (dvd_refl Q) hc, ?_⟩
    simp [shared, sel]
  | cons r rest ih =>
    obtain ⟨p, b, w⟩ := r
    simp only [walk, Bool.and_eq_true] at hw
    obtain ⟨hrow, hnext⟩ := hw
    have hQ : Q ∣ Q * b := dvd_mul_right _ _
    by_cases hp : p ∈ A
    · simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
        beq_iff_eq] at hrow
      obtain ⟨⟨⟨⟨⟨⟨⟨hu, hul⟩, hug⟩, huc⟩, huw⟩, _⟩, hbl⟩, hbg⟩ := hrow
      let u := priv l p b
      have hu0 : u ≠ 0 := ne_of_gt (Nat.zero_lt_one.trans hu)
      have huc' : Nat.Coprime u P := huc
      have hc : Nat.Coprime U u :=
        coprime_of_dvd_parts hUP (dvd_refl u) huc'.symm
      have hsupport : (U * u).primeFactors ⊆ R := by
        intro t ht
        rw [Nat.primeFactors_mul hU hu0, Finset.mem_union] at ht
        rcases ht with ht | ht
        · exact hs ht
        · exact mem_support_of_dvd (hA p hp).2 hul hug
            (Nat.prime_of_mem_primeFactors ht) (Nat.dvd_of_mem_primeFactors ht)
      obtain ⟨V, hVR, hcount, hVc, hbonus⟩ :=
        ih (P * u) (Q * b) (U * u) hnext (mul_ne_zero hU hu0)
          (mul_dvd_mul hUP (dvd_refl u)) hsupport
      rw [Nat.Coprime.primeFactors_mul hc,
        Finset.card_union_of_disjoint hc.disjoint_primeFactors] at hcount
      refine ⟨V, hVR, ?_, coprime_of_dvd_parts (dvd_refl V) hQ hVc, ?_⟩
      · rw [wsum_cons, ite_eq_left hp]
        have hwt : weight w ≤ u.primeFactors.card := weight_le hu huw
        calc
          U.primeFactors.card + (weight w + wsum rest A) ≤
              U.primeFactors.card + (u.primeFactors.card + wsum rest A) :=
            Nat.add_le_add_left (Nat.add_le_add_right hwt _) _
          _ ≤ V.primeFactors.card := by simpa only [Nat.add_assoc] using hcount
      · intro hsh
        by_cases hb : 1 < b
        · obtain ⟨t, ht⟩ := Nat.nonempty_primeFactors.mpr hb
          have htP := Nat.prime_of_mem_primeFactors ht
          have htd := Nat.dvd_of_mem_primeFactors ht
          refine ⟨t, mem_support_of_dvd (hA p hp).2 hbl hbg htP htd, fun htV => ?_⟩
          have hgcd : Nat.gcd V (Q * b) = 1 := hVc
          have hd : t ∣ Nat.gcd V (Q * b) :=
            Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors htV) (htd.trans (dvd_mul_left _ _))
          rw [hgcd] at hd
          exact htP.ne_one (Nat.dvd_one.mp hd)
        · exact hbonus (by simpa [shared_cons, hp, hb] using hsh)
    · obtain ⟨V, hVR, hcount, hVc, hbonus⟩ :=
        ih (P * priv l p b) (Q * b) U hnext hU
          (hUP.trans (dvd_mul_right _ _)) hs
      refine ⟨V, hVR, ?_, coprime_of_dvd_parts (dvd_refl V) hQ hVc, ?_⟩
      · simpa [wsum_cons, hp] using hcount
      · intro hsh
        exact hbonus (by simpa [shared_cons, hp] using hsh)

/-- Supported selected rows spend at most the support size, including the shared slot. -/
theorem wsum_add_shared_le {l : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    (hw : walk l 1 1 rows = true) (R A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    wsum rows A + (if shared rows A = true then 1 else 0) ≤ R.card := by
  obtain ⟨V, hVR, hcount, _, hbonus⟩ :=
    walk_count R A hA rows 1 1 1 hw one_ne_zero (dvd_refl 1) (by simp)
  have hws : wsum rows A ≤ V.primeFactors.card := by simpa using hcount
  by_cases hsh : shared rows A = true
  · obtain ⟨t, htR, htV⟩ := hbonus hsh
    have hsub : insert t V.primeFactors ⊆ R := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact htR
      · exact hVR hs
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem htV] at hcard
    simpa [hsh] using (Nat.add_le_add_right hws 1).trans hcard
  · simpa [hsh] using hws.trans (Finset.card_le_card hVR)

private theorem zipMax_length (a : ℚ) (xs ys : List ℚ) :
    (zipMax a xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih => cases ys <;> simp [zipMax, ih]

private theorem shiftMax_length (a : ℚ) (ys : List ℚ) (v : ℕ) (xs : List ℚ) :
    (shiftMax a ys v xs).length = xs.length := by
  induction v generalizing xs with
  | zero => exact zipMax_length a xs ys
  | succ v ih => cases xs <;> simp [shiftMax, ih]

private theorem zipMax_at (a : ℚ) (xs ys : List ℚ) (j : ℕ)
    (hx : j < xs.length) (hy : j < ys.length) :
    tableAt (zipMax a xs ys) j = max (tableAt xs j) (a * tableAt ys j) := by
  induction j generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp_all [tableAt, zipMax]
  | succ j ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        exact ih xs ys (by simpa using hx) (by simpa using hy)

private theorem shiftMax_at (a : ℚ) (ys : List ℚ) (v : ℕ) (xs : List ℚ) (j : ℕ)
    (hx : j < xs.length) (hy : v ≤ j → j - v < ys.length) :
    tableAt (shiftMax a ys v xs) j =
      if v ≤ j then max (tableAt xs j) (a * tableAt ys (j - v)) else tableAt xs j := by
  induction v generalizing xs j with
  | zero =>
    simpa [shiftMax] using zipMax_at a xs ys j hx (by simpa using hy (Nat.zero_le j))
  | succ v ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases j with
      | zero => simp [shiftMax, tableAt]
      | succ j =>
        have hy' : v ≤ j → j - v < ys.length := by
          intro h
          simpa using hy (Nat.succ_le_succ h)
        simpa [shiftMax, tableAt, Nat.succ_sub_succ_eq_sub] using
          ih xs j (by simpa using hx) hy'

private theorem table_length (c : ℕ) (allow : Bool) (rows : List (ℕ × ℕ × ℕ)) :
    (table c allow rows).length = c + 1 := by
  induction rows with
  | nil => simp [table]
  | cons r rest ih =>
    obtain ⟨p, b, w⟩ := r
    simp only [table]
    split <;> simp [shiftMax_length, ih]

private theorem tableAt_ones (n j : ℕ) : tableAt (List.replicate n (1 : ℚ)) j = 1 := by
  induction n generalizing j with
  | zero => simp [tableAt]
  | succ n ih => cases j <;> simp [List.replicate_succ, tableAt, ih]

private theorem table_at_cons (c : ℕ) (allow : Bool) (p b w : ℕ)
    (rest : List (ℕ × ℕ × ℕ)) (j : ℕ) (hj : j ≤ c) :
    tableAt (table c allow ((p, b, w) :: rest)) j =
      if (allow = true ∨ ¬ 1 < b) ∧ weight w ≤ j then
        max (tableAt (table c allow rest) j)
          (H p * tableAt (table c allow rest) (j - weight w))
      else tableAt (table c allow rest) j := by
  have hj' : j < (table c allow rest).length := by
    rw [table_length]
    omega
  have hk : weight w ≤ j → j - weight w < (table c allow rest).length := by
    intro _
    omega
  by_cases ha : allow = true ∨ ¬ 1 < b
  · simpa only [table, ha, ite_true, true_and] using
      shiftMax_at (H p) (table c allow rest) (weight w) (table c allow rest) j hj' hk
  · have hnot : ¬ ((allow = true ∨ ¬ 1 < b) ∧ weight w ≤ j) := fun h => ha h.1
    rw [table, ite_eq_right ha, ite_eq_right hnot]

private theorem two_le_H {p : ℕ} (hp : 2 ≤ p) : (1 : ℚ) ≤ H p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold H
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem sel_congr_on {rows : List (ℕ × ℕ × ℕ)} {A D : Finset ℕ}
    (h : ∀ r ∈ rows, r.1 ∈ A ↔ r.1 ∈ D) : sel rows A = sel rows D := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases ha : r.1 ∈ A
    · have hd := hr.mp ha
      simpa [sel, ha, hd] using congrArg (List.cons r) ht
    · have hd : r.1 ∉ D := fun hx => ha (hr.mpr hx)
      simpa [sel, ha, hd] using ht

private theorem prod_le_table (c : ℕ) (allow : Bool) (rows : List (ℕ × ℕ × ℕ))
    (hnd : (rows.map fun r => r.1).Nodup) (A : Finset ℕ)
    (hA : ∀ p ∈ A, 2 ≤ p ∧ p ∈ rows.map fun r => r.1)
    (j : ℕ) (hj : j ≤ c) (hcost : wsum rows A ≤ j)
    (hflag : allow = true ∨ shared rows A = false) :
    ∏ p ∈ A, H p ≤ tableAt (table c allow rows) j := by
  induction rows generalizing A j with
  | nil =>
    have he : A = ∅ := by
      ext p
      constructor
      · intro hp
        have hm := (hA p hp).2
        simp at hm
      · simp
    subst A
    simp [table, tableAt_ones]
  | cons r rest ih =>
    obtain ⟨p, b, w⟩ := r
    change (p :: (rest.map fun r => r.1)).Nodup at hnd
    obtain ⟨habs, hnd'⟩ := List.nodup_cons.mp hnd
    rw [table_at_cons c allow p b w rest j hj]
    by_cases hp : p ∈ A
    · have hD : ∀ x ∈ A.erase p, 2 ≤ x ∧ x ∈ rest.map fun r => r.1 := by
        intro x hx
        obtain ⟨hxne, hxA⟩ := Finset.mem_erase.mp hx
        obtain ⟨hx2, hm⟩ := hA x hxA
        change x ∈ p :: (rest.map fun r => r.1) at hm
        exact ⟨hx2, (List.mem_cons.mp hm).resolve_left hxne⟩
      have hsel : sel rest A = sel rest (A.erase p) := by
        apply sel_congr_on
        intro r hr
        have hm : r.1 ∈ rest.map fun r => r.1 := List.mem_map.mpr ⟨r, hr, rfl⟩
        have hne : r.1 ≠ p := fun h => habs (h ▸ hm)
        simp [hne]
      have hws : wsum rest A = wsum rest (A.erase p) := by simp only [wsum, hsel]
      have hsh : shared rest A = shared rest (A.erase p) := by simp only [shared, hsel]
      rw [wsum_cons, ite_eq_left hp, hws] at hcost
      have hflags : (allow = true ∨ ¬ 1 < b) ∧
          (allow = true ∨ shared rest (A.erase p) = false) := by
        rcases hflag with ha | hs
        · exact ⟨Or.inl ha, Or.inl ha⟩
        · have hb : ¬ 1 < b := by
            intro hb
            simp [shared_cons, hp, hb] at hs
          exact ⟨Or.inr hb, Or.inr (by simpa [shared_cons, hp, hb, hsh] using hs)⟩
      rw [ite_eq_left (show (allow = true ∨ ¬ 1 < b) ∧ weight w ≤ j from
        ⟨hflags.1, by omega⟩)]
      have ht := ih hnd' (A.erase p) hD (j - weight w) (by omega) (by omega) hflags.2
      rw [← Finset.mul_prod_erase A H hp]
      exact (mul_le_mul_of_nonneg_left ht (zero_le_one.trans (two_le_H (hA p hp).1))).trans
        (le_max_right _ _)
    · have hD : ∀ x ∈ A, 2 ≤ x ∧ x ∈ rest.map fun r => r.1 := by
        intro x hx
        obtain ⟨hx2, hm⟩ := hA x hx
        change x ∈ p :: (rest.map fun r => r.1) at hm
        exact ⟨hx2, (List.mem_cons.mp hm).resolve_left (fun h => hp (h ▸ hx))⟩
      have ht := ih hnd' A hD j hj (by simpa [wsum_cons, hp] using hcost)
        (by simpa [shared_cons, hp] using hflag)
      split
      · exact ht.trans (le_max_left _ _)
      · exact ht

/-- The bounded selection product fits the knapsack with the given initial shared flag. -/
theorem prod_le_dpBound {rows : List (ℕ × ℕ × ℕ)}
    (hnd : (rows.map fun r => r.1).Nodup) (A : Finset ℕ)
    (hA : ∀ p ∈ A, 2 ≤ p ∧ p ∈ rows.map fun r => r.1) {c : ℕ} {s0 : Bool}
    (hc : wsum rows A + (if s0 = false ∧ shared rows A = true then 1 else 0) ≤ c) :
    ∏ p ∈ A, H p ≤ dpBound rows c s0 := by
  cases s0 with
  | true =>
    have ht := prod_le_table c true rows hnd A hA c le_rfl (by simpa using hc) (Or.inl rfl)
    simpa [dpBound] using ht
  | false =>
    by_cases hsh : shared rows A = true
    · have hcost : wsum rows A + 1 ≤ c := by simpa [hsh] using hc
      have hc0 : c ≠ 0 := by omega
      have ht := prod_le_table c true rows hnd A hA (c - 1) (by omega) (by omega) (Or.inl rfl)
      simpa [dpBound, hc0] using
        ht.trans (le_max_right (tableAt (table c false rows) c) _)
    · have hs : shared rows A = false := by
        cases h : shared rows A with
        | false => rfl
        | true => exact (hsh h).elim
      have ht := prod_le_table c false rows hnd A hA c le_rfl
        (by simpa [hsh] using hc) (Or.inr hs)
      by_cases hc0 : c = 0
      · simpa [dpBound, hc0] using ht
      · simpa [dpBound, hc0] using
          ht.trans (le_max_left _ (tableAt (table c true rows) (c - 1)))

private theorem ascFrom_lt {p : ℕ} {ps : List ℕ} (h : ascFrom p ps = true)
    {x : ℕ} (hx : x ∈ ps) : p < x := by
  induction ps generalizing p with
  | nil => simp at hx
  | cons q qs ih =>
    simp only [ascFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact h.1.trans (ih h.2 hx)

private theorem ascFrom_nodup {p : ℕ} {ps : List ℕ} (h : ascFrom p ps = true) :
    (p :: ps).Nodup := by
  induction ps generalizing p with
  | nil => simp
  | cons q qs ih =>
    apply List.nodup_cons.mpr
    refine ⟨fun hp => (Nat.lt_irrefl p) (ascFrom_lt h hp), ?_⟩
    simp only [ascFrom, Bool.and_eq_true] at h
    exact ih h.2

private theorem asc_nodup {ps : List ℕ} (h : asc ps = true) : ps.Nodup := by
  cases ps with
  | nil => simp
  | cons p ps => exact ascFrom_nodup (p := p) h

private theorem coverFrom_mem {t : ℕ} (ht : t.Prime) (k n : ℕ) (ps : List ℕ)
    (h : coverFrom k n ps = true) (hlo : n ≤ t) (hhi : t < n + k) : t ∈ ps := by
  induction k generalizing n ps with
  | zero => omega
  | succ k ih =>
    cases ps with
    | nil =>
      simp only [coverFrom, Bool.and_eq_true] at h
      by_cases he : t = n
      · subst t
        exact (hasDiv_sound ht 40 h.1).elim
      · exact ih (n + 1) [] h.2 (by omega) (by omega)
    | cons p ps =>
      by_cases hp : n = p
      · rw [coverFrom, ite_eq_left hp] at h
        by_cases he : t = n
        · exact List.mem_cons.mpr (Or.inl (he.trans hp))
        · exact List.mem_cons_of_mem _ (ih (n + 1) ps h (by omega) (by omega))
      · rw [coverFrom, ite_eq_right hp, Bool.and_eq_true] at h
        by_cases he : t = n
        · subst t
          exact (hasDiv_sound ht 40 h.1).elim
        · exact ih (n + 1) (p :: ps) h.2 (by omega) (by omega)

private theorem coverOK_sound {B : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    (hc : coverOK B rows = true) :
    (rows.map Prod.fst).Nodup ∧
      ∀ p, p.Prime → 3 ≤ p → p ≤ B → p ∈ rows.map Prod.fst := by
  simp only [coverOK, Bool.and_eq_true] at hc
  refine ⟨asc_nodup hc.1, fun p hp hlo hhi => ?_⟩
  exact (List.mem_filter.mp (coverFrom_mem hp (B - 2) 3 _ hc.2 hlo (by omega))).1

private theorem map_filter_nodup {α β : Type*} (f : α → β) (k : α → Bool) (xs : List α)
    (h : (xs.map f).Nodup) : ((xs.filter k).map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (f x :: xs.map f).Nodup at h
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    by_cases hx : k x = true
    · have hcons : (f x :: (xs.filter k).map f).Nodup := by
        refine List.nodup_cons.mpr ⟨fun hm => hn ?_, ih ht⟩
        obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, he⟩
      simpa [List.filter_cons, hx] using hcons
    · simpa [List.filter_cons, hx] using ih ht

private theorem mandRows_eq_sel (rows : List (ℕ × ℕ × ℕ)) (mand : List ℕ) :
    mandRows rows mand = sel rows mand.toFinset := by
  have htest (p : ℕ) : mand.contains p = decide (p ∈ mand.toFinset) := by
    by_cases hp : p ∈ mand
    · simp [hp]
    · cases h : mand.contains p with
      | false => simp [hp]
      | true => exact (hp (List.contains_iff_mem.mp h)).elim
  simp only [mandRows, sel, htest]

private theorem mandWeight_eq (rows : List (ℕ × ℕ × ℕ)) (mand : List ℕ) :
    mandWeight rows mand = wsum rows mand.toFinset := by
  simp only [mandWeight, wsum, mandRows_eq_sel]

private theorem mandShared_eq (rows : List (ℕ × ℕ × ℕ)) (mand : List ℕ) :
    mandShared rows mand = shared rows mand.toFinset := by
  simp only [mandShared, shared, mandRows_eq_sel]

private theorem costs_split (rows : List (ℕ × ℕ × ℕ)) {A M : Finset ℕ} (hm : M ⊆ A) :
    wsum rows A = wsum rows M + wsum rows (A \ M) ∧
      shared rows A = (shared rows M || shared rows (A \ M)) := by
  induction rows with
  | nil => simp [wsum, shared, sel]
  | cons r rs ih =>
    obtain ⟨p, b, w⟩ := r
    obtain ⟨hw, hs⟩ := ih
    by_cases hpM : p ∈ M
    · have hpA := hm hpM
      by_cases hb : 1 < b
      all_goals
        simp [wsum_cons, shared_cons, hpA, hpM, hb, hw, hs, Nat.add_assoc]
    · by_cases hpA : p ∈ A
      · by_cases hb : 1 < b
        all_goals
          simp [wsum_cons, shared_cons, hpA, hpM, hb, hw, hs, Nat.add_left_comm]
      · simp [wsum_cons, shared_cons, hpA, hpM, hw, hs]

private theorem sel_without_mand (rows : List (ℕ × ℕ × ℕ)) (mand : List ℕ)
    (D : Finset ℕ) (hD : ∀ p ∈ D, p ∉ mand) :
    sel (rows.filter fun r => !mand.contains r.1) D = sel rows D := by
  unfold sel
  rw [List.filter_filter]
  apply congrArg (fun f : (ℕ × ℕ × ℕ) → Bool => rows.filter f)
  funext r
  by_cases hr : r.1 ∈ D
  · simp [hr, hD r.1 hr]
  · simp [hr]

private theorem split_prod {A M : Finset ℕ} (hM : M ⊆ A) :
    ∏ p ∈ A, H p = (∏ p ∈ M, H p) * ∏ p ∈ A \ M, H p := by
  have he : M ∪ (A \ M) = A := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hp | ⟨hp, _⟩)
      · exact hM hp
      · exact hp
    · intro hp
      by_cases hm : p ∈ M
      · exact Or.inl hm
      · exact Or.inr ⟨hp, hm⟩
  have hd : Disjoint M (A \ M) := by
    apply Finset.disjoint_left.mpr
    intro p hp hd
    exact (Finset.mem_sdiff.mp hd).2 hp
  rw [← Finset.prod_union hd, he]

private theorem three_le_of_mem {N p : ℕ} (h : OddPerfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hn : Odd N := h.odd
  by_contra hlt
  have he : p = 2 := by omega
  subst p
  obtain ⟨k, hk⟩ := hn
  obtain ⟨j, hj⟩ := Nat.dvd_of_mem_primeFactors hp
  omega

/-- A passing private parts cap excludes an odd perfect number with the stated support. -/
theorem false_of_private_parts {N q a m l w B : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    {mand : List ℕ} {hq' : ℚ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2) (hl286 : l < 286)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hRw : R.card ≤ w) (hw1 : 1 ≤ w)
    (h20 : 20 * w ≤ l - 2) (hB : l ≤ B) (hwB : w * 2 < B - 1)
    (hsupp : ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hwalk : walk l 1 1 rows = true) (hcover : coverOK B rows = true)
    (hmand : ∀ p ∈ mand, p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ B) (hmnd : mand.Nodup)
    (hqb : (q : ℚ) / ((q : ℚ) - 1) ≤ hq')
    (hcap : capOK B w rows mand hq' = true) : False := by
  let A := N.primeFactors.filter (fun p => p ≠ q ∧ p ≤ B)
  let T := N.primeFactors.filter (fun p => p ≠ q ∧ B < p)
  let M := mand.toFinset
  let D := A \ M
  let rest := rows.filter fun r => !mand.contains r.1
  let used := wsum rows M + (if shared rows M = true then 1 else 0)
  let bound := dpBound rest (w - used) (shared rows M)
  let tail := 1 / (1 - ((w * 2 : ℕ) : ℚ) / ((B : ℚ) - 1))
  have ha : a ≠ 0 := by
    obtain ⟨k, hk⟩ := (EqSupport.euler_frame h hq hN hqm).2.2.1
    omega
  have hqin : q ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, h.ne_zero⟩
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self q ha) _
  have hA {p : ℕ} (hp : p ∈ A) : p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ B :=
    Finset.mem_filter.mp hp
  have hT {p : ℕ} (hp : p ∈ T) : p ∈ N.primeFactors ∧ p ≠ q ∧ B < p :=
    Finset.mem_filter.mp hp
  have hMA : M ⊆ A := by
    intro p hp
    exact Finset.mem_filter.mpr (hmand p (List.mem_toFinset.mp hp))
  have hD {p : ℕ} (hp : p ∈ D) : p ∈ A ∧ p ∉ mand := by
    obtain ⟨hpA, hpM⟩ := Finset.mem_sdiff.mp hp
    exact ⟨hpA, fun hm => hpM (List.mem_toFinset.mpr hm)⟩
  obtain ⟨hnd, hcover'⟩ := coverOK_sound hcover
  have hentry {p : ℕ} (hp : p ∈ A) : p ∈ rows.map Prod.fst :=
    hcover' p (Nat.prime_of_mem_primeFactors (hA hp).1)
      (three_le_of_mem h (hA hp).1) (hA hp).2.2
  have hbudget := (wsum_add_shared_le hwalk R A fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (hA hp).1, hsupp p (hA hp).1 (hA hp).2.1⟩).trans hRw
  obtain ⟨hweights, hshared⟩ := costs_split rows hMA
  change wsum rows A = wsum rows M + wsum rows D at hweights
  change shared rows A = (shared rows M || shared rows D) at hshared
  rw [hweights, hshared] at hbudget
  have hcost : used +
      (wsum rows D + (if shared rows M = false ∧ shared rows D = true then 1 else 0)) ≤ w := by
    cases hm : shared rows M <;> cases hd : shared rows D <;>
      simp [used, hm, hd] at hbudget ⊢ <;> omega
  have hused : used ≤ w := by omega
  have hs : sel rest D = sel rows D := sel_without_mand rows mand D fun p hp => (hD hp).2
  have hwsRest : wsum rest D = wsum rows D := by simp only [wsum, hs]
  have hshRest : shared rest D = shared rows D := by simp only [shared, hs]
  have hrestcost :
      wsum rest D + (if shared rows M = false ∧ shared rest D = true then 1 else 0) ≤
        w - used := by
    let fee (s : Bool) : ℕ := if shared rows M = false ∧ s = true then 1 else 0
    change wsum rest D + fee (shared rest D) ≤ w - used
    have hfeeCost : used + (wsum rows D + fee (shared rows D)) ≤ w := hcost
    rw [hwsRest, hshRest]
    omega
  have hrestentry : ∀ p ∈ D, 2 ≤ p ∧ p ∈ rest.map fun r => r.1 := by
    intro p hp
    obtain ⟨hpA, hpm⟩ := hD hp
    obtain ⟨r, hr, hrp⟩ := List.mem_map.mp (hentry hpA)
    refine ⟨(Nat.prime_of_mem_primeFactors (hA hpA).1).two_le, ?_⟩
    apply List.mem_map.mpr
    refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hrp⟩
    have hfalse : mand.contains p = false := by
      cases hc : mand.contains p with
      | false => rfl
      | true => exact (hpm (List.contains_iff_mem.mp hc)).elim
    rw [hrp, hfalse]; rfl
  have hdp : ∏ p ∈ D, H p ≤ bound :=
    prod_le_dpBound (map_filter_nodup Prod.fst _ rows hnd) D hrestentry hrestcost
  have htail : ∏ p ∈ T, H p ≤ tail :=
    prod_div_pred_le_of_supported_of_lt_286 hl hl2 hl286 R T hR hRw hw1 h20 hB
      (fun p hp => ⟨Nat.prime_of_mem_primeFactors (hT hp).1, (hT hp).2.2,
        hsupp p (hT hp).1 (hT hp).2.1⟩) hwB
  have he : A ∪ T = N.primeFactors.erase q := by
    ext p
    simp only [A, T, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hp, hne, _⟩ | ⟨hp, hne, _⟩) <;> exact ⟨hne, hp⟩
    · rintro ⟨hne, hp⟩
      rcases le_or_gt p B with hle | hlt
      · exact Or.inl ⟨hp, hne, hle⟩
      · exact Or.inr ⟨hp, hne, hlt⟩
  have hdis : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    exact (not_lt_of_ge (hA hp).2.2) (hT ht).2.2
  have hordinary : ∏ p ∈ N.primeFactors.erase q, H p =
      (∏ p ∈ A, H p) * ∏ p ∈ T, H p := by
    rw [← he, Finset.prod_union hdis]
  have hmprod : ∏ p ∈ M, H p = (mand.map H).prod := by
    exact List.prod_toFinset _ hmnd
  have hhead : ∏ p ∈ A, H p = (mand.map H).prod * ∏ p ∈ D, H p := by
    simpa only [hmprod] using split_prod hMA
  have hab : (2 : ℚ) < ∏ p ∈ N.primeFactors, H p := two_lt_prod_primeFactors_div h
  rw [← Finset.mul_prod_erase N.primeFactors H hqin, hordinary, hhead] at hab
  have hM0 : 0 ≤ (mand.map H).prod := by
    rw [← hmprod]
    exact Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (two_le_H (Nat.prime_of_mem_primeFactors (hA (hMA hp)).1).two_le)
  have hD0 : 0 ≤ ∏ p ∈ D, H p :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (two_le_H (hrestentry p hp).1)
  have hT0 : 0 ≤ ∏ p ∈ T, H p :=
    Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (two_le_H (Nat.prime_of_mem_primeFactors (hT hp).1).two_le)
  have hq0 : 0 ≤ hq' := (zero_le_one.trans (two_le_H hq.two_le)).trans hqb
  have hnear : H q * (mand.map H).prod * (∏ p ∈ D, H p) ≤
      hq' * (mand.map H).prod * bound :=
    mul_le_mul (mul_le_mul_of_nonneg_right hqb hM0) hdp hD0 (mul_nonneg hq0 hM0)
  have hc : hq' * (mand.map H).prod * bound * tail ≤ 2 := by
    simp only [capOK, mandWeight_eq, mandShared_eq, Bool.or_eq_true, decide_eq_true_eq] at hcap
    change w < used ∨ hq' * (mand.map H).prod * bound * tail ≤ 2 at hcap
    exact hcap.resolve_left (not_lt_of_ge hused)
  have hupper := mul_le_mul hnear htail hT0 (mul_nonneg (mul_nonneg hq0 hM0) (hD0.trans hdp))
  exact (not_lt_of_ge (hupper.trans hc)) (by simpa only [mul_assoc] using hab)

/-- The cap test with a tail parameter `t`: with the mandatory primes `mand` charged first,
the bound with the tail factor `1 / (1 - w t / (B - 1))` is at most `2`. -/
def capOKT (B w t : ℕ) (rows : List (ℕ × ℕ × ℕ)) (mand : List ℕ) (hq' : ℚ) : Bool :=
  let used := mandWeight rows mand + (if mandShared rows mand then 1 else 0)
  decide (w < used) ||
    decide (hq' * (mand.map H).prod *
      dpBound (rows.filter fun r => !mand.contains r.1) (w - used) (mandShared rows mand) *
      (1 / (1 - ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1))) ≤ 2)

/-- A passing private parts cap with tail parameters `D` and `t` excludes an odd perfect
number with the stated support.
Restricted result; no published source was checked; novelty not verified. -/
theorem false_of_private_parts_of_tail {N q a m l w B D t : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    {mand : List ℕ} {hq' : ℚ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hRw : R.card ≤ w) (hw1 : 1 ≤ w)
    (hD1 : 1 ≤ D) (hD : 2 * D * w ≤ l - 2) (ht : l < (t + 1 + D).choose D)
    (hB : l ≤ B) (hwB : w * t < B - 1)
    (hsupp : ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hwalk : walk l 1 1 rows = true) (hcover : coverOK B rows = true)
    (hmand : ∀ p ∈ mand, p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ B) (hmnd : mand.Nodup)
    (hqb : (q : ℚ) / ((q : ℚ) - 1) ≤ hq')
    (hcap : capOKT B w t rows mand hq' = true) : False := by
  let A := N.primeFactors.filter (fun p => p ≠ q ∧ p ≤ B)
  let T := N.primeFactors.filter (fun p => p ≠ q ∧ B < p)
  let M := mand.toFinset
  let U := A \ M
  let rest := rows.filter fun r => !mand.contains r.1
  let used := wsum rows M + (if shared rows M = true then 1 else 0)
  let bound := dpBound rest (w - used) (shared rows M)
  let tail := 1 / (1 - ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1))
  have ha : a ≠ 0 := by
    obtain ⟨k, hk⟩ := (EqSupport.euler_frame h hq hN hqm).2.2.1
    omega
  have hqin : q ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, h.ne_zero⟩
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self q ha) _
  have hA {p : ℕ} (hp : p ∈ A) : p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ B :=
    Finset.mem_filter.mp hp
  have hT {p : ℕ} (hp : p ∈ T) : p ∈ N.primeFactors ∧ p ≠ q ∧ B < p :=
    Finset.mem_filter.mp hp
  have hMA : M ⊆ A := by
    intro p hp
    exact Finset.mem_filter.mpr (hmand p (List.mem_toFinset.mp hp))
  have hU {p : ℕ} (hp : p ∈ U) : p ∈ A ∧ p ∉ mand := by
    obtain ⟨hpA, hpM⟩ := Finset.mem_sdiff.mp hp
    exact ⟨hpA, fun hm => hpM (List.mem_toFinset.mpr hm)⟩
  obtain ⟨hnd, hcover'⟩ := coverOK_sound hcover
  have hentry {p : ℕ} (hp : p ∈ A) : p ∈ rows.map Prod.fst :=
    hcover' p (Nat.prime_of_mem_primeFactors (hA hp).1)
      (three_le_of_mem h (hA hp).1) (hA hp).2.2
  have hbudget := (wsum_add_shared_le hwalk R A fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (hA hp).1, hsupp p (hA hp).1 (hA hp).2.1⟩).trans hRw
  obtain ⟨hweights, hshared⟩ := costs_split rows hMA
  change wsum rows A = wsum rows M + wsum rows U at hweights
  change shared rows A = (shared rows M || shared rows U) at hshared
  rw [hweights, hshared] at hbudget
  have hcost : used +
      (wsum rows U + (if shared rows M = false ∧ shared rows U = true then 1 else 0)) ≤ w := by
    cases hm : shared rows M <;> cases hd : shared rows U <;>
      simp [used, hm, hd] at hbudget ⊢ <;> omega
  have hused : used ≤ w := by omega
  have hs : sel rest U = sel rows U := sel_without_mand rows mand U fun p hp => (hU hp).2
  have hwsRest : wsum rest U = wsum rows U := by simp only [wsum, hs]
  have hshRest : shared rest U = shared rows U := by simp only [shared, hs]
  have hrestcost :
      wsum rest U + (if shared rows M = false ∧ shared rest U = true then 1 else 0) ≤
        w - used := by
    let fee (s : Bool) : ℕ := if shared rows M = false ∧ s = true then 1 else 0
    change wsum rest U + fee (shared rest U) ≤ w - used
    have hfeeCost : used + (wsum rows U + fee (shared rows U)) ≤ w := hcost
    rw [hwsRest, hshRest]
    omega
  have hrestentry : ∀ p ∈ U, 2 ≤ p ∧ p ∈ rest.map fun r => r.1 := by
    intro p hp
    obtain ⟨hpA, hpm⟩ := hU hp
    obtain ⟨r, hr, hrp⟩ := List.mem_map.mp (hentry hpA)
    refine ⟨(Nat.prime_of_mem_primeFactors (hA hpA).1).two_le, ?_⟩
    apply List.mem_map.mpr
    refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hrp⟩
    have hfalse : mand.contains p = false := by
      cases hc : mand.contains p with
      | false => rfl
      | true => exact (hpm (List.contains_iff_mem.mp hc)).elim
    rw [hrp, hfalse]; rfl
  have hdp : ∏ p ∈ U, H p ≤ bound :=
    prod_le_dpBound (map_filter_nodup Prod.fst _ rows hnd) U hrestentry hrestcost
  have htail : ∏ p ∈ T, H p ≤ tail :=
    prod_div_pred_le_of_supported (D := D) (t := t) hl hl2 R T hR hRw hw1 hD1 hD ht hB
      (fun p hp => ⟨Nat.prime_of_mem_primeFactors (hT hp).1, (hT hp).2.2,
        hsupp p (hT hp).1 (hT hp).2.1⟩) hwB
  have he : A ∪ T = N.primeFactors.erase q := by
    ext p
    simp only [A, T, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hp, hne, _⟩ | ⟨hp, hne, _⟩) <;> exact ⟨hne, hp⟩
    · rintro ⟨hne, hp⟩
      rcases le_or_gt p B with hle | hlt
      · exact Or.inl ⟨hp, hne, hle⟩
      · exact Or.inr ⟨hp, hne, hlt⟩
  have hdis : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    exact (not_lt_of_ge (hA hp).2.2) (hT ht).2.2
  have hordinary : ∏ p ∈ N.primeFactors.erase q, H p =
      (∏ p ∈ A, H p) * ∏ p ∈ T, H p := by
    rw [← he, Finset.prod_union hdis]
  have hmprod : ∏ p ∈ M, H p = (mand.map H).prod := by
    exact List.prod_toFinset _ hmnd
  have hhead : ∏ p ∈ A, H p = (mand.map H).prod * ∏ p ∈ U, H p := by
    simpa only [hmprod] using split_prod hMA
  have hab : (2 : ℚ) < ∏ p ∈ N.primeFactors, H p := two_lt_prod_primeFactors_div h
  rw [← Finset.mul_prod_erase N.primeFactors H hqin, hordinary, hhead] at hab
  have hM0 : 0 ≤ (mand.map H).prod := by
    rw [← hmprod]
    exact Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (two_le_H (Nat.prime_of_mem_primeFactors (hA (hMA hp)).1).two_le)
  have hU0 : 0 ≤ ∏ p ∈ U, H p :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (two_le_H (hrestentry p hp).1)
  have hT0 : 0 ≤ ∏ p ∈ T, H p :=
    Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (two_le_H (Nat.prime_of_mem_primeFactors (hT hp).1).two_le)
  have hq0 : 0 ≤ hq' := (zero_le_one.trans (two_le_H hq.two_le)).trans hqb
  have hnear : H q * (mand.map H).prod * (∏ p ∈ U, H p) ≤
      hq' * (mand.map H).prod * bound :=
    mul_le_mul (mul_le_mul_of_nonneg_right hqb hM0) hdp hU0 (mul_nonneg hq0 hM0)
  have hc : hq' * (mand.map H).prod * bound * tail ≤ 2 := by
    simp only [capOKT, mandWeight_eq, mandShared_eq, Bool.or_eq_true, decide_eq_true_eq] at hcap
    change w < used ∨ hq' * (mand.map H).prod * bound * tail ≤ 2 at hcap
    exact hcap.resolve_left (not_lt_of_ge hused)
  have hupper := mul_le_mul hnear htail hT0 (mul_nonneg (mul_nonneg hq0 hM0) (hU0.trans hdp))
  exact (not_lt_of_ge (hupper.trans hc)) (by simpa only [mul_assoc] using hab)

/-- The cap test with a tail parameter `t` and a list `excl` of excluded primes: the rows of
the excluded primes are left out of the optional table. The test does not check
`w * t < B - 1` and does not check that the excluded primes are absent; the soundness theorem
has both hypotheses. -/
def capOKTX (B w t : ℕ) (rows : List (ℕ × ℕ × ℕ)) (mand excl : List ℕ) (hq' : ℚ) : Bool :=
  let used := mandWeight rows mand + (if mandShared rows mand then 1 else 0)
  decide (w < used) ||
    decide (hq' * (mand.map H).prod *
      dpBound (rows.filter fun r => !mand.contains r.1 && !excl.contains r.1) (w - used)
        (mandShared rows mand) *
      (1 / (1 - ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1))) ≤ 2)

/-- A passing private parts cap with tail parameters `D` and `t` and with excluded primes
that do not divide `N` excludes an odd perfect number with the stated support.
Restricted result; no published source was checked; novelty not verified. -/
theorem false_of_private_parts_of_tail_of_excluded {N q a m l w B D t : ℕ}
    {rows : List (ℕ × ℕ × ℕ)} {mand excl : List ℕ} {hq' : ℚ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hRw : R.card ≤ w) (hw1 : 1 ≤ w)
    (hD1 : 1 ≤ D) (hD : 2 * D * w ≤ l - 2) (ht : l < (t + 1 + D).choose D)
    (hB : l ≤ B) (hwB : w * t < B - 1)
    (hsupp : ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hwalk : walk l 1 1 rows = true) (hcover : coverOK B rows = true)
    (hmand : ∀ p ∈ mand, p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ B) (hmnd : mand.Nodup)
    (hexcl : ∀ p ∈ excl, p ∉ N.primeFactors)
    (hqb : (q : ℚ) / ((q : ℚ) - 1) ≤ hq')
    (hcap : capOKTX B w t rows mand excl hq' = true) : False := by
  let A := N.primeFactors.filter (fun p => p ≠ q ∧ p ≤ B)
  let T := N.primeFactors.filter (fun p => p ≠ q ∧ B < p)
  let M := mand.toFinset
  let U := A \ M
  let rest := rows.filter fun r => !mand.contains r.1 && !excl.contains r.1
  let used := wsum rows M + (if shared rows M = true then 1 else 0)
  let bound := dpBound rest (w - used) (shared rows M)
  let tail := 1 / (1 - ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1))
  have ha : a ≠ 0 := by
    obtain ⟨k, hk⟩ := (EqSupport.euler_frame h hq hN hqm).2.2.1
    omega
  have hqin : q ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, h.ne_zero⟩
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self q ha) _
  have hA {p : ℕ} (hp : p ∈ A) : p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ B :=
    Finset.mem_filter.mp hp
  have hT {p : ℕ} (hp : p ∈ T) : p ∈ N.primeFactors ∧ p ≠ q ∧ B < p :=
    Finset.mem_filter.mp hp
  have hMA : M ⊆ A := by
    intro p hp
    exact Finset.mem_filter.mpr (hmand p (List.mem_toFinset.mp hp))
  have hU {p : ℕ} (hp : p ∈ U) : p ∈ A ∧ p ∉ mand := by
    obtain ⟨hpA, hpM⟩ := Finset.mem_sdiff.mp hp
    exact ⟨hpA, fun hm => hpM (List.mem_toFinset.mpr hm)⟩
  have hkeep (p : ℕ) (hp : p ∈ U) : (!mand.contains p && !excl.contains p) = true := by
    have hpm := (hU hp).2
    have hpx : p ∉ excl := fun hx => hexcl p hx (hA (hU hp).1).1
    have hmfalse : mand.contains p = false := by
      cases hc : mand.contains p with
      | false => rfl
      | true => exact (hpm (List.contains_iff_mem.mp hc)).elim
    have hxfalse : excl.contains p = false := by
      cases hc : excl.contains p with
      | false => rfl
      | true => exact (hpx (List.contains_iff_mem.mp hc)).elim
    rw [hmfalse, hxfalse]
    rfl
  obtain ⟨hnd, hcover'⟩ := coverOK_sound hcover
  have hentry {p : ℕ} (hp : p ∈ A) : p ∈ rows.map Prod.fst :=
    hcover' p (Nat.prime_of_mem_primeFactors (hA hp).1)
      (three_le_of_mem h (hA hp).1) (hA hp).2.2
  have hbudget := (wsum_add_shared_le hwalk R A fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (hA hp).1, hsupp p (hA hp).1 (hA hp).2.1⟩).trans hRw
  obtain ⟨hweights, hshared⟩ := costs_split rows hMA
  change wsum rows A = wsum rows M + wsum rows U at hweights
  change shared rows A = (shared rows M || shared rows U) at hshared
  rw [hweights, hshared] at hbudget
  have hcost : used +
      (wsum rows U + (if shared rows M = false ∧ shared rows U = true then 1 else 0)) ≤ w := by
    cases hm : shared rows M <;> cases hd : shared rows U <;>
      simp [used, hm, hd] at hbudget ⊢ <;> omega
  have hused : used ≤ w := by omega
  have hs : sel rest U = sel rows U := by
    change sel (rows.filter fun r => !mand.contains r.1 && !excl.contains r.1) U = sel rows U
    unfold sel
    rw [List.filter_filter]
    apply congrArg (fun f : (ℕ × ℕ × ℕ) → Bool => rows.filter f)
    funext r
    by_cases hr : r.1 ∈ U
    · rw [hkeep r.1 hr]
      simp [hr]
    · simp [hr]
  have hwsRest : wsum rest U = wsum rows U := by simp only [wsum, hs]
  have hshRest : shared rest U = shared rows U := by simp only [shared, hs]
  have hrestcost :
      wsum rest U + (if shared rows M = false ∧ shared rest U = true then 1 else 0) ≤
        w - used := by
    let fee (s : Bool) : ℕ := if shared rows M = false ∧ s = true then 1 else 0
    change wsum rest U + fee (shared rest U) ≤ w - used
    have hfeeCost : used + (wsum rows U + fee (shared rows U)) ≤ w := hcost
    rw [hwsRest, hshRest]
    omega
  have hrestentry : ∀ p ∈ U, 2 ≤ p ∧ p ∈ rest.map fun r => r.1 := by
    intro p hp
    have hpA := (hU hp).1
    obtain ⟨r, hr, hrp⟩ := List.mem_map.mp (hentry hpA)
    refine ⟨(Nat.prime_of_mem_primeFactors (hA hpA).1).two_le, ?_⟩
    apply List.mem_map.mpr
    refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hrp⟩
    simpa only [hrp] using hkeep p hp
  have hdp : ∏ p ∈ U, H p ≤ bound :=
    prod_le_dpBound (map_filter_nodup Prod.fst _ rows hnd) U hrestentry hrestcost
  have htail : ∏ p ∈ T, H p ≤ tail :=
    prod_div_pred_le_of_supported (D := D) (t := t) hl hl2 R T hR hRw hw1 hD1 hD ht hB
      (fun p hp => ⟨Nat.prime_of_mem_primeFactors (hT hp).1, (hT hp).2.2,
        hsupp p (hT hp).1 (hT hp).2.1⟩) hwB
  have he : A ∪ T = N.primeFactors.erase q := by
    ext p
    simp only [A, T, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hp, hne, _⟩ | ⟨hp, hne, _⟩) <;> exact ⟨hne, hp⟩
    · rintro ⟨hne, hp⟩
      rcases le_or_gt p B with hle | hlt
      · exact Or.inl ⟨hp, hne, hle⟩
      · exact Or.inr ⟨hp, hne, hlt⟩
  have hdis : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    exact (not_lt_of_ge (hA hp).2.2) (hT ht).2.2
  have hordinary : ∏ p ∈ N.primeFactors.erase q, H p =
      (∏ p ∈ A, H p) * ∏ p ∈ T, H p := by
    rw [← he, Finset.prod_union hdis]
  have hmprod : ∏ p ∈ M, H p = (mand.map H).prod := by
    exact List.prod_toFinset _ hmnd
  have hhead : ∏ p ∈ A, H p = (mand.map H).prod * ∏ p ∈ U, H p := by
    simpa only [hmprod] using split_prod hMA
  have hab : (2 : ℚ) < ∏ p ∈ N.primeFactors, H p := two_lt_prod_primeFactors_div h
  rw [← Finset.mul_prod_erase N.primeFactors H hqin, hordinary, hhead] at hab
  have hM0 : 0 ≤ (mand.map H).prod := by
    rw [← hmprod]
    exact Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (two_le_H (Nat.prime_of_mem_primeFactors (hA (hMA hp)).1).two_le)
  have hU0 : 0 ≤ ∏ p ∈ U, H p :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (two_le_H (hrestentry p hp).1)
  have hT0 : 0 ≤ ∏ p ∈ T, H p :=
    Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (two_le_H (Nat.prime_of_mem_primeFactors (hT hp).1).two_le)
  have hq0 : 0 ≤ hq' := (zero_le_one.trans (two_le_H hq.two_le)).trans hqb
  have hnear : H q * (mand.map H).prod * (∏ p ∈ U, H p) ≤
      hq' * (mand.map H).prod * bound :=
    mul_le_mul (mul_le_mul_of_nonneg_right hqb hM0) hdp hU0 (mul_nonneg hq0 hM0)
  have hc : hq' * (mand.map H).prod * bound * tail ≤ 2 := by
    simp only [capOKTX, mandWeight_eq, mandShared_eq, Bool.or_eq_true, decide_eq_true_eq] at hcap
    change w < used ∨ hq' * (mand.map H).prod * bound * tail ≤ 2 at hcap
    exact hcap.resolve_left (not_lt_of_ge hused)
  have hupper := mul_le_mul hnear htail hT0 (mul_nonneg (mul_nonneg hq0 hM0) (hU0.trans hdp))
  exact (not_lt_of_ge (hupper.trans hc)) (by simpa only [mul_assoc] using hab)

end OddPerfect.PrivParts

#print axioms OddPerfect.PrivParts.wsum_add_shared_le
#print axioms OddPerfect.PrivParts.prod_le_dpBound
#print axioms OddPerfect.PrivParts.false_of_private_parts
#print axioms OddPerfect.PrivParts.capOKT
#print axioms OddPerfect.PrivParts.false_of_private_parts_of_tail
#print axioms OddPerfect.PrivParts.capOKTX
#print axioms OddPerfect.PrivParts.false_of_private_parts_of_tail_of_excluded
