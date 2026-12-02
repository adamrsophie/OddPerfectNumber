import OddPerfect.CommonIndexPrivateParts

/-!
A checker for row data at a fixed prime l above 97: every
admissible set of small primes costs more than five receivers. The theorem is a tool; its
hypotheses are supplied elsewhere.
-/

namespace OddPerfect.RowEngine

open OddPerfect.PrivParts
open OddPerfect.EqCount (weight witnessOK weight_le)
open OddPerfect.EqChain (gm gm_eq)
open OddPerfect.FreeSupport (rowE)

/-- The odd primes up to 97. -/
def smalls : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

/-- Numerator of the upper bound `2 / (1 - 2 ^ (-90)) ^ 6`. -/
def UN : ℕ := 2 * 2 ^ 540

/-- Denominator of the upper bound `2 / (1 - 2 ^ (-90)) ^ 6`. -/
def UD : ℕ := (2 ^ 90 - 1) ^ 6

/-- No odd `d` from the given start with `d * d ≤ r` divides `r`; `false` without fuel. -/
def noOddDiv (r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (r < d * d) || (r % d != 0 && noOddDiv r f (d + 2))

/-- Primality of an odd number below `10 ^ 8` by trial division. -/
def primeOK (r : ℕ) : Bool := decide (3 ≤ r) && r % 2 != 0 && noOddDiv r 5000 3

/-- An edge `(b, r)`: `r` is a prime below `Qb`, different from `l`, dividing the row of `b`. -/
def edgeOK (l Qb : ℕ) (e : ℕ × ℕ) : Bool :=
  primeOK e.2 && decide (e.2 < Qb) && e.2 != l && gm e.1 e.2 l == 0

/-- The members and the children of the members. -/
def closure (edges : List (ℕ × ℕ)) (C : List ℕ) : List ℕ :=
  C ++ (edges.filter fun e => C.contains e.1).map Prod.snd

/-- Weight of the rows headed by members of `C`, plus one if one of them has a shared part. -/
def cost (rows : List (ℕ × ℕ × ℕ)) (C : List ℕ) : ℕ :=
  ((rows.filter fun r => C.contains r.1).map fun r => weight r.2.2).sum +
    (if (rows.filter fun r => C.contains r.1).any (fun r => decide (1 < r.2.1)) then 1 else 0)

/-- The test of one set `ch` of small primes with `∏ p / (p - 1) = n / d`. -/
def test (l Qb : ℕ) (rows : List (ℕ × ℕ × ℕ)) (edges : List (ℕ × ℕ)) (ch : List ℕ)
    (n d : ℕ) : Bool :=
  !(decide (2 * 91 * (Qb - 1) * d < n * (96 * Qb)) &&
      decide (n * l * UD ≤ UN * (d * (l - 1)))) ||
    decide (5 < cost rows (closure edges (l :: ch)))

/-- Apply the test to every sublist with at most `slots` elements. -/
def allSets (t : List ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | [], _, ch, n, d => t ch n d
  | p :: ps, slots, ch, n, d =>
    allSets t ps slots ch n d &&
      (slots == 0 || allSets t ps (slots - 1) (p :: ch) (n * p) (d * (p - 1)))

/-- The whole check for one prime `l`. -/
def rowCheck (l Qb : ℕ) (rows : List (ℕ × ℕ × ℕ)) (edges : List (ℕ × ℕ)) : Bool :=
  decide (97 < l) && decide (2 ≤ Qb) && walk l 1 1 rows &&
    smalls.all (fun p => (rows.map Prod.fst).contains p) && (rows.map Prod.fst).contains l &&
    edges.all (edgeOK l Qb) && allSets (test l Qb rows edges) smalls 4 [] 1 1

private theorem noOddDiv_sound {r f d e : ℕ} (h : noOddDiv r f d = true)
    (hd : d % 2 = 1) (he : e % 2 = 1) (hde : d ≤ e) (hsq : e * e ≤ r) : ¬ e ∣ r := by
  induction f generalizing d with
  | zero => simp [noOddDiv] at h
  | succ f ih =>
    simp only [noOddDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with hlt | ⟨hmod, hrest⟩
    · exact ((not_lt_of_ge ((Nat.mul_le_mul hde hde).trans hsq)) hlt).elim
    · by_cases heq : e = d
      · subst e
        exact fun hdiv => hmod (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih hrest (by omega) (by omega)

/-- Trial division accepts only primes.

Counting tool; no published source was checked; novelty not verified. -/
theorem prime_of_primeOK {r : ℕ} (h : primeOK r = true) : r.Prime := by
  simp only [primeOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨hr, hodd⟩, htrial⟩ := h
  by_contra hnp
  have hp : r.minFac.Prime := by
    apply Nat.minFac_prime
    omega
  have hdiv : r.minFac ∣ r := Nat.minFac_dvd r
  have hmod : r.minFac % 2 ≠ 0 := by
    intro hzero
    exact hodd (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hzero).trans hdiv))
  have hp2 := hp.two_le
  have hsquare : r.minFac * r.minFac ≤ r := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < r by omega) hnp
  exact noOddDiv_sound htrial (by decide) (by omega) (by omega) hsquare hdiv

private theorem mem_smalls {p : ℕ} (hp : p.Prime) (hle : p ≤ 97) (hne : p ≠ 2) :
    p ∈ smalls := by
  have h : ∀ i : Fin 98, (i : ℕ) ∉ smalls → (i : ℕ) ≠ 2 → ¬ (i : ℕ).Prime := by
    decide +kernel
  by_contra hmiss
  exact h ⟨p, by omega⟩ hmiss hne hp

private theorem length_le_weight_sum (rows : List (ℕ × ℕ × ℕ)) :
    rows.length ≤ (rows.map fun r => weight r.2.2).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    have hw : 1 ≤ weight r.2.2 := by
      unfold weight
      split <;> decide
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem card_le_wsum (rows : List (ℕ × ℕ × ℕ)) (A : Finset ℕ)
    (hheads : ∀ p ∈ A, p ∈ rows.map Prod.fst) : A.card ≤ wsum rows A := by
  have hcover : A ⊆ ((sel rows A).map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨r, hr, hhead⟩ := List.mem_map.mp (hheads p hp)
    have hrA : r.1 ∈ A := hhead.symm ▸ hp
    have hsel : r ∈ sel rows A :=
      List.mem_filter.mpr ⟨hr, decide_eq_true hrA⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hsel, hhead⟩)
  have hcard : ((sel rows A).map Prod.fst).toFinset.card ≤ (sel rows A).length := by
    simpa only [List.length_map] using List.toFinset_card_le ((sel rows A).map Prod.fst)
  exact (Finset.card_le_card hcover).trans (hcard.trans (length_le_weight_sum (sel rows A)))

private theorem allSets_sound (t : List ℕ → ℕ → ℕ → Bool) (ps : List ℕ) (slots : ℕ)
    (ch : List ℕ) (n d : ℕ) (T : Finset ℕ) (h : allSets t ps slots ch n d = true)
    (hnd : ps.Nodup) (h2 : ∀ p ∈ ps, 2 ≤ p) (hd : 0 < d) (hsub : T ⊆ ps.toFinset)
    (hcard : T.card ≤ slots) :
    ∃ ch' n' d', t ch' n' d' = true ∧ 0 < d' ∧ ch'.toFinset = ch.toFinset ∪ T ∧
      (n' : ℚ) / d' = (n : ℚ) / d * ∏ p ∈ T, H p := by
  induction ps generalizing slots ch n d T with
  | nil =>
    have hT : T = ∅ := by simpa using hsub
    subst T
    exact ⟨ch, n, d, h, hd, by simp, by simp⟩
  | cons p ps ih =>
    simp only [allSets, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have hnd' := (List.nodup_cons.mp hnd).2
    have hps : ∀ x ∈ ps, 2 ≤ x := fun x hx => h2 x (List.mem_cons_of_mem _ hx)
    have htail {x : ℕ} (hx : x ∈ T) (hne : x ≠ p) : x ∈ ps.toFinset :=
      List.mem_toFinset.mpr
        ((List.mem_cons.mp (List.mem_toFinset.mp (hsub hx))).resolve_left hne)
    by_cases hp : p ∈ T
    · have hpos := Finset.card_pos.mpr ⟨p, hp⟩
      have hslots : slots ≠ 0 := by omega
      have hsub' : T.erase p ⊆ ps.toFinset := by
        intro x hx
        obtain ⟨hne, hxT⟩ := Finset.mem_erase.mp hx
        exact htail hxT hne
      have hcard' : (T.erase p).card ≤ slots - 1 := by
        rw [Finset.card_erase_of_mem hp]
        omega
      have hp2 := h2 p List.mem_cons_self
      have hdp : 0 < d * (p - 1) := Nat.mul_pos hd (by omega)
      obtain ⟨ch', n', d', ht, hd', hch, hrat⟩ :=
        ih (slots - 1) (p :: ch) (n * p) (d * (p - 1)) (T.erase p)
          (h.2.resolve_left hslots) hnd' hps hdp hsub' hcard'
      refine ⟨ch', n', d', ht, hd', ?_, ?_⟩
      · rw [hch]
        ext x
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_erase]
        by_cases hx : x = p
        · subst x
          simp [hp]
        · simp [hx]
      · have hratio : ((n * p : ℕ) : ℚ) / ((d * (p - 1) : ℕ) : ℚ) =
            (n : ℚ) / d * H p := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one,
            H, div_mul_div_comm]
        rw [hrat, hratio, mul_assoc, Finset.mul_prod_erase T H hp]
    · exact ih slots ch n d T h.1 hnd' hps hd
        (fun x hx => htail hx (fun he => hp (he ▸ hx))) hcard

private theorem cost_eq (rows : List (ℕ × ℕ × ℕ)) (C : List ℕ) :
    cost rows C = wsum rows C.toFinset + (if shared rows C.toFinset = true then 1 else 0) := by
  have hcontains (p : ℕ) : C.contains p = decide (p ∈ C.toFinset) := by
    by_cases hp : p ∈ C
    · simp [hp]
    · cases h : C.contains p with
      | false => simp [hp]
      | true => exact (hp (List.contains_iff_mem.mp h)).elim
  have hfee (b : Bool) : (if b then 1 else 0) = (if b = true then 1 else 0 : ℕ) := by
    cases b <;> rfl
  simp only [cost, wsum, shared, sel, hcontains]
  exact congrArg (fun fee => wsum rows C.toFinset + fee) (hfee (shared rows C.toFinset))

/-- Accepted row data rule out a closed set with the stated bounds and receiver budget.

Counting tool; no published source was checked; novelty not verified. -/
theorem false_of_rowCheck {l Qb : ℕ} {rows : List (ℕ × ℕ × ℕ)} {edges : List (ℕ × ℕ)}
    (hc : rowCheck l Qb rows edges = true) (R O : Finset ℕ) (hR : R.card ≤ 5)
    (hO : ∀ p ∈ O, p.Prime ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hlO : l ∈ O) (h2 : 2 ∉ O)
    (hclosed : ∀ p ∈ O, ∀ r : ℕ, r.Prime → r ≠ l → r < Qb →
      r ∣ ∑ i ∈ Finset.range l, p ^ i → r ∈ O)
    (hlo : ((2 * 91 * (Qb - 1) : ℕ) : ℚ) / ((96 * Qb : ℕ) : ℚ) <
      ∏ p ∈ O.filter (fun p => p ≤ 97), ((p : ℚ) / ((p : ℚ) - 1)))
    (hhi : (O.filter (fun p => p ≤ 97)).card ≤ 4 →
      (∏ p ∈ O.filter (fun p => p ≤ 97), ((p : ℚ) / ((p : ℚ) - 1))) *
        ((l : ℚ) / ((l : ℚ) - 1)) ≤ (UN : ℚ) / (UD : ℚ)) :
    False := by
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨hl, hQ⟩, hw⟩, hsm⟩, hhead⟩, he⟩, ht⟩ := hc
  let S := O.filter (fun p => p ≤ 97)
  have hSO : S ⊆ O := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hS : S ⊆ smalls.toFinset := by
    intro p hp
    obtain ⟨hpO, hple⟩ := Finset.mem_filter.mp hp
    exact List.mem_toFinset.mpr (mem_smalls (hO p hpO).1 hple (fun h => h2 (h ▸ hpO)))
  have hScard : S.card ≤ 4 := by
    have ha : insert l S ⊆ O := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hs
      · exact hlO
      · exact hSO hs
    have hcount := card_le_wsum rows (insert l S) (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hs
      · exact hhead
      · exact hsm p (List.mem_toFinset.mp (hS hs)))
    have hbudget := (wsum_add_shared_le hw R (insert l S) (fun p hp => hO p (ha hp))).trans hR
    have hlS : l ∉ S := fun hs => (not_le_of_gt hl) (Finset.mem_filter.mp hs).2
    rw [Finset.card_insert_of_notMem hlS] at hcount
    omega
  obtain ⟨ch, n, d, htest, hd, hch, hratio⟩ :=
    allSets_sound (test l Qb rows edges) smalls 4 [] 1 1 S ht
      (by decide) (by decide) (by decide) hS hScard
  simp only [List.toFinset_nil, Finset.empty_union] at hch
  simp only [Nat.cast_one, div_one, one_mul] at hratio
  have hQpos : (0 : ℚ) < ((96 * Qb : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < 96 * Qb by omega)
  have hdpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hlow : 2 * 91 * (Qb - 1) * d < n * (96 * Qb) := by
    have hrat : ((2 * 91 * (Qb - 1) : ℕ) : ℚ) / ((96 * Qb : ℕ) : ℚ) < (n : ℚ) / d := by
      simpa only [hratio, H] using hlo
    exact_mod_cast (div_lt_div_iff₀ hQpos hdpos).mp hrat
  have hhigh : n * l * UD ≤ UN * (d * (l - 1)) := by
    have hrat : (n : ℚ) / d * ((l : ℚ) / ((l : ℚ) - 1)) ≤ (UN : ℚ) / (UD : ℚ) := by
      simpa only [hratio, H] using hhi hScard
    have hlcast : ((l - 1 : ℕ) : ℚ) = (l : ℚ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ l by omega), Nat.cast_one]
    have hlpos : (0 : ℚ) < ((l - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < l - 1 by omega)
    have hUDpos : (0 : ℚ) < (UD : ℚ) := by exact_mod_cast (show 0 < UD by decide)
    rw [← hlcast, div_mul_div_comm] at hrat
    exact_mod_cast (div_le_div_iff₀ (mul_pos hdpos hlpos) hUDpos).mp hrat
  have hcost : 5 < cost rows (closure edges (l :: ch)) := by
    simpa [test, hlow, hhigh] using htest
  have hbase : ∀ p ∈ l :: ch, p ∈ O := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hlO
    · have hp' := List.mem_toFinset.mpr hp
      rw [hch] at hp'
      exact hSO hp'
  have hclose : (closure edges (l :: ch)).toFinset ⊆ O := by
    intro p hp
    have hp' := List.mem_toFinset.mp hp
    rw [closure, List.mem_append] at hp'
    rcases hp' with hp' | hp'
    · exact hbase p hp'
    · obtain ⟨e, hedge, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨hem, hcontains⟩ := List.mem_filter.mp hedge
      have hev := he e hem
      simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hev
      obtain ⟨⟨⟨hep, heQ⟩, hne⟩, hgm⟩ := hev
      rw [gm_eq] at hgm
      exact hclosed e.1 (hbase e.1 (List.contains_iff_mem.mp hcontains)) e.2
        (prime_of_primeOK hep) hne heQ (Nat.dvd_of_mod_eq_zero hgm)
  have hbudget := wsum_add_shared_le hw R (closure edges (l :: ch)).toFinset
    (fun p hp => hO p (hclose hp))
  rw [cost_eq] at hcost
  exact (not_lt_of_ge (hbudget.trans hR)) hcost

/-- The odd primes from 5 up to 97. -/
def smalls3 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

/-- The check for one prime `l` that enumerates only the sets containing 3. -/
def rowCheck3 (l Qb : ℕ) (rows : List (ℕ × ℕ × ℕ)) (edges : List (ℕ × ℕ)) : Bool :=
  decide (97 < l) && decide (100 ≤ Qb) && walk l 1 1 rows &&
    smalls.all (fun p => (rows.map Prod.fst).contains p) && (rows.map Prod.fst).contains l &&
    edges.all (edgeOK l Qb) && allSets (test l Qb rows edges) smalls3 3 [3] 3 2

private theorem smalls3_bound :
    allSets (fun _ n d => decide (4 * n ≤ 7 * d)) smalls3 4 [] 1 1 = true := by
  decide +kernel

/-- Accepted row data rule out a closed set by checking only candidates that contain 3.

Counting tool; no published source was checked; novelty not verified. -/
theorem false_of_rowCheck3 {l Qb : ℕ} {rows : List (ℕ × ℕ × ℕ)} {edges : List (ℕ × ℕ)}
    (hc : rowCheck3 l Qb rows edges = true) (R O : Finset ℕ) (hR : R.card ≤ 5)
    (hO : ∀ p ∈ O, p.Prime ∧ ∀ s : ℕ, s.Prime →
      s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hlO : l ∈ O) (h2 : 2 ∉ O)
    (hclosed : ∀ p ∈ O, ∀ r : ℕ, r.Prime → r ≠ l → r < Qb →
      r ∣ ∑ i ∈ Finset.range l, p ^ i → r ∈ O)
    (hlo : ((2 * 91 * (Qb - 1) : ℕ) : ℚ) / ((96 * Qb : ℕ) : ℚ) <
      ∏ p ∈ O.filter (fun p => p ≤ 97), ((p : ℚ) / ((p : ℚ) - 1)))
    (hhi : (O.filter (fun p => p ≤ 97)).card ≤ 4 →
      (∏ p ∈ O.filter (fun p => p ≤ 97), ((p : ℚ) / ((p : ℚ) - 1))) *
        ((l : ℚ) / ((l : ℚ) - 1)) ≤ (UN : ℚ) / (UD : ℚ)) :
    False := by
  simp only [rowCheck3, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨hl, hQ⟩, hw⟩, hsm⟩, hhead⟩, he⟩, ht⟩ := hc
  let S := O.filter (fun p => p ≤ 97)
  have hSO : S ⊆ O := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hS : S ⊆ smalls.toFinset := by
    intro p hp
    obtain ⟨hpO, hple⟩ := Finset.mem_filter.mp hp
    exact List.mem_toFinset.mpr (mem_smalls (hO p hpO).1 hple (fun h => h2 (h ▸ hpO)))
  have hScard : S.card ≤ 4 := by
    have ha : insert l S ⊆ O := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hs
      · exact hlO
      · exact hSO hs
    have hcount := card_le_wsum rows (insert l S) (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hs
      · exact hhead
      · exact hsm p (List.mem_toFinset.mp (hS hs)))
    have hbudget := (wsum_add_shared_le hw R (insert l S) (fun p hp => hO p (ha hp))).trans hR
    have hlS : l ∉ S := fun hs => (not_le_of_gt hl) (Finset.mem_filter.mp hs).2
    rw [Finset.card_insert_of_notMem hlS] at hcount
    omega
  have htail {p : ℕ} (hp : p ∈ S) (hne : p ≠ 3) : p ∈ smalls3.toFinset := by
    have hp' : p ∈ 3 :: smalls3 := List.mem_toFinset.mp (hS hp)
    exact List.mem_toFinset.mpr ((List.mem_cons.mp hp').resolve_left hne)
  have hQpos : (0 : ℚ) < ((96 * Qb : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < 96 * Qb by omega)
  have h3 : 3 ∈ S := by
    by_contra h3
    have hsub : S ⊆ smalls3.toFinset := fun p hp => htail hp (fun heq => h3 (heq ▸ hp))
    obtain ⟨_, n, d, hbound, hd, _, hratio⟩ :=
      allSets_sound (fun _ n d => decide (4 * n ≤ 7 * d)) smalls3 4 [] 1 1 S smalls3_bound
        (by decide) (by decide) (by decide) hsub hScard
    have hdpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have hnum : n * 4 ≤ 7 * d := by
      rw [Nat.mul_comm n 4]
      exact of_decide_eq_true hbound
    have hrat : (n : ℚ) / d ≤ 7 / 4 := by
      apply (div_le_div_iff₀ hdpos (by norm_num : (0 : ℚ) < 4)).mpr
      exact_mod_cast hnum
    simp only [Nat.cast_one, div_one, one_mul] at hratio
    rw [hratio] at hrat
    have hgap : (7 : ℚ) / 4 < ((2 * 91 * (Qb - 1) : ℕ) : ℚ) / ((96 * Qb : ℕ) : ℚ) := by
      apply (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 4) hQpos).mpr
      exact_mod_cast (show 7 * (96 * Qb) < (2 * 91 * (Qb - 1)) * 4 by omega)
    exact (not_lt_of_ge hrat) (hgap.trans hlo)
  have hTcard : (S.erase 3).card ≤ 3 := by
    rw [Finset.card_erase_of_mem h3]
    omega
  have hT : S.erase 3 ⊆ smalls3.toFinset := by
    intro p hp
    obtain ⟨hne, hpS⟩ := Finset.mem_erase.mp hp
    exact htail hpS hne
  obtain ⟨ch, n, d, htest, hd, hch, hratio⟩ :=
    allSets_sound (test l Qb rows edges) smalls3 3 [3] 3 2 (S.erase 3) ht
      (by decide) (by decide) (by decide) hT hTcard
  have hch' : ch.toFinset = S := by
    rw [hch]
    ext p
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_erase]
    by_cases hp : p = 3
    · subst p
      simp [h3]
    · simp [hp]
  rw [show ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = H 3 by norm_num [H],
    Finset.mul_prod_erase S H h3] at hratio
  have hdpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hlow : 2 * 91 * (Qb - 1) * d < n * (96 * Qb) := by
    have hrat : ((2 * 91 * (Qb - 1) : ℕ) : ℚ) / ((96 * Qb : ℕ) : ℚ) < (n : ℚ) / d := by
      simpa only [hratio, H] using hlo
    exact_mod_cast (div_lt_div_iff₀ hQpos hdpos).mp hrat
  have hhigh : n * l * UD ≤ UN * (d * (l - 1)) := by
    have hrat : (n : ℚ) / d * ((l : ℚ) / ((l : ℚ) - 1)) ≤ (UN : ℚ) / (UD : ℚ) := by
      simpa only [hratio, H] using hhi hScard
    have hlcast : ((l - 1 : ℕ) : ℚ) = (l : ℚ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ l by omega), Nat.cast_one]
    have hlpos : (0 : ℚ) < ((l - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < l - 1 by omega)
    have hUDpos : (0 : ℚ) < (UD : ℚ) := by exact_mod_cast (show 0 < UD by decide)
    rw [← hlcast, div_mul_div_comm] at hrat
    exact_mod_cast (div_le_div_iff₀ (mul_pos hdpos hlpos) hUDpos).mp hrat
  have hcost : 5 < cost rows (closure edges (l :: ch)) := by
    simpa [test, hlow, hhigh] using htest
  have hbase : ∀ p ∈ l :: ch, p ∈ O := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hlO
    · have hp' := List.mem_toFinset.mpr hp
      rw [hch'] at hp'
      exact hSO hp'
  have hclose : (closure edges (l :: ch)).toFinset ⊆ O := by
    intro p hp
    have hp' := List.mem_toFinset.mp hp
    rw [closure, List.mem_append] at hp'
    rcases hp' with hp' | hp'
    · exact hbase p hp'
    · obtain ⟨e, hedge, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨hem, hcontains⟩ := List.mem_filter.mp hedge
      have hev := he e hem
      simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hev
      obtain ⟨⟨⟨hep, heQ⟩, hne⟩, hgm⟩ := hev
      rw [gm_eq] at hgm
      exact hclosed e.1 (hbase e.1 (List.contains_iff_mem.mp hcontains)) e.2
        (prime_of_primeOK hep) hne heQ (Nat.dvd_of_mod_eq_zero hgm)
  have hbudget := wsum_add_shared_le hw R (closure edges (l :: ch)).toFinset
    (fun p hp => hO p (hclose hp))
  rw [cost_eq] at hcost
  exact (not_lt_of_ge (hbudget.trans hR)) hcost

/-- Modular power with a window of four bits: `acc * b ^ e % n` when `e < 16 ^ fuel`. -/
def powModW (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % n
  | fuel + 1, b, e, acc => powModW n fuel (b ^ 16 % n) (e / 16) (acc * b ^ (e % 16) % n)

/-- The witness test with the windowed modular power. -/
def witnessOKF (m a : ℕ) : Bool :=
  a == 0 || (decide (a < m) && decide (m < 16 ^ (Nat.log2 m / 4 + 1)) &&
    Nat.gcd ((powModW m (Nat.log2 m / 4 + 1) a m 1 + m - a) % m) m == 1)

/-- The windowed modular power computes the intended residue with sufficient fuel.

Restricted result; no published source was checked; novelty not verified. -/
theorem powModW_eq (n : ℕ) : ∀ fuel b e acc, e < 16 ^ fuel →
    powModW n fuel b e acc = acc * b ^ e % n := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc h
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    subst e
    simp only [powModW, pow_zero, mul_one]
  | succ fuel ih =>
    intro b e acc h
    have hdiv : e / 16 < 16 ^ fuel := by
      rw [pow_succ] at h
      omega
    rw [powModW, ih _ _ _ hdiv]
    have he : e = e % 16 + 16 * (e / 16) := by omega
    have hb : b ^ e = b ^ (e % 16) * (b ^ 16) ^ (e / 16) := by
      calc
        b ^ e = b ^ (e % 16 + 16 * (e / 16)) := congrArg (fun k => b ^ k) he
        _ = _ := by rw [pow_add, pow_mul]
    rw [hb, ← mul_assoc]
    exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)

/-- A witness accepted using the windowed power passes the original witness test.

Restricted result; no published source was checked; novelty not verified. -/
theorem witnessOK_of_witnessOKF {m a : ℕ} (h : witnessOKF m a = true) : witnessOK m a = true := by
  simp only [witnessOKF, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [witnessOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  rcases h with ha | ⟨⟨hlt, hfuel⟩, hgcd⟩
  · exact Or.inl ha
  · refine Or.inr ⟨hlt, ?_⟩
    rw [OddPerfect.EqCount.fermatRes, OddPerfect.Pratt.powMod_eq]
    rw [powModW_eq m _ a m 1 hfuel, one_mul] at hgcd
    exact hgcd

/-- One row test with a single remainder in place of the stepwise geometric sum. -/
def rowOKF (l P p b w : ℕ) : Bool :=
  decide (2 ≤ p) && decide (1 < priv l p b) && priv l p b % l != 0 &&
    rowE l p % priv l p b == 0 &&
    Nat.gcd (priv l p b) P == 1 && witnessOKF (priv l p b) w &&
    decide (0 < b) && b % l != 0 && rowE l p % b == 0

/-- The walk over the rows with the fast row test. -/
def walkF (l : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | P, Q, [] => Nat.gcd P Q == 1
  | P, Q, (p, b, w) :: rest => rowOKF l P p b w && walkF l (P * priv l p b) (Q * b) rest

/-- One edge test with a single remainder in place of the stepwise geometric sum. -/
def edgeOKF (l Qb : ℕ) (e : ℕ × ℕ) : Bool :=
  primeOK e.2 && decide (e.2 < Qb) && e.2 != l && decide (2 ≤ e.1) && rowE l e.1 % e.2 == 0

/-- The row check with sets containing `3`, with the fast walk. -/
def rowCheck3F (l Qb : ℕ) (rows : List (ℕ × ℕ × ℕ)) (edges : List (ℕ × ℕ)) : Bool :=
  decide (97 < l) && decide (100 ≤ Qb) && walkF l 1 1 rows &&
    smalls.all (fun p => (rows.map Prod.fst).contains p) && (rows.map Prod.fst).contains l &&
    edges.all (edgeOKF l Qb) && allSets (test l Qb rows edges) smalls3 3 [3] 3 2

private theorem geomSum_eq_rowE (l : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (∑ i ∈ Finset.range l, p ^ i) = rowE l p := by
  have hmul : ∀ n : ℕ, (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ']
      calc
        p ^ n + (p - 1) * p ^ n = (1 + (p - 1)) * p ^ n := by rw [add_mul, one_mul]
        _ = p * p ^ n := by rw [show 1 + (p - 1) = p by omega]
  have hstep := hmul l
  have hsub : p ^ l - 1 = (p - 1) * (∑ i ∈ Finset.range l, p ^ i) := by omega
  rw [rowE, hsub, Nat.mul_div_cancel_left _ (show 0 < p - 1 by omega)]

private theorem rowOK_of_rowOKF {l P p b w : ℕ} (h : rowOKF l P p b w = true) :
    rowOK l P p b w = true := by
  simp only [rowOKF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hpriv⟩, hn⟩, hd⟩, hcop⟩, hw⟩, hb⟩, hbn⟩, hgb⟩ := h
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, gm_eq p (priv l p b) l, gm_eq p b l,
    geomSum_eq_rowE l hp]
  exact ⟨⟨⟨⟨⟨⟨⟨hpriv, hn⟩, hd⟩, hcop⟩, witnessOK_of_witnessOKF hw⟩, hb⟩, hbn⟩, hgb⟩

/-- A successful fast walk also passes the original walk.

Restricted result; no published source was checked; novelty not verified. -/
theorem walk_of_walkF {l : ℕ} : ∀ (rows : List (ℕ × ℕ × ℕ)) (P Q : ℕ),
    walkF l P Q rows = true → walk l P Q rows = true := by
  intro rows
  induction rows with
  | nil =>
    intro P Q h
    simpa only [walkF, walk] using h
  | cons row rest ih =>
    obtain ⟨p, b, w⟩ := row
    intro P Q h
    simp only [walkF, Bool.and_eq_true] at h
    simp only [walk, Bool.and_eq_true]
    exact ⟨rowOK_of_rowOKF h.1, ih _ _ h.2⟩

/-- An edge accepted by the direct remainder test passes the original edge test.

Restricted result; no published source was checked; novelty not verified. -/
theorem edgeOK_of_edgeOKF {l Qb : ℕ} {e : ℕ × ℕ} (h : edgeOKF l Qb e = true) :
    edgeOK l Qb e = true := by
  simp only [edgeOKF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hQ⟩, hne⟩, hbase⟩, hd⟩ := h
  simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq, gm_eq e.1 e.2 l,
    geomSum_eq_rowE l hbase]
  exact ⟨⟨⟨hp, hQ⟩, hne⟩, hd⟩

/-- Acceptance by the fast checker implies acceptance by the checker for sets containing `3`.

Restricted result; no published source was checked; novelty not verified. -/
theorem rowCheck3_of_rowCheck3F {l Qb : ℕ} {rows : List (ℕ × ℕ × ℕ)} {edges : List (ℕ × ℕ)}
    (h : rowCheck3F l Qb rows edges = true) : rowCheck3 l Qb rows edges = true := by
  simp only [rowCheck3F, Bool.and_eq_true] at h
  simp only [rowCheck3, Bool.and_eq_true]
  obtain ⟨⟨⟨⟨⟨⟨hl, hQ⟩, hw⟩, hsm⟩, hhead⟩, he⟩, ht⟩ := h
  have he' : edges.all (edgeOK l Qb) = true :=
    List.all_eq_true.mpr fun e hem => edgeOK_of_edgeOKF (List.all_eq_true.mp he e hem)
  exact ⟨⟨⟨⟨⟨⟨hl, hQ⟩, walk_of_walkF rows 1 1 hw⟩, hsm⟩, hhead⟩, he'⟩, ht⟩

end OddPerfect.RowEngine

#print axioms OddPerfect.RowEngine.prime_of_primeOK
#print axioms OddPerfect.RowEngine.false_of_rowCheck
#print axioms OddPerfect.RowEngine.false_of_rowCheck3
#print axioms OddPerfect.RowEngine.walk_of_walkF
#print axioms OddPerfect.RowEngine.edgeOK_of_edgeOKF
#print axioms OddPerfect.RowEngine.rowCheck3_of_rowCheck3F
#print axioms OddPerfect.RowEngine.powModW_eq
#print axioms OddPerfect.RowEngine.witnessOK_of_witnessOKF
