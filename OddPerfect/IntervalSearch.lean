import Mathlib

/-!
# Interval search

The checker rules out products of ratios from bounded sets of distinct admissible odd
integers. Its soundness proof uses rational inequalities and natural number arithmetic.
-/

namespace OddPerfect.IntervalSearch

open scoped BigOperators

/-- A candidate that is not `skip` and not a proper multiple of 3, 5 or 7. -/
def adm (skip t : ℕ) : Bool :=
  t != skip && (t == 3 || t % 3 != 0) && (t == 5 || t % 5 != 0) && (t == 7 || t % 7 != 0)

/-- The least odd number that is at least `start` and at least `X / (X - Y)` rounded up. -/
def jump (X Y start : ℕ) : ℕ :=
  let c := (X + (X - Y) - 1) / (X - Y)
  max start (if c % 2 = 1 then c else c + 1)

/-- The search. With `node = true` the arguments describe a partial set with product `n / d`
and next candidate at least `p`; with `node = false` they describe the scan of the candidates
from `p` upward. It returns `false` when the fuel runs out. -/
def search (Ln Ld Hn Hd B skip : ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, true, slots, p, n, d =>
    !decide (Ln * d < n * Ld) &&
      (slots == 0 || n * Hd == Hn * d ||
        search Ln Ld Hn Hd B skip f false slots (jump (Hn * d) (n * Hd) p) n d)
  | f + 1, false, slots, p, n, d =>
    decide (B < p) || decide (n * p ^ slots * Ld ≤ Ln * (d * (p - 1) ^ slots)) ||
      ((!adm skip p ||
          (slots != 1 && search Ln Ld Hn Hd B skip f true (slots - 1) (p + 2) (n * p)
            (d * (p - 1)))) &&
        search Ln Ld Hn Hd B skip f false slots (p + 2) n d)

private def factor (t : ℕ) : ℚ := (t : ℚ) / ((t : ℚ) - 1)

private theorem factor_den_pos {t : ℕ} (ht : 3 ≤ t) : 0 < (t : ℚ) - 1 := by
  have h : (3 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  linarith

private theorem one_lt_factor {t : ℕ} (ht : 3 ≤ t) : 1 < factor t := by
  unfold factor
  apply (lt_div_iff₀ (factor_den_pos ht)).2
  linarith

private theorem factor_antitone {p t : ℕ} (hp : 3 ≤ p) (hpt : p ≤ t) :
    factor t ≤ factor p := by
  have h : (p : ℚ) ≤ (t : ℚ) := by exact_mod_cast hpt
  unfold factor
  apply (div_le_div_iff₀ (factor_den_pos (hp.trans hpt)) (factor_den_pos hp)).2
  nlinarith

private theorem ratio_le_iff {a b c e : ℕ} (hb : 0 < b) (he : 0 < e) :
    (a : ℚ) / b ≤ (c : ℚ) / e ↔ a * e ≤ c * b := by
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have heq : (0 : ℚ) < (e : ℚ) := by exact_mod_cast he
  rw [div_le_div_iff₀ hbq heq, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]

private theorem ratio_mul_factor (n d : ℕ) {t : ℕ} (ht : 3 ≤ t) :
    (n : ℚ) / d * factor t = ((n * t : ℕ) : ℚ) / ((d * (t - 1) : ℕ) : ℚ) := by
  have ht1 : 1 ≤ t := by omega
  simp only [factor, Nat.cast_mul, Nat.cast_sub ht1, Nat.cast_one]
  exact div_mul_div_comm _ _ _ _

private theorem ratio_mul_factor_le_iff {Hn Hd n d t : ℕ} (hd : 0 < d) (hHd : 0 < Hd)
    (ht : 3 ≤ t) :
    (n : ℚ) / d * factor t ≤ (Hn : ℚ) / Hd ↔ n * Hd * t ≤ Hn * d * (t - 1) := by
  have hden : 0 < d * (t - 1) := Nat.mul_pos hd (by omega)
  rw [ratio_mul_factor n d ht, ratio_le_iff hden hHd]
  rw [mul_right_comm n t Hd, mul_assoc Hn d (t - 1)]

private theorem prod_factor_erase {T : Finset ℕ} {t : ℕ} (ht : t ∈ T) :
    (∏ u ∈ T, factor u) = factor t * (∏ u ∈ T.erase t, factor u) := by
  calc
    (∏ u ∈ T, factor u) = ∏ u ∈ insert t (T.erase t), factor u := by
      rw [Finset.insert_erase ht]
    _ = _ := Finset.prod_insert (by simp)

private theorem prod_le_of_nonneg (T : Finset ℕ) (f g : ℕ → ℚ) :
    (∀ t ∈ T, 0 ≤ f t ∧ f t ≤ g t) →
      0 ≤ (∏ t ∈ T, f t) ∧ (∏ t ∈ T, f t) ≤ ∏ t ∈ T, g t := by
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty]
    exact ⟨zero_le_one, le_rfl⟩
  | @insert a T ha ih =>
    intro h
    obtain ⟨ha0, hag⟩ := h a (Finset.mem_insert_self a T)
    obtain ⟨hT0, hTg⟩ := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    simp only [Finset.prod_insert ha]
    exact ⟨mul_nonneg ha0 hT0, (mul_le_mul_of_nonneg_right hag hT0).trans
      (mul_le_mul_of_nonneg_left hTg (ha0.trans hag))⟩

private theorem factor_le_prod {T : Finset ℕ} {t : ℕ} (ht : t ∈ T)
    (hT : ∀ u ∈ T, 3 ≤ u) : factor t ≤ ∏ u ∈ T, factor u := by
  have hone : 1 ≤ ∏ u ∈ T.erase t, factor u := by
    have hfactor : ∀ u ∈ T.erase t, 1 ≤ factor u := fun u hu =>
      (one_lt_factor (hT u (Finset.mem_erase.mp hu).2)).le
    calc
      1 = ∏ _u ∈ T.erase t, (1 : ℚ) := by simp
      _ ≤ ∏ u ∈ T.erase t, factor u :=
        (prod_le_of_nonneg (T.erase t) (fun _ => 1) factor
          (fun u hu => ⟨zero_le_one, hfactor u hu⟩)).2
  have htpos : 0 ≤ factor t := zero_le_one.trans (one_lt_factor (hT t ht)).le
  calc
    factor t = factor t * 1 := (mul_one _).symm
    _ ≤ factor t * (∏ u ∈ T.erase t, factor u) := mul_le_mul_of_nonneg_left hone htpos
    _ = _ := (prod_factor_erase ht).symm

private theorem prod_factor_le {T : Finset ℕ} {p slots : ℕ} (hp : 3 ≤ p)
    (hT : ∀ t ∈ T, p ≤ t) (hcard : T.card ≤ slots) :
    (∏ t ∈ T, factor t) ≤ factor p ^ slots := by
  calc
    (∏ t ∈ T, factor t) ≤ ∏ _t ∈ T, factor p :=
      (prod_le_of_nonneg T factor (fun _ => factor p) (fun t ht =>
        ⟨zero_le_one.trans (one_lt_factor (hp.trans (hT t ht))).le,
          factor_antitone hp (hT t ht)⟩)).2
    _ = factor p ^ T.card := by rw [Finset.prod_const]
    _ ≤ factor p ^ slots := pow_le_pow_right₀ (one_lt_factor hp).le hcard

private theorem ratio_mul_pow_le {Ln Ld n d p slots : ℕ} (hLd : 0 < Ld) (hd : 0 < d)
    (hp : 3 ≤ p) (h : n * p ^ slots * Ld ≤ Ln * (d * (p - 1) ^ slots)) :
    (n : ℚ) / d * factor p ^ slots ≤ (Ln : ℚ) / Ld := by
  have hp1 : 1 ≤ p := by omega
  have hden : 0 < d * (p - 1) ^ slots := Nat.mul_pos hd (pow_pos (by omega) _)
  have hratio : (n : ℚ) / d * factor p ^ slots =
      ((n * p ^ slots : ℕ) : ℚ) / ((d * (p - 1) ^ slots : ℕ) : ℚ) := by
    simp only [factor, div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]
    exact div_mul_div_comm _ _ _ _
  rw [hratio]
  exact (ratio_le_iff hden hLd).2 h

private theorem odd_mod_two (t : ℕ) : Odd t ↔ t % 2 = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro ht
    exact ⟨t / 2, by omega⟩

private theorem odd_add_two {p : ℕ} (hp : Odd p) : Odd (p + 2) := by
  have h := (odd_mod_two p).1 hp
  exact (odd_mod_two (p + 2)).2 (by omega)

private theorem odd_gap {p t : ℕ} (hp : Odd p) (ht : Odd t) (hlt : p < t) : p + 2 ≤ t := by
  have hpm := (odd_mod_two p).1 hp
  have htm := (odd_mod_two t).1 ht
  omega

private theorem rounded_le_iff {X Y t : ℕ} (hYX : Y < X) (ht : 0 < t) :
    (X + (X - Y) - 1) / (X - Y) ≤ t ↔ Y * t ≤ X * (t - 1) := by
  have hpos : 0 < X - Y := by omega
  have hdiv : (X + (X - Y) - 1) / (X - Y) < t + 1 ↔
      X + (X - Y) - 1 < (t + 1) * (X - Y) := Nat.div_lt_iff_lt_mul hpos
  rw [add_mul, one_mul] at hdiv
  have hXY : (X - Y) + Y = X := Nat.sub_add_cancel hYX.le
  have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel ht
  have hleft : t * (X - Y) + Y * t = X * t := by
    rw [mul_comm Y t, ← mul_add, hXY, mul_comm t X]
  have hright : X * (t - 1) + X = X * t := calc
    X * (t - 1) + X = X * ((t - 1) + 1) := by rw [mul_add, mul_one]
    _ = X * t := by rw [ht1]
  omega

private theorem jump_spec {X Y start : ℕ} (ho : Odd start) (hYX : Y < X) :
    start ≤ jump X Y start ∧ Odd (jump X Y start) ∧
      ∀ t : ℕ, 3 ≤ t → start ≤ t → Odd t →
        (jump X Y start ≤ t ↔ Y * t ≤ X * (t - 1)) := by
  let c := (X + (X - Y) - 1) / (X - Y)
  let r := if c % 2 = 1 then c else c + 1
  change start ≤ max start r ∧ Odd (max start r) ∧
    ∀ t : ℕ, 3 ≤ t → start ≤ t → Odd t → (max start r ≤ t ↔ Y * t ≤ X * (t - 1))
  have hr : Odd r := by
    apply (odd_mod_two r).2
    change (if c % 2 = 1 then c else c + 1) % 2 = 1
    by_cases hc : c % 2 = 1
    · simpa only [ite_eq_left hc] using hc
    · rw [ite_eq_right hc]
      omega
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · rcases le_total start r with h | h
    · simpa only [max_eq_right h] using hr
    · simpa only [max_eq_left h] using ho
  · intro t ht hstart hto
    simp only [max_le_iff, hstart, true_and]
    refine Iff.trans ?_ (rounded_le_iff hYX (by omega : 0 < t))
    have htm := (odd_mod_two t).1 hto
    change (if c % 2 = 1 then c else c + 1) ≤ t ↔ c ≤ t
    by_cases hc : c % 2 = 1
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      omega

private theorem search_sound {Ln Ld Hn Hd B skip fuel : ℕ} (hLd : 0 < Ld) (hHd : 0 < Hd) :
    ∀ (node : Bool) (slots p n d : ℕ) (T : Finset ℕ),
      3 ≤ p → Odd p → 0 < n → 0 < d →
      (∀ t ∈ T, p ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true) → T.card ≤ slots →
      (if node then (n : ℚ) / d ≤ (Hn : ℚ) / Hd
        else (n : ℚ) / d * factor p ≤ (Hn : ℚ) / Hd) →
      (node = false → T.Nonempty) →
      search Ln Ld Hn Hd B skip fuel node slots p n d = true →
      (Ln : ℚ) / Ld < (n : ℚ) / d * (∏ t ∈ T, factor t) →
      (n : ℚ) / d * (∏ t ∈ T, factor t) ≤ (Hn : ℚ) / Hd → False := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
    simp [search] at hs
  | succ f ih =>
    intro node slots p n d T hp hodd hn hd hT hcard hinv hne hs hlo hhi
    have hratio : 0 ≤ (n : ℚ) / d := by positivity
    cases node with
    | false =>
      change (n : ℚ) / d * factor p ≤ (Hn : ℚ) / Hd at hinv
      have hneT := hne rfl
      have htests : B < p ∨ n * p ^ slots * Ld ≤ Ln * (d * (p - 1) ^ slots) ∨
          ((adm skip p = false ∨
            ((slots != 1) = true ∧ search Ln Ld Hn Hd B skip f true (slots - 1) (p + 2) (n * p)
              (d * (p - 1)) = true)) ∧
            search Ln Ld Hn Hd B skip f false slots (p + 2) n d = true) := by
        simpa [search, or_assoc] using hs
      rcases htests with hB | hpow | ⟨hbranch, hnext⟩
      · obtain ⟨t, ht⟩ := hneT
        exact (not_lt_of_ge ((hT t ht).1.trans (hT t ht).2.1)) hB
      · have hprod := prod_factor_le hp (fun t ht => (hT t ht).1) hcard
        exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hprod hratio).trans
          (ratio_mul_pow_le hLd hd hp hpow))) hlo
      · by_cases hmem : p ∈ T
        · have hadm := (hT p hmem).2.2.2
          have hchild : search Ln Ld Hn Hd B skip f true (slots - 1) (p + 2) (n * p)
              (d * (p - 1)) = true := by
            rcases hbranch with hbad | htake
            · rw [hadm] at hbad
              cases hbad
            · exact htake.2
          have htail :
              ∀ t ∈ T.erase p, p + 2 ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true := by
            intro t ht
            obtain ⟨htne, htT⟩ := Finset.mem_erase.mp ht
            obtain ⟨hpt, htB, hto, hta⟩ := hT t htT
            exact ⟨odd_gap hodd hto (by omega), htB, hto, hta⟩
          have htailcard : (T.erase p).card ≤ slots - 1 := by
            rw [Finset.card_erase_of_mem hmem]
            omega
          have hprod : ((n * p : ℕ) : ℚ) / ((d * (p - 1) : ℕ) : ℚ) *
              (∏ t ∈ T.erase p, factor t) = (n : ℚ) / d * (∏ t ∈ T, factor t) := by
            rw [← ratio_mul_factor n d hp, prod_factor_erase hmem, mul_assoc]
          have hinv' : ((n * p : ℕ) : ℚ) / ((d * (p - 1) : ℕ) : ℚ) ≤ (Hn : ℚ) / Hd := by
            rwa [← ratio_mul_factor n d hp]
          exact ih true (slots - 1) (p + 2) (n * p) (d * (p - 1)) (T.erase p)
            (by omega) (odd_add_two hodd) (Nat.mul_pos hn (by omega))
            (Nat.mul_pos hd (by omega)) htail htailcard hinv' (by intro h; cases h)
            hchild (by rwa [hprod]) (by rwa [hprod])
        · have htail : ∀ t ∈ T, p + 2 ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true := by
            intro t ht
            obtain ⟨hpt, htB, hto, hta⟩ := hT t ht
            have htne : t ≠ p := by
              intro heq
              exact hmem (heq ▸ ht)
            exact ⟨odd_gap hodd hto (by omega), htB, hto, hta⟩
          have hinv' : (n : ℚ) / d * factor (p + 2) ≤ (Hn : ℚ) / Hd :=
            (mul_le_mul_of_nonneg_left (factor_antitone hp (by omega)) hratio).trans hinv
          exact ih false slots (p + 2) n d T (by omega) (odd_add_two hodd) hn hd
            htail hcard hinv' (fun _ => hneT) hnext hlo hhi
    | true =>
      change (n : ℚ) / d ≤ (Hn : ℚ) / Hd at hinv
      have htests : (¬ Ln * d < n * Ld) ∧
          (slots = 0 ∨ n * Hd = Hn * d ∨
            search Ln Ld Hn Hd B skip f false slots (jump (Hn * d) (n * Hd) p) n d =
              true) := by
        simpa [search, or_assoc] using hs
      by_cases hempty : T = ∅
      · subst T
        simp only [Finset.prod_empty, mul_one] at hlo
        exact (not_lt_of_ge ((ratio_le_iff hd hLd).2 (le_of_not_gt htests.1))) hlo
      · have hneT := Finset.nonempty_iff_ne_empty.mpr hempty
        have hslots : slots ≠ 0 := by
          have hpos := Finset.card_pos.mpr hneT
          omega
        have hsingle (t : ℕ) (ht : t ∈ T) : (n : ℚ) / d * factor t ≤ (Hn : ℚ) / Hd :=
          (mul_le_mul_of_nonneg_left
            (factor_le_prod ht (fun u hu => hp.trans (hT u hu).1)) hratio).trans hhi
        by_cases heq : n * Hd = Hn * d
        · obtain ⟨t, ht⟩ := hneT
          have hhi_le := (ratio_le_iff hHd hd).2 (le_of_eq heq.symm)
          have hpos : 0 < (n : ℚ) / d :=
            div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)
          have hlt := mul_lt_mul_of_pos_left (one_lt_factor (hp.trans (hT t ht).1)) hpos
          rw [mul_one] at hlt
          exact (not_lt_of_ge ((hsingle t ht).trans hhi_le)) hlt
        · have hlt := lt_of_le_of_ne ((ratio_le_iff hd hHd).1 hinv) heq
          let j := jump (Hn * d) (n * Hd) p
          obtain ⟨hj, hjo, hspec⟩ := jump_spec hodd hlt
          have hj3 : 3 ≤ j := hp.trans hj
          have hbound : (n : ℚ) / d * factor j ≤ (Hn : ℚ) / Hd :=
            (ratio_mul_factor_le_iff hd hHd hj3).2 ((hspec j hj3 hj hjo).1 le_rfl)
          have htail : ∀ t ∈ T, j ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true := by
            intro t ht
            obtain ⟨hpt, htB, hto, hta⟩ := hT t ht
            have ht3 := hp.trans hpt
            exact ⟨(hspec t ht3 hpt hto).2
              ((ratio_mul_factor_le_iff hd hHd ht3).1 (hsingle t ht)), htB, hto, hta⟩
          exact ih false slots j n d T hj3 hjo hn hd htail hcard hbound (fun _ => hneT)
            ((htests.2.resolve_left hslots).resolve_left heq) hlo hhi

/-- A successful search excludes every bounded admissible set whose product is in the interval.
Restricted result; no published source was checked; novelty not verified. -/
theorem not_mem_interval_of_search {Ln Ld Hn Hd B skip fuel slots start n d : ℕ}
    (hLd : 0 < Ld) (hHd : 0 < Hd) (hd : 0 < d) (hn : 0 < n) (h3 : 3 ≤ start)
    (hodd : Odd start) (hinv : n * Hd ≤ Hn * d)
    (hs : search Ln Ld Hn Hd B skip fuel true slots start n d = true)
    (T : Finset ℕ) (hT : ∀ t ∈ T, start ≤ t ∧ t ≤ B ∧ Odd t ∧ adm skip t = true)
    (hcard : T.card ≤ slots) :
    ¬ ((Ln : ℚ) / Ld < (n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ∧
      (n : ℚ) / d * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤ (Hn : ℚ) / Hd) := by
  rintro ⟨hlo, hhi⟩
  exact search_sound hLd hHd true slots start n d T h3 hodd hn hd hT hcard
    ((ratio_le_iff hd hHd).2 hinv) (by intro h; cases h) hs hlo hhi

/-- A prime distinct from the skipped integer is admissible.
Restricted result; no published source was checked; novelty not verified. -/
theorem adm_of_prime {skip p : ℕ} (hp : p.Prime) (hne : p ≠ skip) : adm skip p = true := by
  have htest (k : ℕ) (hk : k ≠ 1) : (p == k || p % k != 0) = true := by
    by_cases hmod : p % k = 0
    · have hdiv : k ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hkp := ((Nat.dvd_prime hp).mp hdiv).resolve_left hk
      simp [hkp]
    · simp [hmod]
  have hskip : (p != skip) = true := by simp [hne]
  rw [adm, hskip, htest 3 (by decide), htest 5 (by decide), htest 7 (by decide)]
  rfl

example : search 19 10 2 1 100 0 50 true 2 3 1 1 = true := by decide +kernel
example : search 19 10 2 1 100 0 200 true 3 3 1 1 = false := by decide +kernel
example : search 15 8 2 1 100 0 200 true 2 3 1 1 = true := by decide +kernel
example : search 15 8 2 1 100 0 200 true 3 3 1 1 = false := by decide +kernel
example : search 19 10 2 1 100 0 3 true 2 3 1 1 = false := by decide +kernel

end OddPerfect.IntervalSearch

namespace OddPerfect

export IntervalSearch (not_mem_interval_of_search adm_of_prime)

end OddPerfect

#print axioms OddPerfect.not_mem_interval_of_search
#print axioms OddPerfect.adm_of_prime
