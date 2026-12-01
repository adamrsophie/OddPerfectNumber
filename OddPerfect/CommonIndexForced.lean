import OddPerfect.CommonIndexClosureExcluded

/-! # Private parts closure with forced primes

Setting: N = q^a m^2 odd perfect and a prime l that
divides e + 1 for every ordinary exponent e. A prime r that divides the row
1 + p + ... + p^(l-1) of an ordinary prime p divides N; when r is not the special prime it
is an ordinary prime too, so it can join the mandatory list of the cap test. This module
has a Boolean check for such chains and the two closure theorems of the private parts
argument with forced mandatory primes. Conditional tools: no bound is proved here. A
common index prime is not known to exist for an odd perfect number; the family is not
excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect.PrivParts

/-- Check a chain of forced primes: each edge `(p, r)` has `p` already known, `r` prime,
`r = 1` modulo `l`, and `r` divides `1 + p + ... + p ^ (l - 1)` (tested as `p ^ l = 1` and
`p ≠ 1` modulo `r`). Primality is tested by trial division (`Pratt.trialPrime`), which the
kernel evaluates by structural recursion. -/
def forcedOK (l : ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | known, (p, r) :: es =>
    known.contains p && Pratt.trialPrime r && decide (r % l = 1) &&
      decide (p ^ l % r = 1) && decide (p % r ≠ 1) && forcedOK l (r :: known) es

/-- The seeds followed by the forced primes. -/
def forcedList (seeds : List ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  seeds ++ edges.map Prod.snd

private lemma pred_mul_row_add_one {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  obtain ⟨b, rfl⟩ : ∃ b, p = b + 1 := ⟨p - 1, by omega⟩
  rw [show b + 1 - 1 = b by omega]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, ← ih]
    ring

private lemma dvd_row_of_mod {p r l : ℕ} (hp : 1 ≤ p) (hr : r.Prime)
    (hpow : p ^ l % r = 1) (hpmod : p % r ≠ 1) : r ∣ ∑ i ∈ Finset.range l, p ^ i := by
  have hpowD : r ∣ p ^ l - 1 := by
    refine ⟨p ^ l / r, ?_⟩
    have hsplit := Nat.mod_add_div (p ^ l) r
    rw [hpow] at hsplit
    omega
  have hpred : ¬ r ∣ p - 1 := by
    intro hd
    apply hpmod
    calc
      p % r = (p - 1 + 1) % r := by rw [Nat.sub_add_cancel hp]
      _ = ((p - 1) % r + 1 % r) % r := Nat.add_mod _ _ _
      _ = 1 := by
        simp only [Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_eq_of_lt hr.one_lt]
  have hprod : (p - 1) * (∑ i ∈ Finset.range l, p ^ i) = p ^ l - 1 := by
    have hgeom := pred_mul_row_add_one hp l
    omega
  have hmul : r ∣ (p - 1) * (∑ i ∈ Finset.range l, p ^ i) := hprod.symm ▸ hpowD
  exact (hr.dvd_mul.mp hmul).resolve_left hpred

/-- A passing chain with ordinary seeds and targets distinct from the special prime
contains only ordinary prime factors of `N`.

Restricted result; no published source was checked; novelty not verified. -/
theorem mem_primeFactors_of_forcedOK {N q a m l : ℕ} {seeds : List ℕ}
    {edges : List (ℕ × ℕ)} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hok : forcedOK l seeds edges = true)
    (hseeds : ∀ p ∈ seeds, p ∈ N.primeFactors ∧ p ≠ q)
    (hne : ∀ e ∈ edges, e.2 ≠ q) :
    ∀ p ∈ forcedList seeds edges, p ∈ N.primeFactors ∧ p ≠ q := by
  have hl1 : 1 ≤ l := by have := hl.two_le; omega
  have hrow2N (p : ℕ) (hpN : p ∈ N.primeFactors) (hpq : p ≠ q) :
      (∑ i ∈ Finset.range l, p ^ i) ∣ 2 * N := by
    have hp := Nat.prime_of_mem_primeFactors hpN
    have hg : EqSupport.Good N q p := ⟨hp, Nat.dvd_of_mem_primeFactors hpN, hpq⟩
    have hrow := EqSupport.row_dvd_common h hq hN hqm hl hdiv hg
    rw [sigma_one_apply_prime_pow hp, Nat.sub_add_cancel hl1] at hrow
    have hindex : q ^ a * eulerIndex q a m ∣ N := by
      rw [hN]
      exact mul_dvd_mul (dvd_refl (q ^ a)) (eulerIndex_dvd_sq h hq hN hqm)
    exact hrow.trans (hindex.trans ⟨2, mul_comm 2 N⟩)
  induction edges generalizing seeds with
  | nil =>
    intro x hx
    exact hseeds x (by simpa [forcedList] using hx)
  | cons edge es ih =>
    obtain ⟨p, r⟩ := edge
    simp only [forcedOK, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨hps, hrB⟩, hrmod⟩, hpow⟩, hpmod⟩, htail⟩ := hok
    have hr : r.Prime := Pratt.trialPrime_sound hrB
    obtain ⟨hpN, hpq⟩ := hseeds p hps
    have hp := Nat.prime_of_mem_primeFactors hpN
    have hrrow := dvd_row_of_mod hp.one_lt.le hr hpow hpmod
    have hr2 : r ≠ 2 := by
      have hl3 : 2 < l := by have := hl.two_le; omega
      rintro rfl
      rw [Nat.mod_eq_of_lt hl3] at hrmod
      omega
    have hr2N : r ∣ 2 * N := hrrow.trans (hrow2N p hpN hpq)
    have hrN : r ∣ N := (hr.dvd_mul.mp hr2N).resolve_left fun hd =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
    have hnew : ∀ x ∈ r :: seeds, x ∈ N.primeFactors ∧ x ≠ q := by
      intro x hx
      rcases List.mem_cons.mp hx with hxr | hx
      · rw [hxr]
        exact ⟨Nat.mem_primeFactors.mpr ⟨hr, hrN, h.ne_zero⟩, hne (p, r) (by simp)⟩
      · exact hseeds x hx
    intro x hx
    rw [forcedList, List.mem_append, List.map_cons, List.mem_cons] at hx
    apply ih (seeds := r :: seeds) htail hnew (fun e he => hne e (List.mem_cons_of_mem _ he)) x
    rw [forcedList, List.mem_append, List.mem_cons]
    rcases hx with hx | hx | hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx

/-- Every target of a passing chain is congruent to `1` modulo `l`.

Restricted result; no published source was checked; novelty not verified. -/
theorem snd_mod_of_forcedOK {l : ℕ} {seeds : List ℕ} {edges : List (ℕ × ℕ)}
    (hok : forcedOK l seeds edges = true) : ∀ e ∈ edges, e.2 % l = 1 := by
  induction edges generalizing seeds with
  | nil =>
    intro e he
    simp at he
  | cons edge es ih =>
    obtain ⟨p, r⟩ := edge
    simp only [forcedOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨-, -⟩, hrmod⟩, -⟩, -⟩, htail⟩ := hok
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hrmod
    · exact ih (seeds := r :: seeds) htail e he

end OddPerfect.PrivParts

namespace OddPerfect

/-- If the other two primes among `3`, `5`, and `7` divide `N`, the remaining prime
is absent from its prime factors.

Restricted result; no published source was checked; novelty not verified. -/
theorem not_mem_primeFactors_of_three_five_seven {N p : ℕ} (h : OddPerfect N)
    (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (hothers : ∀ r : ℕ, r = 3 ∨ r = 5 ∨ r = 7 → r ≠ p → r ∣ N) :
    p ∉ N.primeFactors := by
  intro hpN
  have hd := Nat.dvd_of_mem_primeFactors hpN
  rcases hp with rfl | rfl | rfl
  · exact not_seven_dvd_of_three_five h hd (hothers 5 (by decide) (by decide))
      (hothers 7 (by decide) (by decide))
  · exact not_seven_dvd_of_three_five h (hothers 3 (by decide) (by decide)) hd
      (hothers 7 (by decide) (by decide))
  · exact not_seven_dvd_of_three_five h (hothers 3 (by decide) (by decide))
      (hothers 5 (by decide) (by decide)) hd

/-- When `5` is the special prime, `7` is absent from the prime factors of `N`.

Restricted result; no published source was checked; novelty not verified. -/
theorem seven_not_mem_primeFactors_of_special_five {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hq5 : q = 5) :
    7 ∉ N.primeFactors := by
  subst q
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization 5) := hqa ▸ hao
  have h3 := Nat.dvd_of_mem_primeFactors (three_mem_primeFactors_of_special_five h hodd)
  have h5 := (hq.dvd_iff_one_le_factorization h.ne_zero).mpr hodd.pos
  exact fun h7 => not_seven_dvd_of_three_five h h3 h5 (Nat.dvd_of_mem_primeFactors h7)

/-- When the common index prime differs from the special prime, the three caps with
forced mandatory primes and excluded primes give the stated Euler index bound.

Restricted result; no published source was checked; novelty not verified. -/
theorem succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne_of_forced
    {N q a m l k B : ℕ} {DE tE DF tF : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    {eE eF eG : List (ℕ × ℕ)} {exE exF exG : List ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl5 : 5 ≤ l) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk2 : 2 ≤ k) (hB : l ≤ B)
    (hDE1 : 1 ≤ DE) (hDE : 2 * DE * k ≤ l - 2) (htE : l < (tE + 1 + DE).choose DE)
    (hkE : k * tE < B - 1)
    (hDF1 : 1 ≤ DF) (hDF : 2 * DF * (k - 1) ≤ l - 2) (htF : l < (tF + 1 + DF).choose DF)
    (hkF : (k - 1) * tF < B - 1)
    (hwalk : PrivParts.walk l 1 1 rows = true) (hcover : PrivParts.coverOK B rows = true)
    (hfE : PrivParts.forcedOK l [l] eE = true) (h4E : ∀ e ∈ eE, e.2 % 4 = 3)
    (hfF : PrivParts.forcedOK l [3, l] eF = true)
    (hfG : PrivParts.forcedOK l [l] eG = true)
    (hbE : ∀ p ∈ PrivParts.forcedList [l] eE, p ≤ B)
    (hnE : (PrivParts.forcedList [l] eE).Nodup)
    (hbF : ∀ p ∈ PrivParts.forcedList [3, l] eF, p ≤ B)
    (hnF : (PrivParts.forcedList [3, l] eF).Nodup)
    (hbG : ∀ p ∈ PrivParts.forcedList [l] eG, p ≤ B)
    (hnG : (PrivParts.forcedList [l] eG).Nodup)
    (hexE : q % l = 1 → ∀ p ∈ exE, p ∉ N.primeFactors)
    (hexF : q = 5 → ∀ p ∈ exF, p ∉ N.primeFactors)
    (hexG : q % l ≠ 1 → q ≠ 5 → ∀ p ∈ exG, p ∉ N.primeFactors)
    (hE : PrivParts.capOKTX B k tE rows (PrivParts.forcedList [l] eE) exE
      (((2 * l + 1 : ℕ) : ℚ) / ((2 * l : ℕ) : ℚ)) = true)
    (hF : PrivParts.capOKTX B (k - 1) tF rows (PrivParts.forcedList [3, l] eF) exF
      (5 / 4) = true)
    (hG : PrivParts.capOKTX B (k - 1) tF rows (PrivParts.forcedList [l] eG) exG
      (13 / 12) = true) :
    k + 1 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hlt
  have hk : (eulerIndex q a m).primeFactors.card ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hl2 : l ≠ 2 := by omega
  have hlN : l ∣ N := dvd_of_dvd_succ h hq hodd hl hl2 hdiv
  have hlmem : l ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlN, h.ne_zero⟩
  have hlseed : ∀ p ∈ [l], p ∈ N.primeFactors ∧ p ≠ q := by
    intro p hp
    rw [List.mem_singleton] at hp
    subst p
    exact ⟨hlmem, hlq⟩
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.two_le
  have hqden : 0 < (q : ℚ) - 1 := by linarith
  by_cases hq1 : q % l = 1
  · obtain ⟨R, hRcard, hR, hsupport⟩ :=
      exists_receivers_of_common_index h hq hN hqm hl hlq hdiv hk1 hk
    have hq4 := (special_mod_four h hq hodd).1
    have hne : ∀ e ∈ eE, e.2 ≠ q := by
      intro e he heq
      have hr4 := h4E e he
      rw [heq] at hr4
      omega
    have hmem := PrivParts.mem_primeFactors_of_forcedOK h hq hN hqm hl hl2 hdiv hfE hlseed hne
    have hmand : ∀ p ∈ PrivParts.forcedList [l] eE,
        p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ B :=
      fun p hp => ⟨(hmem p hp).1, (hmem p hp).2, hbE p hp⟩
    have hboundNat := two_mul_add_one_le_special_of_mod_one h hq hodd hl hl2 hq1
    have hbound : 2 * (l : ℚ) + 1 ≤ (q : ℚ) := by exact_mod_cast hboundNat
    have hlden : 0 < ((2 * l : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < 2 * l by omega)
    have hqb : (q : ℚ) / ((q : ℚ) - 1) ≤
        ((2 * l + 1 : ℕ) : ℚ) / ((2 * l : ℕ) : ℚ) := by
      rw [div_le_div_iff₀ hqden hlden]
      push_cast
      nlinarith only [hbound]
    exact PrivParts.false_of_private_parts_of_tail_of_excluded
      (w := k) (D := DE) (t := tE) (excl := exE)
      h hq hN hqm hl hl2 R hR hRcard hk1 hDE1 hDE htE hB hkE hsupport hwalk hcover
      hmand hnE (hexE hq1) hqb hE
  · obtain ⟨R, hRcard, hR, hsupport⟩ :=
      exists_receivers_of_common_index_of_special_mod_ne_one h hq hN hqm hl hl2 hlq hq1 hdiv hk
    have hRw : R.card ≤ k - 1 := by omega
    have hw1 : 1 ≤ k - 1 := by omega
    by_cases hq5 : q = 5
    · subst q
      have h3mem := three_mem_primeFactors_of_special_five h hodd
      have hseeds : ∀ p ∈ [3, l], p ∈ N.primeFactors ∧ p ≠ 5 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨h3mem, by decide⟩
        · exact hlseed p hp
      have hlgt : 5 < l := by omega
      have hne : ∀ e ∈ eF, e.2 ≠ 5 := by
        intro e he heq
        have hmod := PrivParts.snd_mod_of_forcedOK hfF e he
        rw [heq, Nat.mod_eq_of_lt hlgt] at hmod
        omega
      have hmem := PrivParts.mem_primeFactors_of_forcedOK h hq hN hqm hl hl2 hdiv hfF hseeds hne
      have hmand : ∀ p ∈ PrivParts.forcedList [3, l] eF,
          p ∈ N.primeFactors ∧ p ≠ 5 ∧ p ≤ B :=
        fun p hp => ⟨(hmem p hp).1, (hmem p hp).2, hbF p hp⟩
      have hqb : ((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) ≤ (5 / 4 : ℚ) := by norm_num
      exact PrivParts.false_of_private_parts_of_tail_of_excluded
        (w := k - 1) (D := DF) (t := tF) (excl := exF)
        h hq hN hqm hl hl2 R hR hRw hw1 hDF1 hDF htF hB hkF hsupport hwalk hcover
        hmand hnF (hexF rfl) hqb hF
    · have hne : ∀ e ∈ eG, e.2 ≠ q := by
        intro e he heq
        have hmod := PrivParts.snd_mod_of_forcedOK hfG e he
        rw [heq] at hmod
        exact hq1 hmod
      have hmem := PrivParts.mem_primeFactors_of_forcedOK h hq hN hqm hl hl2 hdiv hfG hlseed hne
      have hmand : ∀ p ∈ PrivParts.forcedList [l] eG,
          p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ B :=
        fun p hp => ⟨(hmem p hp).1, (hmem p hp).2, hbG p hp⟩
      have hboundNat := thirteen_le_special_of_ne_five h hq hodd hq5
      have hbound : (13 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hboundNat
      have hqb : (q : ℚ) / ((q : ℚ) - 1) ≤ (13 / 12 : ℚ) := by
        rw [div_le_div_iff₀ hqden (by norm_num)]
        linarith only [hbound]
      exact PrivParts.false_of_private_parts_of_tail_of_excluded
        (w := k - 1) (D := DF) (t := tF) (excl := exG)
        h hq hN hqm hl hl2 R hR hRw hw1 hDF1 hDF htF hB hkF hsupport hwalk hcover
        hmand hnG (hexG hq1 hq5) hqb hG

/-- When the common index prime equals the special prime, the cap with forced mandatory
primes and excluded primes gives the stated Euler index bound.

Restricted result; no published source was checked; novelty not verified. -/
theorem succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_forced
    {N q a m l k B D t : ℕ} {rows : List (ℕ × ℕ × ℕ)} {seeds : List ℕ}
    {eS : List (ℕ × ℕ)} {excl : List ℕ}
    (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hlq : l = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk1 : 1 ≤ k) (hB : l ≤ B)
    (hD1 : 1 ≤ D) (hD : 2 * D * k ≤ l - 2) (ht : l < (t + 1 + D).choose D)
    (hkB : k * t < B - 1)
    (hseeds : ∀ p ∈ seeds, p.Prime ∧ p ≠ 2 ∧ p ∣ l + 1)
    (hfS : PrivParts.forcedOK l seeds eS = true)
    (hbS : ∀ p ∈ PrivParts.forcedList seeds eS, p ≤ B)
    (hnS : (PrivParts.forcedList seeds eS).Nodup)
    (hwalk : PrivParts.walk l 1 1 rows = true) (hcover : PrivParts.coverOK B rows = true)
    (hexcl : ∀ p ∈ excl, p ∉ N.primeFactors)
    (hS : PrivParts.capOKTX B k t rows (PrivParts.forcedList seeds eS) excl
      ((l : ℚ) / ((l : ℚ) - 1)) = true) :
    k + 1 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hlt
  have hk : (eulerIndex q a m).primeFactors.card ≤ k := by omega
  obtain ⟨R, hRcard, hR, hsupport⟩ :=
    exists_receivers_of_common_index_of_special_eq h hq hN hqm hl hlq hdiv hk
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hq4 := (special_mod_four h hq hodd).1
  have hl2 : l ≠ 2 := by
    rw [hlq]
    omega
  have hseedN : ∀ p ∈ seeds, p ∈ N.primeFactors ∧ p ≠ q := by
    intro p hp
    obtain ⟨hpp, hp2, hpd⟩ := hseeds p hp
    have hpdq : p ∣ q + 1 := by simpa only [hlq] using hpd
    exact mem_primeFactors_of_dvd_special_succ h hq hodd hpp hp2 hpdq
  have hne : ∀ e ∈ eS, e.2 ≠ q := by
    intro e he heq
    have hmod := PrivParts.snd_mod_of_forcedOK hfS e he
    rw [heq, ← hlq, Nat.mod_self] at hmod
    omega
  have hmem := PrivParts.mem_primeFactors_of_forcedOK h hq hN hqm hl hl2 hdiv hfS hseedN hne
  have hmand : ∀ p ∈ PrivParts.forcedList seeds eS,
      p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ B :=
    fun p hp => ⟨(hmem p hp).1, (hmem p hp).2, hbS p hp⟩
  have hqb : (q : ℚ) / ((q : ℚ) - 1) ≤ (l : ℚ) / ((l : ℚ) - 1) :=
    le_of_eq (congrArg (fun x : ℕ => (x : ℚ) / ((x : ℚ) - 1)) hlq.symm)
  exact PrivParts.false_of_private_parts_of_tail_of_excluded (w := k) (D := D) (t := t)
    (excl := excl) h hq hN hqm hl hl2 R hR hRcard hk1 hD1 hD ht hB hkB hsupport hwalk hcover
    hmand hnS hexcl hqb hS

end OddPerfect

#print axioms OddPerfect.PrivParts.mem_primeFactors_of_forcedOK
#print axioms OddPerfect.PrivParts.snd_mod_of_forcedOK
#print axioms OddPerfect.not_mem_primeFactors_of_three_five_seven
#print axioms OddPerfect.seven_not_mem_primeFactors_of_special_five
#print axioms OddPerfect.succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne_of_forced
#print axioms OddPerfect.succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq_of_forced
