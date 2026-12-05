import OddPerfect.AbundancyGap

/-!
# An explicit gap around 2 for a special factor times few factors t/(t − 1)

Let q be a prime, q and a congruent to 1 modulo 4, and let T be a set of odd numbers t ≥ 3 with
|T| + 2 ≤ n. Then σ(q^a)/q^a · ∏ t/(t − 1) differs from 2 by at least 1/(2 (12 n)^(2^n − 1)),
whatever the exponent a is. The same bound holds for the product over T alone when |T| ≤ n.
The bound is far from sharp; its use is that it is explicit and uniform in a. No published
source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- Product of the values `c / d` over a list of pairs `(d, c)`. -/
private def epg_prod (l : List (ℕ × ℕ)) : ℚ := (l.map fun x => (x.2 : ℚ) / x.1).prod

private lemma epg_prod_nil : epg_prod [] = 1 := by simp [epg_prod]

private lemma epg_prod_cons (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    epg_prod (x :: l) = (x.2 : ℚ) / x.1 * epg_prod l := by
  simp [epg_prod]

private lemma epg_perm {l₁ l₂ : List (ℕ × ℕ)} (h : l₁.Perm l₂) : epg_prod l₁ = epg_prod l₂ := by
  unfold epg_prod
  exact (h.map _).prod_eq

private lemma epg_step (C D : ℕ) (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    (C : ℚ) / D * epg_prod (x :: l) = ((C * x.2 : ℕ) : ℚ) / ((D * x.1 : ℕ) : ℚ) * epg_prod l := by
  rw [epg_prod_cons, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, div_mul_div_comm]

private lemma epg_gap (C D : ℕ) (hD : 0 < D) (h : (C : ℚ) / D ≠ 2) :
    1 / (D : ℚ) ≤ |2 - (C : ℚ) / D| := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hz : (2 * (D : ℤ) - C) ≠ 0 := by
    intro h0
    apply h
    have h1 : (C : ℤ) = 2 * D := by omega
    have h2 : (C : ℚ) = 2 * D := by exact_mod_cast h1
    rw [h2]
    field_simp
  have key : (2 : ℚ) - C / D = ((2 * (D : ℤ) - C : ℤ) : ℚ) / D := by
    push_cast
    field_simp
  rw [key, abs_div, abs_of_pos hD']
  apply div_le_div_of_nonneg_right _ hD'.le
  have h3 : (1 : ℤ) ≤ |2 * (D : ℤ) - C| := Int.one_le_abs hz
  exact_mod_cast h3

private lemma epg_val (y : ℕ × ℕ) (hy : 2 ≤ y.1 ∧ (y.2 = y.1 + 1 ∨ y.2 + 1 = y.1)) (E : ℚ)
    (hE : 0 < E) (hEy : E ≤ y.1) :
    1 - 1 / E ≤ (y.2 : ℚ) / y.1 ∧ (y.2 : ℚ) / y.1 ≤ 1 + 1 / E := by
  have hy0 : (0 : ℚ) < y.1 := lt_of_lt_of_le hE hEy
  have hinv : 1 / (y.1 : ℚ) ≤ 1 / E := one_div_le_one_div_of_le hE hEy
  have hinv0 : 0 ≤ 1 / (y.1 : ℚ) := by positivity
  rcases hy.2 with h | h
  · have h' : (y.2 : ℚ) = y.1 + 1 := by rw [h]; push_cast; ring
    rw [h', add_div, div_self hy0.ne']
    constructor <;> linarith
  · have h' : (y.2 : ℚ) = y.1 - 1 := by
      have h'' : (y.2 : ℚ) + 1 = y.1 := by exact_mod_cast h
      linarith
    rw [h', sub_div, div_self hy0.ne']
    constructor <;> linarith

private lemma epg_tail (e : ℚ) (he : 0 ≤ e) : ∀ R : List (ℕ × ℕ),
    (∀ x ∈ R, 1 - e ≤ (x.2 : ℚ) / x.1 ∧ (x.2 : ℚ) / x.1 ≤ 1 + e) → (R.length : ℚ) * e ≤ 1 →
    1 - R.length * e ≤ epg_prod R ∧ epg_prod R * (1 - R.length * e) ≤ 1
  | [], _, _ => by simp [epg_prod]
  | x :: R, hR, hle => by
    have hlen : (((x :: R).length : ℕ) : ℚ) = R.length + 1 := by simp
    rw [hlen] at hle ⊢
    have hm : (0 : ℚ) ≤ R.length := by positivity
    obtain ⟨hp1, hp2⟩ := epg_tail e he R (fun y hy => hR y (List.mem_cons_of_mem x hy))
      (by nlinarith)
    obtain ⟨hv1, hv2⟩ := hR x (by simp)
    rw [epg_prod_cons]
    have he1 : e ≤ 1 := by nlinarith
    have hp0 : 0 ≤ epg_prod R := by nlinarith
    have hq : 0 ≤ 1 - (R.length + 1) * e := by linarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hv1 hp0,
        mul_le_mul_of_nonneg_left hp1 (by linarith : (0 : ℚ) ≤ 1 - e),
        mul_nonneg hm (mul_nonneg he he)]
    · have h1 : (x.2 : ℚ) / x.1 * epg_prod R * (1 - (R.length + 1) * e) ≤
          (1 + e) * epg_prod R * (1 - (R.length + 1) * e) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv2 hp0) hq
      nlinarith [mul_nonneg hp0 (mul_nonneg (by linarith : (0 : ℚ) ≤ R.length + 1)
        (mul_nonneg he he))]

private lemma epg_fin {n i : ℕ} {D X : ℚ} (hn : 1 ≤ n) (hi : i ≤ n) (hD : 0 < D)
    (hDle : D ≤ (12 * (n : ℚ)) ^ (2 ^ i - 1)) (hX : 1 / (2 * D) ≤ X) :
    1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤ X := by
  have hK : (1 : ℚ) ≤ 12 * n := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : (12 * (n : ℚ)) ^ (2 ^ i - 1) ≤ (12 * n) ^ (2 ^ n - 1) :=
    pow_le_pow_right₀ hK (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hi) 1)
  refine le_trans ?_ hX
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma epg_core (n : ℕ) (hn : 1 ≤ n) : ∀ (R : List (ℕ × ℕ)) (C D i : ℕ), 0 < D →
    (D : ℚ) ≤ (12 * (n : ℚ)) ^ (2 ^ i - 1) → i + R.length ≤ n →
    (∀ x ∈ R, 2 ≤ x.1 ∧ (x.2 = x.1 + 1 ∨ x.2 + 1 = x.1)) →
    R.Pairwise (fun x y => x.1 ≤ y.1) →
    (∀ j, (C : ℚ) / D * epg_prod (R.take j) ≠ 2) →
    (C : ℚ) / D * epg_prod R < 9 / 4 →
    1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤ |2 - (C : ℚ) / D * epg_prod R|
  | [], C, D, i, hD, hDle, hlen, _, _, hpre, _ => by
    have hD' : (0 : ℚ) < D := by exact_mod_cast hD
    have h0 := hpre 0
    rw [List.take_zero, epg_prod_nil, mul_one] at h0
    rw [epg_prod_nil, mul_one]
    refine epg_fin hn (by simpa using hlen) hD' hDle ?_
    exact le_trans (one_div_le_one_div_of_le hD' (by linarith)) (epg_gap C D hD h0)
  | x :: R, C, D, i, hD, hDle, hlen, hR, hs, hpre, hP => by
    have hD' : (0 : ℚ) < D := by exact_mod_cast hD
    have hD1 : (1 : ℚ) ≤ D := by exact_mod_cast hD
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have hx := hR x (by simp)
    rw [List.pairwise_cons] at hs
    simp only [List.length_cons] at hlen
    by_cases hstop : 12 * (n : ℚ) * D ≤ x.1
    · have hE : (0 : ℚ) < 12 * n * D := by positivity
      have hbd : ∀ y ∈ x :: R, 1 - 1 / (12 * (n : ℚ) * D) ≤ (y.2 : ℚ) / y.1 ∧
          (y.2 : ℚ) / y.1 ≤ 1 + 1 / (12 * (n : ℚ) * D) := by
        intro y hy
        refine epg_val y (hR y hy) _ hE (le_trans hstop ?_)
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_rfl
        · exact_mod_cast hs.1 y hy
      have hlenq : (((x :: R).length : ℕ) : ℚ) ≤ n := by
        have : (x :: R).length ≤ n := by simp only [List.length_cons]; omega
        exact_mod_cast this
      have hu : (((x :: R).length : ℕ) : ℚ) * (1 / (12 * n * D)) ≤ 1 / D / 12 := by
        calc _ ≤ (n : ℚ) * (1 / (12 * n * D)) :=
              mul_le_mul_of_nonneg_right hlenq (by positivity)
          _ = 1 / D / 12 := by
              rw [mul_one_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
              ring
      have hw1 : 1 / (D : ℚ) ≤ 1 := by rw [div_le_one hD']; exact hD1
      have hu0 : 0 ≤ (((x :: R).length : ℕ) : ℚ) * (1 / (12 * n * D)) := by positivity
      obtain ⟨hl, hup⟩ := epg_tail (1 / (12 * n * D)) (by positivity) (x :: R) hbd
        (by linarith)
      have h0 := hpre 0
      rw [List.take_zero, epg_prod_nil, mul_one] at h0
      have hgap := epg_gap C D hD h0
      have hS0 : (0 : ℚ) ≤ C / D := by positivity
      have hP0 : 11 / 12 ≤ epg_prod (x :: R) := by linarith
      have hS3 : (C : ℚ) / D ≤ 3 := by
        nlinarith [mul_le_mul_of_nonneg_left hP0 hS0]
      have hP1 : epg_prod (x :: R) ≤ 12 / 11 := by
        nlinarith [mul_le_mul_of_nonneg_left
          (by linarith : (11 / 12 : ℚ) ≤ 1 - (((x :: R).length : ℕ) : ℚ) * (1 / (12 * n * D)))
          (by linarith : (0 : ℚ) ≤ epg_prod (x :: R))]
      have habs : |epg_prod (x :: R) - 1| ≤
          2 * ((((x :: R).length : ℕ) : ℚ) * (1 / (12 * n * D))) := by
        refine abs_le.2 ⟨by linarith, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hP1 hu0]
      have hmain : |2 - (C : ℚ) / D| - |(C : ℚ) / D * (epg_prod (x :: R) - 1)| ≤
          |2 - (C : ℚ) / D * epg_prod (x :: R)| := by
        have := abs_sub_abs_le_abs_sub (2 - (C : ℚ) / D) ((C : ℚ) / D * (epg_prod (x :: R) - 1))
        rwa [show 2 - (C : ℚ) / D - (C : ℚ) / D * (epg_prod (x :: R) - 1) =
          2 - (C : ℚ) / D * epg_prod (x :: R) by ring] at this
      rw [abs_mul, abs_of_nonneg hS0] at hmain
      have hprod : (C : ℚ) / D * |epg_prod (x :: R) - 1| ≤
          3 * (2 * ((((x :: R).length : ℕ) : ℚ) * (1 / (12 * n * D)))) :=
        mul_le_mul hS3 habs (abs_nonneg _) (by norm_num)
      refine epg_fin hn (by omega) hD' hDle ?_
      have : 1 / (2 * (D : ℚ)) = 1 / D / 2 := by ring
      linarith
    · rw [not_le] at hstop
      have hx0 : 0 < x.1 := by omega
      have hpos : 0 < D * x.1 := Nat.mul_pos hD hx0
      have hexp : 2 ^ (i + 1) - 1 = (2 ^ i - 1) * 2 + 1 := by
        have : 0 < 2 ^ i := by positivity
        rw [pow_succ]
        omega
      have hDle' : (((D * x.1 : ℕ)) : ℚ) ≤ (12 * (n : ℚ)) ^ (2 ^ (i + 1) - 1) := by
        rw [hexp, pow_succ, pow_mul, Nat.cast_mul]
        calc (D : ℚ) * x.1 ≤ D * (12 * n * D) := mul_le_mul_of_nonneg_left hstop.le hD'.le
          _ = (D : ℚ) ^ 2 * (12 * n) := by ring
          _ ≤ ((12 * (n : ℚ)) ^ (2 ^ i - 1)) ^ 2 * (12 * n) := by gcongr
      have key := epg_core n hn R (C * x.2) (D * x.1) (i + 1) hpos hDle' (by omega)
        (fun y hy => hR y (List.mem_cons_of_mem x hy)) hs.2
        (fun j => by
          have := hpre (j + 1)
          rwa [List.take_succ_cons, epg_step] at this)
        (by rwa [epg_step] at hP)
      rw [epg_step]
      exact key

private lemma epg_abstract (n : ℕ) (hn : 1 ≤ n) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, 2 ≤ x.1 ∧ (x.2 = x.1 + 1 ∨ x.2 + 1 = x.1))
    (hs : L.Pairwise (fun x y => x.1 ≤ y.1)) (hpre : ∀ j, epg_prod (L.take j) ≠ 2)
    (hlen : L.length ≤ n) :
    1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤ |2 - epg_prod L| := by
  by_cases hP : epg_prod L < 9 / 4
  · have := epg_core n hn L 1 1 0 Nat.one_pos (by simp) (by simpa using hlen) hL hs
      (fun j => by simpa using hpre j) (by simpa using hP)
    simpa using this
  · have hK : (12 : ℚ) ≤ 12 * n := by
      have : (1 : ℚ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h1 : (12 * (n : ℚ)) ≤ (12 * n) ^ (2 ^ n - 1) := le_self_pow₀ (by linarith) (by omega)
    calc 1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ ≤ |2 - epg_prod L| := by
          rw [abs_sub_comm]
          exact le_abs.mpr (Or.inl (by linarith))

private lemma epg_take_closed {L : List (ℕ × ℕ)} (hs : L.Pairwise (fun x y => x.1 ≤ y.1))
    {x y : ℕ × ℕ} {j : ℕ} (hx : x ∈ L) (hy : y ∈ L.take j) (hxy : x.1 < y.1) :
    x ∈ L.take j := by
  have hs' : (L.take j ++ L.drop j).Pairwise (fun x y => x.1 ≤ y.1) := by
    rwa [List.take_append_drop]
  have hx' : x ∈ L.take j ++ L.drop j := by rwa [List.take_append_drop]
  rw [List.pairwise_append] at hs'
  rcases List.mem_append.1 hx' with hx' | hx'
  · exact hx'
  · exact absurd (hs'.2.2 y hy x hx') (by omega)

private lemma epg_sorted_bound (n : ℕ) (hn : 1 ≤ n) (L0 : List (ℕ × ℕ))
    (hL : ∀ x ∈ L0, 2 ≤ x.1 ∧ (x.2 = x.1 + 1 ∨ x.2 + 1 = x.1)) (hlen : L0.length ≤ n)
    (hgood : ∀ s, s.Subperm L0 → (∀ x ∈ L0, ∀ y ∈ s, x.1 < y.1 → x ∈ s) →
      epg_prod s ≠ 2) :
    1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤ |2 - epg_prod L0| := by
  have hperm := List.mergeSort_perm L0 (fun x y : ℕ × ℕ => decide (x.1 ≤ y.1))
  have hsort : (L0.mergeSort (fun x y : ℕ × ℕ => decide (x.1 ≤ y.1))).Pairwise
      (fun x y => x.1 ≤ y.1) :=
    (List.pairwise_mergeSort (le := fun x y : ℕ × ℕ => decide (x.1 ≤ y.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L0).imp
      (fun h => by simpa using h)
  rw [← epg_perm hperm]
  apply epg_abstract n hn _ (fun x hx => hL x (hperm.mem_iff.1 hx)) hsort
  · intro j
    apply hgood
    · exact (List.take_sublist j _).subperm.trans hperm.subperm
    · intro x hx y hy hxy
      exact epg_take_closed hsort (hperm.mem_iff.2 hx) hy hxy
  · rw [hperm.length_eq]
    exact hlen

private lemma epg_mul_den : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1 ≠ 0) →
    epg_prod l * (((l.map Prod.fst).prod : ℕ) : ℚ) = (((l.map Prod.snd).prod : ℕ) : ℚ)
  | [], _ => by simp [epg_prod]
  | x :: l, h => by
    have ih := epg_mul_den l fun y hy => h y (List.mem_cons_of_mem x hy)
    have hx : ((x.1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h x (by simp)
    have e : (x.2 : ℚ) / x.1 * x.1 = x.2 := div_mul_cancel₀ _ hx
    simp only [epg_prod_cons, List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [← ih]
    linear_combination (epg_prod l * (((l.map Prod.fst).prod : ℕ) : ℚ)) * e

private lemma epg_odd_prod : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, Odd x.2) →
    Odd (l.map Prod.snd).prod
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.prod_cons]
    exact (h x (by simp)).mul (epg_odd_prod l fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma epg_odd_ne (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, Odd x.2 ∧ x.1 + 1 = x.2 ∧ 2 ≤ x.1) :
    epg_prod l ≠ 2 := by
  intro h
  have hmul := epg_mul_den l (fun x hx => by have := (hl x hx).2.2; omega)
  rw [h] at hmul
  have hN : 2 * (l.map Prod.fst).prod = (l.map Prod.snd).prod := by exact_mod_cast hmul
  obtain ⟨k, hk⟩ := epg_odd_prod l (fun x hx => (hl x hx).1)
  omega

private lemma epg_sigma_eq {q a : ℕ} (hq : q.Prime) :
    ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) = (q : ℚ) / ((q - 1 : ℕ) : ℚ) *
      (((q ^ (a + 1) - 1 : ℕ) : ℚ) / ((q ^ (a + 1) : ℕ) : ℚ)) := by
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (q : ℚ) ≠ 0 := by linarith
  rw [sigma_one_apply_prime_pow hq, Nat.cast_sub hq.one_le,
    Nat.cast_sub (Nat.one_le_pow _ _ hq.pos)]
  push_cast
  rw [← geom_sum_mul (q : ℚ) (a + 1)]
  field_simp
  ring

private lemma epg_special_ne {q a : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (ha4 : a % 4 = 1)
    (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, Odd x.2 ∧ x.1 + 1 = x.2 ∧ 2 ≤ x.1) :
    ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) * epg_prod l ≠ 2 := by
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  cases l with
  | nil =>
    rw [epg_sigma_eq hq, epg_prod_nil, mul_one]
    have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
    have hc1 : ((q - 1 : ℕ) : ℚ) = q - 1 := by rw [Nat.cast_sub hq.one_le]; simp
    have hA : (q : ℚ) / ((q - 1 : ℕ) : ℚ) ≤ 5 / 4 := by
      rw [hc1, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hB : ((q ^ (a + 1) - 1 : ℕ) : ℚ) / ((q ^ (a + 1) : ℕ) : ℚ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le _ _) (by positivity)
    have hB0 : 0 ≤ ((q ^ (a + 1) - 1 : ℕ) : ℚ) / ((q ^ (a + 1) : ℕ) : ℚ) := by positivity
    intro h
    nlinarith [mul_le_mul hA hB hB0 (by norm_num)]
  | cons y l' =>
    intro h
    have hmul := epg_mul_den (y :: l') (fun x hx => by have := (hl x hx).2.2; omega)
    have hqa : ((q ^ a : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (pow_ne_zero a hq.ne_zero)
    have key : ((σ 1 (q ^ a) : ℕ) : ℚ) * (((y :: l').map Prod.snd).prod : ℕ) =
        2 * ((q ^ a : ℕ) : ℚ) * (((y :: l').map Prod.fst).prod : ℕ) := by
      rw [← hmul, ← h, div_mul_eq_mul_div]
      field_simp
    have hN : σ 1 (q ^ a) * ((y :: l').map Prod.snd).prod =
        2 * q ^ a * ((y :: l').map Prod.fst).prod := by exact_mod_cast key
    have hσ4 : σ 1 (q ^ a) % 4 = 2 := by
      rw [AbundancyGap.sigma_mod_four hq hq4]
      omega
    obtain ⟨c, hc⟩ := epg_odd_prod (y :: l') (fun x hx => (hl x hx).1)
    generalize ((y :: l').map Prod.snd).prod = C at hN hc
    have hC4 : C % 4 = 1 ∨ C % 4 = 3 := by omega
    have hL4 : σ 1 (q ^ a) * C % 4 = 2 := by
      rw [Nat.mul_mod, hσ4]
      rcases hC4 with h4 | h4 <;> simp [h4]
    obtain ⟨hyo, hy1, _⟩ := hl y (by simp)
    obtain ⟨k, hk⟩ := hyo
    rw [List.map_cons, List.prod_cons] at hN
    have hy2 : y.1 = 2 * k := by omega
    rw [hy2] at hN
    have h4 : 2 * q ^ a * (2 * k * (l'.map Prod.fst).prod) =
        4 * (q ^ a * k * (l'.map Prod.fst).prod) := by ring
    omega

private lemma epg_sub_ne {q a : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (ha4 : a % 4 = 1)
    (M : List (ℕ × ℕ)) (hM : ∀ x ∈ M, Odd x.2 ∧ x.1 + 1 = x.2 ∧ 2 ≤ x.1) (s : List (ℕ × ℕ))
    (hsub : s.Sublist ((q - 1, q) :: (q ^ (a + 1), q ^ (a + 1) - 1) :: M))
    (hcl : (q ^ (a + 1), q ^ (a + 1) - 1) ∈ s → (q - 1, q) ∈ s) : epg_prod s ≠ 2 := by
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  have hqf : Odd q ∧ q - 1 + 1 = q ∧ 2 ≤ q - 1 :=
    ⟨hq.odd_of_ne_two (by omega), by omega, by omega⟩
  have hpow : q ≤ q ^ (a + 1) := Nat.le_self_pow (by omega) q
  have hspq : (q ^ (a + 1), q ^ (a + 1) - 1) ≠ (q - 1, q) := by
    intro h
    have := congrArg Prod.fst h
    dsimp only at this
    omega
  have hσ := epg_sigma_eq hq (a := a)
  rcases List.sublist_cons_iff.1 hsub with h1 | ⟨r, rfl, hr⟩
  · rcases List.sublist_cons_iff.1 h1 with h2 | ⟨r, rfl, hr⟩
    · exact epg_odd_ne s (fun x hx => hM x (h2.subset hx))
    · have hqr : (q - 1, q) ∈ r := by
        rcases List.mem_cons.1 (hcl (by simp)) with h | h
        · exact absurd h.symm hspq
        · exact h
      have e : epg_prod ((q ^ (a + 1), q ^ (a + 1) - 1) :: r) =
          ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) * epg_prod (r.erase (q - 1, q)) := by
        rw [hσ, epg_prod_cons, epg_perm (List.perm_cons_erase hqr), epg_prod_cons]
        ring
      rw [e]
      exact epg_special_ne hq hq4 ha4 _
        (fun x hx => hM x (hr.subset (List.mem_of_mem_erase hx)))
  · rcases List.sublist_cons_iff.1 hr with h2 | ⟨r', rfl, hr'⟩
    · refine epg_odd_ne _ (fun x hx => ?_)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hqf
      · exact hM x (h2.subset hx)
    · have e : epg_prod ((q - 1, q) :: (q ^ (a + 1), q ^ (a + 1) - 1) :: r') =
          ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) * epg_prod r' := by
        rw [hσ, epg_prod_cons, epg_prod_cons]
        ring
      rw [e]
      exact epg_special_ne hq hq4 ha4 _ (fun x hx => hM x (hr'.subset hx))

private lemma epg_memM (T : Finset ℕ) (hT : ∀ t ∈ T, 3 ≤ t ∧ Odd t) :
    ∀ x ∈ T.toList.map (fun t => (t - 1, t)), Odd x.2 ∧ x.1 + 1 = x.2 ∧ 2 ≤ x.1 := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h3, hodd⟩ := hT t (Finset.mem_toList.1 ht)
  exact ⟨hodd, by dsimp only; omega, by dsimp only; omega⟩

private lemma epg_prodM (T : Finset ℕ) (hT : ∀ t ∈ T, 3 ≤ t ∧ Odd t) :
    epg_prod (T.toList.map (fun t => (t - 1, t))) = ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) := by
  unfold epg_prod
  rw [List.map_map, Finset.prod_map_toList]
  refine Finset.prod_congr rfl fun t ht => ?_
  have h1 : 1 ≤ t := by have := (hT t ht).1; omega
  show (t : ℚ) / ((t - 1 : ℕ) : ℚ) = _
  rw [Nat.cast_sub h1, Nat.cast_one]

/-- Let `q` be a prime with `q % 4 = 1`, let `a % 4 = 1`, and let `T` be a finite set of odd
numbers at least 3 with `T.card + 2 ≤ n`. Then `σ(q^a)/q^a · ∏_{t ∈ T} t/(t − 1)` differs from
2 by at least `1 / (2 (12 n)^(2^n − 1))`, uniformly in the exponent `a`.

No published source was checked; novelty not verified. -/
theorem inv_le_abs_two_sub_special_mul_prod {q a n : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (ha4 : a % 4 = 1) (T : Finset ℕ) (hT : ∀ t ∈ T, 3 ≤ t ∧ Odd t) (hn : T.card + 2 ≤ n) :
    1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤
      |2 - ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
        ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))| := by
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  have hM := epg_memM T hT
  have hpow : q ≤ q ^ (a + 1) := Nat.le_self_pow (by omega) q
  rw [← epg_prodM T hT, epg_sigma_eq hq]
  have hval : (q : ℚ) / ((q - 1 : ℕ) : ℚ) *
      (((q ^ (a + 1) - 1 : ℕ) : ℚ) / ((q ^ (a + 1) : ℕ) : ℚ)) *
      epg_prod (T.toList.map fun t => (t - 1, t)) =
      epg_prod ((q - 1, q) :: (q ^ (a + 1), q ^ (a + 1) - 1) ::
        T.toList.map fun t => (t - 1, t)) := by
    rw [epg_prod_cons, epg_prod_cons]
    ring
  rw [hval]
  apply epg_sorted_bound n (by omega)
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨by dsimp only; omega, Or.inl (by dsimp only; omega)⟩
    · exact ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
    · exact ⟨(hM x hx).2.2, Or.inl (hM x hx).2.1.symm⟩
  · simp only [List.length_cons, List.length_map, Finset.length_toList]
    omega
  · intro s hs hcl
    obtain ⟨s', hps, hsub⟩ := hs
    rw [← epg_perm hps]
    exact epg_sub_ne hq hq4 ha4 _ hM s' hsub fun h => hps.mem_iff.2
      (hcl (q - 1, q) (by simp) (q ^ (a + 1), q ^ (a + 1) - 1) (hps.mem_iff.1 h)
        (by dsimp only; omega))

/-- Let `T` be a finite set of odd numbers at least 3 with `T.card ≤ n` and `1 ≤ n`. Then
`∏_{t ∈ T} t/(t − 1)` differs from 2 by at least `1 / (2 (12 n)^(2^n − 1))`.

No published source was checked; novelty not verified. -/
theorem inv_le_abs_two_sub_prod {n : ℕ} (T : Finset ℕ) (hT : ∀ t ∈ T, 3 ≤ t ∧ Odd t)
    (hn : T.card ≤ n) (hn1 : 1 ≤ n) :
    1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤
      |2 - ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))| := by
  have hM := epg_memM T hT
  rw [← epg_prodM T hT]
  apply epg_sorted_bound n hn1 _ (fun x hx => ⟨(hM x hx).2.2, Or.inl (hM x hx).2.1.symm⟩)
  · simpa using hn
  · intro s hs _
    exact epg_odd_ne s fun x hx => hM x (hs.subset hx)

/-- The list form behind the two theorems above. Let `L` be a list of at most `n` pairs
`(d, c)` of natural numbers with `d ≥ 2` and `c = d + 1` or `c = d − 1`, read as the fractions
`c / d`. If no part `s` of `L` that contains, with each of its members, every member of `L`
of smaller first entry has product 2, then the product over `L` differs from 2 by at least
`1 / (2 (12 n)^(2^n − 1))`.

No published source was checked; novelty not verified. -/
theorem inv_le_abs_two_sub_list_prod (n : ℕ) (hn : 1 ≤ n) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, 2 ≤ x.1 ∧ (x.2 = x.1 + 1 ∨ x.2 + 1 = x.1)) (hlen : L.length ≤ n)
    (hgood : ∀ s : List (ℕ × ℕ), s.Subperm L → (∀ x ∈ L, ∀ y ∈ s, x.1 < y.1 → x ∈ s) →
      (s.map fun x => (x.2 : ℚ) / x.1).prod ≠ 2) :
    1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤
      |2 - (L.map fun x => (x.2 : ℚ) / x.1).prod| :=
  epg_sorted_bound n hn L hL hlen hgood

end OddPerfect

#print axioms OddPerfect.inv_le_abs_two_sub_special_mul_prod
#print axioms OddPerfect.inv_le_abs_two_sub_prod
#print axioms OddPerfect.inv_le_abs_two_sub_list_prod
