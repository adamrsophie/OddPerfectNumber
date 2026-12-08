import OddPerfect.RadicalBound

/-!
# An integer gap for products of rows `x ^ 2 + x + 1`

Let `q ≥ 2`, `Y = q ^ (a + 1)`, `M ≥ 1`, and let `S` be a finite set of positive integers below
`Y` such that `(q - 1) * M * Y * ∏ x ^ 2 = q * B * (Y - 1) * ∏ (x ^ 2 + x + 1)` (products over
`S`). Then the least element `x` of `S` satisfies `x < |S| * M ^ 2`, and
`∏ x ≤ (|S| * M ^ 2) ^ ((5 ^ |S| - 1) / 4)`. The gap: `Δ = (q - 1) M - q B` is a positive
integer, `q (M - B) = M + Δ` gives `q - 1 ≤ M Δ`, and
`Δ / ((q - 1) M) < 1 - ∏ x ^ 2 / (x ^ 2 + x + 1) ≤ ∑ 1 / x ≤ |S| / x`.
The product bound removes the least element and repeats with `M x ^ 2`
in place of `M`. This identity is the one met by the bare receivers of an odd perfect number
(`SpecialHalfSquareReceivers`), where it bounds them without any hypothesis on their rows.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction

namespace OddPerfect

private theorem rpg_prod_lt {Y x : ℕ} {S : Finset ℕ} (hS : ∀ y ∈ S, 1 ≤ y)
    (hx : x ∈ S) (hxY : x < Y) :
    Y * (∏ y ∈ S, y ^ 2) < (Y - 1) * (∏ y ∈ S, (y ^ 2 + y + 1)) := by
  have hxq : (0 : ℚ) < x := by exact_mod_cast (show 0 < x from hS x hx)
  have hb : (x : ℚ) + 1 ≤ Y := by exact_mod_cast (show x + 1 ≤ Y by omega)
  have hrow : Y * x ^ 2 < (Y - 1) * (x ^ 2 + x + 1) := by
    have hr : (Y : ℚ) * (x : ℚ) ^ 2 < ((Y : ℚ) - 1) * ((x : ℚ) ^ 2 + x + 1) := by
      have h := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ (x : ℚ) + 1 by positivity)
      nlinarith only [h, hxq]
    have hc : ((Y - 1 : ℕ) : ℚ) = (Y : ℚ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ Y by omega), Nat.cast_one]
    rw [← hc] at hr
    exact_mod_cast hr
  have hp : 0 < ∏ y ∈ S.erase x, y ^ 2 :=
    Finset.prod_pos fun y hy => pow_pos (hS y (Finset.mem_of_mem_erase hy)) _
  have hle : (∏ y ∈ S.erase x, y ^ 2) ≤ ∏ y ∈ S.erase x, (y ^ 2 + y + 1) :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ _ => by omega
  rw [← Finset.mul_prod_erase S (fun y => y ^ 2) hx,
    ← Finset.mul_prod_erase S (fun y => y ^ 2 + y + 1) hx, ← mul_assoc, ← mul_assoc]
  exact (mul_lt_mul_of_pos_right hrow hp).trans_le
    (Nat.mul_le_mul_left ((Y - 1) * (x ^ 2 + x + 1)) hle)

private theorem rpg_gap_le {q M B : ℕ} (hq : 2 ≤ q) (hM : 1 ≤ M)
    (hgap : q * B < (q - 1) * M) : q - 1 ≤ M * ((q - 1) * M - q * B) := by
  let D := (q - 1) * M - q * B
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hqM : (q - 1) * M + M = q * M := by
    calc
      _ = (q - 1 + 1) * M := by rw [add_mul, one_mul]
      _ = _ := by rw [show q - 1 + 1 = q by omega]
  have hDM : q * M = q * B + (M + D) := by dsimp [D]; omega
  have hB : B ≤ M := by
    by_contra! h
    have h' := Nat.mul_le_mul_left q h.le
    omega
  have hfactor : q * (M - B) = M + D := by
    have he := congrArg (fun t : ℕ => q * t) (show M - B + B = M by omega)
    simp only [mul_add] at he
    omega
  have hqle : q ≤ M + D := Nat.le_of_dvd (by omega) ⟨M - B, hfactor.symm⟩
  have hMD : M + D ≤ M * D + 1 := by
    have hMq : (1 : ℚ) ≤ M := by exact_mod_cast hM
    have hDq : (1 : ℚ) ≤ D := by exact_mod_cast hD
    have h := mul_nonneg (sub_nonneg.mpr hMq) (sub_nonneg.mpr hDq)
    have h' : (M : ℚ) + D ≤ M * D + 1 := by nlinarith only [h]
    exact_mod_cast h'
  change q - 1 ≤ M * D
  omega

private theorem rpg_ratio_le {x : ℕ} {S : Finset ℕ} (hx : 0 < x)
    (hmin : ∀ y ∈ S, x ≤ y) :
    1 - ((∏ y ∈ S, y ^ 2 : ℕ) : ℚ) / ((∏ y ∈ S, (y ^ 2 + y + 1) : ℕ) : ℚ) ≤
      (S.card : ℚ) / x := by
  let t : ℕ → ℚ := fun y => ((y : ℚ) + 1) / ((y : ℚ) ^ 2 + y + 1)
  have ht0 : ∀ y ∈ S, 0 ≤ t y := by
    intro y _
    dsimp [t]
    positivity
  have ht1 : ∀ y ∈ S, t y ≤ 1 := by
    intro y _
    dsimp [t]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (y : ℚ)]
  have htprod : ((∏ y ∈ S, y ^ 2 : ℕ) : ℚ) / ((∏ y ∈ S, (y ^ 2 + y + 1) : ℕ) : ℚ) =
      ∏ y ∈ S, (1 - t y) := by
    simp only [Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro y _
    dsimp [t]
    have hy : (y : ℚ) ^ 2 + y + 1 ≠ 0 := by positivity
    apply (div_eq_iff hy).2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hy]
    ring
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx
  have hsum : (∑ y ∈ S, t y) ≤ ∑ _y ∈ S, (1 : ℚ) / x := by
    apply Finset.sum_le_sum
    intro y hy
    have hxy : (x : ℚ) ≤ y := by exact_mod_cast hmin y hy
    have hyq := hxq.trans_le hxy
    calc
      t y ≤ 1 / (y : ℚ) := by
        dsimp [t]
        rw [div_le_div_iff₀ (by positivity) hyq]
        nlinarith only []
      _ ≤ 1 / (x : ℚ) := by
        rw [div_le_div_iff₀ hyq hxq]
        simpa only [one_mul] using hxy
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hW := one_sub_sum_le_prod_one_sub S t ht0 ht1
  rw [htprod]
  calc
    _ ≤ ∑ y ∈ S, t y := by linarith only [hW]
    _ ≤ (S.card : ℚ) * (1 / (x : ℚ)) := hsum
    _ = _ := by simp only [div_eq_mul_inv, one_mul]

private theorem rpg_pow_form (n : ℕ) : ∃ t : ℕ, 5 ^ n = 4 * t + 1 := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨5 * t + 1, ?_⟩
    rw [pow_succ, ht]
    omega

private theorem rpg_exp_succ (n : ℕ) :
    (5 ^ (n + 1) - 1) / 4 = 1 + 5 * ((5 ^ n - 1) / 4) := by
  obtain ⟨t, ht⟩ := rpg_pow_form n
  rw [pow_succ, ht]
  omega

/-- The least element of a set satisfying the row identity is below `|S| * M ^ 2`.
No published source was checked; novelty not verified. -/
theorem lt_card_mul_sq_of_row_gap {q a M B x : ℕ} {S : Finset ℕ} (hq : 2 ≤ q) (hM : 1 ≤ M)
    (hS : ∀ y ∈ S, 1 ≤ y) (hx : x ∈ S) (hmin : ∀ y ∈ S, x ≤ y) (hxY : x < q ^ (a + 1))
    (hid : (q - 1) * M * q ^ (a + 1) * ∏ y ∈ S, y ^ 2 =
      q * B * (q ^ (a + 1) - 1) * ∏ y ∈ S, (y ^ 2 + y + 1)) :
    x < S.card * M ^ 2 := by
  let Y := q ^ (a + 1)
  let A := (q - 1) * M
  let K := q * B
  let P : ℕ := ∏ y ∈ S, y ^ 2
  let F : ℕ := ∏ y ∈ S, (y ^ 2 + y + 1)
  have h : A * (Y * P) = K * ((Y - 1) * F) := calc
    A * (Y * P) = A * Y * P := (mul_assoc _ _ _).symm
    _ = K * (Y - 1) * F := hid
    _ = _ := mul_assoc _ _ _
  have hx0 : 0 < x := hS x hx
  have hY : 1 < Y := (hS x hx).trans_lt hxY
  have hY1 : 0 < Y - 1 := by omega
  have hA : 0 < A := Nat.mul_pos (Nat.sub_pos_of_lt hq) hM
  have hP : 0 < P := Finset.prod_pos fun y hy => pow_pos (hS y hy) _
  have hF : 0 < F := Finset.prod_pos fun _ _ => by positivity
  have hgap : K < A := by
    by_contra! hle
    have hlt : A * (Y * P) < K * ((Y - 1) * F) := by
      calc
        A * (Y * P) ≤ K * (Y * P) := Nat.mul_le_mul_right _ hle
        _ < K * ((Y - 1) * F) :=
          mul_lt_mul_of_pos_left (rpg_prod_lt hS hx hxY) (hA.trans_le hle)
    exact hlt.ne h
  let D := A - K
  have hmul : q - 1 ≤ M * D := rpg_gap_le hq hM hgap
  have hAq : (0 : ℚ) < A := by exact_mod_cast hA
  have hPq : (0 : ℚ) < P := by exact_mod_cast hP
  have hFq : (0 : ℚ) < F := by exact_mod_cast hF
  have hRq : (0 : ℚ) < ((Y - 1 : ℕ) : ℚ) * F := by
    exact_mod_cast (Nat.mul_pos hY1 hF)
  have hYq : ((Y - 1 : ℕ) : ℚ) < (Y : ℚ) := by
    exact_mod_cast (show Y - 1 < Y by omega)
  have heq : (K : ℚ) / A = (Y : ℚ) * P / (((Y - 1 : ℕ) : ℚ) * F) := by
    rw [div_eq_div_iff hAq.ne' hRq.ne']
    exact_mod_cast h.symm.trans (mul_comm _ _)
  have hratio : (P : ℚ) / F < (K : ℚ) / A := by
    rw [heq, div_lt_div_iff₀ hFq hRq]
    nlinarith only [mul_pos (sub_pos.mpr hYq) (mul_pos hPq hFq)]
  have hDq : (D : ℚ) = (A : ℚ) - K := Nat.cast_sub hgap.le
  have hfrac : (D : ℚ) / A < (S.card : ℚ) / x := by
    have hsum := rpg_ratio_le hx0 hmin
    change 1 - (P : ℚ) / F ≤ (S.card : ℚ) / x at hsum
    rw [hDq, sub_div, div_self hAq.ne']
    linarith only [hratio, hsum]
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx0
  have hcross : D * x < S.card * A := by
    exact_mod_cast (div_lt_div_iff₀ hAq hxq).mp hfrac
  have hbound : S.card * A ≤ D * (S.card * M ^ 2) := by
    calc
      S.card * A ≤ S.card * ((M * D) * M) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M hmul)
      _ = _ := by ring
  have hlt := hcross.trans_le hbound
  by_contra! hx'
  exact (not_lt_of_ge (Nat.mul_le_mul_left D hx')) hlt

/-- The product of a set satisfying the row identity is at most
`(|S| * M ^ 2) ^ ((5 ^ |S| - 1) / 4)`.
No published source was checked; novelty not verified. -/
theorem prod_le_of_row_gap {q a M B : ℕ} {S : Finset ℕ} (hq : 2 ≤ q) (hM : 1 ≤ M)
    (hS : ∀ y ∈ S, 1 ≤ y ∧ y < q ^ (a + 1))
    (hid : (q - 1) * M * q ^ (a + 1) * ∏ y ∈ S, y ^ 2 =
      q * B * (q ^ (a + 1) - 1) * ∏ y ∈ S, (y ^ 2 + y + 1)) :
    ∏ y ∈ S, y ≤ (S.card * M ^ 2) ^ ((5 ^ S.card - 1) / 4) := by
  generalize hn : S.card = n
  induction n generalizing S M B with
  | zero =>
    have hzero : S = ∅ := Finset.card_eq_zero.mp hn
    subst S
    simp
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x := S.min' hne
    have hx : x ∈ S := Finset.min'_mem S hne
    have hmin : ∀ y ∈ S, x ≤ y := fun y hy => Finset.min'_le S y hy
    let C := (n + 1) * M ^ 2
    have hxC : x ≤ C := by
      have h := lt_card_mul_sq_of_row_gap hq hM (fun y hy => (hS y hy).1) hx hmin (hS x hx).2 hid
      rw [hn] at h
      exact h.le
    let M' := M * x ^ 2
    let B' := B * (x ^ 2 + x + 1)
    have hM' : 1 ≤ M' := Nat.mul_pos hM (pow_pos (hS x hx).1 _)
    have hcard : (S.erase x).card = n := calc
      (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
      _ = n := by omega
    have hid' : (q - 1) * M' * q ^ (a + 1) * ∏ y ∈ S.erase x, y ^ 2 =
        q * B' * (q ^ (a + 1) - 1) * ∏ y ∈ S.erase x, (y ^ 2 + y + 1) := by
      rw [← Finset.mul_prod_erase S (fun y => y ^ 2) hx,
        ← Finset.mul_prod_erase S (fun y => y ^ 2 + y + 1) hx] at hid
      calc
        _ = (q - 1) * M * q ^ (a + 1) * (x ^ 2 * ∏ y ∈ S.erase x, y ^ 2) := by
          dsimp [M']
          ring
        _ = _ := hid
        _ = _ := by
          dsimp [B']
          ring
    have hrest : (∏ y ∈ S.erase x, y) ≤ (n * M' ^ 2) ^ ((5 ^ n - 1) / 4) :=
      ih (S := S.erase x) (M := M') (B := B') hM'
        (fun y hy => hS y (Finset.mem_of_mem_erase hy)) hid' hcard
    have hbase : n * M' ^ 2 ≤ C ^ 5 := by
      calc
        n * M' ^ 2 = (n * M ^ 2) * x ^ 4 := by dsimp [M']; ring
        _ ≤ C * x ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ n))
        _ ≤ C * C ^ 4 := Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) hxC 4)
        _ = C ^ 5 := by ring
    let e := (5 ^ n - 1) / 4
    change (∏ y ∈ S, y) ≤ C ^ ((5 ^ (n + 1) - 1) / 4)
    rw [rpg_exp_succ, ← Finset.mul_prod_erase S (fun y => y) hx]
    calc
      _ ≤ C * (n * M' ^ 2) ^ e := Nat.mul_le_mul hxC hrest
      _ ≤ C * (C ^ 5) ^ e := Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) hbase e)
      _ = C ^ (1 + 5 * e) := by rw [pow_add, pow_one, pow_mul]

end OddPerfect

#print axioms OddPerfect.lt_card_mul_sq_of_row_gap
#print axioms OddPerfect.prod_le_of_row_gap
