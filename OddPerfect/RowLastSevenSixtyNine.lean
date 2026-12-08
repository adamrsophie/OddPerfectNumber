import OddPerfect.EisensteinRows

/-!
# The last step for rows divisible by the square of 769

In the Eisenstein integers `4 + ω` has norm 13 and `17 - 15 ω` has norm 769. This module shows
that `x - ω` is never `(4 + ω) ^ c * (17 - 15 ω) ^ e` when `c` is 2 modulo 2304, `e` is 1
modulo 1152 and `e` is at least 2, and the same for the mirror form with the conjugate
elements and the sign `-1`. These are the exponent classes that a sieve to the period 2304
leaves. The proof evaluates at the two roots of `X^2 + X + 1` modulo the square of 769, which
gives one linear congruence between the two exponents, and then at the two roots modulo the
prime 18457, where the 769 remaining cases are checked by the kernel.
No published source was checked; novelty not verified.
-/

namespace OddPerfect

open QuadraticAlgebra Eis

private def rls_eval (z : ℤ) (w : Eis) : ℤ := w.re + w.im * z

private lemma rls_eval_mul {m z : ℤ} (hz : m ∣ z ^ 2 + z + 1) (v w : Eis) :
    rls_eval z (v * w) ≡ rls_eval z v * rls_eval z w [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨d, hd⟩ := hz
  have h : rls_eval z v * rls_eval z w - rls_eval z (v * w) =
      v.im * w.im * (z ^ 2 + z + 1) := by
    simp only [rls_eval, re_mul, im_mul]
    ring
  exact ⟨v.im * w.im * d, by rw [h, hd]; ring⟩

private lemma rls_eval_pow {m z : ℤ} (hz : m ∣ z ^ 2 + z + 1) (w : Eis) (n : ℕ) :
    rls_eval z (w ^ n) ≡ rls_eval z w ^ n [ZMOD m] := by
  induction n with
  | zero =>
    simp only [pow_zero]
    have h : rls_eval z (1 : Eis) = 1 := by simp [rls_eval]
    rw [h]
  | succ n ih =>
    simp only [pow_succ]
    exact (rls_eval_mul hz _ _).trans (ih.mul (Int.ModEq.refl _))

private lemma rls_row_mod {m z x a b : ℤ} {c e : ℕ}
    (h : (⟨x, -1⟩ : Eis) = ⟨4, 1⟩ ^ c * ⟨17, -15⟩ ^ e)
    (hz : m ∣ z ^ 2 + z + 1) (ha : 4 + z ≡ a [ZMOD m]) (hb : 17 - 15 * z ≡ b [ZMOD m]) :
    x - z ≡ a ^ c * b ^ e [ZMOD m] := by
  have hp := (rls_eval_mul hz ((⟨4, 1⟩ : Eis) ^ c) ((⟨17, -15⟩ : Eis) ^ e)).trans
    ((rls_eval_pow hz ⟨4, 1⟩ c).mul (rls_eval_pow hz ⟨17, -15⟩ e))
  rw [← h] at hp
  change x + (-1) * z ≡ (4 + 1 * z) ^ c * (17 + (-15) * z) ^ e [ZMOD m] at hp
  rw [show x + (-1) * z = x - z by ring, one_mul,
    show 17 + (-15) * z = 17 - 15 * z by ring] at hp
  exact hp.trans ((ha.pow c).mul (hb.pow e))

private lemma rls_square {x : ℤ} {c e : ℕ} (he2 : 2 ≤ e)
    (h : (⟨x, -1⟩ : Eis) = ⟨4, 1⟩ ^ c * ⟨17, -15⟩ ^ e) :
    (304936 : ℤ) ^ c * 156925 ^ e ≡ 572857 [ZMOD 591361] := by
  have hs : (17 - 15 * (286428 : ℤ)) ^ 2 ≡ 0 [ZMOD 591361] := by decide
  have hz : (17 - 15 * (286428 : ℤ)) ^ e ≡ 0 [ZMOD 591361] := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, e = 2 + d := ⟨e - 2, by omega⟩
    rw [hd, pow_add]
    simpa only [zero_mul] using hs.mul (Int.ModEq.refl ((17 - 15 * (286428 : ℤ)) ^ d))
  have h0 : x - 286428 ≡ (4 + 286428) ^ c * (17 - 15 * 286428) ^ e [ZMOD 591361] :=
    rls_row_mod (z := 286428) h (by decide) (Int.ModEq.refl _) (Int.ModEq.refl _)
  have hzero : x - 286428 ≡ 0 [ZMOD 591361] :=
    h0.trans (by simpa only [mul_zero] using (Int.ModEq.refl ((4 + 286428 : ℤ) ^ c)).mul hz)
  have h1 : x - 304932 ≡ 304936 ^ c * 156925 ^ e [ZMOD 591361] :=
    rls_row_mod (z := 304932) h (by decide) (by decide) (by decide)
  have hd := hzero.add (Int.ModEq.refl ((286428 : ℤ) - 304932))
  rw [show x - 286428 + (286428 - 304932) = x - 304932 by ring, zero_add] at hd
  exact h1.symm.trans (hd.trans (by decide))

private lemma rls_prime_mod {x : ℤ} {c e : ℕ}
    (h : (⟨x, -1⟩ : Eis) = ⟨4, 1⟩ ^ c * ⟨17, -15⟩ ^ e) :
    (1738 : ℤ) ^ c * 10921 ^ e ≡ 16726 ^ c * 7585 ^ e + 14988 [ZMOD 18457] := by
  have h0 : x - 1734 ≡ 1738 ^ c * 10921 ^ e [ZMOD 18457] :=
    rls_row_mod (z := 1734) h (by decide) (by decide) (by decide)
  have h1 : x - 16722 ≡ 16726 ^ c * 7585 ^ e [ZMOD 18457] :=
    rls_row_mod (z := 16722) h (by decide) (by decide) (by decide)
  have hd := h1.add (Int.ModEq.refl (14988 : ℤ))
  rw [show x - 16722 + 14988 = x - 1734 by ring] at hd
  exact h0.symm.trans hd

private lemma rls_split {m a b u v k : ℤ} {e₀ i j : ℕ}
    (hk : a ^ 2 * b ^ e₀ ≡ k [ZMOD m]) (ha : (a ^ 2304) ^ i ≡ u [ZMOD m])
    (hb : (b ^ 2304) ^ j ≡ v [ZMOD m]) :
    a ^ (2 + 2304 * i) * b ^ (e₀ + 2304 * j) ≡ k * u * v [ZMOD m] := by
  calc
    _ = (a ^ 2 * b ^ e₀) * (a ^ 2304) ^ i * (b ^ 2304) ^ j := by
      simp only [pow_add, pow_mul]
      ac_rfl
    _ ≡ _ [ZMOD m] := (hk.mul ha).mul hb

private lemma rls_linear_mul (g t : ℤ) :
    (1 + 769 * g) * (1 + 769 * t) ≡ 1 + 769 * (g + t) [ZMOD 591361] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-(g * t), by ring⟩

private lemma rls_linear_pow (g : ℤ) (n : ℕ) :
    (1 + 769 * g) ^ n ≡ 1 + 769 * (g * (n : ℤ)) [ZMOD 591361] := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≡ (1 + 769 * (g * (n : ℤ))) * (1 + 769 * g) [ZMOD 591361] := by
        rw [pow_succ]
        exact ih.mul (Int.ModEq.refl _)
      _ ≡ 1 + 769 * (g * (n : ℤ) + g) [ZMOD 591361] := rls_linear_mul _ _
      _ = _ := by push_cast; ring

private lemma rls_linear {e₀ i j : ℕ} {k kinv κ : ℤ}
    (hk : (304936 : ℤ) ^ 2 * 156925 ^ e₀ ≡ k [ZMOD 591361])
    (hki : k * kinv ≡ 1 [ZMOD 591361]) (hκ : 572857 * kinv ≡ 1 + 769 * κ [ZMOD 591361])
    (h : (304936 : ℤ) ^ (2 + 2304 * i) * 156925 ^ (e₀ + 2304 * j) ≡ 572857 [ZMOD 591361]) :
    229 * (i : ℤ) + 20 * (j : ℤ) ≡ κ [ZMOD 769] := by
  have ha : (304936 : ℤ) ^ 2304 ≡ 1 + 769 * 229 [ZMOD 591361] := by decide +kernel
  have hb : (156925 : ℤ) ^ 2304 ≡ 1 + 769 * 20 [ZMOD 591361] := by decide +kernel
  have hs := rls_split hk ((ha.pow i).trans (rls_linear_pow 229 i))
    ((hb.pow j).trans (rls_linear_pow 20 j))
  have hm := (hs.symm.trans h).mul (Int.ModEq.refl kinv)
  have hp : (1 + 769 * (229 * (i : ℤ))) * (1 + 769 * (20 * (j : ℤ))) ≡
      1 + 769 * κ [ZMOD 591361] := by
    have hf := hki.mul (Int.ModEq.refl
      ((1 + 769 * (229 * (i : ℤ))) * (1 + 769 * (20 * (j : ℤ)))))
    rw [one_mul] at hf
    rw [show k * (1 + 769 * (229 * (i : ℤ))) * (1 + 769 * (20 * (j : ℤ))) * kinv =
      k * kinv * ((1 + 769 * (229 * (i : ℤ))) * (1 + 769 * (20 * (j : ℤ)))) by ac_rfl] at hm
    exact hf.symm.trans (hm.trans hκ)
  have hl := (rls_linear_mul (229 * (i : ℤ)) (20 * (j : ℤ))).symm.trans hp
  rw [Int.modEq_iff_dvd] at hl ⊢
  obtain ⟨t, ht⟩ := hl
  exact ⟨t, by linarith only [ht]⟩

private lemma rls_index_mod (n : ℕ) : (n : ℤ) ≡ ((n % 769 : ℕ) : ℤ) [ZMOD 769] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-((n / 769 : ℕ) : ℤ), ?_⟩
  have h : ((n % 769 : ℕ) : ℤ) + 769 * ((n / 769 : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast (Nat.mod_add_div n 769)
  linarith only [h]

private def rls_last_exp (κ : ℤ) (i : ℕ) : ℕ :=
  (423 * (κ + 175872 * (i : ℤ)) % 769).toNat

private lemma rls_last_exp_eq {κ : ℤ} {i j : ℕ}
    (h : 229 * (i : ℤ) + 20 * (j : ℤ) ≡ κ [ZMOD 769]) :
    j % 769 = rls_last_exp κ (i % 769) := by
  let r : ℤ := ((i % 769 : ℕ) : ℤ)
  have hi : (i : ℤ) ≡ r [ZMOD 769] := rls_index_mod i
  have ht := h.sub ((Int.ModEq.refl (229 : ℤ)).mul hi)
  rw [show 229 * (i : ℤ) + 20 * (j : ℤ) - 229 * (i : ℤ) = 20 * (j : ℤ) by ring,
    show κ - 229 * r = κ + (-229) * r by ring] at ht
  have hu := (Int.ModEq.refl κ).add
    ((show (-229 : ℤ) ≡ 175872 [ZMOD 769] by decide).mul (Int.ModEq.refl r))
  have hv := (Int.ModEq.refl (423 : ℤ)).mul (ht.trans hu)
  have hw : 423 * (20 * (j : ℤ)) ≡ (j : ℤ) [ZMOD 769] := by
    rw [← mul_assoc]
    simpa only [one_mul] using
      (show (423 : ℤ) * 20 ≡ 1 [ZMOD 769] by decide).mul (Int.ModEq.refl (j : ℤ))
  have hj := (rls_index_mod j).symm.trans (hw.symm.trans hv)
  have hjlt : ((j % 769 : ℕ) : ℤ) < 769 := by
    exact_mod_cast (Nat.mod_lt j (by decide : 0 < 769))
  change ((j % 769 : ℕ) : ℤ) % 769 = 423 * (κ + 175872 * r) % 769 at hj
  rw [Int.emod_eq_of_lt (by positivity) hjlt] at hj
  exact congrArg Int.toNat hj

private lemma rls_period {u : ℤ} (hu : u ^ 769 ≡ 1 [ZMOD 18457]) (n : ℕ) :
    u ^ n ≡ u ^ (n % 769) [ZMOD 18457] := by
  calc
    u ^ n = u ^ (n % 769) * (u ^ 769) ^ (n / 769) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ u ^ (n % 769) [ZMOD 18457] := by
      simpa only [one_pow, mul_one] using
        (Int.ModEq.refl (u ^ (n % 769))).mul (hu.pow (n / 769))

private def rls_lastOK (κ k₀ k₁ : ℤ) : Bool :=
  (List.range 769).all fun i =>
    (k₀ * 2738 ^ i * 8365 ^ (rls_last_exp κ i)) % 18457 !=
      (k₁ * 8693 ^ i * 11483 ^ (rls_last_exp κ i) + 14988) % 18457

private lemma rls_finish {e₀ i j : ℕ} {k kinv κ k₀ k₁ : ℤ}
    (hk : (304936 : ℤ) ^ 2 * 156925 ^ e₀ ≡ k [ZMOD 591361])
    (hki : k * kinv ≡ 1 [ZMOD 591361]) (hκ : 572857 * kinv ≡ 1 + 769 * κ [ZMOD 591361])
    (hk₀ : (1738 : ℤ) ^ 2 * 10921 ^ e₀ ≡ k₀ [ZMOD 18457])
    (hk₁ : (16726 : ℤ) ^ 2 * 7585 ^ e₀ ≡ k₁ [ZMOD 18457])
    (hOK : rls_lastOK κ k₀ k₁ = true)
    (hs : (304936 : ℤ) ^ (2 + 2304 * i) * 156925 ^ (e₀ + 2304 * j) ≡ 572857 [ZMOD 591361])
    (hp : (1738 : ℤ) ^ (2 + 2304 * i) * 10921 ^ (e₀ + 2304 * j) ≡
      16726 ^ (2 + 2304 * i) * 7585 ^ (e₀ + 2304 * j) + 14988 [ZMOD 18457]) :
    False := by
  have hj := rls_last_exp_eq (rls_linear hk hki hκ hs)
  have ha : (1738 : ℤ) ^ 2304 ≡ 2738 [ZMOD 18457] := by decide +kernel
  have hb : (10921 : ℤ) ^ 2304 ≡ 8365 [ZMOD 18457] := by decide +kernel
  have hc : (16726 : ℤ) ^ 2304 ≡ 8693 [ZMOD 18457] := by decide +kernel
  have hd : (7585 : ℤ) ^ 2304 ≡ 11483 [ZMOD 18457] := by decide +kernel
  have h0 := rls_split hk₀ ((ha.pow i).trans (rls_period (u := 2738) (by decide +kernel) i))
    ((hb.pow j).trans (rls_period (u := 8365) (by decide +kernel) j))
  have h1 := rls_split hk₁ ((hc.pow i).trans (rls_period (u := 8693) (by decide +kernel) i))
    ((hd.pow j).trans (rls_period (u := 11483) (by decide +kernel) j))
  have hf := h0.symm.trans (hp.trans (h1.add (Int.ModEq.refl 14988)))
  rw [hj] at hf
  change (k₀ * 2738 ^ (i % 769) * 8365 ^ (rls_last_exp κ (i % 769))) % 18457 =
    (k₁ * 8693 ^ (i % 769) * 11483 ^ (rls_last_exp κ (i % 769)) + 14988) % 18457 at hf
  unfold rls_lastOK at hOK
  have hcheck := List.all_eq_true.mp hOK (i % 769)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa [hf] using hcheck

/-- The element `x - ω` is not `(4 + ω) ^ c * (17 - 15 ω) ^ e` when `c` is 2 modulo 2304,
`e` is 1 modulo 1152 and `e` is at least 2.
No published source was checked; novelty not verified. -/
theorem row_ne_pow_mul_pow_sevensixtynine (x : ℤ) (c e : ℕ) (hc : c % 2304 = 2)
    (he : e % 1152 = 1) (he2 : 2 ≤ e) :
    (⟨x, -1⟩ : Eis) ≠ ⟨4, 1⟩ ^ c * ⟨17, -15⟩ ^ e := by
  intro h
  have hs := rls_square he2 h
  have hp := rls_prime_mod h
  have hc' : c = 2 + 2304 * (c / 2304) := by omega
  have hm : e % 2304 % 1152 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 1152 ∣ 2304), he]
  have hr : e % 2304 = 1 ∨ e % 2304 = 1153 := by omega
  rcases hr with he₀ | he₀
  · have he' : e = 1 + 2304 * (e / 2304) := by omega
    rw [hc', he'] at hs hp
    exact rls_finish (e₀ := 1) (k := 286789) (kinv := 502173) (κ := 569)
      (k₀ := 17083) (k₁ := 2095)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hs hp
  · have he' : e = 1153 + 2304 * (e / 2304) := by omega
    rw [hc', he'] at hs hp
    exact rls_finish (e₀ := 1153) (k := 509030) (kinv := 379133) (κ := 559)
      (k₀ := 15855) (k₁ := 1716)
      (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hs hp

/-- The mirror form: `x - ω` is not `-((3 - ω) ^ c * (32 + 15 ω) ^ e)` when `c` is 2 modulo
2304, `e` is 1 modulo 1152 and `e` is at least 2.
No published source was checked; novelty not verified. -/
theorem row_ne_neg_pow_mul_pow_sevensixtynine (x : ℤ) (c e : ℕ) (hc : c % 2304 = 2)
    (he : e % 1152 = 1) (he2 : 2 ≤ e) :
    (⟨x, -1⟩ : Eis) ≠ -(⟨3, -1⟩ ^ c * ⟨32, 15⟩ ^ e) := by
  intro h
  have ha : star (⟨3, -1⟩ : Eis) = ⟨4, 1⟩ := rfl
  have hb : star (⟨32, 15⟩ : Eis) = ⟨17, -15⟩ := rfl
  have hx : -star (⟨x, -1⟩ : Eis) = ⟨-x - 1, -1⟩ := by
    ext
    · change -(x + 1) = -x - 1
      ring
    · rfl
  have hs := congrArg (fun w : Eis => -star w) h
  change -star (⟨x, -1⟩ : Eis) = -star (-(⟨3, -1⟩ ^ c * ⟨32, 15⟩ ^ e)) at hs
  rw [hx, star_neg, neg_neg, star_mul, star_pow, star_pow, ha, hb, mul_comm] at hs
  exact row_ne_pow_mul_pow_sevensixtynine (-x - 1) c e hc he he2 hs

end OddPerfect

#print axioms OddPerfect.row_ne_pow_mul_pow_sevensixtynine
#print axioms OddPerfect.row_ne_neg_pow_mul_pow_sevensixtynine
