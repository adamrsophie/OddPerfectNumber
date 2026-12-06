import OddPerfect.EisensteinRows
import OddPerfect.SpecialSquareRowMore

/-!
# Rows divisible by 193: a prime factor outside 3, 97, 193

For every natural number `x` with 193 dividing `x^2 + x + 1`, the number `x^2 + x + 1` has a
prime factor other than 3, 97 and 193. Equivalently `x^2 + x + 1 = 3^a 97^b 193^c` has no
solution with `c ≥ 1`. No valuation is bounded: the statement holds for every power of 193.

Proof. In the Eisenstein integers `x − ω = θ s^b t^c`, where `θ` has norm 1 or 3, `s` is
`11 + 3ω` or its conjugate and `t` is `16 + 7ω` or its conjugate. A ring map to the integers
modulo a prime `l` sends `ω` to a root of `X^2 + X + 1`. The coefficient of `ω` on the left is
`−1`; this is tested modulo 7 and modulo 13. Modulo 193 the factor `t` vanishes at one root, so
`x` is that root, and the value at the other root is the difference of the roots; the same
holds modulo 97 when `b ≥ 1`. After raising to the powers 16 and 8 all four tests depend only
on `b` and `c` modulo 12, and the kernel checks that no class passes all of them.

For an odd perfect `N`: a prime `p` with `p^2` exactly dividing `N` and 193 dividing
`p^2 + p + 1` sends a prime other than 3, 97, 193 into `N`. With the row of
`SpecialSquareRowMore`: if `N = 193^a m^2` and `m ≤ 193^a`, such a row with `193^1025` exists.
The prime found may already divide `N` for another reason, so no count of prime factors
follows. Statements about a hypothetical odd perfect number; nothing is excluded. No
published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

open QuadraticAlgebra Eis

private def ers_s : Bool → Eis
  | false => ⟨11, 3⟩
  | true => star ⟨11, 3⟩

private def ers_t : Bool → Eis
  | false => ⟨16, 7⟩
  | true => star ⟨16, 7⟩

private lemma ers_nrm_pow (w : Eis) (n : ℕ) : nrm (w ^ n) = nrm w ^ n := by
  induction n with
  | zero => simp only [pow_zero, nrm_one]
  | succ n ih => simp only [pow_succ, nrm_mul, ih]

private lemma ers_associate {v w : Eis} {q : ℤ} (hq : q ≠ 0) (hv : nrm v = q)
    (hw : nrm w = q) (hp : Prime v) :
    ∃ u : Eis, nrm u = 1 ∧ (w = u * v ∨ w = u * star v) := by
  have hd : v ∣ w * star w := ⟨star v, by rw [mul_star_eq, hw, mul_star_eq, hv]⟩
  have finish (v' : Eis) (hv' : nrm v' = q) (hd' : v' ∣ w) :
      ∃ u : Eis, nrm u = 1 ∧ w = u * v' := by
    obtain ⟨u, hu⟩ := hd'
    have hh : q * nrm u = q * 1 := by
      calc
        q * nrm u = nrm w := by rw [hu, nrm_mul, hv']
        _ = q * 1 := by rw [hw, mul_one]
    exact ⟨u, mul_left_cancel₀ hq hh, hu.trans (mul_comm _ _)⟩
  rcases hp.dvd_or_dvd hd with h | ⟨d, h⟩
  · obtain ⟨u, hu, e⟩ := finish v hv h
    exact ⟨u, hu, Or.inl e⟩
  · have hd' : star v ∣ w := ⟨star d, by
      calc
        w = star (star w) := (star_star w).symm
        _ = star v * star d := by rw [h, star_mul, mul_comm]⟩
    obtain ⟨u, hu, e⟩ := finish (star v) (by rw [nrm_star, hv]) hd'
    exact ⟨u, hu, Or.inr e⟩

private lemma ers_row_shape {x : ℤ} {a b c : ℕ} (hc : 1 ≤ c)
    (h : nrm ⟨x, -1⟩ = 3 ^ a * 97 ^ b * 193 ^ c) :
    ∃ (θ : Eis) (s t : Bool),
      nrm θ = (3 : ℤ) ^ a ∧ (⟨x, -1⟩ : Eis) = θ * ers_s s ^ b * ers_t t ^ c := by
  have hp193 : Nat.Prime 193 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hnT : nrm (ers_t false) = 193 := by decide
  have hnS : nrm (ers_s false) = 97 := by decide
  have hT : Prime (ers_t false) := prime_of_nrm_prime (by rw [hnT]; exact hp193)
  have hS : Prime (ers_s false) := prime_of_nrm_prime (by rw [hnS]; exact hp97)
  obtain ⟨ρ, θ1, hρ, hθ1, he⟩ :=
    exists_root_pow_mul_of_row hp193 (by decide) x c hc (3 ^ a * 97 ^ b) h
  have hρ' : nrm ρ = 193 := hρ
  have hsplit : ∃ (τ θ3 : Eis), nrm τ = 97 ∧ nrm θ3 = (3 : ℤ) ^ a ∧
      (⟨x, -1⟩ : Eis) = θ3 * τ ^ b * ρ ^ c := by
    by_cases hb : b = 0
    · refine ⟨ers_s false, θ1, hnS, ?_, ?_⟩
      · simpa only [hb, pow_zero, mul_one] using hθ1
      · simpa only [hb, pow_zero, mul_one, mul_comm θ1 (ρ ^ c)] using he
    · have hn : nrm ⟨x, -1⟩ = 3 ^ a * 193 ^ c * (97 : ℤ) ^ b := by rw [h]; ring
      obtain ⟨τ, θ2, hτ, _, he'⟩ :=
        exists_root_pow_mul_of_row hp97 (by decide) x b (by omega) (3 ^ a * 193 ^ c) hn
      have hτ' : nrm τ = 97 := hτ
      have hP : Prime τ := prime_of_nrm_prime (by rw [hτ']; exact hp97)
      have hnd : ¬ τ ∣ ρ ^ c := by
        intro hd
        obtain ⟨v, hv⟩ := hP.dvd_of_dvd_pow hd
        have hh : (97 : ℤ) ∣ 193 := ⟨nrm v, by rw [← hρ', hv, nrm_mul, hτ']⟩
        exact (by decide : ¬ (97 : ℤ) ∣ 193) hh
      have hd : τ ^ b ∣ ρ ^ c * θ1 := ⟨θ2, he.symm.trans he'⟩
      have hd' : τ ^ b ∣ θ1 := by
        solve_by_elim [Prime.pow_dvd_of_dvd_mul_left]
      obtain ⟨θ3, he3⟩ := hd'
      refine ⟨τ, θ3, hτ', ?_, by rw [he, he3]; ring⟩
      have hh : (97 : ℤ) ^ b * nrm θ3 = 97 ^ b * 3 ^ a := by
        calc
          (97 : ℤ) ^ b * nrm θ3 = nrm θ1 := by rw [he3, nrm_mul, ers_nrm_pow, hτ']
          _ = 97 ^ b * 3 ^ a := hθ1.trans (mul_comm _ _)
      exact mul_left_cancel₀ (pow_ne_zero b (by decide : (97 : ℤ) ≠ 0)) hh
  obtain ⟨τ, v, hnτ, hv, e⟩ := hsplit
  obtain ⟨u, hu, hut⟩ := ers_associate (by decide) hnT hρ' hT
  obtain ⟨w, hw, hws⟩ := ers_associate (by decide) hnS hnτ hS
  have hs : ∃ s : Bool, τ = w * ers_s s := by
    rcases hws with hs | hs
    · exact ⟨false, hs⟩
    · exact ⟨true, hs⟩
  have ht : ∃ t : Bool, ρ = u * ers_t t := by
    rcases hut with ht | ht
    · exact ⟨false, ht⟩
    · exact ⟨true, ht⟩
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := ht
  refine ⟨v * w ^ b * u ^ c, s, t, ?_, ?_⟩
  · simp only [nrm_mul, ers_nrm_pow, hv, hw, hu, one_pow, mul_one]
  · rw [e, hs, ht, mul_pow, mul_pow]
    ac_rfl

private def ers_eval (z : ℤ) (w : Eis) : ℤ := w.re + w.im * z

private lemma ers_eval_mul {l z : ℤ} (hz : l ∣ z ^ 2 + z + 1) (v w : Eis) :
    ers_eval z (v * w) ≡ ers_eval z v * ers_eval z w [ZMOD l] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨d, hd⟩ := hz
  have he : ers_eval z v * ers_eval z w - ers_eval z (v * w) =
      v.im * w.im * (z ^ 2 + z + 1) := by
    simp only [ers_eval, re_mul, im_mul]
    ring
  exact ⟨v.im * w.im * d, by rw [he, hd]; ring⟩

private lemma ers_eval_pow {l z : ℤ} (hz : l ∣ z ^ 2 + z + 1) (w : Eis) (n : ℕ) :
    ers_eval z (w ^ n) ≡ ers_eval z w ^ n [ZMOD l] := by
  induction n with
  | zero =>
    simp only [pow_zero]
    have e : ers_eval z (1 : Eis) = 1 := by simp [ers_eval]
    rw [e]
  | succ n ih =>
    simp only [pow_succ]
    exact (ers_eval_mul hz _ _).trans (ih.mul (Int.ModEq.refl _))

private def ers_raw (z : ℤ) (θ s t : Eis) (b c : ℕ) : ℤ :=
  ers_eval z θ * ers_eval z s ^ b * ers_eval z t ^ c

private lemma ers_row_mod {l z x : ℤ} {θ s t : Eis} {b c : ℕ}
    (he : (⟨x, -1⟩ : Eis) = θ * s ^ b * t ^ c) (hz : l ∣ z ^ 2 + z + 1) :
    ers_raw z θ s t b c ≡ x - z [ZMOD l] := by
  have hs := (ers_eval_mul hz θ (s ^ b)).trans
    ((Int.ModEq.refl (ers_eval z θ)).mul (ers_eval_pow hz s b))
  have ht := (ers_eval_mul hz (θ * s ^ b) (t ^ c)).trans
    (hs.mul (ers_eval_pow hz t c))
  have hx : ers_eval z (θ * s ^ b * t ^ c) = x - z := by
    rw [← he]
    change x + (-1) * z = x - z
    ring
  rw [hx] at ht
  exact ht.symm

private lemma ers_period {l u : ℤ} (hu : u ^ 12 ≡ 1 [ZMOD l]) (n : ℕ) :
    u ^ n ≡ u ^ (n % 12) [ZMOD l] := by
  calc
    u ^ n = u ^ (n % 12) * (u ^ 12) ^ (n / 12) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ u ^ (n % 12) [ZMOD l] := by
      simpa only [one_pow, mul_one] using
        (Int.ModEq.refl (u ^ (n % 12))).mul (hu.pow (n / 12))

private lemma ers_mod (l u : ℤ) : u % l ≡ u [ZMOD l] := by
  change (u % l) % l = u % l
  simp

private def ers_small (l z : ℤ) (k : ℕ) (θ s t : Eis) (b c : ℕ) : ℤ :=
  (ers_eval z θ ^ k % l) * ((ers_eval z s ^ k % l) ^ b % l) *
    ((ers_eval z t ^ k % l) ^ c % l)

private lemma ers_small_mod (l z : ℤ) (k : ℕ) (θ s t : Eis) (b c : ℕ)
    (hs : (ers_eval z s ^ k) ^ 12 ≡ 1 [ZMOD l])
    (ht : (ers_eval z t ^ k) ^ 12 ≡ 1 [ZMOD l]) :
    ers_small l z k θ s t (b % 12) (c % 12) ≡ ers_raw z θ s t b c ^ k [ZMOD l] := by
  have hb := (ers_mod l ((ers_eval z s ^ k % l) ^ (b % 12))).trans
    (((ers_mod l (ers_eval z s ^ k)).pow (b % 12)).trans (ers_period hs b).symm)
  have hc := (ers_mod l ((ers_eval z t ^ k % l) ^ (c % 12))).trans
    (((ers_mod l (ers_eval z t ^ k)).pow (c % 12)).trans (ers_period ht c).symm)
  calc
    ers_small l z k θ s t (b % 12) (c % 12) ≡
        ers_eval z θ ^ k * (ers_eval z s ^ k) ^ b * (ers_eval z t ^ k) ^ c [ZMOD l] :=
      ((ers_mod l (ers_eval z θ ^ k)).mul hb).mul hc
    _ = ers_raw z θ s t b c ^ k := by
      simp only [ers_raw, mul_pow, ← pow_mul]
      rw [Nat.mul_comm b k, Nat.mul_comm c k]

private lemma ers_small_test {l z0 z1 x : ℤ} {θ s t : Eis} {b c : ℕ}
    (he : (⟨x, -1⟩ : Eis) = θ * s ^ b * t ^ c)
    (hz0 : l ∣ z0 ^ 2 + z0 + 1) (hz1 : l ∣ z1 ^ 2 + z1 + 1)
    (hs0 : (ers_eval z0 s ^ 1) ^ 12 ≡ 1 [ZMOD l])
    (ht0 : (ers_eval z0 t ^ 1) ^ 12 ≡ 1 [ZMOD l])
    (hs1 : (ers_eval z1 s ^ 1) ^ 12 ≡ 1 [ZMOD l])
    (ht1 : (ers_eval z1 t ^ 1) ^ 12 ≡ 1 [ZMOD l]) :
    ers_small l z0 1 θ s t (b % 12) (c % 12) -
      ers_small l z1 1 θ s t (b % 12) (c % 12) ≡ z1 - z0 [ZMOD l] := by
  have h0 := (ers_small_mod l z0 1 θ s t b c hs0 ht0).trans
    (by simpa only [pow_one] using ers_row_mod he hz0)
  have h1 := (ers_small_mod l z1 1 θ s t b c hs1 ht1).trans
    (by simpa only [pow_one] using ers_row_mod he hz1)
  have hh := h0.sub h1
  rwa [show (x - z0) - (x - z1) = z1 - z0 by ring] at hh

private lemma ers_zero_s {l z : ℤ} {θ s t : Eis} {b c : ℕ}
    (hs : ers_eval z s ≡ 0 [ZMOD l]) (hb : b ≠ 0) :
    ers_raw z θ s t b c ≡ 0 [ZMOD l] := by
  have h := hs.pow b
  rw [zero_pow hb] at h
  simpa only [ers_raw, mul_zero, zero_mul] using
    ((Int.ModEq.refl (ers_eval z θ)).mul h).mul (Int.ModEq.refl (ers_eval z t ^ c))

private lemma ers_zero_t {l z : ℤ} {θ s t : Eis} {b c : ℕ}
    (ht : ers_eval z t ≡ 0 [ZMOD l]) (hc : c ≠ 0) :
    ers_raw z θ s t b c ≡ 0 [ZMOD l] := by
  have h := ht.pow c
  rw [zero_pow hc] at h
  simpa only [ers_raw, mul_zero] using
    (Int.ModEq.refl (ers_eval z θ * ers_eval z s ^ b)).mul h

private lemma ers_big_test {l z0 z1 x : ℤ} {θ s t : Eis} {b c k : ℕ}
    (he : (⟨x, -1⟩ : Eis) = θ * s ^ b * t ^ c)
    (hz0 : l ∣ z0 ^ 2 + z0 + 1) (hz1 : l ∣ z1 ^ 2 + z1 + 1)
    (hzero : ers_raw z0 θ s t b c ≡ 0 [ZMOD l])
    (hs : (ers_eval z1 s ^ k) ^ 12 ≡ 1 [ZMOD l])
    (ht : (ers_eval z1 t ^ k) ^ 12 ≡ 1 [ZMOD l]) :
    ers_small l z1 k θ s t (b % 12) (c % 12) ≡ (z0 - z1) ^ k [ZMOD l] := by
  have hx := (ers_row_mod he hz0).symm.trans hzero
  have hd := hx.add (Int.ModEq.refl (z0 - z1))
  rw [show x - z0 + (z0 - z1) = x - z1 by ring, zero_add] at hd
  exact (ers_small_mod l z1 k θ s t b c hs ht).trans
    (((ers_row_mod he hz1).trans hd).pow k)

private def ers_root97 : Bool → ℤ
  | false => 35
  | true => 61

private def ers_root193 : Bool → ℤ
  | false => 84
  | true => 108

private def ers_theta (i : Fin 12) : Eis :=
  match i.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨-1, 0⟩
  | 2 => ⟨0, 1⟩
  | 3 => ⟨0, -1⟩
  | 4 => ⟨-1, -1⟩
  | 5 => ⟨1, 1⟩
  | 6 => ⟨1, 2⟩
  | 7 => ⟨-1, -2⟩
  | 8 => ⟨-2, -1⟩
  | 9 => ⟨2, 1⟩
  | 10 => ⟨1, -1⟩
  | _ => ⟨-1, 1⟩

private lemma ers_theta_complete {θ : Eis} (h : nrm θ = 1 ∨ nrm θ = 3) :
    ∃ i : Fin 12, θ = ers_theta i := by
  rcases h with h | h
  · rcases eq_of_nrm_eq_one h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  · rcases eq_of_nrm_eq_three h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩

private def ers_accept (θ : Eis) (s t : Bool) (b c : ℕ) : Prop :=
  let v := fun l z k => ers_small l z k θ (ers_s s) (ers_t t) b c
  (v 7 2 1 - v 7 4 1 ≡ 2 [ZMOD 7]) ∧
    (v 13 3 1 - v 13 9 1 ≡ 6 [ZMOD 13]) ∧
    (v 193 (ers_root193 t) 16 ≡ (192 - ers_root193 t - ers_root193 t) ^ 16 [ZMOD 193]) ∧
    (b = 0 ∨ (v 97 (ers_root97 s) 8 ≡ (96 - ers_root97 s - ers_root97 s) ^ 8 [ZMOD 97]))

private lemma ers_finite (s t : Bool) :
    ∀ i b c : Fin 12, ¬ ers_accept (ers_theta i) s t b c := by
  cases s <;> cases t <;> unfold ers_accept <;> decide +kernel

private lemma ers_row_accept {x : ℤ} {θ : Eis} {s t : Bool} {b c : ℕ}
    (he : (⟨x, -1⟩ : Eis) = θ * ers_s s ^ b * ers_t t ^ c) (hc : c ≠ 0) :
    ers_accept θ s t (b % 12) (c % 12) := by
  unfold ers_accept
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ers_small_test (l := 7) (z0 := 2) (z1 := 4) he (by decide) (by decide)
      (by cases s <;> decide) (by cases t <;> decide)
      (by cases s <;> decide) (by cases t <;> decide)
  · exact ers_small_test (l := 13) (z0 := 3) (z1 := 9) he (by decide) (by decide)
      (by cases s <;> decide) (by cases t <;> decide)
      (by cases s <;> decide) (by cases t <;> decide)
  · apply ers_big_test (l := 193) (z0 := 192 - ers_root193 t) (z1 := ers_root193 t) he
    · cases t <;> decide
    · cases t <;> decide
    · exact ers_zero_t (by cases t <;> decide) hc
    · cases s <;> cases t <;> decide
    · cases t <;> decide
  · by_cases hb : b % 12 = 0
    · exact Or.inl hb
    · right
      apply ers_big_test (l := 97) (z0 := 96 - ers_root97 s) (z1 := ers_root97 s) he
      · cases s <;> decide
      · cases s <;> decide
      · exact ers_zero_s (by cases s <;> decide) (by omega)
      · cases s <;> decide
      · cases s <;> cases t <;> decide

private lemma ers_nine_not_dvd (x : ℕ) : ¬ 9 ∣ x ^ 2 + x + 1 := by
  intro h
  have hx : x ≡ x % 9 [MOD 9] := by
    change x % 9 = (x % 9) % 9
    simp
  have hh := ((hx.pow 2).add hx).add (Nat.ModEq.refl 1)
  have hn : ∀ y : Fin 9, ((y : ℕ) ^ 2 + y + 1) % 9 ≠ 0 := by decide
  have he : ((x % 9) ^ 2 + x % 9 + 1) % 9 = (x ^ 2 + x + 1) % 9 := hh.symm
  exact hn ⟨x % 9, Nat.mod_lt _ (by decide)⟩ (he.trans (Nat.dvd_iff_mod_eq_zero.mp h))

/-- A row sum cannot be a product of powers of 3, 97 and 193 with positive exponent at 193.
No published source was checked; novelty not verified. -/
theorem sq_add_add_one_ne_three_pow_mul_pow_mul_pow (x a b c : ℕ) (hc : 1 ≤ c) :
    x ^ 2 + x + 1 ≠ 3 ^ a * 97 ^ b * 193 ^ c := by
  intro h
  have ha : a ≤ 1 := by
    by_contra hle
    have hd : (9 : ℕ) ∣ 3 ^ a := by
      have e : a = 2 + (a - 2) := by omega
      refine ⟨3 ^ (a - 2), ?_⟩
      calc
        (3 : ℕ) ^ a = 3 ^ (2 + (a - 2)) := congrArg ((3 : ℕ) ^ ·) e
        _ = 9 * 3 ^ (a - 2) := pow_add 3 2 (a - 2)
    apply ers_nine_not_dvd x
    rw [h]
    exact (hd.mul_right (97 ^ b)).mul_right (193 ^ c)
  have hcast : (x : ℤ) ^ 2 + x + 1 = (3 : ℤ) ^ a * 97 ^ b * 193 ^ c := by
    exact_mod_cast h
  have hn : nrm ⟨(x : ℤ), -1⟩ = (3 : ℤ) ^ a * 97 ^ b * 193 ^ c := by
    rw [nrm_mk, ← hcast]
    ring
  obtain ⟨θ, s, t, hθ, he⟩ := ers_row_shape hc hn
  have hθ' : nrm θ = 1 ∨ nrm θ = 3 := by
    rcases (by omega : a = 0 ∨ a = 1) with h0 | h1
    · exact Or.inl (by simpa only [h0, pow_zero] using hθ)
    · exact Or.inr (by simpa only [h1, pow_one] using hθ)
  obtain ⟨i, rfl⟩ := ers_theta_complete hθ'
  exact ers_finite s t i ⟨b % 12, Nat.mod_lt _ (by decide)⟩
    ⟨c % 12, Nat.mod_lt _ (by decide)⟩ (ers_row_accept he (by omega))

private lemma ers_strip {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    ∃ e m : ℕ, n = q ^ e * m ∧ ¬ q ∣ m := by
  let e := n.factorization q
  obtain ⟨m, hm⟩ := (hq.pow_dvd_iff_le_factorization hn).mpr (le_refl e)
  refine ⟨e, m, hm, ?_⟩
  rintro ⟨k, hk⟩
  have hd : q ^ (e + 1) ∣ n := ⟨k, by rw [hm, hk, pow_succ, mul_assoc]⟩
  have hh := (hq.pow_dvd_iff_le_factorization hn).mp hd
  change e + 1 ≤ e at hh
  omega

/-- A row sum divisible by 193 has a prime divisor other than 3, 97 and 193.
No published source was checked; novelty not verified. -/
theorem exists_prime_dvd_sq_add_add_one_of_oneninetythree_dvd {x : ℕ}
    (h : 193 ∣ x ^ 2 + x + 1) :
    ∃ r, r.Prime ∧ r ∣ x ^ 2 + x + 1 ∧ r ≠ 3 ∧ r ≠ 97 ∧ r ≠ 193 := by
  let n := x ^ 2 + x + 1
  change 193 ∣ n at h
  have hn : n ≠ 0 := by dsimp [n]; omega
  obtain ⟨c, n1, hn1, h193⟩ := ers_strip (by norm_num : Nat.Prime 193) hn
  have hc : 1 ≤ c := by
    by_contra hc
    have e : c = 0 := by omega
    exact h193 (by simpa only [hn1, e, pow_zero, one_mul] using h)
  have hn1' : n1 ≠ 0 := by intro e; exact hn (by rw [hn1, e, mul_zero])
  obtain ⟨b, n2, hn2, h97⟩ := ers_strip (by norm_num : Nat.Prime 97) hn1'
  have hn2' : n2 ≠ 0 := by intro e; exact hn1' (by rw [hn2, e, mul_zero])
  obtain ⟨a, n3, hn3, h3⟩ := ers_strip Nat.prime_three hn2'
  have hne : n3 ≠ 1 := by
    intro h1
    apply sq_add_add_one_ne_three_pow_mul_pow_mul_pow x a b c hc
    change n = _
    rw [hn1, hn2, hn3, h1, mul_one]
    ac_rfl
  have h21 : n2 ∣ n1 := ⟨97 ^ b, by rw [hn2, mul_comm]⟩
  have h32 : n3 ∣ n2 := ⟨3 ^ a, by rw [hn3, mul_comm]⟩
  have h1n : n1 ∣ n := ⟨193 ^ c, by rw [hn1, mul_comm]⟩
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hne
  refine ⟨r, hr, hd.trans (h32.trans (h21.trans h1n)), ?_, ?_, ?_⟩
  · rintro rfl
    exact h3 hd
  · rintro rfl
    exact h97 (hd.trans h32)
  · rintro rfl
    exact h193 (hd.trans (h32.trans h21))

private lemma ers_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  calc
    (∑ i ∈ Finset.range (2 + 1), p ^ i) = 1 + p + p ^ 2 := by
      norm_num [Finset.sum_range_succ]
    _ = p ^ 2 + p + 1 := by ac_rfl

private lemma ers_two_not_dvd_square_row (p : ℕ) : ¬ 2 ∣ p ^ 2 + p + 1 := by
  have he : 2 ∣ p ^ 2 + p := by
    rw [show p ^ 2 + p = p * (p + 1) by ring]
    rcases Nat.even_or_odd p with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact dvd_mul_of_dvd_left (show 2 ∣ p from ⟨j, by omega⟩) _
    · exact dvd_mul_of_dvd_right (show 2 ∣ p + 1 from ⟨j + 1, by omega⟩) _
  intro hd
  exact (by decide : ¬ (2 : ℕ) ∣ 1) ((Nat.dvd_add_right he).mp hd)

/-- If an exact square row sum is divisible by 193, the sum and the odd perfect number
have a common prime divisor other than 3, 97 and 193.
No published source was checked; novelty not verified. -/
theorem exists_prime_dvd_of_square_row_oneninetythree {N p : ℕ} (h : OddPerfect N)
    (hp : p.Prime) (he : N.factorization p = 2) (hd : 193 ∣ p ^ 2 + p + 1) :
    ∃ r, r.Prime ∧ r ∣ N ∧ r ∣ p ^ 2 + p + 1 ∧ r ≠ 3 ∧ r ≠ 97 ∧ r ≠ 193 := by
  obtain ⟨r, hr, hrd, hr3, hr97, hr193⟩ :=
    exists_prime_dvd_sq_add_add_one_of_oneninetythree_dvd hd
  have hpN : p ∣ N :=
    (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans
      ((hp.pow_dvd_iff_le_factorization h.ne_zero).mpr (by rw [he]))
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpN, h.ne_zero⟩
  have hprod : σ 1 N = ∏ q ∈ N.primeFactors, σ 1 (q ^ N.factorization q) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ h.ne_zero,
      Nat.prod_factorization_eq_prod_primeFactors]
  have hrow : σ 1 (p ^ N.factorization p) ∣ σ 1 N := by
    rw [hprod]
    exact Finset.dvd_prod_of_mem (fun q => σ 1 (q ^ N.factorization q)) hmem
  rw [he, ers_sigma_sq hp, h.sigma_eq] at hrow
  have hrN : r ∣ N := by
    rcases (Nat.Prime.dvd_mul hr).mp (hrd.trans hrow) with h2 | hn
    · have e := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2
      rw [e] at hrd
      exact False.elim (ers_two_not_dvd_square_row p hrd)
    · exact hn
  exact ⟨r, hr, hrN, hrd, hr3, hr97, hr193⟩

/-- If the square root of the ordinary part is at most the special power of 193, an exact
square row sum is divisible by the power 1025 of 193 and shares a prime factor other than
3, 97 and 193 with the odd perfect number.
No published source was checked; novelty not verified. -/
theorem exists_row_and_prime_oneninetythree_of_le_special_pow {N a m : ℕ}
    (h : OddPerfect N) (hN : N = 193 ^ a * m ^ 2) (hm : ¬ 193 ∣ m) (hle : m ≤ 193 ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 193 ^ 1025 ∣ p ^ 2 + p + 1 ∧
      ∃ r, r.Prime ∧ r ∣ N ∧ r ∣ p ^ 2 + p + 1 ∧ r ≠ 3 ∧ r ≠ 97 ∧ r ≠ 193 :=
  by
    obtain ⟨p, hp, he, hd⟩ :=
      exists_row_oneninetythree_pow_1025_dvd_of_le_special_pow h hN hm hle
    have hd' : 193 ∣ p ^ 2 + p + 1 :=
      (dvd_pow_self 193 (by decide : (1025 : ℕ) ≠ 0)).trans hd
    exact ⟨p, hp, he, hd, exists_prime_dvd_of_square_row_oneninetythree h
      (Nat.prime_of_mem_primeFactors hp) he hd'⟩

end OddPerfect

#print axioms OddPerfect.sq_add_add_one_ne_three_pow_mul_pow_mul_pow
#print axioms OddPerfect.exists_prime_dvd_sq_add_add_one_of_oneninetythree_dvd
#print axioms OddPerfect.exists_prime_dvd_of_square_row_oneninetythree
#print axioms OddPerfect.exists_row_and_prime_oneninetythree_of_le_special_pow
