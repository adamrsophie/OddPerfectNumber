import OddPerfect.ComponentBound
import OddPerfect.VietaPairs
import OddPerfect.Euler

/-!
# A normalized two component inequality for odd perfect numbers

Let `p`, `q` be two distinct prime factors of an odd perfect number `N`, let
`X = p ^ e` and `Q = q ^ a` be their full components, and let `A = N / (Q * X)`. With
`g = gcd(2 * A, σ(A))`, `U = 2 * A / g` and `V = σ(A) / g`:

* `Q * X < 54 * U ^ 4`,
* `N < 54 * A * U ^ 4` and `N < 864 * A ^ 5`,
* if `e = a = 2`: `N ≤ A * V ^ 2` and `N < 4 * A ^ 3`.

The proof clears denominators in `V * σ(X) * σ(Q) = U * X * Q`, orients the pair by the
integer `D = V * p * q - U * (p - 1) * (q - 1)`, and splits on the exponent of the second
component. These inequalities hold for every odd perfect number; they do not bound `N` and
decide nothing about existence. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-! ## Helpers copied from the landed component bound -/

/-- The geometric identity `(p - 1) * σ(p ^ e) + 1 = p ^ (e + 1)`. -/
private lemma cn_pred_mul_sigma_add_one {p e : ℕ} (hp : p.Prime) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  have h1 := hp.one_lt
  rw [sigma_one_apply_prime_pow hp, mul_comm]
  have := geom_sum_mul_add (p - 1) (e + 1)
  rwa [Nat.sub_add_cancel h1.le] at this

/-- A proper divisor of an odd perfect number is deficient. -/
private lemma cn_sigma_lt_two_mul {N d : ℕ} (h : OddPerfect N) (hd : d ∣ N) (hne : d ≠ N) :
    σ 1 d < 2 * d := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd h.pos
  have h1 := abundancy_lt_of_dvd_of_ne h.ne_zero hd hne
  rw [(perfect_iff_abundancy_eq_two h.pos).mp h.perfect, abundancy,
    div_lt_iff₀ (by exact_mod_cast hd0)] at h1
  exact_mod_cast h1

/-- The decomposition `N = q ^ a * (p ^ e * A)`, coprimality of `A` with `p` and `q`, and
the divisor sum equation. -/
private lemma cn_setup {N p q : ℕ} (h : OddPerfect N) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ∃ A, N / (q ^ N.factorization q * p ^ N.factorization p) = A ∧
      N = q ^ N.factorization q * (p ^ N.factorization p * A) ∧ 0 < A ∧ Nat.Coprime p A ∧
      Nat.Coprime q A ∧
      σ 1 (q ^ N.factorization q) * (σ 1 (p ^ N.factorization p) * σ 1 A) =
        2 * (q ^ N.factorization q * (p ^ N.factorization p * A)) := by
  set N1 := ordCompl[q] N with hN1
  have hN1z : N1 ≠ 0 := (Nat.ordCompl_pos q h.ne_zero).ne'
  have hf : N1.factorization p = N.factorization p := by
    rw [hN1, Nat.factorization_ordCompl, Finsupp.erase_ne hpq]
  set A := ordCompl[p] N1 with hA
  have hA0 : 0 < A := Nat.ordCompl_pos p hN1z
  have hN1eq : p ^ N.factorization p * A = N1 := by
    rw [← hf]
    exact Nat.ordProj_mul_ordCompl_eq_self N1 p
  have hNeq : q ^ N.factorization q * N1 = N := Nat.ordProj_mul_ordCompl_eq_self N q
  have hcq : Nat.Coprime q N1 := Nat.coprime_ordCompl hq h.ne_zero
  have hcp : Nat.Coprime p A := Nat.coprime_ordCompl hp hN1z
  have hcqA : Nat.Coprime q A := Nat.Coprime.coprime_dvd_right (Nat.ordCompl_dvd N1 p) hcq
  have hN : N = q ^ N.factorization q * (p ^ N.factorization p * A) := by rw [hN1eq, hNeq]
  have hsigXA : σ 1 (p ^ N.factorization p * A) = σ 1 (p ^ N.factorization p) * σ 1 A :=
    isMultiplicative_sigma.map_mul_of_coprime (hcp.pow_left _)
  have hcQ : Nat.Coprime (q ^ N.factorization q) (p ^ N.factorization p * A) := by
    rw [hN1eq]
    exact hcq.pow_left _
  have hsigN : σ 1 N = σ 1 (q ^ N.factorization q) * σ 1 (p ^ N.factorization p * A) := by
    have := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcQ
    rw [← hN] at this
    exact this
  refine ⟨A, ?_, hN, hA0, hcp, hcqA, ?_⟩
  · refine Nat.div_eq_of_eq_mul_left
      (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hp.pos _)) ?_
    calc N = q ^ N.factorization q * (p ^ N.factorization p * A) := hN
      _ = A * (q ^ N.factorization q * p ^ N.factorization p) := by ring
  · rw [← hsigXA, ← hsigN, h.sigma_eq, ← hN]

/-! ## Arithmetic lemmas -/

/-- If `q ^ (k + 1)` divides `V * M` and `V < q ^ 2`, then `q ^ k` divides `M`. -/
private lemma cn_pow_dvd_of_succ {q k V M : ℕ} (hq : q.Prime) (hV0 : 0 < V) (hV : V < q ^ 2)
    (h : q ^ (k + 1) ∣ V * M) : q ^ k ∣ M := by
  by_cases hd : q ∣ V
  · obtain ⟨W, rfl⟩ := hd
    have hW : ¬ q ∣ W := by
      rintro ⟨W', rfl⟩
      have hW' : 1 ≤ W' := by
        rcases Nat.eq_zero_or_pos W' with h0 | h0
        · rw [h0] at hV0
          simp at hV0
        · exact h0
      have : q * q * 1 ≤ q * q * W' := Nat.mul_le_mul_left _ hW'
      nlinarith
    have h1 : q * q ^ k ∣ q * (W * M) := by
      rw [← pow_succ', ← mul_assoc]
      exact h
    have h2 : q ^ k ∣ W * M := Nat.dvd_of_mul_dvd_mul_left hq.pos h1
    exact (Nat.Coprime.pow_left k
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hW)).dvd_of_dvd_mul_left h2
  · have hc : Nat.Coprime (q ^ (k + 1)) V :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hd)
    exact (pow_dvd_pow q (Nat.le_succ k)).trans (hc.dvd_of_dvd_mul_left h)

/-- The cleared identity `X Q (V p q) + V = X Q (U r t) + V p X + V q Q`, where
`r σ(X) + 1 = p X` and `t σ(Q) + 1 = q Q`. -/
private lemma cn_key {p q r t X Q U V sX sQ : ℕ} (hsX : r * sX + 1 = p * X)
    (hsQ : t * sQ + 1 = q * Q) (heq : V * sX * sQ = U * X * Q) :
    X * Q * (V * p * q) + V = X * Q * (U * r * t) + V * p * X + V * q * Q := by
  have h1 : (r : ℤ) * sX + 1 = p * X := by exact_mod_cast hsX
  have h2 : (t : ℤ) * sQ + 1 = q * Q := by exact_mod_cast hsQ
  have h3 : (V : ℤ) * sX * sQ = U * X * Q := by exact_mod_cast heq
  have : ((X * Q * (V * p * q) + V : ℕ) : ℤ) =
      ((X * Q * (U * r * t) + V * p * X + V * q * Q : ℕ) : ℤ) := by
    push_cast
    linear_combination ((r : ℤ) * t) * h3 - ((V : ℤ) * ((p : ℤ) * X - 1)) * h2 -
      ((V : ℤ) * t * sQ) * h1
  exact_mod_cast this

/-- Orientation: `D X < 2 V q` or `D Q < 2 V p`, in cleared form. -/
private lemma cn_orient {p q r t X Q U V sX sQ : ℕ} (hsX : r * sX + 1 = p * X)
    (hsQ : t * sQ + 1 = q * Q) (heq : V * sX * sQ = U * X * Q) (hV : 1 ≤ V) :
    X * (V * p * q) < X * (U * r * t) + 2 * V * q ∨
      Q * (V * q * p) < Q * (U * t * r) + 2 * V * p := by
  have key := cn_key hsX hsQ heq
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have m1 := Nat.mul_le_mul_left Q h1
  have m2 := Nat.mul_le_mul_left X h2
  nlinarith

/-- Common consequences of the cleared equation, used by every case of the core. -/
private lemma cn_common {p q r t X Q U V sX sQ : ℕ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpr : p = r + 1) (hr : 2 ≤ r) (hX0 : 0 < X) (hQ0 : 0 < Q)
    (hsX : r * sX + 1 = p * X) (hsQ : t * sQ + 1 = q * Q)
    (heq : V * sX * sQ = U * X * Q) (hV : 1 ≤ V) (hQd : Q ∣ V * sX)
    (hor : X * (V * p * q) < X * (U * r * t) + 2 * V * q) :
    0 < sX ∧ 2 * sX < 3 * X ∧ Q ≤ V * sX ∧ U * r * t < V * p * q ∧ X < 2 * V * q := by
  have hp3 : 3 ≤ p := by omega
  have hsX0 : 0 < sX := by
    rcases Nat.eq_zero_or_pos sX with h0 | h0
    · rw [h0, mul_zero, zero_add] at hsX
      have hX1 : 1 ≤ X := hX0
      have := Nat.mul_le_mul hp3 hX1
      linarith
    · exact h0
  have h2sX : 2 * sX < 3 * X := by
    by_contra hc
    push Not at hc
    have h1 := Nat.mul_le_mul_left r hc
    have h2 := Nat.mul_le_mul_right X hr
    rw [hpr] at hsX
    linarith
  have hQle : Q ≤ V * sX := Nat.le_of_dvd (Nat.mul_pos (by omega) hsX0) hQd
  have key := cn_key hsX hsQ heq
  have hD : U * r * t < V * p * q := by
    have h1 : V ≤ V * p * X := by
      have : 1 ≤ p * X := Nat.mul_pos hp0 hX0
      calc V = V * 1 := (mul_one V).symm
        _ ≤ V * (p * X) := Nat.mul_le_mul_left V this
        _ = V * p * X := by ring
    have h2 : 0 < V * q * Q := Nat.mul_pos (Nat.mul_pos (by omega) hq0) hQ0
    have h3 : X * Q * (U * r * t) < X * Q * (V * p * q) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h3
  have hX2Vq : X < 2 * V * q := by
    have h1 := Nat.mul_le_mul_left X (hD : U * r * t + 1 ≤ V * p * q)
    linarith
  exact ⟨hsX0, h2sX, hQle, hD, hX2Vq⟩

/-- Core case: the exponent of `q` is `2`. -/
private lemma cn_case_two {q X U V sX : ℕ} (hq : q.Prime) (hV : 1 ≤ V) (hVU : V < U)
    (hsX0 : 0 < sX) (h2sX : 2 * sX < 3 * X) (hQd : q ^ 2 ∣ V * sX)
    (hX2Vq : X < 2 * V * q) : X * q ^ 2 < 54 * U ^ 4 := by
  have hq0 := hq.pos
  have hq3V : q < 3 * V := by
    by_cases hVq : V < q
    · have hnd : ¬ q ∣ V := fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      have hcop : Nat.Coprime (q ^ 2) V :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd)
      have hd : q ^ 2 ∣ sX := hcop.dvd_of_dvd_mul_left hQd
      have hle : q ^ 2 ≤ sX := Nat.le_of_dvd hsX0 hd
      have h1 : q * (2 * q) < q * (6 * V) := by linarith
      have := Nat.lt_of_mul_lt_mul_left h1
      omega
    · omega
  have hq3 : q ^ 3 < (3 * V) ^ 3 := Nat.pow_lt_pow_left hq3V (by norm_num)
  have hV4 : V ^ 4 < U ^ 4 := Nat.pow_lt_pow_left hVU (by norm_num)
  have h1 : X * q ^ 2 < 2 * V * q * q ^ 2 :=
    Nat.mul_lt_mul_of_pos_right hX2Vq (pow_pos hq0 2)
  have h2 : 2 * V * q ^ 3 < 2 * V * (3 * V) ^ 3 :=
    Nat.mul_lt_mul_of_pos_left hq3 (by omega)
  linarith

/-- Core case: the exponent of `q` is at least `4`. -/
private lemma cn_case_four {q k X U V sX : ℕ} (hq : q.Prime) (hV : 1 ≤ V) (hVU : V < U)
    (hsX0 : 0 < sX) (h2sX : 2 * sX < 3 * X) (hQd : q ^ (k + 4) ∣ V * sX)
    (hQle : q ^ (k + 4) ≤ V * sX) (hX2Vq : X < 2 * V * q) :
    X * q ^ (k + 4) < 54 * U ^ 4 := by
  have hq0 := hq.pos
  have hU4 : 0 < U ^ 4 := pow_pos (by omega) 4
  have hq2V : q ^ 2 < 3 * V := by
    by_cases hVq : V < q ^ 2
    · have hQd' : q ^ (k + 3 + 1) ∣ V * sX := by
        rw [show k + 3 + 1 = k + 4 by omega]
        exact hQd
      have hd : q ^ (k + 3) ∣ sX := cn_pow_dvd_of_succ hq (by omega) hVq hQd'
      have hle : q ^ (k + 3) ≤ sX := Nat.le_of_dvd hsX0 hd
      have hpow : q ^ (k + 3) = q ^ (k + 2) * q := pow_succ q (k + 2)
      have hq2le : q ^ 2 ≤ q ^ (k + 2) := Nat.pow_le_pow_right hq0 (by omega)
      rw [hpow] at hle
      have h1 : q * (2 * q ^ (k + 2)) < q * (6 * V) := by linarith
      have h2 := Nat.lt_of_mul_lt_mul_left h1
      linarith
    · push Not at hVq
      linarith
  have hX2 : X * X < 12 * V ^ 3 := by
    have h1 : X * X < (2 * V * q) * (2 * V * q) := Nat.mul_self_lt_mul_self hX2Vq
    have h2 : 4 * V ^ 2 * q ^ 2 < 4 * V ^ 2 * (3 * V) :=
      Nat.mul_lt_mul_of_pos_left hq2V (Nat.mul_pos (by norm_num) (pow_pos (by omega) 2))
    linarith
  have a1 : X * q ^ (k + 4) ≤ X * (V * sX) := Nat.mul_le_mul_left X hQle
  have a2 : V * (2 * sX) < V * (3 * X) := Nat.mul_lt_mul_of_pos_left h2sX (by omega)
  have a3 : X * (V * (2 * sX)) ≤ X * (V * (3 * X)) := Nat.mul_le_mul_left X a2.le
  have a4 : V * (X * X) < V * (12 * V ^ 3) := Nat.mul_lt_mul_of_pos_left hX2 (by omega)
  have a5 : V ^ 4 < U ^ 4 := Nat.pow_lt_pow_left hVU (by norm_num)
  linarith

/-- Core case: the exponent of `q` is `1` and `q ≤ p`. -/
private lemma cn_case_one_le {p q X U V : ℕ} (hq0 : 0 < q) (hV : 1 ≤ V) (hVU : V < U)
    (hUpq : p * q < U * (p + q)) (hqp : q ≤ p) (hX2Vq : X < 2 * V * q) :
    X * q < 54 * U ^ 4 := by
  have hU0 : 0 < U := by omega
  have hU4 : 0 < U ^ 4 := pow_pos hU0 4
  have hq2U : q < 2 * U := by
    have h0 := Nat.mul_le_mul_left U hqp
    have h1 : q * p < 2 * U * p := by linarith
    exact Nat.lt_of_mul_lt_mul_right h1
  have h1 : X * q < 2 * V * q * q := Nat.mul_lt_mul_of_pos_right hX2Vq hq0
  have h2 : q * q < (2 * U) * (2 * U) := Nat.mul_self_lt_mul_self hq2U
  have h3 : V * (q * q) < V * ((2 * U) * (2 * U)) :=
    Nat.mul_lt_mul_of_pos_left h2 (by omega)
  have h4 : V * U ^ 2 ≤ U * U ^ 2 := Nat.mul_le_mul_right _ hVU.le
  have h5 : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) U
  have h6 : U * U ^ 2 ≤ U ^ 2 * U ^ 2 := Nat.mul_le_mul_right _ h5
  linarith

/-- Core case: the exponent of `q` is `1` and `U (p - 1) < V p`; then `X < V`. -/
private lemma cn_case_one_neg {p q r X U V sX : ℕ} (hq0 : 0 < q) (hr : 2 ≤ r)
    (hsX : r * sX + 1 = p * X) (heq : V * sX * (q + 1) = U * X * q) (hV : 1 ≤ V)
    (hVU : V < U) (hQle : q ≤ V * sX) (hsX0 : 0 < sX) (h2sX : 2 * sX < 3 * X)
    (hK : U * r < V * p) : X * q < 54 * U ^ 4 := by
  have hU0 : 0 < U := by omega
  have hU4 : 0 < U ^ 4 := pow_pos hU0 4
  have hVsX : V * sX < U * X := by
    have h0 : 0 < V * sX := Nat.mul_pos (by omega) hsX0
    have h1 : V * sX * q < U * X * q := by linarith
    exact Nat.lt_of_mul_lt_mul_right h1
  have hXV : X < V := by
    have h1 : r * (V * sX) < r * (U * X) := Nat.mul_lt_mul_of_pos_left hVsX (by omega)
    have h2 : V * (r * sX + 1) = V * (p * X) := by rw [hsX]
    have h3 : (U * r + 1) * X ≤ (V * p) * X := Nat.mul_le_mul_right X hK
    linarith
  have a1 : X * q ≤ X * (V * sX) := Nat.mul_le_mul_left X hQle
  have a2 : V * (2 * sX) < V * (3 * X) := Nat.mul_lt_mul_of_pos_left h2sX (by omega)
  have a3 : X * (V * (2 * sX)) ≤ X * (V * (3 * X)) := Nat.mul_le_mul_left X a2.le
  have a4 : V * (X * X) < V * (V * V) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mul_self_lt_mul_self hXV) (by omega)
  have a5 : V ^ 3 < U ^ 3 := Nat.pow_lt_pow_left hVU (by norm_num)
  have a6 : U ^ 3 ≤ U ^ 4 := Nat.pow_le_pow_right hU0 (by norm_num)
  linarith

/-- Core case: the exponent of `q` is `1`, `p < q` and `V p < U (p - 1)`. -/
private lemma cn_case_one_pos {p q r t e X U V : ℕ} (hp : p.Prime) (hpr : p = r + 1)
    (hqt : q = t + 1) (hX : X = p ^ e) (he2 : 2 ≤ e) (hev : Even e) (hV : 1 ≤ V)
    (hVU : V < U) (hXd : X ∣ V * (q + 1)) (hD : U * r * t < V * p * q)
    (hX2Vq : X < 2 * V * q) (hp2U : p < 2 * U) (hK : V * p < U * r) :
    X * q < 54 * U ^ 4 := by
  have hp0 := hp.pos
  have hq0 : 0 < q := by omega
  have hU0 : 0 < U := by omega
  have hU4 : 0 < U ^ 4 := pow_pos hU0 4
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hK
  have hqUr : q < U * r := by
    have e1 : U * r * t = (V * p + k + 1) * t := by rw [hk]
    have e2 := Nat.zero_le (k * t)
    rw [hqt] at hD ⊢
    linarith
  have hUrp : U * r < U * p := Nat.mul_lt_mul_of_pos_left (by omega) hU0
  obtain ⟨m, hm⟩ := hev
  rcases (by omega : e = 2 ∨ 4 ≤ e) with he2' | he4
  · subst he2'
    rw [hX]
    have h1 : p ^ 2 < (2 * U) ^ 2 := Nat.pow_lt_pow_left hp2U (by norm_num)
    have h2 : p ^ 2 * q < (2 * U) ^ 2 * q := Nat.mul_lt_mul_of_pos_right h1 hq0
    have h3 : q < 2 * U * U := by
      have : U * r < U * (2 * U) := Nat.mul_lt_mul_of_pos_left (by omega) hU0
      linarith
    have h4 : (2 * U) ^ 2 * q < (2 * U) ^ 2 * (2 * U * U) :=
      Nat.mul_lt_mul_of_pos_left h3 (pow_pos (by omega) 2)
    linarith
  · have hp2 : p ^ 2 ≤ U := by
      by_cases hVp : p ^ 2 ≤ V
      · omega
      · push Not at hVp
        obtain ⟨j, rfl⟩ : ∃ j, e = j + 4 := ⟨e - 4, by omega⟩
        rw [hX] at hXd
        have hXd' : p ^ (j + 3 + 1) ∣ V * (q + 1) := by
          rw [show j + 3 + 1 = j + 4 by omega]
          exact hXd
        have hd : p ^ (j + 3) ∣ q + 1 := cn_pow_dvd_of_succ hp (by omega) hVp hXd'
        have hle : p ^ (j + 3) ≤ q + 1 := Nat.le_of_dvd (by omega) hd
        have hpow : p ^ (j + 3) = p ^ (j + 2) * p := pow_succ p (j + 2)
        have hp2le : p ^ 2 ≤ p ^ (j + 2) := Nat.pow_le_pow_right hp0 (by omega)
        rw [hpow] at hle
        have h1 : p ^ (j + 2) * p < U * p := by linarith
        have := Nat.lt_of_mul_lt_mul_right h1
        linarith
    have hqUp : q < U * p := lt_trans hqUr hUrp
    have f1 : X * q < 2 * V * q * q := Nat.mul_lt_mul_of_pos_right hX2Vq hq0
    have f2 : q * q < (U * p) * (U * p) := Nat.mul_self_lt_mul_self hqUp
    have f3 : V * (q * q) < V * ((U * p) * (U * p)) :=
      Nat.mul_lt_mul_of_pos_left f2 (by omega)
    have f4 : V * U ^ 2 * p ^ 2 ≤ V * U ^ 2 * U := Nat.mul_le_mul_left _ hp2
    have f5 : V * U ^ 3 ≤ U * U ^ 3 := Nat.mul_le_mul_right _ hVU.le
    linarith

/-- Core case: the exponent of `q` is `1`. -/
private lemma cn_case_one {p q r t e X U V sX sQ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpr : p = r + 1) (hqt : q = t + 1) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hX : X = p ^ e) (he2 : 2 ≤ e) (hev : Even e)
    (hsX : r * sX + 1 = p * X) (hsQ : t * sQ + 1 = q * q)
    (heq : V * sX * sQ = U * X * q) (hV : 1 ≤ V) (hVU : V < U)
    (hXd : X ∣ V * sQ) (hpU : ¬ p ∣ U) (hsX0 : 0 < sX) (h2sX : 2 * sX < 3 * X)
    (hQle : q ≤ V * sX) (hD : U * r * t < V * p * q) (hX2Vq : X < 2 * V * q) :
    X * q < 54 * U ^ 4 := by
  have hq0 := hq.pos
  have hsQ' : sQ = q + 1 := by
    rw [hqt] at hsQ ⊢
    have h1 : t * sQ = t * (t + 2) := Nat.add_right_cancel (hsQ.trans (by ring))
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) h1
    omega
  subst hsQ'
  have hUpq : p * q < U * (p + q) := by
    have h1 := Nat.mul_le_mul_right (p * q) (hVU : V + 1 ≤ U)
    rw [hpr, hqt] at hD h1 ⊢
    linarith
  rcases (Nat.lt_or_ge p q).symm with hqp | hpq'
  · exact cn_case_one_le hq0 hV hVU hUpq hqp hX2Vq
  · have hp2U : p < 2 * U := by
      have h0 := Nat.mul_le_mul_left U hpq'.le
      have h1 : p * q < 2 * U * q := by linarith
      exact Nat.lt_of_mul_lt_mul_right h1
    rcases lt_trichotomy (U * r) (V * p) with hK | hK | hK
    · exact cn_case_one_neg hq0 hr hsX heq hV hVU hQle hsX0 h2sX hK
    · exfalso
      have h1 : p ∣ U * r := ⟨V, by rw [hK]; ring⟩
      rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
      · exact hpU h2
      · have := Nat.le_of_dvd (by omega) h2
        omega
    · exact cn_case_one_pos hp hpr hqt hX he2 hev hV hVU hXd hD hX2Vq hp2U hK

/-- The abstract core: after orientation, `X Q < 54 U ^ 4`. -/
private lemma cn_core {p q r t e a X Q U V sX sQ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpr : p = r + 1) (hqt : q = t + 1) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hX : X = p ^ e) (hQ : Q = q ^ a)
    (hsX : r * sX + 1 = p * X) (hsQ : t * sQ + 1 = q * Q)
    (heq : V * sX * sQ = U * X * Q) (hV : 1 ≤ V) (hVU : V < U)
    (hQd : Q ∣ V * sX) (hXd : X ∣ V * sQ) (hpU : ¬ p ∣ U)
    (hor : X * (V * p * q) < X * (U * r * t) + 2 * V * q)
    (hshape : (a = 1 ∧ 2 ≤ e ∧ Even e) ∨ a = 2 ∨ 4 ≤ a) :
    X * Q < 54 * U ^ 4 := by
  have hX0 : 0 < X := hX ▸ pow_pos hp.pos e
  have hQ0 : 0 < Q := hQ ▸ pow_pos hq.pos a
  obtain ⟨hsX0, h2sX, hQle, hD, hX2Vq⟩ :=
    cn_common hp.pos hq.pos hpr hr hX0 hQ0 hsX hsQ heq hV hQd hor
  subst hQ
  rcases hshape with ⟨ha, he2, hev⟩ | ha | ha
  · subst ha
    rw [pow_one] at hsQ heq hQle ⊢
    exact cn_case_one hp hq hpr hqt hr ht hX he2 hev hsX hsQ heq hV hVU hXd hpU hsX0 h2sX
      hQle hD hX2Vq
  · subst ha
    exact cn_case_two hq hV hVU hsX0 h2sX hQd hX2Vq
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 4 := ⟨a - 4, by omega⟩
    exact cn_case_four hq hV hVU hsX0 h2sX hQd hQle hX2Vq

/-- The exponent shapes allowed by Euler's form: the exponent `a` of `q` is `1` (and then
the exponent `e` of `p` is even and at least `2`), or `2`, or at least `4`. -/
private lemma cn_shape {N p q : ℕ} (h : OddPerfect N) (hp : p.Prime) (hq : q.Prime)
    (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q) :
    (N.factorization q = 1 ∧ 2 ≤ N.factorization p ∧ Even (N.factorization p)) ∨
      N.factorization q = 2 ∨ 4 ≤ N.factorization q := by
  obtain ⟨s, hs, -, -, hs4, hev⟩ := exists_special_prime h
  have ha1 : 1 ≤ N.factorization q := (hq.dvd_iff_one_le_factorization h.ne_zero).mp hqN
  have he1 : 1 ≤ N.factorization p := (hp.dvd_iff_one_le_factorization h.ne_zero).mp hpN
  by_cases hqs : q = s
  · rw [← hqs] at hs4
    obtain ⟨m, hm⟩ := hev p hp (by rw [← hqs]; exact hpq)
    by_cases ha : N.factorization q = 1
    · exact Or.inl ⟨ha, by omega, ⟨m, hm⟩⟩
    · right
      right
      omega
  · obtain ⟨m, hm⟩ := hev q hq hqs
    right
    omega

/-- The normalized data `A`, `U`, `V` of a pair of distinct prime factors. -/
private lemma cn_data {N p q : ℕ} (h : OddPerfect N) (hp : p.Prime) (hq : q.Prime)
    (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q) :
    ∃ A U V : ℕ, N / (q ^ N.factorization q * p ^ N.factorization p) = A ∧
      2 * A / Nat.gcd (2 * A) (σ 1 A) = U ∧ σ 1 A / Nat.gcd (2 * A) (σ 1 A) = V ∧
      N = q ^ N.factorization q * (p ^ N.factorization p * A) ∧ 0 < A ∧
      1 ≤ V ∧ V < U ∧ U ≤ 2 * A ∧ V < 2 * A ∧
      V * σ 1 (p ^ N.factorization p) * σ 1 (q ^ N.factorization q) =
        U * p ^ N.factorization p * q ^ N.factorization q ∧
      q ^ N.factorization q ∣ V * σ 1 (p ^ N.factorization p) ∧
      p ^ N.factorization p ∣ V * σ 1 (q ^ N.factorization q) ∧
      ¬ p ∣ U ∧ ¬ q ∣ U := by
  obtain ⟨A, hAdef, hN, hA0, hcp, hcq, hsig⟩ := cn_setup h hp hq hpq
  have hg0 : 0 < Nat.gcd (2 * A) (σ 1 A) := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨U, hU⟩ : ∃ U, 2 * A / Nat.gcd (2 * A) (σ 1 A) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, σ 1 A / Nat.gcd (2 * A) (σ 1 A) = V := ⟨_, rfl⟩
  have hUg : U * Nat.gcd (2 * A) (σ 1 A) = 2 * A := by
    rw [← hU]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hVg : V * Nat.gcd (2 * A) (σ 1 A) = σ 1 A := by
    rw [← hV]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  obtain ⟨g, hgdef⟩ : ∃ g, Nat.gcd (2 * A) (σ 1 A) = g := ⟨_, rfl⟩
  rw [hgdef] at hg0 hUg hVg
  have hS0 : 0 < σ 1 A := sigma_pos 1 A hA0.ne'
  have ha1 : 1 ≤ N.factorization q := (hq.dvd_iff_one_le_factorization h.ne_zero).mp hqN
  have hQ2 : 2 ≤ q ^ N.factorization q :=
    le_trans hq.two_le (Nat.le_self_pow (by omega) q)
  have hX1 : 1 ≤ p ^ N.factorization p := Nat.one_le_pow _ _ hp.pos
  have hAN : A ∣ N := (dvd_mul_of_dvd_right (dvd_mul_left A _) _).trans (dvd_of_eq hN.symm)
  have hAlt : A < N := by
    have h3 := Nat.mul_le_mul hQ2 (Nat.mul_le_mul hX1 (le_refl A))
    have : A < q ^ N.factorization q * (p ^ N.factorization p * A) := by linarith
    exact lt_of_lt_of_eq this hN.symm
  have hSA : σ 1 A < 2 * A := cn_sigma_lt_two_mul h hAN hAlt.ne
  have hV1 : 1 ≤ V := by
    rcases Nat.eq_zero_or_pos V with h0 | h0
    · rw [h0, zero_mul] at hVg
      omega
    · exact h0
  have hVU : V < U := Nat.lt_of_mul_lt_mul_right (a := g) (by rw [hVg, hUg]; exact hSA)
  have hU2A : U ≤ 2 * A := by
    calc U = U * 1 := (mul_one U).symm
      _ ≤ U * g := Nat.mul_le_mul_left U hg0
      _ = 2 * A := hUg
  have heq : V * σ 1 (p ^ N.factorization p) * σ 1 (q ^ N.factorization q) =
      U * p ^ N.factorization p * q ^ N.factorization q := by
    apply Nat.eq_of_mul_eq_mul_right hg0
    calc V * σ 1 (p ^ N.factorization p) * σ 1 (q ^ N.factorization q) * g
        = σ 1 (q ^ N.factorization q) * (σ 1 (p ^ N.factorization p) * (V * g)) := by ring
      _ = σ 1 (q ^ N.factorization q) * (σ 1 (p ^ N.factorization p) * σ 1 A) := by
          rw [hVg]
      _ = 2 * (q ^ N.factorization q * (p ^ N.factorization p * A)) := hsig
      _ = U * g * p ^ N.factorization p * q ^ N.factorization q := by rw [hUg]; ring
      _ = U * p ^ N.factorization p * q ^ N.factorization q * g := by ring
  have hcopQ : Nat.Coprime (q ^ N.factorization q) (σ 1 (q ^ N.factorization q)) :=
    ((coprime_sigma_prime_pow hq _).pow_right _).symm
  have hcopX : Nat.Coprime (p ^ N.factorization p) (σ 1 (p ^ N.factorization p)) :=
    ((coprime_sigma_prime_pow hp _).pow_right _).symm
  have hQd : q ^ N.factorization q ∣ V * σ 1 (p ^ N.factorization p) :=
    hcopQ.dvd_of_dvd_mul_right ⟨U * p ^ N.factorization p, by rw [heq]; ring⟩
  have hXd : p ^ N.factorization p ∣ V * σ 1 (q ^ N.factorization q) := by
    refine hcopX.dvd_of_dvd_mul_right ⟨U * q ^ N.factorization q, ?_⟩
    rw [show V * σ 1 (q ^ N.factorization q) * σ 1 (p ^ N.factorization p) =
      V * σ 1 (p ^ N.factorization p) * σ 1 (q ^ N.factorization q) by ring, heq]
    ring
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h.not_two_dvd hpN
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact h.not_two_dvd hqN
  have hpU : ¬ p ∣ U := by
    intro hd
    have h2 : p ∣ 2 * A := by
      rw [← hUg]
      exact Dvd.dvd.mul_right hd g
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
    · have := Nat.le_of_dvd two_pos h3
      have := hp.two_le
      omega
    · exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcp h3
  have hqU : ¬ q ∣ U := by
    intro hd
    have h2 : q ∣ 2 * A := by
      rw [← hUg]
      exact Dvd.dvd.mul_right hd g
    rcases (Nat.Prime.dvd_mul hq).mp h2 with h3 | h3
    · have := Nat.le_of_dvd two_pos h3
      have := hq.two_le
      omega
    · exact (Nat.Prime.coprime_iff_not_dvd hq).mp hcq h3
  exact ⟨A, U, V, hAdef, hU, hV, hN, hA0, hV1, hVU, hU2A, lt_of_lt_of_le hVU hU2A, heq, hQd,
    hXd, hpU, hqU⟩

/-- The pair bound from the normalized data. -/
private lemma cn_pair {N p q U V : ℕ} (h : OddPerfect N) (hp : p.Prime) (hq : q.Prime)
    (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q) (hV1 : 1 ≤ V) (hVU : V < U)
    (heq : V * σ 1 (p ^ N.factorization p) * σ 1 (q ^ N.factorization q) =
      U * p ^ N.factorization p * q ^ N.factorization q)
    (hQd : q ^ N.factorization q ∣ V * σ 1 (p ^ N.factorization p))
    (hXd : p ^ N.factorization p ∣ V * σ 1 (q ^ N.factorization q))
    (hpU : ¬ p ∣ U) (hqU : ¬ q ∣ U) :
    q ^ N.factorization q * p ^ N.factorization p < 54 * U ^ 4 := by
  have hsX : (p - 1) * σ 1 (p ^ N.factorization p) + 1 = p * p ^ N.factorization p := by
    rw [cn_pred_mul_sigma_add_one hp, pow_succ, mul_comm]
  have hsQ : (q - 1) * σ 1 (q ^ N.factorization q) + 1 = q * q ^ N.factorization q := by
    rw [cn_pred_mul_sigma_add_one hq, pow_succ, mul_comm]
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h.not_two_dvd hpN
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact h.not_two_dvd hqN
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hshq := cn_shape h hp hq hpN hqN hpq
  have hshp := cn_shape h hq hp hqN hpN hpq.symm
  rcases cn_orient hsX hsQ heq hV1 with ho | ho
  · have := cn_core hp hq (by omega : p = p - 1 + 1) (by omega : q = q - 1 + 1) (by omega)
      (by omega) rfl rfl hsX hsQ heq hV1 hVU hQd hXd hpU ho hshq
    rwa [mul_comm] at this
  · have heq' : V * σ 1 (q ^ N.factorization q) * σ 1 (p ^ N.factorization p) =
        U * q ^ N.factorization q * p ^ N.factorization p := by
      rw [show V * σ 1 (q ^ N.factorization q) * σ 1 (p ^ N.factorization p) =
        V * σ 1 (p ^ N.factorization p) * σ 1 (q ^ N.factorization q) by ring, heq]
      ring
    exact cn_core hq hp (by omega : q = q - 1 + 1) (by omega : p = p - 1 + 1) (by omega)
      (by omega) rfl rfl hsQ hsX heq' hV1 hVU hXd hQd hqU ho hshp

/-- `σ(p ^ 2) = phi3 p` for a prime `p`. -/
private lemma cn_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = phi3 p := by
  rw [sigma_one_apply_prime_pow hp, phi3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

/-- For a square pair: `p * q ≤ V`. -/
private lemma cn_sq_pair {p q V : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hV : 0 < V)
    (hQd : q ^ 2 ∣ V * phi3 p) (hXd : p ^ 2 ∣ V * phi3 q) : p * q ≤ V := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  by_cases hpV : p ∣ V
  · by_cases hqV : q ∣ V
    · exact Nat.le_of_dvd hV
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr hpq) hpV hqV)
    · have hc : Nat.Coprime (q ^ 2) V :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqV)
      have h1 : q ^ 2 ∣ phi3 p := hc.dvd_of_dvd_mul_left hQd
      have h2 : ¬ p ∣ phi3 q := fun h2 => not_sq_dvd_phi3_pair hq hp h1 h2
      have hc2 : Nat.Coprime (p ^ 2) (phi3 q) :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr h2)
      have h3 : p ^ 2 ∣ V := hc2.dvd_of_dvd_mul_right hXd
      have h4 : p ^ 2 ≤ V := Nat.le_of_dvd hV h3
      have h5 : q ^ 2 ≤ phi3 p := Nat.le_of_dvd (by unfold phi3; positivity) h1
      have h6 : q < p := by
        unfold phi3 at h5
        by_contra hc'
        push Not at hc'
        have h7 : p + 1 ≤ q := by omega
        have := Nat.mul_le_mul h7 h7
        nlinarith
      have := Nat.mul_le_mul_left p h6.le
      nlinarith
  · have hc : Nat.Coprime (p ^ 2) V :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpV)
    have h1 : p ^ 2 ∣ phi3 q := hc.dvd_of_dvd_mul_left hXd
    have h2 : ¬ q ∣ phi3 p := fun h2 => not_sq_dvd_phi3_pair hp hq h1 h2
    have hc2 : Nat.Coprime (q ^ 2) (phi3 p) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).mpr h2)
    have h3 : q ^ 2 ∣ V := hc2.dvd_of_dvd_mul_right hQd
    have h4 : q ^ 2 ≤ V := Nat.le_of_dvd hV h3
    have h5 : p ^ 2 ≤ phi3 q := Nat.le_of_dvd (by unfold phi3; positivity) h1
    have h6 : p < q := by
      unfold phi3 at h5
      by_contra hc'
      push Not at hc'
      have h7 : q + 1 ≤ p := by omega
      have := Nat.mul_le_mul h7 h7
      nlinarith
    have := Nat.mul_le_mul_right q h6.le
    nlinarith

/-! ## The public bounds -/

/-- For any two distinct prime factors `p`, `q` of an odd perfect number `N`, with
`A = N / (q ^ a * p ^ e)`, `g = gcd(2 * A, σ(A))` and `U = 2 * A / g`:
`q ^ a * p ^ e < 54 * U ^ 4`. This holds for every odd perfect number and any two distinct
prime factors; it does not bound `N` and decides nothing about existence. No published
source was checked; novelty not verified. -/
theorem component_pair_lt_normalized {N p q : ℕ} (h : OddPerfect N) (hp : p.Prime)
    (hq : q.Prime) (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q) :
    q ^ N.factorization q * p ^ N.factorization p <
      54 * (2 * (N / (q ^ N.factorization q * p ^ N.factorization p)) /
        Nat.gcd (2 * (N / (q ^ N.factorization q * p ^ N.factorization p)))
          (σ 1 (N / (q ^ N.factorization q * p ^ N.factorization p)))) ^ 4 := by
  obtain ⟨A, U, V, hAdef, hUdef, -, -, -, hV1, hVU, -, -, heq, hQd, hXd, hpU, hqU⟩ :=
    cn_data h hp hq hpN hqN hpq
  rw [hAdef, hUdef]
  exact cn_pair h hp hq hpN hqN hpq hV1 hVU heq hQd hXd hpU hqU

/-- With the notation of `component_pair_lt_normalized`: `N < 54 * A * U ^ 4`. This holds
for every odd perfect number and any two distinct prime factors; it does not bound `N` and
decides nothing about existence. No published source was checked; novelty not verified. -/
theorem lt_mul_complement_normalized {N p q : ℕ} (h : OddPerfect N) (hp : p.Prime)
    (hq : q.Prime) (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q) :
    N < 54 * (N / (q ^ N.factorization q * p ^ N.factorization p)) *
      (2 * (N / (q ^ N.factorization q * p ^ N.factorization p)) /
        Nat.gcd (2 * (N / (q ^ N.factorization q * p ^ N.factorization p)))
          (σ 1 (N / (q ^ N.factorization q * p ^ N.factorization p)))) ^ 4 := by
  obtain ⟨A, U, V, hAdef, hUdef, -, hN, hA0, hV1, hVU, -, -, heq, hQd, hXd, hpU, hqU⟩ :=
    cn_data h hp hq hpN hqN hpq
  have h1 := cn_pair h hp hq hpN hqN hpq hV1 hVU heq hQd hXd hpU hqU
  rw [hAdef, hUdef]
  calc N = q ^ N.factorization q * (p ^ N.factorization p * A) := hN
    _ = A * (q ^ N.factorization q * p ^ N.factorization p) := by ring
    _ < A * (54 * U ^ 4) := Nat.mul_lt_mul_of_pos_left h1 hA0
    _ = 54 * A * U ^ 4 := by ring

/-- With `A = N / (q ^ a * p ^ e)` for two distinct prime factors `p`, `q` of an odd
perfect number `N`: `N < 864 * A ^ 5`. This holds for every odd perfect number and any two
distinct prime factors; it does not bound `N` and decides nothing about existence. No
published source was checked; novelty not verified. -/
theorem lt_mul_complement_pow_five_of_ne {N p q : ℕ} (h : OddPerfect N) (hp : p.Prime)
    (hq : q.Prime) (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q) :
    N < 864 * (N / (q ^ N.factorization q * p ^ N.factorization p)) ^ 5 := by
  obtain ⟨A, U, V, hAdef, -, -, hN, hA0, hV1, hVU, hU2A, -, heq, hQd, hXd, hpU, hqU⟩ :=
    cn_data h hp hq hpN hqN hpq
  have h1 := cn_pair h hp hq hpN hqN hpq hV1 hVU heq hQd hXd hpU hqU
  rw [hAdef]
  calc N = q ^ N.factorization q * (p ^ N.factorization p * A) := hN
    _ = A * (q ^ N.factorization q * p ^ N.factorization p) := by ring
    _ < A * (54 * U ^ 4) := Nat.mul_lt_mul_of_pos_left h1 hA0
    _ ≤ A * (54 * (2 * A) ^ 4) :=
        Nat.mul_le_mul_left A (Nat.mul_le_mul_left 54 (Nat.pow_le_pow_left hU2A 4))
    _ = 864 * A ^ 5 := by ring

/-- For two distinct prime factors `p`, `q` of an odd perfect number `N`, both of exponent
`2`, with `A = N / (q ^ 2 * p ^ 2)` and `V = σ(A) / gcd(2 * A, σ(A))`: `N ≤ A * V ^ 2`.
This holds for every odd perfect number and any two such prime factors; it does not bound
`N` and decides nothing about existence. No published source was checked; novelty not
verified. -/
theorem le_mul_complement_sq_of_square_pair {N p q : ℕ} (h : OddPerfect N) (hp : p.Prime)
    (hq : q.Prime) (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q)
    (he : N.factorization p = 2) (ha : N.factorization q = 2) :
    N ≤ (N / (q ^ N.factorization q * p ^ N.factorization p)) *
      (σ 1 (N / (q ^ N.factorization q * p ^ N.factorization p)) /
        Nat.gcd (2 * (N / (q ^ N.factorization q * p ^ N.factorization p)))
          (σ 1 (N / (q ^ N.factorization q * p ^ N.factorization p)))) ^ 2 := by
  obtain ⟨A, U, V, hAdef, -, hVdef, hN, -, hV1, -, -, -, -, hQd, hXd, -, -⟩ :=
    cn_data h hp hq hpN hqN hpq
  rw [hAdef, hVdef]
  rw [he, ha, cn_sigma_sq hp] at hQd
  rw [he, ha, cn_sigma_sq hq] at hXd
  have hpqV := cn_sq_pair hp hq hpq (by omega) hQd hXd
  rw [he, ha] at hN
  calc N = q ^ 2 * (p ^ 2 * A) := hN
    _ = A * (p * q) ^ 2 := by ring
    _ ≤ A * V ^ 2 := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hpqV 2)

/-- For two distinct prime factors `p`, `q` of an odd perfect number `N`, both of exponent
`2`, with `A = N / (q ^ 2 * p ^ 2)`: `N < 4 * A ^ 3`. This holds for every odd perfect
number and any two such prime factors; it does not bound `N` and decides nothing about
existence. No published source was checked; novelty not verified. -/
theorem lt_mul_complement_cube_of_square_pair {N p q : ℕ} (h : OddPerfect N) (hp : p.Prime)
    (hq : q.Prime) (hpN : p ∣ N) (hqN : q ∣ N) (hpq : p ≠ q)
    (he : N.factorization p = 2) (ha : N.factorization q = 2) :
    N < 4 * (N / (q ^ N.factorization q * p ^ N.factorization p)) ^ 3 := by
  have h4 := le_mul_complement_sq_of_square_pair h hp hq hpN hqN hpq he ha
  obtain ⟨A, U, V, hAdef, -, hVdef, -, hA0, -, -, -, hV2A, -⟩ :=
    cn_data h hp hq hpN hqN hpq
  rw [hAdef, hVdef] at h4
  rw [hAdef]
  calc N ≤ A * V ^ 2 := h4
    _ < A * (2 * A) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hV2A (by norm_num)) hA0
    _ = 4 * A ^ 3 := by ring

end OddPerfect

#print axioms OddPerfect.component_pair_lt_normalized
#print axioms OddPerfect.lt_mul_complement_normalized
#print axioms OddPerfect.lt_mul_complement_pow_five_of_ne
#print axioms OddPerfect.le_mul_complement_sq_of_square_pair
#print axioms OddPerfect.lt_mul_complement_cube_of_square_pair
