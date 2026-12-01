import OddPerfect.ComponentCutCube

/-!
# Bounds from ordered layers of components

N odd perfect, written as A times a list of blocks
B_1, ..., B_h that are pairwise coprime and coprime to A, with σ(A) even. If no block
shares a factor with the divisor sum of a later block, then every block B satisfies
B < A gcd(B, σ(B)) and N < A^(h+1) times the product of the numbers gcd(B, σ(B)). When
every block is coprime to its own divisor sum this is N < A^(h+1); for two blocks it is
the landed cube bound. The order hypothesis says that the blocks are layers of the
divisor sum graph with no edge from a later layer into an earlier one; the numbers
gcd(B, σ(B)) measure the edges inside a block. The hypothesis is not known to hold for a
useful choice of blocks: the components 3^4, 11^2, 7^2 form a cycle (11 divides σ(3^4),
7 divides σ(11^2), 3 divides σ(7^2)). These inequalities do not bound N, because the
cofactor A is not bounded.

The strict bound for N assumes the list is nonempty.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma lay_lt_sigma {n : ℕ} (hn : 1 < n) : n < σ 1 n := by
  have hn0 : n ≠ 0 := by omega
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩
  have hnn : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩
  have hmem : n ∈ n.divisors.erase 1 := Finset.mem_erase.mpr ⟨hn.ne', hnn⟩
  have hsum : n ≤ ∑ d ∈ n.divisors.erase 1, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) hmem
  rw [sigma_one_apply, ← Finset.sum_erase_add _ _ h1]
  omega

private lemma lay_coprime_prod_map {X : ℕ} {Bs : List ℕ} {f : ℕ → ℕ}
    (h : ∀ B ∈ Bs, Nat.Coprime X (f B)) : Nat.Coprime X (Bs.map f).prod := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h B (List.mem_cons.mpr (Or.inl rfl))).mul_right
      (ih fun Y hY => h Y (List.mem_cons.mpr (Or.inr hY)))

private lemma lay_sigma_prod {Bs : List ℕ} (hB : Bs.Pairwise Nat.Coprime) :
    σ 1 Bs.prod = (Bs.map fun B => σ 1 B).prod := by
  induction Bs with
  | nil =>
    simpa only [List.map_nil, List.prod_nil] using (show σ 1 1 = 1 from
      isMultiplicative_sigma.map_one)
  | cons X R ih =>
    obtain ⟨hXR, hR⟩ := List.pairwise_cons.mp hB
    have hX : Nat.Coprime X R.prod := by
      simpa using lay_coprime_prod_map (f := id) hXR
    simp only [List.map_cons, List.prod_cons]
    rw [isMultiplicative_sigma.map_mul_of_coprime hX, ih hR]

private lemma lay_prod_pos {Bs : List ℕ} (h : ∀ B ∈ Bs, 0 < B) : 0 < Bs.prod := by
  induction Bs with
  | nil => simp
  | cons X R ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h X (List.mem_cons.mpr (Or.inl rfl)))
      (ih fun Y hY => h Y (List.mem_cons.mpr (Or.inr hY)))

private lemma lay_prod_lt {Bs : List ℕ} {f : ℕ → ℕ} (hne : Bs ≠ [])
    (hpos : ∀ B ∈ Bs, 0 < B) (hlt : ∀ B ∈ Bs, B < f B) : Bs.prod < (Bs.map f).prod := by
  induction Bs with
  | nil => exact (hne rfl).elim
  | cons X R ih =>
    have hRpos : ∀ Y ∈ R, 0 < Y := fun Y hY => hpos Y (List.mem_cons.mpr (Or.inr hY))
    have hTailLe : R.prod ≤ (R.map f).prod := by
      by_cases hR : R = []
      · subst R
        simp
      · exact (ih hR hRpos (fun Y hY => hlt Y (List.mem_cons.mpr (Or.inr hY)))).le
    simp only [List.map_cons, List.prod_cons]
    exact (Nat.mul_lt_mul_of_pos_right (hlt X (List.mem_cons.mpr (Or.inl rfl)))
      (lay_prod_pos hRpos)).trans_le (Nat.mul_le_mul_left (f X) hTailLe)

private lemma lay_div_gcd_dvd {X C S : ℕ} (hX0 : 0 < X) (hXd : X ∣ C * S) :
    X / Nat.gcd X S ∣ C := by
  let g := Nat.gcd X S
  have hgdX : g ∣ X := Nat.gcd_dvd_left X S
  have hgdS : g ∣ S := Nat.gcd_dvd_right X S
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgdX hX0
  have hrel : Nat.Coprime (X / g) (S / g) := Nat.coprime_div_gcd_div_gcd hg0
  apply hrel.dvd_of_dvd_mul_right
  obtain ⟨D, hD⟩ := hXd
  refine ⟨D, Nat.eq_of_mul_eq_mul_left hg0 ?_⟩
  calc
    g * (C * (S / g)) = C * ((S / g) * g) := by ring
    _ = C * S := by rw [Nat.div_mul_cancel hgdS]
    _ = X * D := hD
    _ = (X / g * g) * D := by rw [Nat.div_mul_cancel hgdX]
    _ = g * (X / g * D) := by ring

private lemma lay_suffix_bound {A C : ℕ} {Bs : List ℕ} (hA0 : 0 < A)
    (h1 : ∀ B ∈ Bs, 1 < B) (hcut : Bs.Pairwise fun X Y => Nat.Coprime X (σ 1 Y))
    (hInv : C * (Bs.map fun B => σ 1 B).prod = A * Bs.prod) :
    ∀ B ∈ Bs, B < A * Nat.gcd B (σ 1 B) := by
  induction Bs generalizing C with
  | nil => simp
  | cons X R ih =>
    obtain ⟨hXR, hR⟩ := List.pairwise_cons.mp hcut
    have hX0 : 0 < X := Nat.zero_lt_one.trans (h1 X (List.mem_cons.mpr (Or.inl rfl)))
    have hpos : ∀ B ∈ X :: R, 0 < B := fun B hB => Nat.zero_lt_one.trans (h1 B hB)
    have hC0 : 0 < C :=
      Nat.pos_of_dvd_of_pos ⟨_, hInv.symm⟩ (Nat.mul_pos hA0 (lay_prod_pos hpos))
    have hProdLt : (X :: R).prod < ((X :: R).map fun B => σ 1 B).prod :=
      lay_prod_lt (by simp) hpos (fun B hB => lay_lt_sigma (h1 B hB))
    have hCA : C < A := by
      apply Nat.lt_of_mul_lt_mul_right (a := (X :: R).prod)
      calc
        C * (X :: R).prod < C * ((X :: R).map fun B => σ 1 B).prod :=
          Nat.mul_lt_mul_of_pos_left hProdLt hC0
        _ = A * (X :: R).prod := hInv
    simp only [List.map_cons, List.prod_cons] at hInv
    rw [← mul_assoc C] at hInv
    have hXd : X ∣ C * σ 1 X := by
      apply (lay_coprime_prod_map (f := fun Y => σ 1 Y) hXR).dvd_of_dvd_mul_right
      exact ⟨A * R.prod, hInv.trans (by ring)⟩
    have hXDivLt : X / Nat.gcd X (σ 1 X) < A :=
      (Nat.le_of_dvd hC0 (lay_div_gcd_dvd hX0 hXd)).trans_lt hCA
    have hXlt : X < A * Nat.gcd X (σ 1 X) := by
      have hg : Nat.gcd X (σ 1 X) ∣ X := Nat.gcd_dvd_left _ _
      have hg0 := Nat.pos_of_dvd_of_pos hg hX0
      have hlt := Nat.mul_lt_mul_of_pos_right hXDivLt hg0
      rwa [Nat.div_mul_cancel hg] at hlt
    obtain ⟨D, hD⟩ := hXd
    have hNext : D * (R.map fun B => σ 1 B).prod = A * R.prod := by
      apply Nat.eq_of_mul_eq_mul_left hX0
      calc
        X * (D * (R.map fun B => σ 1 B).prod) = C * σ 1 X * (R.map fun B => σ 1 B).prod := by
          rw [← mul_assoc, ← hD]
        _ = A * (X * R.prod) := hInv
        _ = X * (A * R.prod) := by ring
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hXlt
    · exact ih (C := D) (fun Y hY => h1 Y (List.mem_cons.mpr (Or.inr hY))) hR hNext B hB

private lemma lay_prod_mul {A : ℕ} {Bs : List ℕ} (f : ℕ → ℕ) :
    (Bs.map fun B => A * f B).prod = A ^ Bs.length * (Bs.map f).prod := by
  induction Bs with
  | nil => simp
  | cons X R ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]
    ring

private lemma lay_prod_gcd_eq_one {Bs : List ℕ}
    (hself : ∀ B ∈ Bs, Nat.Coprime B (σ 1 B)) :
    (Bs.map fun B => Nat.gcd B (σ 1 B)).prod = 1 := by
  induction Bs with
  | nil => rfl
  | cons X R ih =>
    have hX : Nat.gcd X (σ 1 X) = 1 := hself X (List.mem_cons.mpr (Or.inl rfl))
    rw [List.map_cons, List.prod_cons, hX, one_mul]
    exact ih fun Y hY => hself Y (List.mem_cons.mpr (Or.inr hY))

/-- Each block satisfies a strict bound in terms of the cofactor and its divisor sum gcd.
Restricted result; no published source was checked; novelty not verified. -/
theorem lt_mul_gcd_sigma_of_layers {N A : ℕ} {Bs : List ℕ} (h : OddPerfect N)
    (hN : N = A * Bs.prod) (hA : ∀ B ∈ Bs, Nat.Coprime A B)
    (hB : Bs.Pairwise Nat.Coprime) (h1 : ∀ B ∈ Bs, 1 < B) (hEven : Even (σ 1 A))
    (hcut : Bs.Pairwise fun X Y => Nat.Coprime X (σ 1 Y)) :
    ∀ B ∈ Bs, B < A * Nat.gcd B (σ 1 B) := by
  have hA0 : 0 < A := Nat.pos_of_dvd_of_pos ⟨Bs.prod, hN⟩ h.pos
  have hAp : Nat.Coprime A Bs.prod := by
    simpa using lay_coprime_prod_map (f := id) hA
  obtain ⟨C, hC⟩ := hEven
  have hS : σ 1 A = 2 * C := by omega
  have hSigma : σ 1 A * (Bs.map fun B => σ 1 B).prod = 2 * (A * Bs.prod) := by
    rw [← lay_sigma_prod hB, ← isMultiplicative_sigma.map_mul_of_coprime hAp, ← hN, h.sigma_eq]
  rw [hS, mul_assoc] at hSigma
  exact lay_suffix_bound hA0 h1 hcut (Nat.eq_of_mul_eq_mul_left two_pos hSigma)

/-- A nonempty ordered list of blocks gives a cofactor power bound with divisor sum gcd factors.
Restricted result; no published source was checked; novelty not verified. -/
theorem lt_pow_succ_length_mul_prod_gcd_of_layers {N A : ℕ} {Bs : List ℕ}
    (h : OddPerfect N) (hN : N = A * Bs.prod) (hne : Bs ≠ [])
    (hA : ∀ B ∈ Bs, Nat.Coprime A B) (hB : Bs.Pairwise Nat.Coprime)
    (h1 : ∀ B ∈ Bs, 1 < B) (hEven : Even (σ 1 A))
    (hcut : Bs.Pairwise fun X Y => Nat.Coprime X (σ 1 Y)) :
    N < A ^ (Bs.length + 1) * (Bs.map fun B => Nat.gcd B (σ 1 B)).prod := by
  have hA0 : 0 < A := Nat.pos_of_dvd_of_pos ⟨Bs.prod, hN⟩ h.pos
  have hpos : ∀ B ∈ Bs, 0 < B := fun B hB => Nat.zero_lt_one.trans (h1 B hB)
  have hLt := lay_prod_lt hne hpos (lt_mul_gcd_sigma_of_layers h hN hA hB h1 hEven hcut)
  calc
    N = A * Bs.prod := hN
    _ < A * (Bs.map fun B => A * Nat.gcd B (σ 1 B)).prod :=
      Nat.mul_lt_mul_of_pos_left hLt hA0
    _ = _ := by
      rw [lay_prod_mul (fun B => Nat.gcd B (σ 1 B)), pow_succ]
      ring

/-- Each block is strictly less than the cofactor when coprime to its own divisor sum.
Restricted result; no published source was checked; novelty not verified. -/
theorem lt_of_coprime_layers {N A : ℕ} {Bs : List ℕ} (h : OddPerfect N)
    (hN : N = A * Bs.prod) (hA : ∀ B ∈ Bs, Nat.Coprime A B)
    (hB : Bs.Pairwise Nat.Coprime) (h1 : ∀ B ∈ Bs, 1 < B) (hEven : Even (σ 1 A))
    (hself : ∀ B ∈ Bs, Nat.Coprime B (σ 1 B))
    (hcut : Bs.Pairwise fun X Y => Nat.Coprime X (σ 1 Y)) :
    ∀ B ∈ Bs, B < A := by
  intro B hMem
  have hLt := lt_mul_gcd_sigma_of_layers h hN hA hB h1 hEven hcut B hMem
  have hG : Nat.gcd B (σ 1 B) = 1 := hself B hMem
  rwa [hG, mul_one] at hLt

/-- A nonempty ordered list of blocks coprime to their divisor sums gives a strict power bound.
Restricted result; no published source was checked; novelty not verified. -/
theorem lt_pow_succ_length_of_coprime_layers {N A : ℕ} {Bs : List ℕ} (h : OddPerfect N)
    (hN : N = A * Bs.prod) (hne : Bs ≠ []) (hA : ∀ B ∈ Bs, Nat.Coprime A B)
    (hB : Bs.Pairwise Nat.Coprime) (h1 : ∀ B ∈ Bs, 1 < B) (hEven : Even (σ 1 A))
    (hself : ∀ B ∈ Bs, Nat.Coprime B (σ 1 B))
    (hcut : Bs.Pairwise fun X Y => Nat.Coprime X (σ 1 Y)) :
    N < A ^ (Bs.length + 1) := by
  have hLt := lt_pow_succ_length_mul_prod_gcd_of_layers h hN hne hA hB h1 hEven hcut
  rwa [lay_prod_gcd_eq_one hself, mul_one] at hLt

end OddPerfect

#print axioms OddPerfect.lt_mul_gcd_sigma_of_layers
#print axioms OddPerfect.lt_pow_succ_length_mul_prod_gcd_of_layers
#print axioms OddPerfect.lt_of_coprime_layers
#print axioms OddPerfect.lt_pow_succ_length_of_coprime_layers
