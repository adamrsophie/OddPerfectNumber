import OddPerfect.SpecialHalfSquarePart

/-!
# Half the special divisor sum: the q-weight of the sender rows

Setting: N = q^a m^2 odd perfect with special prime q, σ(q^a)/2 = T = b^2 u with u squarefree,
h = m/(u b), X = b h. The primes of u that do not divide X divide m exactly once, so they have
exponent 2 in N and rows p^2 + p + 1. Let W be the sum of the q-adic valuations of these rows.
Then W ≤ a, and the other a - W factors q of σ(m^2) = q^a J divide σ(m'^2), where m' = m/U1,
U1 is the product of those primes and m' ≤ X^2. Since σ(m'^2) < 2 m'^2, this gives
q^a < 2 X^4 q^W for every odd perfect N, and q^a < 32 b^8 q^W on the branch m ≤ q^a. This is
the general form of the bounds of `SpecialHalfSquareRows` (W = 0) and `SpecialHalfSquareFive`
(a = 5, W ≤ 3).
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma ssw_padic_eq_factorization {q n : ℕ} (hq : q.Prime) :
    padicValNat q n = n.factorization q := by
  rw [Nat.factorization_def _ hq, Nat.padicValNat_def]

private lemma ssw_pow_dvd_iff {q n k : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    q ^ k ∣ n ↔ k ≤ padicValNat q n := by
  constructor
  · intro hd
    have hf := ((Nat.factorization_le_iff_dvd (pow_ne_zero k hq.ne_zero) hn).mpr hd) q
    rw [Nat.Prime.factorization_pow hq, Finsupp.single_eq_same,
      ← ssw_padic_eq_factorization hq] at hf
    exact hf
  · intro hk
    apply (pow_dvd_pow q hk).trans
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd _ _

private lemma ssw_val_mul {q x y : ℕ} (hq : q.Prime) (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValNat q (x * y) = padicValNat q x + padicValNat q y := by
  simp only [ssw_padic_eq_factorization hq, Nat.factorization_mul hx hy, Finsupp.add_apply]

private lemma ssw_total_val {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : padicValNat q (σ 1 (m ^ 2)) = a := by
  have hm : m ≠ 0 := fun hz => hqm (hz.symm ▸ dvd_zero q)
  have hpos := (sigma_pos 1 _ (pow_ne_zero 2 hm)).ne'
  have hs := sigma_sq_eq_mul_eulerIndex h hq hN hqm
  have hindex : ¬ q ∣ eulerIndex q a m :=
    fun hd => hqm (hq.dvd_of_dvd_pow (hd.trans (eulerIndex_dvd_sq h hq hN hqm)))
  have hle : a ≤ padicValNat q (σ 1 (m ^ 2)) := (ssw_pow_dvd_iff hq hpos).mp ⟨_, hs⟩
  have hn : ¬ a + 1 ≤ padicValNat q (σ 1 (m ^ 2)) := by
    intro hl
    obtain ⟨d, hd⟩ := (ssw_pow_dvd_iff hq hpos).mpr hl
    rw [hs, pow_succ q a, mul_assoc] at hd
    exact hindex ⟨d, Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos a) hd⟩
  omega

private lemma ssw_dvd_prod {q : ℕ} (hq : q.Prime) (S : Finset ℕ) :
    q ∣ (∏ p ∈ S, p) ↔ ∃ p ∈ S, q ∣ p := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    constructor
    · intro hd
      exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))
    · rintro ⟨p, hp, _⟩
      simp at hp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, hq.dvd_mul, ih]
    constructor
    · rintro (hd | ⟨r, hr, hd⟩)
      · exact ⟨p, Finset.mem_insert_self _ _, hd⟩
      · exact ⟨r, Finset.mem_insert_of_mem hr, hd⟩
    · rintro ⟨r, hr, hd⟩
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact Or.inl hd
      · exact Or.inr ⟨r, hr, hd⟩

private lemma ssw_prod_coprime {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S, Nat.Coprime p n) : Nat.Coprime (∏ p ∈ S, p) n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    exact (hS p (Finset.mem_insert_self _ _)).mul_left
      (ih fun r hr => hS r (Finset.mem_insert_of_mem hr))

private lemma ssw_coprime_prod_of_not_mem {p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hS : ∀ r ∈ S, r.Prime) (hn : p ∉ S) :
    Nat.Coprime p (∏ r ∈ S, r) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨r, hr, hdr⟩ := (ssw_dvd_prod hp S).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (hS r hr)).mp hdr
  exact hn (he.symm ▸ hr)

private lemma ssw_prod_primes_dvd {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    have h := hS p (Finset.mem_insert_self _ _)
    have ht : ∀ r ∈ S, r.Prime ∧ r ∣ n := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hc := ssw_coprime_prod_of_not_mem h.1 (fun r hr => (ht r hr).1) hp
    exact hc.mul_dvd_of_dvd_of_dvd h.2 (ih ht)

private lemma ssw_split {u X : ℕ} (hu : Squarefree u) :
    let A := u.primeFactors.filter (fun p => ¬ p ∣ X)
    let U := ∏ p ∈ A, p
    ∃ V : ℕ, U * V = u ∧ V ∣ X ∧ Nat.Coprime U (V * X) := by
  intro A U
  let B := u.primeFactors \ A
  let V := ∏ p ∈ B, p
  have hA : A ⊆ u.primeFactors := fun _ hp => (Finset.mem_filter.mp hp).1
  have hprod : ∏ p ∈ u.primeFactors, p = u := Nat.prod_primeFactors_of_squarefree hu
  have he : U * V = u := by
    change (∏ p ∈ A, p) * (∏ p ∈ u.primeFactors \ A, p) = u
    rw [mul_comm, Finset.prod_sdiff hA]
    exact hprod
  have hd : V ∣ X := by
    apply ssw_prod_primes_dvd
    intro p hp
    obtain ⟨hpU, hpA⟩ := Finset.mem_sdiff.mp hp
    refine ⟨Nat.prime_of_mem_primeFactors hpU, ?_⟩
    by_contra hpd
    exact hpA (Finset.mem_filter.mpr ⟨hpU, hpd⟩)
  refine ⟨V, he, hd, ssw_prod_coprime ?_⟩
  intro p hp
  obtain ⟨hpu, hpn⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hpu
  apply hprime.coprime_iff_not_dvd.mpr
  intro hh
  exact (hprime.dvd_mul.mp hh).elim (fun hpV => hpn (hpV.trans hd)) hpn

private lemma ssw_sigma_prime_sq {p : ℕ} (hp : p.Prime) :
    σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  change (∑ i ∈ Finset.range 3, p ^ i) = p ^ 2 + p + 1
  rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
    Finset.sum_range_zero]
  ring

private lemma ssw_sigma_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    σ 1 ((∏ p ∈ S, p) ^ 2) = ∏ p ∈ S, (p ^ 2 + p + 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have h := hS p (Finset.mem_insert_self _ _)
    have ht : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hc := ssw_coprime_prod_of_not_mem h ht hp
    rw [Finset.prod_insert hp, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 2),
      ssw_sigma_prime_sq h, ih ht, Finset.prod_insert hp]

private lemma ssw_prod_sq_le (S : Finset ℕ) :
    (∏ p ∈ S, p) ^ 2 ≤ ∏ p ∈ S, (p ^ 2 + p + 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, mul_pow]
    have hrow : p ^ 2 ≤ p ^ 2 + p + 1 := by omega
    exact Nat.mul_le_mul hrow ih

private lemma ssw_val_prod {q : ℕ} (hq : q.Prime) (S : Finset ℕ) :
    padicValNat q (∏ p ∈ S, (p ^ 2 + p + 1)) =
      ∑ p ∈ S, padicValNat q (p ^ 2 + p + 1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (fun hd => hq.ne_one (Nat.dvd_one.mp hd))
  | @insert p S hp ih =>
    have hpos (r : ℕ) : 0 < r ^ 2 + r + 1 := by omega
    have ht : 0 < ∏ r ∈ S, (r ^ 2 + r + 1) := Finset.prod_pos fun r _ => hpos r
    rw [Finset.prod_insert hp, Finset.sum_insert hp, ssw_val_mul hq (hpos p).ne' ht.ne', ih]

private lemma ssw_weight_bounds {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) :
    let X := b * (m / (u * b))
    let W := ∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ X), padicValNat q (p ^ 2 + p + 1)
    W ≤ a ∧ q ^ (a - W) < 2 * X ^ 4 := by
  intro X W
  have hm : m ≠ 0 := fun hz => hqm (hz.symm ▸ dvd_zero q)
  have hbulk := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hmx : m = u * X := by
    dsimp only [X]
    rw [← mul_assoc]
    exact (Nat.mul_div_cancel' hbulk).symm
  let A := u.primeFactors.filter (fun p => ¬ p ∣ X)
  let U := ∏ p ∈ A, p
  obtain ⟨V, hUV, hVX, hcop⟩ := ssw_split (X := X) hu
  change U * V = u at hUV
  change Nat.Coprime U (V * X) at hcop
  let R := V * X
  have hUR : m = U * R := by
    unfold R
    rw [← mul_assoc, hUV, hmx]
  have hU0 : U ≠ 0 := fun hz => hm (by simpa only [hz, zero_mul] using hUR)
  have hR0 : R ≠ 0 := fun hz => hm (by simpa only [hz, mul_zero] using hUR)
  have hX0 : X ≠ 0 := fun hz => hR0 (by simp only [R, hz, mul_zero])
  have hRd : R ∣ X ^ 2 := by
    obtain ⟨d, hd⟩ := hVX
    refine ⟨d, ?_⟩
    calc
      X ^ 2 = X * X := pow_two _
      _ = X * (V * d) := congrArg (fun z => X * z) hd
      _ = R * d := by unfold R; ring
  have hUs : σ 1 (U ^ 2) = ∏ p ∈ A, (p ^ 2 + p + 1) :=
    ssw_sigma_prod fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hUVσ : σ 1 (m ^ 2) = σ 1 (U ^ 2) * σ 1 (R ^ 2) := by
    rw [hUR, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)
  have hσU0 := (sigma_pos 1 _ (pow_ne_zero 2 hU0)).ne'
  have hσR0 := (sigma_pos 1 _ (pow_ne_zero 2 hR0)).ne'
  have hvalU : padicValNat q (σ 1 (U ^ 2)) = W := by
    rw [hUs, ssw_val_prod hq]
  have hval := ssw_val_mul hq hσU0 hσR0
  rw [← hUVσ, ssw_total_val h hq hN hqm, hvalU] at hval
  refine ⟨by omega, ?_⟩
  have hqR : q ^ (a - W) ∣ σ 1 (R ^ 2) := (ssw_pow_dvd_iff hq hσR0).mpr (by omega)
  have hdef := sigma_sq_lt h hq hN hqm
  rw [hUVσ, hUR, mul_pow U R 2] at hdef
  have hboundU : U ^ 2 ≤ σ 1 (U ^ 2) := by
    rw [hUs]
    exact ssw_prod_sq_le A
  have hdefR : σ 1 (R ^ 2) < 2 * R ^ 2 := by
    have hlt : U ^ 2 * σ 1 (R ^ 2) < U ^ 2 * (2 * R ^ 2) := by
      calc
        U ^ 2 * σ 1 (R ^ 2) ≤ σ 1 (U ^ 2) * σ 1 (R ^ 2) :=
          Nat.mul_le_mul_right _ hboundU
        _ < 2 * (U ^ 2 * R ^ 2) := hdef
        _ = U ^ 2 * (2 * R ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hlt
  calc
    q ^ (a - W) ≤ σ 1 (R ^ 2) := Nat.le_of_dvd (Nat.pos_of_ne_zero hσR0) hqR
    _ < 2 * R ^ 2 := hdefR
    _ ≤ 2 * X ^ 4 := by
      have hRX := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hX0) 2) hRd
      have hle := Nat.pow_le_pow_left hRX 2
      rw [← pow_mul] at hle
      exact Nat.mul_le_mul_left 2 hle

/-- The rows `p ^ 2 + p + 1` of the primes of `u` outside `b * h` carry at most `a` factors
`q` in total.
No published source was checked; novelty not verified. -/
theorem sender_weight_le {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) :
    (∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))),
        padicValNat q (p ^ 2 + p + 1)) ≤ a :=
  (ssw_weight_bounds h hq hN hqm hT hu).1

/-- For every odd perfect `N`: `q ^ a < 2 * (b * h) ^ 4 * q ^ W`, with `W` the total `q`-adic
valuation of the rows `p ^ 2 + p + 1` of the primes `p` of `u` outside `b * h`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_mul_pow_sender_weight {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) :
    q ^ a < 2 * (b * (m / (u * b))) ^ 4 * q ^
      (∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))),
        padicValNat q (p ^ 2 + p + 1)) := by
  let X := b * (m / (u * b))
  let W := ∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ X), padicValNat q (p ^ 2 + p + 1)
  obtain ⟨hle, hlt⟩ : W ≤ a ∧ q ^ (a - W) < 2 * X ^ 4 :=
    ssw_weight_bounds h hq hN hqm hT hu
  change q ^ a < 2 * X ^ 4 * q ^ W
  calc
    q ^ a = q ^ (a - W) * q ^ W := by rw [← pow_add, Nat.sub_add_cancel hle]
    _ < 2 * X ^ 4 * q ^ W := Nat.mul_lt_mul_of_pos_right hlt (pow_pos hq.pos W)

/-- If the sender rows carry at most `a - c` factors `q`, then `q ^ c < 2 * (b * h) ^ 4`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_sender_weight_add_le {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) {c : ℕ}
    (hW : (∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))),
        padicValNat q (p ^ 2 + p + 1)) + c ≤ a) :
    q ^ c < 2 * (b * (m / (u * b))) ^ 4 := by
  let W := ∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))),
    padicValNat q (p ^ 2 + p + 1)
  change W + c ≤ a at hW
  have hc : c ≤ a - W := by omega
  have hpower : q ^ c ≤ q ^ (a - W) :=
    Nat.le_of_dvd (pow_pos hq.pos _) (pow_dvd_pow q hc)
  exact hpower.trans_lt (ssw_weight_bounds h hq hN hqm hT hu).2

/-- On the branch `m ≤ q ^ a`: `q ^ a < 32 * b ^ 8 * q ^ W`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_mul_pow_sender_weight_of_le_special_pow {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u)
    (hle : m ≤ q ^ a) :
    q ^ a < 32 * b ^ 8 * q ^
      (∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))),
        padicValNat q (p ^ 2 + p + 1)) := by
  let X := b * (m / (u * b))
  let W := ∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ X), padicValNat q (p ^ 2 + p + 1)
  have hk := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  have hx : X ^ 4 ≤ (b * (2 * b)) ^ 4 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left b hk.le) 4
  change q ^ a < 32 * b ^ 8 * q ^ W
  calc
    q ^ a < 2 * X ^ 4 * q ^ W := special_pow_lt_mul_pow_sender_weight h hq hN hqm hT hu
    _ ≤ 2 * (b * (2 * b)) ^ 4 * q ^ W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hx)
    _ = 32 * b ^ 8 * q ^ W := by ring

end OddPerfect

#print axioms OddPerfect.sender_weight_le
#print axioms OddPerfect.special_pow_lt_mul_pow_sender_weight
#print axioms OddPerfect.special_pow_lt_of_sender_weight_add_le
#print axioms OddPerfect.special_pow_lt_mul_pow_sender_weight_of_le_special_pow
