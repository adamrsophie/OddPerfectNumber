import OddPerfect.RowSieve
import OddPerfect.RowLastSevenSixtyNine
import OddPerfect.EisensteinRowSupport
import OddPerfect.StrongRowBlocks
import OddPerfect.ThreeFreeParity

/-!
# Rows divisible by the square of 769: a prime factor at least 31

No natural number `x` has `x^2 + x + 1 = 3^a * 7^b * 13^c * 19^d * 769^e` with `e` at least 2.
The condition on `e` is needed: `360^2 + 360 + 1 = 13^2 * 769`.

Proof: in the Eisenstein integers `x - ω` is one of twelve elements of norm 1 or 3 times
powers of elements of norm 7, 13, 19 and 769 or their conjugates. The staged sieve of
`OddPerfect.RowSieve`, evaluated by the kernel with nine stages up to the period 2304, leaves
two mirror frames with the exponents of 7 and 19 zero, the exponent of 13 equal to 2 modulo
2304 and the exponent of 769 equal to 1 modulo 1152. These are excluded by
`OddPerfect.RowLastSevenSixtyNine`.

Consequences: a row sum `x^2 + x + 1` divisible by the square of 769 has a prime factor `r`
with `r` at least 31, `r` equal to 1 modulo 3 and `r` different from 769. For an odd perfect
number with special prime 769 whose ordinary square root is at most the special prime power,
the square row of level 1174183 has such a prime, and its exponent in the number is at
least 4. This last statement is a branch result: the bound on the square root is a hypothesis.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

open QuadraticAlgebra Eis

namespace RowSieve

namespace SevenSixtyNine


/-- Conjugate of `w.1 + w.2 ω`. -/
def conjZ (w : ℤ × ℤ) : ℤ × ℤ := (w.1 - w.2, -w.2)

/-- The twelve elements of norm 1 or 3 (units, and units times `1 - ω`). -/
def heads : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1),
    (1, -1), (-1, 1), (1, 2), (-1, -2), (-2, -1), (2, 1)]

/-- Elements of norm 7, 13, 19 and 769. -/
def primes769 : List (ℤ × ℤ) := [(3, 1), (4, 1), (5, 2), (32, 15)]

/-- The sixteen choices of conjugates. -/
def orients : List (List Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b =>
    [false, true].flatMap fun c => [false, true].map fun d => [a, b, c, d]

/-- Stages `(k, m1, ms)` for 769: periods 6, 12, 36, 72, 144, 288, 576, 1152, 2304. The
moduli are `4 * 7 * 9`, `8 * 13`, `19 * 27 * 37`, `5 * 16 * 73`, `32`, `17 * 64 * 97`,
`128 * 193 * 577`, `256 * 1153` and `512 * 769`. -/
def stages769 : List (ℕ × ℕ × List ℕ) :=
  [(6, 252, []), (2, 104, []), (3, 18981, []), (2, 5840, []), (2, 32, []),
    (2, 105536, []), (2, 14254208, []), (2, 295168, []), (2, 393728, [])]

/-- The elements of a frame for 769: conjugates where `o` says so. -/
def frameEls769 (o : List Bool) : List (ℤ × ℤ) :=
  List.zipWith (fun w b => if b then conjZ w else w) primes769 o

/-- The classes left at period 2304 in one frame for 769: the first three exponents are zero
(only without conjugate) or positive, the exponent at 769 is at least 2. -/
def classes769 (h : ℤ × ℤ) (o : List Bool) : List (List ℕ) :=
  finalClasses h (frameEls769 o) 1 stages769
    (initClasses (List.zipWith (fun b z => !b && z) o [true, true, true, false]) [1, 1, 1, 2])

/-- The frames for 769 with the head `h` that keep a class, with their classes. -/
def leftovers769 (h : ℤ × ℤ) : List (List Bool × List (List ℕ)) :=
  (orients.map fun o => (o, classes769 h o)).filter fun t => !t.2.isEmpty

/-- All moduli of the stages for 769 are periodic, in every frame. -/
def valid769 : Bool := orients.all fun o => validStages (frameEls769 o) [1, 1, 1, 2] 1 stages769

/-- Kernel evaluation: the stage moduli for 769 are periodic in all sixteen frames. -/
theorem valid769_eq : valid769 = true := by
  decide +kernel

/-- Kernel evaluation: with the head `(1, 0)` one frame keeps two classes. -/
theorem leftovers769_0 : leftovers769 (1, 0) =
    [([false, false, false, true], [[0, 2, 0, 1153], [0, 2, 0, 2305]])] := by
  decide +kernel

/-- Kernel evaluation: with the head `(-1, 0)` one frame keeps two classes. -/
theorem leftovers769_1 : leftovers769 (-1, 0) =
    [([false, true, false, false], [[0, 2, 0, 1153], [0, 2, 0, 2305]])] := by
  decide +kernel

/-- Kernel evaluation: with the head `(0, 1)` no frame keeps a class. -/
theorem leftovers769_2 : leftovers769 (0, 1) = [] := by
  decide +kernel

/-- Kernel evaluation: with the head `(0, -1)` no frame keeps a class. -/
theorem leftovers769_3 : leftovers769 (0, -1) = [] := by
  decide +kernel

/-- Kernel evaluation: with the head `(-1, -1)` no frame keeps a class. -/
theorem leftovers769_4 : leftovers769 (-1, -1) = [] := by
  decide +kernel

/-- Kernel evaluation: with the head `(1, 1)` no frame keeps a class. -/
theorem leftovers769_5 : leftovers769 (1, 1) = [] := by
  decide +kernel

/-- Kernel evaluation: with the head `(1, -1)` no frame keeps a class. -/
theorem leftovers769_6 : leftovers769 (1, -1) = [] := by
  decide +kernel

/-- Kernel evaluation: with the head `(-1, 1)` no frame keeps a class. -/
theorem leftovers769_7 : leftovers769 (-1, 1) = [] := by
  decide +kernel

/-- Kernel evaluation: with the head `(1, 2)` no frame keeps a class. -/
theorem leftovers769_8 : leftovers769 (1, 2) = [] := by
  decide +kernel

/-- Kernel evaluation: with the head `(-1, -2)` no frame keeps a class. -/
theorem leftovers769_9 : leftovers769 (-1, -2) = [] := by
  decide +kernel

/-- Kernel evaluation: with the head `(-2, -1)` no frame keeps a class. -/
theorem leftovers769_10 : leftovers769 (-2, -1) = [] := by
  decide +kernel

/-- Kernel evaluation: with the head `(2, 1)` no frame keeps a class. -/
theorem leftovers769_11 : leftovers769 (2, 1) = [] := by
  decide +kernel

end SevenSixtyNine

end RowSieve

open RowSieve RowSieve.SevenSixtyNine

private lemma rss_nrm_pow (w : Eis) (n : ℕ) : nrm (w ^ n) = nrm w ^ n := by
  induction n with
  | zero => simp only [pow_zero, nrm_one]
  | succ n ih => simp only [pow_succ, nrm_mul, ih]

private lemma rss_associate {v w : Eis} {q : ℤ} (hq : q ≠ 0) (hv : nrm v = q)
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

private lemma rss_toEis_conj (w : ℤ × ℤ) : toEis (conjZ w) = star (toEis w) := by
  ext
  · change w.1 - w.2 = (star (toEis w)).re
    simp only [re_star, toEis]
    ring
  · calc
      (toEis (conjZ w)).im = -(toEis w).im := rfl
      _ = (star (toEis w)).im := by rw [im_star]

private def rss_pick (w : ℤ × ℤ) (o : Bool) : Eis :=
  toEis (if o then conjZ w else w)

private lemma rss_nrm_pick {w : ℤ × ℤ} {q : ℕ} (o : Bool) (hw : nrm (toEis w) = q) :
    nrm (rss_pick w o) = q := by
  cases o
  · exact hw
  · change nrm (toEis (conjZ w)) = _
    rw [rss_toEis_conj, nrm_star, hw]

private lemma rss_nrm_mul_pick {A : Eis} {w : ℤ × ℤ} {k q : ℕ} (o : Bool) (j : ℕ)
    (hA : nrm A = k) (hw : nrm (toEis w) = q) :
    nrm (A * rss_pick w o ^ j) = ((k * q ^ j : ℕ) : ℤ) := by
  rw [nrm_mul, rss_nrm_pow, hA, rss_nrm_pick o hw, Nat.cast_mul, Nat.cast_pow]

private lemma rss_split {x M : ℤ} {A θ : Eis} {q j k : ℕ} {w : ℤ × ℤ}
    (hq : q.Prime) (hq3 : q ≠ 3) (hw : nrm (toEis w) = q)
    (hA : nrm A = k) (hnd : ¬ q ∣ k) (hθ : nrm θ = M * (q : ℤ) ^ j)
    (hx : (⟨x, -1⟩ : Eis) = A * θ) :
    ∃ (v : Eis) (o : Bool), nrm v = M ∧ (j = 0 → o = false) ∧
      (⟨x, -1⟩ : Eis) = (A * rss_pick w o ^ j) * v := by
  by_cases hj : j = 0
  · refine ⟨θ, false, ?_, fun _ => rfl, ?_⟩
    · simpa only [hj, pow_zero, mul_one] using hθ
    · simpa only [hj, pow_zero, mul_one] using hx
  have hnrow : nrm ⟨x, -1⟩ = (k : ℤ) * M * (q : ℤ) ^ j := by
    rw [hx, nrm_mul, hA, hθ, mul_assoc]
  obtain ⟨ρ, θ₀, hnρ, _, hrow⟩ :=
    exists_root_pow_mul_of_row hq hq3 x j (by omega) ((k : ℤ) * M) hnrow
  have hpρ : Prime ρ := prime_of_nrm_prime (by rw [hnρ]; simpa using hq)
  have hndA : ¬ ρ ∣ A := by
    rintro ⟨v, hv⟩
    have hd : (q : ℤ) ∣ (k : ℤ) := ⟨nrm v, by rw [← hA, hv, nrm_mul, hnρ]⟩
    exact hnd (by exact_mod_cast hd)
  have hd : ρ ^ j ∣ A * θ := ⟨θ₀, hx.symm.trans hrow⟩
  have hdθ : ρ ^ j ∣ θ := by
    solve_by_elim [Prime.pow_dvd_of_dvd_mul_left]
  obtain ⟨v, hv⟩ := hdθ
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hn : (q : ℤ) ^ j * nrm v = (q : ℤ) ^ j * M := by
    calc
      (q : ℤ) ^ j * nrm v = nrm θ := by rw [hv, nrm_mul, rss_nrm_pow, hnρ]
      _ = (q : ℤ) ^ j * M := hθ.trans (mul_comm _ _)
  have hnv := mul_left_cancel₀ (pow_ne_zero j hq0) hn
  have hpw : Prime (toEis w) := prime_of_nrm_prime (by rw [hw]; simpa using hq)
  obtain ⟨u, hu, horient⟩ := rss_associate hq0 hw hnρ hpw
  obtain ⟨o, ho⟩ : ∃ o : Bool, ρ = u * rss_pick w o := by
    rcases horient with h | h
    · exact ⟨false, h⟩
    · refine ⟨true, ?_⟩
      change ρ = u * toEis (conjZ w)
      rw [rss_toEis_conj]
      exact h
  refine ⟨u ^ j * v, o, ?_, fun h => (hj h).elim, ?_⟩
  · rw [nrm_mul, rss_nrm_pow, hu, one_pow, one_mul, hnv]
  · rw [hx, hv, ho, mul_pow]
    ac_rfl

private lemma rss_row_shape {x : ℤ} {a b c d e : ℕ}
    (hn : nrm ⟨x, -1⟩ = 3 ^ a * 7 ^ b * 13 ^ c * 19 ^ d * 769 ^ e) :
    ∃ (θ : Eis) (o1 o2 o3 o4 : Bool), nrm θ = (3 : ℤ) ^ a ∧
      (b = 0 → o1 = false) ∧ (c = 0 → o2 = false) ∧ (d = 0 → o3 = false) ∧
      (⟨x, -1⟩ : Eis) = θ * rss_pick (3, 1) o1 ^ b * rss_pick (4, 1) o2 ^ c *
        rss_pick (5, 2) o3 ^ d * rss_pick (32, 15) o4 ^ e := by
  have h7 : Nat.Prime 7 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  have h769 : Nat.Prime 769 := by norm_num
  have hn7 : nrm (toEis (3, 1)) = (7 : ℤ) := by decide
  have hn13 : nrm (toEis (4, 1)) = (13 : ℤ) := by decide
  have hn19 : nrm (toEis (5, 2)) = (19 : ℤ) := by decide
  have hn769 : nrm (toEis (32, 15)) = (769 : ℤ) := by decide
  obtain ⟨θ₁, o4, hθ₁, _, hr₁⟩ :=
    rss_split (k := 1) h769 (by decide) hn769 nrm_one (by decide) hn
      (show (⟨x, -1⟩ : Eis) = 1 * ⟨x, -1⟩ by rw [one_mul])
  simp only [one_mul] at hr₁
  have ha₁ : nrm (rss_pick (32, 15) o4 ^ e) = ((769 ^ e : ℕ) : ℤ) := by
    rw [rss_nrm_pow, rss_nrm_pick (q := 769) o4 hn769, Nat.cast_pow]
  have hd₁ : ¬ 19 ∣ 769 ^ e :=
    fun hd => (by decide : ¬ (19 : ℕ) ∣ 769) (h19.dvd_of_dvd_pow hd)
  obtain ⟨θ₂, o3, hθ₂, h3, hr₂⟩ :=
    rss_split h19 (by decide) hn19 ha₁ hd₁ hθ₁ hr₁
  have ha₂ := rss_nrm_mul_pick (q := 19) o3 d ha₁ hn19
  have hd₂ : ¬ 13 ∣ 769 ^ e * 19 ^ d := by
    intro hd
    rcases (Nat.Prime.dvd_mul h13).mp hd with h | h
    · exact (by decide : ¬ (13 : ℕ) ∣ 769) (h13.dvd_of_dvd_pow h)
    · exact (by decide : ¬ (13 : ℕ) ∣ 19) (h13.dvd_of_dvd_pow h)
  obtain ⟨θ₃, o2, hθ₃, h2, hr₃⟩ :=
    rss_split h13 (by decide) hn13 ha₂ hd₂ hθ₂ hr₂
  have ha₃ := rss_nrm_mul_pick (q := 13) o2 c ha₂ hn13
  have hd₃ : ¬ 7 ∣ 769 ^ e * 19 ^ d * 13 ^ c := by
    intro hd
    rcases (Nat.Prime.dvd_mul h7).mp hd with h | h
    · rcases (Nat.Prime.dvd_mul h7).mp h with h | h
      · exact (by decide : ¬ (7 : ℕ) ∣ 769) (h7.dvd_of_dvd_pow h)
      · exact (by decide : ¬ (7 : ℕ) ∣ 19) (h7.dvd_of_dvd_pow h)
    · exact (by decide : ¬ (7 : ℕ) ∣ 13) (h7.dvd_of_dvd_pow h)
  obtain ⟨θ, o1, hθ, h1, hr⟩ := rss_split h7 (by decide) hn7 ha₃ hd₃ hθ₃ hr₃
  refine ⟨θ, o1, o2, o3, o4, hθ, h1, h2, h3, ?_⟩
  rw [hr]
  ac_rfl

private lemma rss_theta_complete {θ : Eis} (hθ : nrm θ = 1 ∨ nrm θ = 3) :
    ∃ h ∈ heads, θ = toEis h := by
  rcases hθ with h | h
  · rcases eq_of_nrm_eq_one h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(1, 0), by decide, rfl⟩
    · exact ⟨(-1, 0), by decide, rfl⟩
    · exact ⟨(0, 1), by decide, rfl⟩
    · exact ⟨(0, -1), by decide, rfl⟩
    · exact ⟨(-1, -1), by decide, rfl⟩
    · exact ⟨(1, 1), by decide, rfl⟩
  · rcases eq_of_nrm_eq_three h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(1, 2), by decide, rfl⟩
    · exact ⟨(-1, -2), by decide, rfl⟩
    · exact ⟨(-2, -1), by decide, rfl⟩
    · exact ⟨(2, 1), by decide, rfl⟩
    · exact ⟨(1, -1), by decide, rfl⟩
    · exact ⟨(-1, 1), by decide, rfl⟩

private lemma rss_nine_not_dvd (x : ℕ) : ¬ 9 ∣ x ^ 2 + x + 1 := by
  intro h
  have hx : x ≡ x % 9 [MOD 9] := by
    change x % 9 = (x % 9) % 9
    simp
  have hh := ((hx.pow 2).add hx).add (Nat.ModEq.refl 1)
  have hn : ∀ y : Fin 9, ((y : ℕ) ^ 2 + y + 1) % 9 ≠ 0 := by decide
  have he : ((x % 9) ^ 2 + x % 9 + 1) % 9 = (x ^ 2 + x + 1) % 9 := hh.symm
  exact hn ⟨x % 9, Nat.mod_lt _ (by decide)⟩ (he.trans (Nat.dvd_iff_mod_eq_zero.mp h))

private lemma rss_axis_bounds {n : ℕ} {o : Bool} (h : n = 0 → o = false) :
    (n = 0 ∧ (!o && true) = true) ∨ 1 ≤ n := by
  by_cases hn : n = 0
  · have ho := h hn
    subst o
    exact Or.inl ⟨hn, by decide⟩
  · exact Or.inr (by omega)

private lemma rss_frame_mem {os : List (List Bool)} {cs : List Bool → List (List ℕ)}
    {o : List Bool} {rs : List ℕ} (ho : o ∈ os) (hrs : rs ∈ cs o) :
    (o, cs o) ∈ (os.map fun t => (t, cs t)).filter (fun t => !t.2.isEmpty) := by
  have not_empty (xs : List (List ℕ)) (hr : rs ∈ xs) : (!xs.isEmpty) = true := by
    cases xs with
    | nil => cases hr
    | cons _ _ => rfl
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨o, ho, rfl⟩, not_empty (cs o) hrs⟩

private lemma rss_extract_frame {o t : List Bool} {xs : List (List ℕ)} {rs : List ℕ}
    {ls : List (List Bool × List (List ℕ))} (hp : (o, xs) ∈ ls) (hrs : rs ∈ xs)
    (ht : ls = [(t, [[0, 2, 0, 1153], [0, 2, 0, 2305]])]) :
    o = t ∧ (rs = [0, 2, 0, 1153] ∨ rs = [0, 2, 0, 2305]) := by
  rw [ht] at hp
  have he : (o, xs) = (t, [[0, 2, 0, 1153], [0, 2, 0, 2305]]) := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hp
  have hc : xs = [[0, 2, 0, 1153], [0, 2, 0, 2305]] := congrArg Prod.snd he
  rw [hc] at hrs
  exact ⟨congrArg Prod.fst he, by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hrs⟩

private lemma rss_surviving_frame {h : ℤ × ℤ} {o : List Bool} {xs : List (List ℕ)}
    {rs : List ℕ} (hh : h ∈ heads) (hp : (o, xs) ∈ leftovers769 h) (hrs : rs ∈ xs) :
    ((h = (1, 0) ∧ o = [false, false, false, true]) ∨
      (h = (-1, 0) ∧ o = [false, true, false, false])) ∧
      (rs = [0, 2, 0, 1153] ∨ rs = [0, 2, 0, 2305]) := by
  have empty {ls : List (List Bool × List (List ℕ))} (hm : (o, xs) ∈ ls)
      (he : ls = []) : False := by
    rw [he] at hm
    cases hm
  simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · obtain ⟨ho, hr⟩ :=
      rss_extract_frame hp hrs ((congrArg leftovers769 h0).trans leftovers769_0)
    exact ⟨Or.inl ⟨h0, ho⟩, hr⟩
  · obtain ⟨ho, hr⟩ :=
      rss_extract_frame hp hrs ((congrArg leftovers769 h1).trans leftovers769_1)
    exact ⟨Or.inr ⟨h1, ho⟩, hr⟩
  · exact (empty hp ((congrArg leftovers769 h2).trans leftovers769_2)).elim
  · exact (empty hp ((congrArg leftovers769 h3).trans leftovers769_3)).elim
  · exact (empty hp ((congrArg leftovers769 h4).trans leftovers769_4)).elim
  · exact (empty hp ((congrArg leftovers769 h5).trans leftovers769_5)).elim
  · exact (empty hp ((congrArg leftovers769 h6).trans leftovers769_6)).elim
  · exact (empty hp ((congrArg leftovers769 h7).trans leftovers769_7)).elim
  · exact (empty hp ((congrArg leftovers769 h8).trans leftovers769_8)).elim
  · exact (empty hp ((congrArg leftovers769 h9).trans leftovers769_9)).elim
  · exact (empty hp ((congrArg leftovers769 h10).trans leftovers769_10)).elim
  · exact (empty hp ((congrArg leftovers769 h11).trans leftovers769_11)).elim

private lemma rss_read_axes {b c d e r : ℕ} (hb : InClass 2304 1 b 0)
    (hc : InClass 2304 1 c 2) (hd : InClass 2304 1 d 0) (he : InClass 2304 2 e r)
    (hr : r = 1153 ∨ r = 2305) :
    b = 0 ∧ d = 0 ∧ c % 2304 = 2 ∧ e % 1152 = 1 := by
  simp only [InClass, Nat.ModEq] at hb hc hd he
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [← Nat.mod_mod_of_dvd e (by decide : 1152 ∣ 2304)]
  omega

private lemma rss_sieve {x : ℤ} {h : ℤ × ℤ} {o1 o2 o3 o4 : Bool} {b c d e : ℕ}
    (hh : h ∈ heads) (hb : b = 0 → o1 = false) (hc : c = 0 → o2 = false)
    (hd : d = 0 → o3 = false) (he : 2 ≤ e)
    (hx : (⟨x, -1⟩ : Eis) = toEis h * rss_pick (3, 1) o1 ^ b * rss_pick (4, 1) o2 ^ c *
      rss_pick (5, 2) o3 ^ d * rss_pick (32, 15) o4 ^ e) : False := by
  let o := [o1, o2, o3, o4]
  let ns := [b, c, d, e]
  let zs := List.zipWith (fun b z => !b && z) o [true, true, true, false]
  have ho : [o1, o2, o3, o4] ∈ orients := by
    cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> decide
  have hv : (orients.all fun t =>
      validStages (frameEls769 t) [1, 1, 1, 2] 1 stages769) = true := valid769_eq
  have hval := List.all_eq_true.mp hv o ho
  have hlo : ∀ l ∈ ([1, 1, 1, 2] : List ℕ), 1 ≤ l := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    omega
  have hst : ∀ s ∈ stages769, 1 ≤ s.1 ∧ 1 ≤ s.2.1 ∧ ∀ m ∈ s.2.2, 1 ≤ m := by
    intro s hs
    simp only [stages769, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, fun _ hm => by cases hm⟩
  have hns : ∀ i < ns.length,
      (ns.getD i 0 = 0 ∧ zs.getD i false = true) ∨
        ([1, 1, 1, 2] : List ℕ).getD i 0 ≤ ns.getD i 0 := by
    intro i hi
    change i < 4 at hi
    interval_cases i
    · exact rss_axis_bounds hb
    · exact rss_axis_bounds hc
    · exact rss_axis_bounds hd
    · exact Or.inr he
  have hprod : (⟨x, -1⟩ : Eis) =
      toEis h * (List.zipWith (fun w n => toEis w ^ n) (frameEls769 o) ns).prod := by
    change _ = toEis h * (rss_pick (3, 1) o1 ^ b * (rss_pick (4, 1) o2 ^ c *
      (rss_pick (5, 2) o3 ^ d * (rss_pick (32, 15) o4 ^ e * 1))))
    rw [hx, mul_one]
    ac_rfl
  obtain ⟨rs, hrs, _, haxes⟩ :=
    exists_class_of_eq_mul_prod (zs := zs) (ns := ns) hval rfl rfl rfl hlo hst hns hprod
  have hrs' : rs ∈ classes769 h o := hrs
  have hkeep : (o, classes769 h o) ∈ leftovers769 h := by
    unfold leftovers769
    exact rss_frame_mem (os := orients) (cs := classes769 h) (o := o) ho hrs'
  obtain ⟨hframe, hclass⟩ := rss_surviving_frame hh hkeep hrs'
  have hread : b = 0 ∧ d = 0 ∧ c % 2304 = 2 ∧ e % 1152 = 1 := by
    rcases hclass with rfl | rfl
    · exact rss_read_axes (r := 1153) (haxes 0 (by decide : 0 < 4)) (haxes 1 (by decide : 1 < 4))
        (haxes 2 (by decide : 2 < 4)) (haxes 3 (by decide : 3 < 4)) (Or.inl rfl)
    · exact rss_read_axes (r := 2305) (haxes 0 (by decide : 0 < 4)) (haxes 1 (by decide : 1 < 4))
        (haxes 2 (by decide : 2 < 4)) (haxes 3 (by decide : 3 < 4)) (Or.inr rfl)
  obtain ⟨hb0, hd0, hc2, he1⟩ := hread
  change (⟨x, -1⟩ : Eis) = toEis h * (List.zipWith (fun w n => toEis w ^ n)
    (frameEls769 [o1, o2, o3, o4]) [b, c, d, e]).prod at hprod
  rcases hframe with ⟨hhf, hof⟩ | ⟨hhf, hof⟩
  · change [o1, o2, o3, o4] = [false, false, false, true] at hof
    rw [hhf, hof, hb0, hd0] at hprod
    change (⟨x, -1⟩ : Eis) = (1 : Eis) * (⟨3, 1⟩ ^ (0 : ℕ) *
      (⟨4, 1⟩ ^ c * (⟨5, 2⟩ ^ (0 : ℕ) * (⟨17, -15⟩ ^ e * 1)))) at hprod
    exact row_ne_pow_mul_pow_sevensixtynine x c e hc2 he1 he (by
      simpa only [pow_zero, one_mul, mul_one] using hprod)
  · change [o1, o2, o3, o4] = [false, true, false, false] at hof
    rw [hhf, hof, hb0, hd0] at hprod
    change (⟨x, -1⟩ : Eis) = (-1 : Eis) * (⟨3, 1⟩ ^ (0 : ℕ) *
      (⟨3, -1⟩ ^ c * (⟨5, 2⟩ ^ (0 : ℕ) * (⟨32, 15⟩ ^ e * 1)))) at hprod
    exact row_ne_neg_pow_mul_pow_sevensixtynine x c e hc2 he1 he (by
      simpa only [pow_zero, one_mul, mul_one, neg_mul] using hprod)

private lemma rss_strip {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    ∃ e m : ℕ, e = n.factorization q ∧ n = q ^ e * m ∧ ¬ q ∣ m := by
  let e := n.factorization q
  obtain ⟨m, hm⟩ := (hq.pow_dvd_iff_le_factorization hn).mpr (le_refl e)
  refine ⟨e, m, rfl, hm, ?_⟩
  rintro ⟨k, hk⟩
  have hd : q ^ (e + 1) ∣ n := ⟨k, by rw [hm, hk, pow_succ, mul_assoc]⟩
  have hh := (hq.pow_dvd_iff_le_factorization hn).mp hd
  change e + 1 ≤ e at hh
  omega

private lemma rss_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  calc
    (∑ i ∈ Finset.range (2 + 1), p ^ i) = 1 + p + p ^ 2 := by
      norm_num [Finset.sum_range_succ]
    _ = p ^ 2 + p + 1 := by ac_rfl

private lemma rss_even_exponent {v k : ℕ} (hpos : 1 ≤ v) (heven : v = 2 * k)
    (hmod : v % 3 ≠ 2) : 4 ≤ v := by
  omega

/-- No natural number `x` has `x^2 + x + 1 = 3^a * 7^b * 13^c * 19^d * 769^e` with `e` at
least 2.
No published source was checked; novelty not verified. -/
theorem sq_add_add_one_ne_of_sevensixtynine_sq (x a b c d e : ℕ) (he : 2 ≤ e) :
    x ^ 2 + x + 1 ≠ 3 ^ a * 7 ^ b * 13 ^ c * 19 ^ d * 769 ^ e := by
  intro h
  have ha : a ≤ 1 := by
    by_contra hle
    have hd : (9 : ℕ) ∣ 3 ^ a := pow_dvd_pow 3 (by omega : 2 ≤ a)
    apply rss_nine_not_dvd x
    rw [h]
    exact (((hd.mul_right (7 ^ b)).mul_right (13 ^ c)).mul_right (19 ^ d)).mul_right (769 ^ e)
  have hcast : (x : ℤ) ^ 2 + x + 1 = (3 : ℤ) ^ a * 7 ^ b * 13 ^ c * 19 ^ d * 769 ^ e := by
    exact_mod_cast h
  have hn : nrm ⟨(x : ℤ), -1⟩ = (3 : ℤ) ^ a * 7 ^ b * 13 ^ c * 19 ^ d * 769 ^ e := by
    rw [nrm_mk, ← hcast]
    ring
  obtain ⟨θ, o1, o2, o3, o4, hθ, hb, hc, hd, hx⟩ := rss_row_shape hn
  have hθ' : nrm θ = 1 ∨ nrm θ = 3 := by
    rcases (by omega : a = 0 ∨ a = 1) with h0 | h1
    · exact Or.inl (by simpa only [h0, pow_zero] using hθ)
    · exact Or.inr (by simpa only [h1, pow_one] using hθ)
  obtain ⟨head, hh, rfl⟩ := rss_theta_complete hθ'
  exact rss_sieve (o4 := o4) hh hb hc hd he hx

/-- A row sum divisible by the square of 769 has a prime divisor that is at least 31, is 1
modulo 3 and is not 769.
No published source was checked; novelty not verified. -/
theorem exists_prime_dvd_sq_add_add_one_of_sevensixtynine_sq_dvd {x : ℕ}
    (h : 769 ^ 2 ∣ x ^ 2 + x + 1) :
    ∃ r, r.Prime ∧ r ∣ x ^ 2 + x + 1 ∧ 31 ≤ r ∧ r % 3 = 1 ∧ r ≠ 769 := by
  let n := x ^ 2 + x + 1
  change 769 ^ 2 ∣ n at h
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hq : Nat.Prime 769 := by norm_num
  have tail_ne_zero {n m u : ℕ} (h0 : n ≠ 0) (hf : n = u * m) : m ≠ 0 := by
    intro hz
    exact h0 (by simpa only [hz, mul_zero] using hf)
  have tail_dvd {n m u : ℕ} (hf : n = u * m) : m ∣ n :=
    ⟨u, hf.trans (mul_comm _ _)⟩
  obtain ⟨e, n1, heq, h1, h769⟩ := rss_strip hq hn
  have he : 2 ≤ e := by
    rw [heq]
    exact (hq.pow_dvd_iff_le_factorization hn).mp h
  have hn1 := tail_ne_zero hn h1
  obtain ⟨d, n2, _, h2, h19⟩ := rss_strip (by norm_num : Nat.Prime 19) hn1
  have hn2 := tail_ne_zero hn1 h2
  obtain ⟨c, n3, _, h3, h13⟩ := rss_strip (by norm_num : Nat.Prime 13) hn2
  have hn3 := tail_ne_zero hn2 h3
  obtain ⟨b, n4, _, h4, h7⟩ := rss_strip (by norm_num : Nat.Prime 7) hn3
  obtain ⟨a, n5, _, h5, hthree⟩ := rss_strip Nat.prime_three (tail_ne_zero hn3 h4)
  have hne : n5 ≠ 1 := by
    intro hlast
    apply sq_add_add_one_ne_of_sevensixtynine_sq x a b c d e he
    change n = _
    rw [h1, h2, h3, h4, h5, hlast, mul_one]
    ac_rfl
  have hd54 := tail_dvd h5
  have hd53 := hd54.trans (tail_dvd h4)
  have hd52 := hd53.trans (tail_dvd h3)
  have hd51 := hd52.trans (tail_dvd h2)
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
  have hrn : r ∣ n := hrd.trans (hd51.trans (tail_dvd h1))
  have hr3 : r ≠ 3 := by rintro rfl; exact hthree hrd
  have hr7 : r ≠ 7 := by rintro rfl; exact h7 (hrd.trans hd54)
  have hr13 : r ≠ 13 := by rintro rfl; exact h13 (hrd.trans hd53)
  have hr19 : r ≠ 19 := by rintro rfl; exact h19 (hrd.trans hd52)
  have hr769 : r ≠ 769 := by rintro rfl; exact h769 (hrd.trans hd51)
  have hr1 : r % 3 = 1 := OPNThreeFree.target_mod_three (p := x) hr hr3 (by
    rw [show 1 + x + x ^ 2 = n by dsimp [n]; ac_rfl]
    exact hrn)
  have hr31 : 31 ≤ r := by
    by_contra hlt
    have hsmall : ∀ s : Fin 31, (s : ℕ).Prime → (s : ℕ) % 3 = 1 →
        (s : ℕ) ≠ 7 → (s : ℕ) ≠ 13 → (s : ℕ) ≠ 19 → False := by decide
    exact hsmall ⟨r, by omega⟩ hr hr1 hr7 hr13 hr19
  exact ⟨r, hr, hrn, hr31, hr1, hr769⟩

/-- If an exact square row sum of an odd perfect number is divisible by the square of 769,
the sum and the number have a common prime divisor that is at least 31, is 1 modulo 3 and is
not 769.
No published source was checked; novelty not verified. -/
theorem exists_prime_dvd_of_square_row_sevensixtynine_sq {N p : ℕ} (h : OddPerfect N)
    (hp : p.Prime) (he : N.factorization p = 2) (hd : 769 ^ 2 ∣ p ^ 2 + p + 1) :
    ∃ r, r.Prime ∧ r ∣ N ∧ r ∣ p ^ 2 + p + 1 ∧ 31 ≤ r ∧ r % 3 = 1 ∧ r ≠ 769 := by
  obtain ⟨r, hr, hrd, hr31, hr1, hr769⟩ :=
    exists_prime_dvd_sq_add_add_one_of_sevensixtynine_sq_dvd hd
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
  rw [he, rss_sigma_sq hp, h.sigma_eq] at hrow
  have hrN : r ∣ N := by
    rcases (Nat.Prime.dvd_mul hr).mp (hrd.trans hrow) with h2 | hn
    · have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2
      omega
    · exact hn
  exact ⟨r, hr, hrN, hrd, hr31, hr1, hr769⟩

/-- If 769 is the special prime and the ordinary square root is at most the special prime
power, an exact square row at a prime two modulo three has row sum divisible by
`769 ^ 1174183` and shares with the odd perfect number a prime that is at least 31, is 1
modulo 3, is not 769 and has exponent at least 4 in the number.
No published source was checked; novelty not verified. -/
theorem exists_row_and_prime_sevensixtynine_of_le_special_pow {N a m : ℕ}
    (h : OddPerfect N) (hN : N = 769 ^ a * m ^ 2) (hm : ¬ 769 ∣ m) (hle : m ≤ 769 ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ p % 3 = 2 ∧
      769 ^ 1174183 ∣ p ^ 2 + p + 1 ∧
      ∃ r, r.Prime ∧ r ∣ N ∧ r ∣ p ^ 2 + p + 1 ∧ 31 ≤ r ∧ r % 3 = 1 ∧ r ≠ 769 ∧
        4 ≤ N.factorization r := by
  obtain ⟨p, hp, he, hp3, hd⟩ :=
    exists_row_sevensixtynine_pow_1174183_dvd_of_le_special_pow h hN hm hle
  have hd' : 769 ^ 2 ∣ p ^ 2 + p + 1 := (pow_dvd_pow 769 (by decide : 2 ≤ 1174183)).trans hd
  obtain ⟨r, hr, hrN, hrd, hr31, hr1, hr769⟩ :=
    exists_prime_dvd_of_square_row_sevensixtynine_sq h (Nat.prime_of_mem_primeFactors hp) he hd'
  have hm0 : m ≠ 0 := by
    intro hz
    exact h.ne_zero (by rw [hN, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
  have hp0 : (769 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have hrq : ¬ r ∣ 769 := fun hdq =>
    hr769 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 769)).mp hdq)
  have hz : (769 ^ a).factorization r = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hdq => hrq (hr.dvd_of_dvd_pow hdq))
  have hsq : (m ^ 2).factorization r = 2 * m.factorization r := by
    rw [pow_two, Nat.factorization_mul hm0 hm0, Finsupp.add_apply, two_mul]
  have hev : N.factorization r = 2 * m.factorization r := by
    rw [hN, Nat.factorization_mul hp0 (pow_ne_zero 2 hm0), Finsupp.add_apply, hz, zero_add, hsq]
  have hpos : 1 ≤ N.factorization r :=
    (hr.pow_dvd_iff_le_factorization h.ne_zero).mp (by simpa only [pow_one] using hrN)
  have hrmod := factorization_mod_three_ne_two_of_not_three_dvd h
    (not_three_dvd_of_special_sevensixtynine h hN hm) hr hrN hr1
  exact ⟨p, hp, he, hp3, hd, r, hr, hrN, hrd, hr31, hr1, hr769,
    rss_even_exponent hpos hev hrmod⟩

end OddPerfect

#print axioms OddPerfect.sq_add_add_one_ne_of_sevensixtynine_sq
#print axioms OddPerfect.exists_prime_dvd_sq_add_add_one_of_sevensixtynine_sq_dvd
#print axioms OddPerfect.exists_prime_dvd_of_square_row_sevensixtynine_sq
#print axioms OddPerfect.exists_row_and_prime_sevensixtynine_of_le_special_pow
