import OddPerfect.EisensteinRows

/-!
# A staged sieve for products in the Eisenstein integers

Setting: an element `x - ω` of the Eisenstein integers is a product `head * ∏ w_i ^ n_i` with
unknown exponents `n_i`. Modulo a natural number `m` the coefficient of `ω` of the product is
`-1`. If the powers of every `w_i` are periodic modulo `m` with period `L`, this is a condition
on the classes of the exponents modulo `L`. The checker of this module works by stages: the
classes at period `L0` are lifted to period `k * L0` and tested modulo the moduli of the stage.
The exponent zero is its own class. The theorem `exists_class_of_eq_mul_prod` says that the
classes of the exponents of an actual product are in the final list.

Arithmetic modulo `m` is done on pairs of residues (`emul`, `epow`), so the moduli need no
root of `X^2 + X + 1`. The checker is evaluated by the kernel in the modules that use it.
No published source was checked; novelty not verified.
-/

namespace OddPerfect

open QuadraticAlgebra Eis

namespace RowSieve

/-- Product in `(ℤ/m)[ω]`, `ω ^ 2 = -1 - ω`, on pairs of residues. -/
def emul (m : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  ((u.1 * v.1 + (m - 1) * (u.2 * v.2)) % m,
    (u.1 * v.2 + u.2 * v.1 + (m - 1) * (u.2 * v.2)) % m)

/-- Binary powering with fuel. -/
def epowAux (m : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, r => r
  | f + 1, u, e, r =>
    if e = 0 then r
    else epowAux m f (emul m u u) (e / 2) (if e % 2 = 1 then emul m r u else r)

/-- `u ^ e` in `(ℤ/m)[ω]`. -/
def epow (m : ℕ) (u : ℕ × ℕ) (e : ℕ) : ℕ × ℕ := epowAux m e u e (1 % m, 0)

/-- Residues modulo `m` of `w.1 + w.2 ω`. -/
def red (m : ℕ) (w : ℤ × ℤ) : ℕ × ℕ := ((w.1 % (m : ℤ)).toNat, (w.2 % (m : ℤ)).toNat)

/-- The powers `g * G ^ j` with the exponents `r + j * L0`, for `j < k`. -/
def axisOpts (m : ℕ) (G : ℕ × ℕ) (L0 : ℕ) : ℕ → ℕ × ℕ → ℕ → List ((ℕ × ℕ) × ℕ)
  | 0, _, _ => []
  | k + 1, g, r => (g, r) :: axisOpts m G L0 k (emul m g G) (r + L0)

/-- The lifts of the exponent class `r` of the element `w` from period `L0` to period
`k * L0`, each with its power of `w` modulo `m`. The class `0` is the exponent zero. -/
def liftOpts (m L0 k : ℕ) (w : ℤ × ℤ) (r : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  if r = 0 then [((1 % m, 0), 0)]
  else axisOpts m (epow m (red m w) L0) L0 k (epow m (red m w) r) r

/-- All choices of one option per axis whose product with `acc` has coefficient `m - 1` at
`ω`; a choice is reported as its list of exponents. -/
def sweep (m : ℕ) : List (List ((ℕ × ℕ) × ℕ)) → ℕ × ℕ → List ℕ → List (List ℕ)
  | [], acc, out => if acc.2 = m - 1 then [out.reverse] else []
  | opts :: rest, acc, out =>
    opts.flatMap fun o => sweep m rest (emul m acc o.1) (o.2 :: out)

/-- `acc * ∏ w_i ^ r_i` modulo `m`. -/
def valueAux (m : ℕ) : List (ℤ × ℤ) → List ℕ → ℕ × ℕ → ℕ × ℕ
  | w :: ws, r :: rs, acc => valueAux m ws rs (emul m acc (epow m (red m w) r))
  | _, _, acc => acc

/-- The test modulo `m`: the coefficient of `ω` in `head * ∏ w_i ^ r_i` is `-1`. -/
def test (m : ℕ) (head : ℤ × ℤ) (ws : List (ℤ × ℤ)) (rs : List ℕ) : Bool :=
  (valueAux m ws rs (red m head)).2 == m - 1

/-- Modulo `m` the powers of each `w_i` have period `L` from the exponent `lo_i` on. -/
def periodOK (m L : ℕ) : List (ℤ × ℤ) → List ℕ → Bool
  | w :: ws, lo :: los =>
    (epow m (red m w) (L + lo) == epow m (red m w) lo) && periodOK m L ws los
  | _, _ => true

/-- One stage: lift the classes from period `L0` to `k * L0`, keep those that pass the test
modulo `m1` (by a sweep) and modulo every member of `ms`. -/
def stage (head : ℤ × ℤ) (ws : List (ℤ × ℤ)) (L0 k m1 : ℕ) (ms : List ℕ)
    (surv : List (List ℕ)) : List (List ℕ) :=
  (surv.flatMap fun rs =>
    sweep m1 (List.zipWith (liftOpts m1 L0 k) ws rs) (red m1 head) []).filter
      fun rs => ms.all fun m => test m head ws rs

/-- The classes at period 1: exponent zero where allowed, else the least exponent. -/
def initClasses : List Bool → List ℕ → List (List ℕ)
  | z :: zs, lo :: los =>
    (initClasses zs los).flatMap fun rs => if z then [0 :: rs, lo :: rs] else [lo :: rs]
  | _, _ => [[]]

/-- The classes left after the stages `(k, m1, ms)`, started at period `L0`. -/
def finalClasses (head : ℤ × ℤ) (ws : List (ℤ × ℤ)) :
    ℕ → List (ℕ × ℕ × List ℕ) → List (List ℕ) → List (List ℕ)
  | _, [], surv => surv
  | L0, (k, m1, ms) :: rest, surv =>
    finalClasses head ws (k * L0) rest (stage head ws L0 k m1 ms surv)

/-- Every modulus of every stage is periodic at the period of its stage. -/
def validStages (ws : List (ℤ × ℤ)) (los : List ℕ) : ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | L0, (k, m1, ms) :: rest =>
    (m1 :: ms).all (fun m => periodOK m (k * L0) ws los) && validStages ws los (k * L0) rest

/-- The period after the stages. -/
def stagePeriod : ℕ → List (ℕ × ℕ × List ℕ) → ℕ
  | L0, [] => L0
  | L0, (k, _, _) :: rest => stagePeriod (k * L0) rest

/-- The element of the Eisenstein integers with the coordinates `w`. -/
def toEis (w : ℤ × ℤ) : Eis := ⟨w.1, w.2⟩

/-- The exponent `n` lies in the class `r` at period `L`, on an axis with least positive
exponent `lo`: the class `0` is the exponent zero. -/
def InClass (L lo n r : ℕ) : Prop := (r = 0 ∧ n = 0) ∨ (lo ≤ r ∧ lo ≤ n ∧ n ≡ r [MOD L])

private abbrev rsv_R (m : ℕ) (u : Eis) : ℕ × ℕ := red m (u.re, u.im)

private lemma rsv_coord {m b : ℕ} {a : ℤ} (h : a ≡ (b : ℤ) [ZMOD (m : ℤ)]) :
    (a % (m : ℤ)).toNat = b % m := by
  have h' : a % (m : ℤ) = ((b % m : ℕ) : ℤ) := by
    push_cast
    exact h
  exact congrArg Int.toNat h'

private lemma rsv_coord_mod {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    a ≡ ((a % (m : ℤ)).toNat : ℤ) [ZMOD (m : ℤ)] := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg a (by omega : (m : ℤ) ≠ 0))]
  change a % (m : ℤ) = (a % (m : ℤ)) % (m : ℤ)
  simp

private lemma rsv_neg_mod {m : ℕ} (hm : 1 ≤ m) :
    (-1 : ℤ) ≡ ((m - 1 : ℕ) : ℤ) [ZMOD (m : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨1, by omega⟩

private lemma rsv_R_one (m : ℕ) : rsv_R m 1 = (1 % m, 0) := by
  have h : ((1 : ℤ) % (m : ℤ)).toNat = 1 % m := rsv_coord (Int.ModEq.refl (1 : ℤ))
  apply Prod.ext
  · simpa only [rsv_R, red, re_one] using h
  · simp [rsv_R, red]

private lemma rsv_R_mul {m : ℕ} (hm : 1 ≤ m) (u v : Eis) :
    rsv_R m (u * v) = emul m (rsv_R m u) (rsv_R m v) := by
  have hr (z : Eis) := rsv_coord_mod hm z.re
  have hi (z : Eis) := rsv_coord_mod hm z.im
  have hc := rsv_neg_mod hm
  have hre : (u * v).re = u.re * v.re + (-1) * (u.im * v.im) := by
    rw [re_mul]
    ring
  have him : (u * v).im = u.re * v.im + u.im * v.re + (-1) * (u.im * v.im) := by
    rw [im_mul]
    ring
  apply Prod.ext
  · change ((u * v).re % (m : ℤ)).toNat =
      ((rsv_R m u).1 * (rsv_R m v).1 + (m - 1) * ((rsv_R m u).2 * (rsv_R m v).2)) % m
    apply rsv_coord
    rw [hre]
    simp only [Nat.cast_add, Nat.cast_mul]
    exact ((hr u).mul (hr v)).add (hc.mul ((hi u).mul (hi v)))
  · change ((u * v).im % (m : ℤ)).toNat =
      ((rsv_R m u).1 * (rsv_R m v).2 + (rsv_R m u).2 * (rsv_R m v).1 +
        (m - 1) * ((rsv_R m u).2 * (rsv_R m v).2)) % m
    apply rsv_coord
    rw [him]
    simp only [Nat.cast_add, Nat.cast_mul]
    exact (((hr u).mul (hi v)).add ((hi u).mul (hr v))).add (hc.mul ((hi u).mul (hi v)))

private lemma rsv_powAux {m : ℕ} (hm : 1 ≤ m) (f : ℕ) (u : Eis) (e : ℕ) (r : Eis)
    (h : e < 2 ^ f) : epowAux m f (rsv_R m u) e (rsv_R m r) = rsv_R m (r * u ^ e) := by
  induction f generalizing u e r with
  | zero =>
    rw [pow_zero] at h
    have he : e = 0 := by omega
    subst e
    simp [epowAux]
  | succ f ih =>
    by_cases he : e = 0
    · subst e
      simp [epowAux]
    · have hd : e / 2 < 2 ^ f := by
        rw [pow_succ] at h
        omega
      have hp : u ^ e = (u * u) ^ (e / 2) * u ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]
        exact congrArg (fun n : ℕ => u ^ n) (by omega)
      have ha : (if e % 2 = 1 then emul m (rsv_R m r) (rsv_R m u) else rsv_R m r) =
          rsv_R m (r * u ^ (e % 2)) := by
        rcases (by omega : e % 2 = 0 ∨ e % 2 = 1) with h0 | h1
        · simp [h0]
        · simp [h1, rsv_R_mul hm]
      simp only [epowAux, he, ↓reduceIte]
      rw [ha, ← rsv_R_mul hm, ih (u * u) (e / 2) (r * u ^ (e % 2)) hd, hp]
      exact congrArg (rsv_R m) (by
        rw [mul_assoc, mul_comm (u ^ (e % 2)) ((u * u) ^ (e / 2))])

private lemma rsv_pow {m : ℕ} (hm : 1 ≤ m) (u : Eis) (e : ℕ) :
    epow m (rsv_R m u) e = rsv_R m (u ^ e) := by
  have h : e < 2 ^ e := by
    induction e with
    | zero => norm_num
    | succ e ih =>
      rw [pow_succ]
      omega
  rw [epow, ← rsv_R_one m, rsv_powAux hm e u e 1 h, one_mul]

private lemma rsv_pow_red {m : ℕ} (hm : 1 ≤ m) (w : ℤ × ℤ) (e : ℕ) :
    epow m (red m w) e = rsv_R m (toEis w ^ e) :=
  rsv_pow hm (toEis w) e

private lemma rsv_period {m L lo r : ℕ} (hm : 1 ≤ m) (u : Eis)
    (h : rsv_R m (u ^ (L + lo)) = rsv_R m (u ^ lo)) (hr : lo ≤ r) (t : ℕ) :
    rsv_R m (u ^ (r + t * L)) = rsv_R m (u ^ r) := by
  have hstep (a : ℕ) (ha : lo ≤ a) : rsv_R m (u ^ (a + L)) = rsv_R m (u ^ a) := by
    obtain ⟨d, rfl⟩ : ∃ d, a = lo + d := ⟨a - lo, by omega⟩
    rw [show lo + d + L = L + lo + d by omega, pow_add u (L + lo) d, pow_add u lo d,
      rsv_R_mul hm, rsv_R_mul hm, h]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hstep (r + t * L) (by omega), ih]

private lemma rsv_row_im {m : ℕ} (hm : 1 ≤ m) (x : ℤ) :
    (rsv_R m (⟨x, -1⟩ : Eis)).2 = m - 1 := by
  have h := rsv_coord (rsv_neg_mod hm)
  rwa [Nat.mod_eq_of_lt (by omega : m - 1 < m)] at h

/- Positive classes store a representative at or below the actual exponent. -/
private def rsv_Classes (L : ℕ) : List ℕ → List ℕ → List ℕ → Prop
  | [], [], [] => True
  | lo :: los, n :: ns, r :: rs =>
    ((r = 0 ∧ n = 0) ∨ (lo ≤ r ∧ ∃ t : ℕ, n = r + t * L)) ∧ rsv_Classes L los ns rs
  | _, _, _ => False

private lemma rsv_classes_spec {L : ℕ} {los ns rs : List ℕ} (hc : rsv_Classes L los ns rs) :
    rs.length = ns.length ∧
      ∀ i < ns.length, InClass L (los.getD i 0) (ns.getD i 0) (rs.getD i 0) := by
  induction ns generalizing los rs with
  | nil =>
    cases los with
    | cons lo los => cases rs <;> simp [rsv_Classes] at hc
    | nil =>
      cases rs with
      | cons r rs => simp [rsv_Classes] at hc
      | nil =>
        refine ⟨rfl, ?_⟩
        intro i hi
        simp at hi
  | cons n ns ih =>
    cases los with
    | nil => cases rs <;> simp [rsv_Classes] at hc
    | cons lo los =>
      cases rs with
      | nil => simp [rsv_Classes] at hc
      | cons r rs =>
        obtain ⟨hh, ht⟩ := hc
        obtain ⟨hlen, hget⟩ := ih ht
        refine ⟨congrArg Nat.succ hlen, ?_⟩
        intro i hi
        cases i with
        | zero =>
          change InClass L lo n r
          rcases hh with ⟨hr, hn⟩ | ⟨hle, t, hn⟩
          · exact Or.inl ⟨hr, hn⟩
          · refine Or.inr ⟨hle, by omega, ?_⟩
            change n % L = r % L
            rw [hn, Nat.add_mod, Nat.mul_mod]
            simp
        | succ i => exact hget i (Nat.lt_of_succ_lt_succ hi)

private lemma rsv_value {m L : ℕ} (hm : 1 ≤ m) {ws : List (ℤ × ℤ)} {los ns rs : List ℕ}
    (acc : Eis) (hw : ws.length = ns.length) (hc : rsv_Classes L los ns rs)
    (hp : periodOK m L ws los = true) :
    valueAux m ws rs (rsv_R m acc) =
      rsv_R m (acc * (List.zipWith (fun w n => toEis w ^ n) ws ns).prod) := by
  induction ws generalizing los ns rs acc with
  | nil => simp [valueAux]
  | cons w ws ih =>
    cases ns with
    | nil => simp at hw
    | cons n ns =>
      cases los with
      | nil => cases rs <;> simp [rsv_Classes] at hc
      | cons lo los =>
        cases rs with
        | nil => simp [rsv_Classes] at hc
        | cons r rs =>
          obtain ⟨hh, ht⟩ := hc
          have hwt : ws.length = ns.length := Nat.succ.inj hw
          have hper : (epow m (red m w) (L + lo) = epow m (red m w) lo) ∧
              periodOK m L ws los = true := by
            simpa only [periodOK, Bool.and_eq_true, beq_iff_eq] using hp
          have hpow : rsv_R m (toEis w ^ r) = rsv_R m (toEis w ^ n) := by
            rcases hh with ⟨rfl, rfl⟩ | ⟨hle, t, hn⟩
            · rfl
            · have h := hper.1
              rw [rsv_pow_red hm w (L + lo), rsv_pow_red hm w lo] at h
              rw [hn]
              exact (rsv_period hm (toEis w) h hle t).symm
          calc
            _ = valueAux m ws rs (rsv_R m (acc * toEis w ^ n)) := by
              rw [valueAux, rsv_pow_red hm w r, hpow, rsv_R_mul hm]
            _ = _ := by
              rw [ih (acc * toEis w ^ n) hwt ht hper.2]
              simp only [List.zipWith, List.prod_cons, mul_assoc]

private lemma rsv_axis {m : ℕ} (hm : 1 ≤ m) (u : Eis) (L k r j : ℕ) (hj : j < k) :
    (rsv_R m (u ^ (r + j * L)), r + j * L) ∈
      axisOpts m (rsv_R m (u ^ L)) L k (rsv_R m (u ^ r)) r := by
  induction k generalizing r j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [axisOpts]
    | succ j =>
      have he : r + (j + 1) * L = r + L + j * L := by
        rw [Nat.succ_mul]
        omega
      rw [axisOpts, he]
      apply List.mem_cons_of_mem
      rw [← rsv_R_mul hm, ← pow_add]
      exact ih (r + L) j (by omega)

private lemma rsv_lift {m L k lo n r : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hlo : 1 ≤ lo)
    (w : ℤ × ℤ) (hc : (r = 0 ∧ n = 0) ∨ (lo ≤ r ∧ ∃ t : ℕ, n = r + t * L)) :
    ∃ r', ((r' = 0 ∧ n = 0) ∨ (lo ≤ r' ∧ ∃ t : ℕ, n = r' + t * (k * L))) ∧
      (epow m (red m w) r', r') ∈ liftOpts m L k w r := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨hr, t, ht⟩
  · refine ⟨0, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rw [rsv_pow_red hm w 0, pow_zero, rsv_R_one]
    simp [liftOpts]
  · let j := t % k
    have hj : j < k := Nat.mod_lt _ (by omega)
    have ht' : j + k * (t / k) = t := Nat.mod_add_div t k
    refine ⟨r + j * L, Or.inr ⟨by omega, t / k, ?_⟩, ?_⟩
    · calc
        n = r + t * L := ht
        _ = r + (j + k * (t / k)) * L := by rw [ht']
        _ = r + j * L + (t / k) * (k * L) := by ring
    · have hr0 : r ≠ 0 := by omega
      simp only [liftOpts, hr0, ↓reduceIte, rsv_pow_red hm w]
      exact rsv_axis hm (toEis w) L k r j hj

private lemma rsv_lift_lists {m L k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {ws : List (ℤ × ℤ)} {los ns rs : List ℕ} (hw : ws.length = ns.length)
    (hlo : ∀ lo ∈ los, 1 ≤ lo) (hc : rsv_Classes L los ns rs) :
    ∃ rs', rsv_Classes (k * L) los ns rs' ∧
      ∀ acc out, (valueAux m ws rs' acc).2 = m - 1 →
        out.reverse ++ rs' ∈ sweep m (List.zipWith (liftOpts m L k) ws rs) acc out := by
  induction ws generalizing los ns rs with
  | nil =>
    cases ns with
    | cons n ns => simp at hw
    | nil =>
      cases los with
      | cons lo los => cases rs <;> simp [rsv_Classes] at hc
      | nil =>
        cases rs with
        | cons r rs => simp [rsv_Classes] at hc
        | nil =>
          refine ⟨[], trivial, ?_⟩
          intro acc out h
          change acc.2 = m - 1 at h
          simp [sweep, h]
  | cons w ws ih =>
    cases ns with
    | nil => simp at hw
    | cons n ns =>
      cases los with
      | nil => cases rs <;> simp [rsv_Classes] at hc
      | cons lo los =>
        cases rs with
        | nil => simp [rsv_Classes] at hc
        | cons r rs =>
          obtain ⟨hh, ht⟩ := hc
          obtain ⟨r', hh', ho⟩ := rsv_lift hm hk (hlo lo (by simp)) w hh
          obtain ⟨rs', ht', hsw⟩ := ih (Nat.succ.inj hw)
            (fun l hl => hlo l (List.mem_cons_of_mem _ hl)) ht
          refine ⟨r' :: rs', ⟨hh', ht'⟩, ?_⟩
          intro acc out hv
          rw [List.zipWith, sweep]
          apply List.mem_flatMap.mpr
          refine ⟨(epow m (red m w) r', r'), ho, ?_⟩
          rw [valueAux] at hv
          simpa [List.reverse_cons, List.append_assoc] using
            hsw (emul m acc (epow m (red m w) r')) (r' :: out) hv

private lemma rsv_stage {head : ℤ × ℤ} {ws : List (ℤ × ℤ)} {los ns rs : List ℕ}
    {L k m1 : ℕ} {ms : List ℕ} {surv : List (List ℕ)} {x : ℤ}
    (hw : ws.length = ns.length) (hlo : ∀ lo ∈ los, 1 ≤ lo)
    (hk : 1 ≤ k) (hm1 : 1 ≤ m1) (hms : ∀ m ∈ ms, 1 ≤ m)
    (hp : ∀ m ∈ m1 :: ms, periodOK m (k * L) ws los = true)
    (hrs : rs ∈ surv) (hc : rsv_Classes L los ns rs)
    (hx : (⟨x, -1⟩ : Eis) = toEis head * (List.zipWith (fun w n => toEis w ^ n) ws ns).prod) :
    ∃ rs' ∈ stage head ws L k m1 ms surv, rsv_Classes (k * L) los ns rs' := by
  obtain ⟨rs', hc', hs⟩ := rsv_lift_lists hm1 hk hw hlo hc
  have hvalue (m : ℕ) (hm : 1 ≤ m) (hmem : m ∈ m1 :: ms) :
      (valueAux m ws rs' (red m head)).2 = m - 1 := by
    change (valueAux m ws rs' (rsv_R m (toEis head))).2 = m - 1
    rw [rsv_value hm (toEis head) hw hc' (hp m hmem), ← hx]
    exact rsv_row_im hm x
  refine ⟨rs', ?_, hc'⟩
  unfold stage
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_flatMap.mpr
    exact ⟨rs, hrs, hs (red m1 head) [] (hvalue m1 hm1 (by simp))⟩
  · apply List.all_eq_true.mpr
    intro m hm
    exact beq_iff_eq.mpr (hvalue m (hms m hm) (List.mem_cons_of_mem _ hm))

private lemma rsv_final {head : ℤ × ℤ} {ws : List (ℤ × ℤ)} {los ns : List ℕ} {x : ℤ}
    (hw : ws.length = ns.length) (hlo : ∀ lo ∈ los, 1 ≤ lo)
    (hx : (⟨x, -1⟩ : Eis) = toEis head * (List.zipWith (fun w n => toEis w ^ n) ws ns).prod)
    (stages : List (ℕ × ℕ × List ℕ)) (L : ℕ) (surv : List (List ℕ))
    (hst : ∀ s ∈ stages, 1 ≤ s.1 ∧ 1 ≤ s.2.1 ∧ ∀ m ∈ s.2.2, 1 ≤ m)
    (hval : validStages ws los L stages = true)
    (hc : ∃ rs ∈ surv, rsv_Classes L los ns rs) :
    ∃ rs ∈ finalClasses head ws L stages surv, rsv_Classes (stagePeriod L stages) los ns rs := by
  induction stages generalizing L surv with
  | nil => exact hc
  | cons s rest ih =>
    obtain ⟨k, m1, ms⟩ := s
    obtain ⟨hk, hm1, hms⟩ := hst (k, m1, ms) (by simp)
    have hv : (m1 :: ms).all (fun m => periodOK m (k * L) ws los) = true ∧
        validStages ws los (k * L) rest = true := by
      change ((m1 :: ms).all (fun m => periodOK m (k * L) ws los) &&
        validStages ws los (k * L) rest) = true at hval
      simpa only [Bool.and_eq_true] using hval
    obtain ⟨rs, hrs, hc⟩ := hc
    have hn := rsv_stage hw hlo hk hm1 hms (List.all_eq_true.mp hv.1) hrs hc hx
    exact ih (k * L) _ (fun s hs => hst s (List.mem_cons_of_mem _ hs)) hv.2 hn

private lemma rsv_init {zs : List Bool} {los ns : List ℕ}
    (hz : zs.length = ns.length) (hl : los.length = ns.length)
    (hlo : ∀ lo ∈ los, 1 ≤ lo)
    (hns : ∀ i < ns.length,
      (ns.getD i 0 = 0 ∧ zs.getD i false = true) ∨ los.getD i 0 ≤ ns.getD i 0) :
    ∃ rs ∈ initClasses zs los, rsv_Classes 1 los ns rs := by
  induction ns generalizing zs los with
  | nil =>
    cases zs with
    | cons z zs => simp at hz
    | nil =>
      cases los with
      | cons lo los => simp at hl
      | nil => exact ⟨[], by simp [initClasses], trivial⟩
  | cons n ns ih =>
    cases zs with
    | nil => simp at hz
    | cons z zs =>
      cases los with
      | nil => simp at hl
      | cons lo los =>
        obtain ⟨rs, hrs, hc⟩ := ih (Nat.succ.inj hz) (Nat.succ.inj hl)
          (fun l hl => hlo l (List.mem_cons_of_mem _ hl))
          (fun i hi => hns i.succ (Nat.succ_lt_succ hi))
        have hhead := hns 0 (by simp)
        change (n = 0 ∧ z = true) ∨ lo ≤ n at hhead
        by_cases hn : n = 0
        · have hpos := hlo lo (by simp)
          have hz' := (hhead.resolve_right (by omega)).2
          refine ⟨0 :: rs, ?_, ⟨Or.inl ⟨rfl, hn⟩, hc⟩⟩
          rw [initClasses]
          exact List.mem_flatMap.mpr ⟨rs, hrs, by simp [hz']⟩
        · have hle := hhead.resolve_left (fun hh => hn hh.1)
          refine ⟨lo :: rs, ?_, ⟨Or.inr ⟨le_rfl, n - lo, ?_⟩, hc⟩⟩
          · rw [initClasses]
            exact List.mem_flatMap.mpr ⟨rs, hrs, by cases z <;> simp⟩
          · rw [Nat.mul_one]
            omega

/-- The exponents of an actual Eisenstein product with coefficient negative one at ω belong
to classes in the final sieve list. No published source was checked; novelty not verified. -/
theorem exists_class_of_eq_mul_prod {head : ℤ × ℤ} {ws : List (ℤ × ℤ)} {zs : List Bool}
    {los ns : List ℕ} {stages : List (ℕ × ℕ × List ℕ)} {x : ℤ}
    (hval : validStages ws los 1 stages = true)
    (hw : ws.length = ns.length) (hz : zs.length = ns.length) (hl : los.length = ns.length)
    (hlo : ∀ lo ∈ los, 1 ≤ lo)
    (hst : ∀ s ∈ stages, 1 ≤ s.1 ∧ 1 ≤ s.2.1 ∧ ∀ m ∈ s.2.2, 1 ≤ m)
    (hns : ∀ i < ns.length,
      (ns.getD i 0 = 0 ∧ zs.getD i false = true) ∨ los.getD i 0 ≤ ns.getD i 0)
    (hx : (⟨x, -1⟩ : Eis) = toEis head * (List.zipWith (fun w n => toEis w ^ n) ws ns).prod) :
    ∃ rs ∈ finalClasses head ws 1 stages (initClasses zs los), rs.length = ns.length ∧
      ∀ i < ns.length,
        InClass (stagePeriod 1 stages) (los.getD i 0) (ns.getD i 0) (rs.getD i 0) := by
  obtain ⟨rs, hrs, hc⟩ :=
    rsv_final hw hlo hx stages 1 (initClasses zs los) hst hval (rsv_init hz hl hlo hns)
  exact ⟨rs, hrs, rsv_classes_spec hc⟩

end RowSieve

end OddPerfect

#print axioms OddPerfect.RowSieve.exists_class_of_eq_mul_prod
