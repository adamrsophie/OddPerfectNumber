import OddPerfect.SpecialSquareRow
import OddPerfect.SpecialThirteenRow
import OddPerfect.LargePrimes

/-!
# A checked table for the square rows at a special prime

Setting: N = q^a m^2 odd perfect with special prime q, q minus 1 equal to three times a power
of two. A row p^e below the square of its power of q is a square row p^2 with p below q^v,
q^v the exact power of q in p^2 + p + 1, so p is one of the two roots of x^2 + x + 1 modulo
q^v. This module gives a checker for a table of the levels: each entry holds the next digit of
one root in base q and a certificate for each of the two roots (kept, a root at the next
level, even, a base 2 Fermat witness, or a divisor). A prime at a checked level is one of the
kept roots. For a kept root a second check gives a prime factor of p^2 + p + 1 above a bound
whose cube is not 1 modulo q; the row of such a prime has no factor q. A weighted product
inequality gives q^a < m under its hypotheses (weights for every row and a row without a
factor q that costs more than their product); it is used to contradict m ≤ q^a when no row
lies above a table. On its own q^a < m is not proved.

The module holds the checker and its soundness; tables are data of other modules. Statements
about a hypothetical odd perfect number; no special prime is excluded. No published source
was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect.SquareRowTable

/-- Value of a digit list in base `q`, least significant digit first, as the pair
`(q ^ length, value)`. -/
def rootState (q : ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], T, r => (T, r)
  | d :: ds, T, r => rootState q ds (T * q) (r + d * T)

/-- One certificate for a root `x` modulo `T`. Code 0: kept. Code 1: `x` is a root modulo
`T * q`. Code 2: even and not 2. Code 4: base 2 Fermat witness. Any other code is a divisor
strictly between 1 and `x`. -/
def certOK (q T x c : ℕ) : Bool :=
  if c = 0 then true
  else if c = 1 then (x * x + x + 1) % (T * q) == 0
  else if c = 2 then x % 2 == 0 && x != 2
  else if c = 4 then x != 2 && RowEngine.powModW x (Nat.log2 x / 4 + 1) 2 (x - 1) 1 != 1
  else decide (1 < c) && decide (c < x) && x % c == 0

/-- The levels of a block, from the state `(T, r)` with `T = q ^ v` and `r` the root at
level `v`. Each entry is the next digit and the certificates of the two roots. -/
def blockAux (q : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (d, c0, c1) :: rest, T, r =>
      decide (d < q) && (((r + d * T) * (r + d * T) + (r + d * T) + 1) % (T * q) == 0) &&
        certOK q (T * q) (r + d * T) c0 && certOK q (T * q) (T * q - 1 - (r + d * T)) c1 &&
        blockAux q rest (T * q) (r + d * T)

/-- The kept roots of a block with their levels. -/
def keptAux (q : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _, _ => []
  | (d, c0, c1) :: rest, v, T, r =>
      (if c0 = 0 then [(v + 1, r + d * T)] else []) ++
        ((if c1 = 0 then [(v + 1, T * q - 1 - (r + d * T))] else []) ++
          keptAux q rest (v + 1) (T * q) (r + d * T))

/-- The block check after the digits `pre`. -/
def blockOK (q : ℕ) (pre : List ℕ) (chunk : List (ℕ × ℕ × ℕ)) : Bool :=
  decide ((rootState q pre 1 0).2 < (rootState q pre 1 0).1) &&
    blockAux q chunk (rootState q pre 1 0).1 (rootState q pre 1 0).2

/-- The kept roots of a block after the digits `pre`. -/
def keptRoots (q : ℕ) (pre : List ℕ) (chunk : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  keptAux q chunk pre.length (rootState q pre 1 0).1 (rootState q pre 1 0).2

/-- The forced prime check for a root `x` modulo `T`: the cofactor of `T * c` in
`x ^ 2 + x + 1` is prime to `q`, has a cube other than 1 modulo `q` and has no divisor from 2
to `B`. -/
def forcedOK (q B T x c : ℕ) : Bool :=
  (x * x + x + 1) % (T * c) == 0 && (x * x + x + 1) / (T * c) % q != 0 &&
    ((x * x + x + 1) / (T * c)) ^ 3 % q != 1 &&
    (List.range (B + 1)).all (fun f => decide (f < 2) || (x * x + x + 1) / (T * c) % f != 0)

/-- The root at level `v` given by the digits `ds`, or the other root when `conj` is true. -/
def rootAt (q : ℕ) (ds : List ℕ) (v : ℕ) (conj : Bool) : ℕ :=
  if conj then (rootState q (ds.take v) 1 0).1 - 1 - (rootState q (ds.take v) 1 0).2
  else (rootState q (ds.take v) 1 0).2

/-- The weight of `p` in a list of pairs (prime, weight); 1 when `p` is not listed. -/
def weightOf (ws : List (ℕ × ℕ)) (p : ℕ) : ℕ := (ws.lookup p).getD 1

private lemma sqt_rootState_fst (q : ℕ) (ds : List ℕ) (T r : ℕ) :
    (rootState q ds T r).1 = T * q ^ ds.length := by
  induction ds generalizing T r with
  | nil =>
    change T = T * q ^ 0
    rw [pow_zero, mul_one]
  | cons d ds ih =>
    rw [rootState, ih, List.length_cons, pow_succ]
    ac_rfl

private lemma sqt_prime_cast_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm

private lemma sqt_fermat {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    RowEngine.powModW p (Nat.log2 p / 4 + 1) 2 (p - 1) 1 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hlog : p < 2 ^ (Nat.log2 p + 1) := by
    exact Nat.lt_log2_self
  have hf : p - 1 < 16 ^ (Nat.log2 p / 4 + 1) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
    exact (lt_of_le_of_lt (Nat.sub_le p 1) hlog).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
  have hz : ((2 : ℕ) : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (sqt_prime_cast_ne_zero Nat.prime_two hp hp2.symm)
  have hmod : Nat.ModEq p (2 ^ (p - 1)) 1 :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa only [Nat.cast_pow, Nat.cast_one] using hz)
  rw [RowEngine.powModW_eq p _ 2 (p - 1) 1 hf, one_mul]
  change 2 ^ (p - 1) % p = 1 % p at hmod
  rwa [Nat.mod_eq_of_lt hp.one_lt] at hmod

private lemma sqt_cert_eq_zero {q T p v c : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization q = v) (hT : T = q ^ v)
    (hok : certOK q T p c = true) : c = 0 := by
  by_contra hc
  by_cases h1 : c = 1
  · simp only [certOK, hc, eq_true h1, ↓reduceIte] at hok
    have hd : q ^ (v + 1) ∣ p ^ 2 + p + 1 := by
      rw [pow_succ, ← hT, pow_two]
      exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hok)
    have hle := (hq.pow_dvd_iff_le_factorization (by omega : p ^ 2 + p + 1 ≠ 0)).mp hd
    omega
  by_cases h2 : c = 2
  · simp only [certOK, hc, h1, eq_true h2, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero hok.1
    exact hok.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  by_cases h4 : c = 4
  · simp only [certOK, hc, h1, h2, eq_true h4, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, bne_iff_ne] at hok
    exact hok.2 (sqt_fermat hp hok.1)
  simp only [certOK, hc, h1, h2, h4, ↓reduceIte] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨hc1, hcp⟩, hmod⟩ := hok
  rcases hp.eq_one_or_self_of_dvd c (Nat.dvd_of_mod_eq_zero hmod) with he | he <;> omega

private lemma sqt_mem_keptAux {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (chunk : List (ℕ × ℕ × ℕ)) {p v : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization q = v) (hlt : p < q ^ v) :
    ∀ (T r v0 : ℕ), T = q ^ v0 → r < T → blockAux q chunk T r = true →
      v0 < v → v ≤ v0 + chunk.length → (v, p) ∈ keptAux q chunk v0 T r := by
  induction chunk with
  | nil =>
    intro _ _ _ _ _ _ hv0 hv1
    simp only [List.length_nil, Nat.add_zero] at hv1
    omega
  | cons entry rest ih =>
    intro T r v0 hT hr hok hv0 hv1
    obtain ⟨d, c0, c1⟩ := entry
    simp only [blockAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hd, hmod⟩, hc0⟩, hc1⟩, htail⟩ := hok
    have hT' : T * q = q ^ (v0 + 1) := by rw [hT, pow_succ]
    have hr' : r + d * T < T * q := by
      calc
        r + d * T < T + d * T := Nat.add_lt_add_right hr _
        _ = (d + 1) * T := by ring
        _ ≤ T * q := by
          rw [mul_comm T q]
          exact Nat.mul_le_mul_right T (by omega)
    by_cases hlevel : v = v0 + 1
    · rw [hlevel] at hv hlt ⊢
      have hroot : q ^ (v0 + 1) ∣ (r + d * T) ^ 2 + (r + d * T) + 1 := by
        rw [← hT', pow_two]
        exact Nat.dvd_of_mod_eq_zero hmod
      have hdiv : q ^ (v0 + 1) ∣ p ^ 2 + p + 1 :=
        (hq.pow_dvd_iff_le_factorization (by omega : p ^ 2 + p + 1 ≠ 0)).mpr hv.ge
      have hrq : r + d * T < q ^ (v0 + 1) := hT' ▸ hr'
      rcases eq_or_add_add_one_eq_of_prime_pow_dvd hq hq3 hroot hdiv hrq hlt with he | he
      · rw [he] at hp hv ⊢
        have hc := sqt_cert_eq_zero hq hp hv hT' hc0
        simp only [keptAux, eq_true hc, ↓reduceIte]
        exact List.mem_append.mpr (Or.inl (by simp))
      · have he' : p = T * q - 1 - (r + d * T) := by omega
        rw [he'] at hp hv ⊢
        have hc := sqt_cert_eq_zero hq hp hv hT' hc1
        simp only [keptAux, eq_true hc, ↓reduceIte]
        exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (by simp))))
    · simp only [List.length_cons] at hv1
      have hmem := ih (T * q) (r + d * T) (v0 + 1) hT' hr' htail (by omega) (by omega)
      rw [keptAux]
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hmem)))

/-- A prime below its exact row power at a checked block level is listed among the kept roots.
No published source was checked; novelty not verified. -/
theorem mem_keptRoots_of_blockOK {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) {pre : List ℕ}
    {chunk : List (ℕ × ℕ × ℕ)} (hok : blockOK q pre chunk = true) {p v : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization q = v) (hlt : p < q ^ v) (hv0 : pre.length < v)
    (hv1 : v ≤ pre.length + chunk.length) : (v, p) ∈ keptRoots q pre chunk := by
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hT : (rootState q pre 1 0).1 = q ^ pre.length := by
    rw [sqt_rootState_fst, one_mul]
  exact sqt_mem_keptAux hq hq3 chunk hp hv hlt _ _ _ hT hok.1 hok.2 hv0 hv1

private lemma sqt_cube_mod_of_prime_dvd {q : ℕ} (hq : q.Prime) (w : ℕ) :
    w ≠ 0 → (∀ s, s.Prime → s ∣ w → s ^ 3 % q = 1) → w ^ 3 % q = 1 := by
  suffices h : ∀ b n : ℕ, n ≤ b → n ≠ 0 →
      (∀ s, s.Prime → s ∣ n → s ^ 3 % q = 1) → n ^ 3 % q = 1 by
    exact h w w (le_refl w)
  intro b
  induction b with
  | zero =>
    intro n hn hn0 _
    omega
  | succ b ih =>
    intro n hn hn0 hall
    by_cases hn1 : n = 1
    · rw [hn1, one_pow, Nat.mod_eq_of_lt hq.one_lt]
    let s := n.minFac
    have hs : s.Prime := Nat.minFac_prime hn1
    have hsd : s ∣ n := Nat.minFac_dvd n
    have hcubeS := hall s hs hsd
    obtain ⟨t, ht⟩ := hsd
    have ht0 : t ≠ 0 := by
      intro hz
      exact hn0 (by rw [ht, hz, mul_zero])
    have htn : t < n := by
      rw [ht]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hs.one_lt (Nat.pos_of_ne_zero ht0)
    have htd : t ∣ n := ⟨s, by rw [ht, mul_comm s t]⟩
    have hcubeT := ih t (by omega) ht0 (fun p hp hd => hall p hp (hd.trans htd))
    rw [ht, mul_pow, Nat.mul_mod, hcubeS, hcubeT, one_mul, Nat.mod_eq_of_lt hq.one_lt]

/-- A successful cofactor check forces a prime divisor above the trial bound, distinct from
`q`, whose cube is not congruent to one modulo `q`.
No published source was checked; novelty not verified. -/
theorem exists_prime_of_forcedOK {q B T x c : ℕ} (hq : q.Prime)
    (h : forcedOK q B T x c = true) :
    ∃ s, s.Prime ∧ B < s ∧ s ≠ q ∧ s ∣ x ^ 2 + x + 1 ∧ s ^ 3 % q ≠ 1 := by
  let w := (x * x + x + 1) / (T * c)
  simp only [forcedOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨hd, hqmod⟩, hcube⟩, hall⟩ := h
  change w % q ≠ 0 at hqmod
  change w ^ 3 % q ≠ 1 at hcube
  have hw : w ≠ 0 := fun hz => hqmod (by rw [hz, Nat.zero_mod])
  have hdw : w ∣ x ^ 2 + x + 1 := by
    have hmul : w * (T * c) = x * x + x + 1 :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
    exact ⟨T * c, by simpa only [pow_two] using hmul.symm⟩
  have hex : ∃ s, s.Prime ∧ s ∣ w ∧ s ^ 3 % q ≠ 1 := by
    by_contra hn
    apply hcube
    apply sqt_cube_mod_of_prime_dvd hq w hw
    intro s hs hsw
    by_contra hsc
    exact hn ⟨s, hs, hsw, hsc⟩
  obtain ⟨s, hs, hsw, hsc⟩ := hex
  have hB : B < s := by
    by_contra hle
    have hm := List.all_eq_true.mp hall s (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hm
    rcases hm with hslt | hmod
    · exact (not_lt_of_ge hs.two_le) hslt
    · exact hmod (Nat.mod_eq_zero_of_dvd hsw)
  refine ⟨s, hs, hB, ?_, hsw.trans hdw, hsc⟩
  rintro rfl
  exact hqmod (Nat.mod_eq_zero_of_dvd hsw)

private lemma sqt_dvd_three {d n k : ℕ} (hk : d ∣ 2 ^ k * 3) (hdn : d ∣ n) (hn : Odd n) :
    d ∣ 3 := by
  have hd : Odd d := Nat.not_even_iff_odd.mp fun ⟨i, hi⟩ =>
    hn.not_two_dvd_nat ((show 2 ∣ d from ⟨i, by omega⟩).trans hdn)
  have hc : Nat.Coprime (2 ^ k) d := (Nat.coprime_two_left.mpr hd).pow_left k
  exact hc.symm.dvd_of_dvd_mul_left hk

/-- If a prime's cube is not one modulo `q`, its even exponent row contributes no `q`
when `q` minus one is three times a power of two.
No published source was checked; novelty not verified. -/
theorem factorization_sigma_eq_zero_of_cube_ne_one {q k s e : ℕ} (hq : q.Prime)
    (hk : q - 1 = 2 ^ k * 3) (hs : s.Prime) (hcube : s ^ 3 % q ≠ 1) (he : Even e) :
    (σ 1 (s ^ e)).factorization q = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  by_cases hsq : s = q
  · subst s
    exact hq.coprime_iff_not_dvd.mp (coprime_sigma_prime_pow hq e).symm
  have : Fact q.Prime := ⟨hq⟩
  intro hd
  apply hcube
  have hz : (s : ZMod q) ^ 3 = 1 := by
    by_cases ho : orderOf (s : ZMod q) = 1
    · rw [orderOf_eq_one_iff.mp ho, one_pow]
    · have hi := (dvd_sigma_prime_pow_iff hs hq hsq).mp hd
      simp only [ho, ↓reduceIte] at hi
      have hqord := ZMod.orderOf_dvd_card_sub_one (sqt_prime_cast_ne_zero hs hq hsq)
      rw [hk] at hqord
      obtain ⟨t, ht⟩ := sqt_dvd_three hqord hi he.add_one
      rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
  have hmod : Nat.ModEq q (s ^ 3) 1 :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa only [Nat.cast_pow, Nat.cast_one] using hz)
  change s ^ 3 % q = 1 % q at hmod
  rwa [Nat.mod_eq_of_lt hq.one_lt] at hmod

private lemma sqt_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  calc
    (∑ i ∈ Finset.range (2 + 1), p ^ i) = 1 + p + p ^ 2 := by
      norm_num [Finset.sum_range_succ]
    _ = p ^ 2 + p + 1 := by ac_rfl

/-- An odd prime dividing the divisor sum of an exact square row also divides the odd perfect
number.
No published source was checked; novelty not verified. -/
theorem dvd_of_prime_dvd_square_row {N p s : ℕ} (h : OddPerfect N) (hp : p.Prime)
    (he : N.factorization p = 2) (hs : s.Prime) (hs2 : s ≠ 2) (hd : s ∣ p ^ 2 + p + 1) :
    s ∣ N := by
  have hprod := pow_mul_sigma_dvd h hp
  rw [he] at hprod
  have hrow : σ 1 (p ^ 2) ∣ 2 * N := (dvd_mul_left _ _).trans hprod
  rw [sqt_sigma_sq hp] at hrow
  have hc : Nat.Coprime s 2 := hs.coprime_iff_not_dvd.mpr fun hsD =>
    hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp hsD)
  exact hc.dvd_of_dvd_mul_left (hd.trans hrow)

private lemma sqt_ordinary {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p ∈ N.primeFactors) (hpq : p ≠ q) :
    p.Prime ∧ p ≠ 2 ∧ Even (N.factorization p) ∧ 0 < N.factorization p := by
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hpp := Nat.prime_of_mem_primeFactors hp
  refine ⟨hpp, fun h2 => h.not_two_dvd (h2 ▸ Nat.dvd_of_mem_primeFactors hp), ?_, ?_⟩
  · rw [hfac p hpq, Nat.factorization_pow]
    exact ⟨m.factorization p, by simp [two_mul]⟩
  · rw [← Nat.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

/-- An ordinary row below the square of its special prime power has exponent two, and its
prime is below that special prime power.
No published source was checked; novelty not verified. -/
theorem square_row_of_pow_lt {N q a m k p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k * 3)
    (hp : p ∈ N.primeFactors.erase q)
    (hlt : p ^ N.factorization p <
      q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q)) :
    N.factorization p = 2 ∧ p < q ^ (p ^ 2 + p + 1).factorization q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    intro heq
    have hpos : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
    omega
  obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
  obtain ⟨hpp, hp2, hev, hpos⟩ := sqt_ordinary h hq hN hqm hpN hpq
  have ho : orderOf (p : ZMod q) = N.factorization p + 1 := by
    by_contra hne
    exact (not_lt_of_ge hlt.le)
      (pow_two_mul_factorization_sigma_prime_pow_lt hpp hq hp2 hq2 hpq hev hpos hne)
  have hidx : N.factorization p + 1 ∣ q - 1 :=
    ho ▸ ZMod.orderOf_dvd_card_sub_one (sqt_prime_cast_ne_zero hpp hq hpq)
  rw [hk] at hidx
  have hdiv := sqt_dvd_three hidx (dvd_refl _) hev.add_one
  have hle := Nat.le_of_dvd (by decide : 0 < 3) hdiv
  have he : N.factorization p = 2 := by obtain ⟨j, hj⟩ := hev; omega
  rw [he, sqt_sigma_sq hpp, pow_mul'] at hlt
  exact ⟨he, (Nat.pow_lt_pow_iff_left two_ne_zero).mp hlt⟩

/-- Weighted ordinary row bounds force the special prime power below the square root of the
ordinary part when a row sending no factor of `q` outweighs the product of the weights.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_weights {N q a m s W : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (w : ℕ → ℕ)
    (hw : ∀ p ∈ N.primeFactors.erase q,
      q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q) ≤ w p * p ^ N.factorization p)
    (hW : ∏ p ∈ N.primeFactors.erase q, w p ≤ W) (hs : s ∈ N.primeFactors.erase q)
    (hs0 : (σ 1 (s ^ N.factorization s)).factorization q = 0) (hws : w s = 1)
    (hlt : W < s ^ N.factorization s) : q ^ a < m := by
  by_contra hcontra
  let u (p : ℕ) := if p = s then s ^ N.factorization s else 1
  have hrow (p : ℕ) (hp : p ∈ N.primeFactors.erase q) :
      u p * q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q) ≤
        w p * p ^ N.factorization p := by
    by_cases hps : p = s
    · subst p
      simp [u, hs0, hws]
    · simpa [u, hps] using hw p hp
  have hu : (∏ p ∈ N.primeFactors.erase q, u p) = s ^ N.factorization s := by
    simp only [u, Finset.prod_ite_eq', hs, ↓reduceIte]
  have hbound := prod_mul_special_pow_le_prod_mul_sq h hq hN hqm u w hrow
  rw [hu] at hbound
  have hm : m ^ 2 ≤ q ^ (2 * a) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (le_of_not_gt hcontra) 2
  exact (not_lt_of_ge (hbound.trans (Nat.mul_le_mul hW hm)))
    (Nat.mul_lt_mul_of_pos_right hlt (pow_pos hq.pos _))

private lemma sqt_weight_cons (ws : List (ℕ × ℕ)) (x c p : ℕ) :
    weightOf ((x, c) :: ws) p = if p = x then c else weightOf ws p := by
  by_cases h : p = x
  · subst p
    unfold weightOf
    rw [List.lookup_cons]
    simp
  · simp only [h, ↓reduceIte]
    unfold weightOf
    rw [List.lookup_cons]
    split
    · rename_i hb
      exfalso
      apply h
      exact beq_iff_eq.mp hb
    · rfl

/-- The product of the weights on a finite set is at most the product of all list weights
with each raised to at least one.
No published source was checked; novelty not verified. -/
theorem prod_weightOf_le (ws : List (ℕ × ℕ)) (O : Finset ℕ) :
    ∏ p ∈ O, weightOf ws p ≤ (ws.map (fun e => max 1 e.2)).prod := by
  induction ws generalizing O with
  | nil =>
    change (∏ _p ∈ O, (1 : ℕ)) ≤ 1
    simp
  | cons entry ws ih =>
    obtain ⟨x, c⟩ := entry
    change _ ≤ max 1 c * (ws.map (fun e => max 1 e.2)).prod
    by_cases hx : x ∈ O
    · have htail : (∏ p ∈ O.erase x, weightOf ((x, c) :: ws) p) =
          ∏ p ∈ O.erase x, weightOf ws p := by
        apply Finset.prod_congr rfl
        intro p hp
        simp only [sqt_weight_cons, (Finset.mem_erase.mp hp).1, ↓reduceIte]
      rw [← Finset.mul_prod_erase O (weightOf ((x, c) :: ws)) hx, htail]
      simp only [sqt_weight_cons, eq_self, ↓reduceIte]
      exact Nat.mul_le_mul (le_max_right _ _) (ih (O.erase x))
    · have heq : (∏ p ∈ O, weightOf ((x, c) :: ws) p) = ∏ p ∈ O, weightOf ws p := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpne : p ≠ x := fun he => hx (he ▸ hp)
        simp only [sqt_weight_cons, hpne, ↓reduceIte]
      rw [heq]
      simpa only [one_mul] using Nat.mul_le_mul (le_max_left 1 c) (ih O)

end OddPerfect.SquareRowTable

#print axioms OddPerfect.SquareRowTable.mem_keptRoots_of_blockOK
#print axioms OddPerfect.SquareRowTable.exists_prime_of_forcedOK
#print axioms OddPerfect.SquareRowTable.factorization_sigma_eq_zero_of_cube_ne_one
#print axioms OddPerfect.SquareRowTable.dvd_of_prime_dvd_square_row
#print axioms OddPerfect.SquareRowTable.square_row_of_pow_lt
#print axioms OddPerfect.SquareRowTable.special_pow_lt_of_weights
#print axioms OddPerfect.SquareRowTable.prod_weightOf_le
