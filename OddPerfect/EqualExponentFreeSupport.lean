import OddPerfect.EqualExponentSupport
import OddPerfect.EqualExponentRowBudget

/-!
# Equal exponents: row pieces free of the special prime and of the index prime

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, `l` is
an odd prime and every prime factor of `N` other than `q` has exponent `l - 1`. Write
`J = eulerIndex q a m` and `R_l(s) = ∑ i < l, s ^ i = σ(s ^ (l - 1))`.

Assume `l ∤ a + 1`. The landed `padicValNat_eulerIndex_index_add` gives `v_l(J) = l - 1`, so
`l ∣ J`. If `J` has at most five prime factors, then `J.primeFactors.erase l` has at most four.

Let `s` be a good source (a prime factor of `N` other than `q`) and `M` a divisor of `R_l(s)`
with `1 < M ≤ B < q` and `l ∤ M`. Every prime factor `r` of `M` divides `q ^ a J` (landed
`EqSupport.row_dvd`), differs from `q` (`r ≤ M < q`) and from `l`; so `r` is a prime factor
of `J` other than `l`. Pairwise coprime pieces have disjoint sets of prime factors; a piece
counts `2` with a witness (`EqCount.witnessOK`) and `1` otherwise. A total count of at least
`5` is a contradiction (`freeCheck_sound`).

`satCheck_sound` is the saturation form: a prefix of pieces of total count at least `4` is
walked once; then every prime `p < T` other than `s` and `l` that divides `N` would give one
more piece `R_l(p)` (or `R_l(p) / l` for `p ≡ 1 mod l`), a fifth slot.

Restricted to the family where every ordinary exponent equals `l - 1`; the special exponent and
the number of prime factors of the Euler index stay unbounded in general; the family is not
excluded. Restricted result; no published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect.FreeSupport

open OddPerfect.EqCount (weight witnessOK weight_le)
open OddPerfect.EqChain (gm dvd_sigma_of_gm)
open OddPerfect.EqSupport (Good row_dvd euler_frame)

/-! ## Computable checker -/

/-- The row `R_l(x) = (x ^ l - 1) / (x - 1)`, written for kernel evaluation. -/
def rowE (l x : ℕ) : ℕ := (x ^ l - 1) / (x - 1)

/-- One piece test: `1 < M ≤ B`, `l ∤ M`, `M` divides the row of `s`, `M` is coprime to the
product `P` of the earlier pieces, and the witness test. -/
def stepOK (l B P s M w : ℕ) : Bool :=
  decide (1 < M) && decide (M ≤ B) && M % l != 0 && gm s M l == 0 && Nat.gcd M P == 1 &&
    witnessOK M w

/-- Walk the pieces `(s, M, w)` from the state `(P, k)`; the final state, or `none` when a test
fails. -/
def freeWalk (l B : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ)
  | P, k, [] => some (P, k)
  | P, k, (s, M, w) :: rest =>
    if stepOK l B P s M w then freeWalk l B (P * M) (k + weight w) rest else none

/-- The certificate test: every piece passes and the total count is at least `5`. -/
def freeCheck (l B : ℕ) (pieces : List (ℕ × ℕ × ℕ)) : Bool :=
  match freeWalk l B 1 0 pieces with
  | some (_, k) => decide (5 ≤ k)
  | none => false

/-- Some `d` with `2 ≤ d < n` and `d < D` divides `n`. -/
def hasDiv (n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => (decide (2 ≤ d) && decide (d < n) && n % d == 0) || hasDiv n d

/-- The piece of a source `n` in the saturation test: `R_l(n) / l` for `n ≡ 1 mod l`, else
`R_l(n)`. -/
def satPiece (l n : ℕ) : ℕ :=
  bif n % l == 1 then rowE l n / l else rowE l n

/-- The saturation test for one `n`: `n < 2`, `n = s`, `n = l`, `n` has a small divisor, or the
piece of `n` passes against the product `P`. -/
def satOK (l s B P n : ℕ) : Bool :=
  decide (n < 2) || n == s || n == l || hasDiv n 45 || stepOK l B P n (satPiece l n) 0

/-- `f n` holds for every `n < T`. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

/-- The saturation certificate: the prefix walks to a count of at least `4`, and every `n < T`
passes `satOK`. -/
def satCheck (l s B T : ℕ) (pre : List (ℕ × ℕ × ℕ)) : Bool :=
  match freeWalk l B 1 0 pre with
  | some (P, k) => decide (4 ≤ k) && allBelow (satOK l s B P) T
  | none => false

/-! ## Elementary soundness -/

/-- Soundness of `hasDiv`: a prime has no small proper divisor. -/
theorem hasDiv_sound {n : ℕ} (hn : n.Prime) : ∀ D, hasDiv n D = true → False := by
  intro D
  induction D with
  | zero => simp [hasDiv]
  | succ d ih =>
    intro hd
    simp only [hasDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
    rcases hd with ⟨⟨h2, hlt⟩, hmod⟩ | hd
    · have := (Nat.prime_def_lt.mp hn).2 d hlt (Nat.dvd_of_mod_eq_zero hmod)
      omega
    · exact ih hd

/-- Soundness of `allBelow`. -/
theorem allBelow_sound {f : ℕ → Bool} : ∀ T, allBelow f T = true → ∀ n < T, f n = true := by
  intro T
  induction T with
  | zero => intro _ n hn; omega
  | succ t ih =>
    intro h n hn
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n t with hn' | hn'
    · exact ih h.2 n hn'
    · obtain rfl : n = t := by omega
      exact h.1

/-! ## Soundness -/

section Sound

variable {N q a m l B : ℕ}

/-- The meaning of a state `(P, k)`: `P ≠ 0`, every prime factor of `P` is a prime factor of
`J` other than `l`, and `k ≤ ω(P)`. -/
abbrev Holds (J l P k : ℕ) : Prop :=
  P ≠ 0 ∧ (∀ r ∈ P.primeFactors, r ∈ J.primeFactors.erase l) ∧ k ≤ P.primeFactors.card

/-- The start state holds. -/
theorem holds_one (J l : ℕ) : Holds J l 1 0 := ⟨one_ne_zero, by simp, by simp⟩

/-- In the family, `l ∤ a + 1` makes `l` a prime factor of the Euler index. Restricted to the family
where every ordinary exponent equals `l - 1`; the special exponent and the number of prime
factors of the Euler index stay unbounded in general; the family is not excluded. Restricted
result; no published source was checked; novelty not verified. -/
theorem index_mem_primeFactors (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1)
    (hla : ¬ l ∣ a + 1) : l ∈ (eulerIndex q a m).primeFactors := by
  have hv := padicValNat_eulerIndex_index_add h hq hN hqm hl hl2 hexp
  rw [Nat.padicValNat_def, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hla,
    add_zero] at hv
  have h3 : 3 ≤ l := by have := hl.two_le; omega
  have hJ0 : eulerIndex q a m ≠ 0 := by
    intro h0
    rw [h0, multiplicity_zero_right] at hv
    omega
  have hlJ : l ∣ eulerIndex q a m := by
    by_contra hd
    rw [multiplicity_eq_zero_of_not_dvd hd] at hv
    omega
  exact Nat.mem_primeFactors.mpr ⟨hl, hlJ, hJ0⟩

/-- A state with count at least `5` contradicts `ω(J) ≤ 5` when `l ∈ J.primeFactors`. -/
theorem false_of_holds {J : ℕ} (hmem : l ∈ J.primeFactors) (hJ : J.primeFactors.card ≤ 5)
    {P k : ℕ} (hs : Holds J l P k) (hk : 5 ≤ k) : False := by
  have h1 := Finset.card_le_card (show P.primeFactors ⊆ J.primeFactors.erase l from hs.2.1)
  rw [Finset.card_erase_of_mem hmem] at h1
  have := hs.2.2
  omega

/-- One accepted piece of a good source extends a state that holds. Restricted to the family where
every ordinary exponent equals `l - 1`; the special exponent and the number of prime factors of
the Euler index stay unbounded in general; the family is not excluded. Restricted result; no
published source was checked; novelty not verified. -/
theorem holds_step (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1)
    (hJ0 : eulerIndex q a m ≠ 0) (hB : B < q) {s P k M w : ℕ} (hs : Good N q s)
    (hst : stepOK l B P s M w = true) (hP : Holds (eulerIndex q a m) l P k) :
    Holds (eulerIndex q a m) l (P * M) (k + weight w) := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hst
  obtain ⟨⟨⟨⟨⟨hM1, hMB⟩, hMl⟩, hgm⟩, hcop⟩, hw⟩ := hst
  have hMrow : M ∣ q ^ a * eulerIndex q a m :=
    (dvd_sigma_of_gm hs.1 hl.one_lt.le hgm).trans (row_dvd h hq hN hqm hexp hs)
  have hM0 : M ≠ 0 := by omega
  have hcop' : Nat.Coprime M P := hcop
  refine ⟨mul_ne_zero hP.1 hM0, fun r hr => ?_, ?_⟩
  · rw [Nat.primeFactors_mul hP.1 hM0, Finset.mem_union] at hr
    rcases hr with hr | hr
    · exact hP.2.1 r hr
    · have hrP := Nat.prime_of_mem_primeFactors hr
      have hrM := Nat.dvd_of_mem_primeFactors hr
      have hrq : r ≠ q := by
        have := Nat.le_of_dvd (by omega) hrM
        omega
      have hrl : r ≠ l := by
        rintro rfl
        exact hMl (Nat.mod_eq_zero_of_dvd hrM)
      rcases (Nat.Prime.dvd_mul hrP).mp (hrM.trans hMrow) with h' | h'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hrP hq).mp (hrP.dvd_of_dvd_pow h')) hrq
      · exact Finset.mem_erase.mpr ⟨hrl, Nat.mem_primeFactors.mpr ⟨hrP, h', hJ0⟩⟩
  · rw [Nat.Coprime.primeFactors_mul hcop'.symm, Finset.card_union_of_disjoint
      hcop'.symm.disjoint_primeFactors]
    have := weight_le hM1 hw
    have := hP.2.2
    omega

/-- An accepted walk of pieces of good sources carries a state that holds to its final
state. Restricted to the family where every ordinary exponent equals `l - 1`;
the special exponent and the number of prime factors of the Euler index stay unbounded in
general; the family is not excluded. Restricted result; no published source was checked;
novelty not verified. -/
theorem holds_walk (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1)
    (hJ0 : eulerIndex q a m ≠ 0) (hB : B < q) :
    ∀ (c : List (ℕ × ℕ × ℕ)) (P k P' k' : ℕ), (∀ x ∈ c, Good N q x.1) →
      freeWalk l B P k c = some (P', k') → Holds (eulerIndex q a m) l P k →
      Holds (eulerIndex q a m) l P' k' := by
  intro c
  induction c with
  | nil =>
    intro P k P' k' _ hw hs
    simp only [freeWalk, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact hs
  | cons e rest ih =>
    obtain ⟨s, M, w⟩ := e
    intro P k P' k' hsrc hw hs
    simp only [freeWalk] at hw
    by_cases hst : stepOK l B P s M w = true
    · simp only [hst, ↓reduceIte] at hw
      exact ih (P * M) (k + weight w) P' k'
        (fun x hx => hsrc x (List.mem_cons.mpr (Or.inr hx))) hw
        (holds_step h hq hN hqm hl hexp hJ0 hB (hsrc (s, M, w) (List.mem_cons.mpr (Or.inl rfl)))
          hst hs)
    · simp [hst] at hw

/-- Soundness of an accepted free support certificate. In the family where every ordinary
exponent equals `l - 1`, with `l ∤ a + 1`, an Euler index with at most five prime factors and
a special prime above `B`, pieces of good sources accepted by `freeCheck` give a
contradiction. Restricted to the family where every ordinary exponent equals `l - 1`;
the special exponent and the number of prime factors of the Euler index stay unbounded in
general; the family is not excluded. Restricted result; no published source was checked;
novelty not verified. -/
theorem freeCheck_sound {N q a m l B : ℕ} {pieces : List (ℕ × ℕ × ℕ)} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1)
    (hla : ¬ l ∣ a + 1) (hJ : (eulerIndex q a m).primeFactors.card ≤ 5) (hB : B < q)
    (hsrc : ∀ x ∈ pieces, x.1.Prime ∧ x.1 ∣ N ∧ x.1 ≠ q)
    (hc : freeCheck l B pieces = true) : False := by
  have hmem := index_mem_primeFactors h hq hN hqm hl hl2 hexp hla
  have hJ0 : eulerIndex q a m ≠ 0 := (Nat.mem_primeFactors.mp hmem).2.2
  cases hw : freeWalk l B 1 0 pieces with
  | none => simp [freeCheck, hw] at hc
  | some r =>
    obtain ⟨P, k⟩ := r
    simp only [freeCheck, hw, decide_eq_true_eq] at hc
    exact false_of_holds hmem hJ
      (holds_walk h hq hN hqm hl hexp hJ0 hB pieces 1 0 P k hsrc hw (holds_one _ _)) hc

/-- Soundness of an accepted saturation certificate. In the family where every ordinary
exponent equals `l - 1`, with `l ∤ a + 1`, an Euler index with at most five prime factors and
a special prime above `B`: if the prefix pieces come from good sources and `satCheck` accepts,
then every prime factor `p ≠ q` of `N` is `s`, `l`, or at least `T`. The family is not
excluded. The special exponent and the number of prime factors of the Euler index stay
unbounded in general. Restricted result; no published source was checked; novelty not
verified. -/
theorem satCheck_sound {N q a m l B s T : ℕ} {pre : List (ℕ × ℕ × ℕ)} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1)
    (hla : ¬ l ∣ a + 1) (hJ : (eulerIndex q a m).primeFactors.card ≤ 5) (hB : B < q)
    (hsrc : ∀ x ∈ pre, x.1.Prime ∧ x.1 ∣ N ∧ x.1 ≠ q)
    (hc : satCheck l s B T pre = true) :
    ∀ p ∈ N.primeFactors, p ≠ q → p = s ∨ p = l ∨ T ≤ p := by
  intro p hp hpq
  by_cases hps : p = s
  · exact Or.inl hps
  by_cases hpl : p = l
  · exact Or.inr (Or.inl hpl)
  refine Or.inr (Or.inr ?_)
  rcases Nat.lt_or_ge p T with hpT | hpT
  · exfalso
    have hmem := index_mem_primeFactors h hq hN hqm hl hl2 hexp hla
    have hJ0 : eulerIndex q a m ≠ 0 := (Nat.mem_primeFactors.mp hmem).2.2
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpN := Nat.dvd_of_mem_primeFactors hp
    cases hw : freeWalk l B 1 0 pre with
    | none => simp [satCheck, hw] at hc
    | some r =>
      obtain ⟨P, k⟩ := r
      simp only [satCheck, hw, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hk, hall⟩ := hc
      have hHP := holds_walk h hq hN hqm hl hexp hJ0 hB pre 1 0 P k hsrc hw (holds_one _ _)
      have hsat := allBelow_sound T hall p hpT
      simp only [satOK, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hsat
      rcases hsat with (((h1 | h1) | h1) | h1) | h1
      · have := hpP.two_le
        omega
      · exact hps h1
      · exact hpl h1
      · exact hasDiv_sound hpP 45 h1
      · have hst := holds_step h hq hN hqm hl hexp hJ0 hB ⟨hpP, hpN, hpq⟩ h1 hHP
        have hw0 : weight 0 = 1 := rfl
        exact false_of_holds hmem hJ hst (by rw [hw0]; omega)
  · exact hpT

/-- The index prime is a good source when it lies below `q`. Restricted to the family where every
ordinary exponent equals `l - 1`; the special exponent and the number of prime factors of the
Euler index stay unbounded in general; the family is not excluded. Restricted result; no
published source was checked; novelty not verified. -/
theorem good_index (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1) (hlq : l < q) :
    Good N q l := by
  obtain ⟨-, hqa, hao, -⟩ := euler_frame h hq hN hqm
  refine ⟨hl, ?_, by omega⟩
  by_contra hlN
  exact not_all_exponents_eq_pred_prime h hq (hqa ▸ hao) hl hl2 hlN hexp

/-- An odd prime `t < q` dividing the row of a good source is a good source. Restricted to the
family where every ordinary exponent equals `l - 1`; the special exponent and the number of
prime factors of the Euler index stay unbounded in general; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem good_of_row (h : OddPerfect N) (hl : l.Prime)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1) {p t : ℕ}
    (hp : Good N q p) (ht : t.Prime) (ht2 : t ≠ 2) (htq : t < q) (hgm : gm p t l = 0) :
    Good N q t := by
  have hpN' : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2.1, h.ne_zero⟩
  exact ⟨ht, OPNStarter.force_prime h.perfect hp.1 (hexp p hpN' hp.2.2) ht ht2
    (dvd_sigma_of_gm hp.1 hl.one_lt.le hgm), by omega⟩

end Sound

end OddPerfect.FreeSupport

#print axioms OddPerfect.FreeSupport.hasDiv_sound
#print axioms OddPerfect.FreeSupport.allBelow_sound
#print axioms OddPerfect.FreeSupport.holds_one
#print axioms OddPerfect.FreeSupport.index_mem_primeFactors
#print axioms OddPerfect.FreeSupport.false_of_holds
#print axioms OddPerfect.FreeSupport.holds_step
#print axioms OddPerfect.FreeSupport.holds_walk
#print axioms OddPerfect.FreeSupport.freeCheck_sound
#print axioms OddPerfect.FreeSupport.satCheck_sound
#print axioms OddPerfect.FreeSupport.good_index
#print axioms OddPerfect.FreeSupport.good_of_row
