import OddPerfect.SpecialShortRow

/-!
# Short rows: packing by valuation

Fix a prime q and an even exponent e ≥ 4 with q not dividing e + 1. Call a prime r short when
r^e < q^(2w), where w is the valuation of q in σ(r^e). If r is short, every smaller prime p
has a strictly smaller valuation of q in σ(p^e): the monomials p^i r^j of small degree would
otherwise be more than e + 1 distinct roots of X^(e + 1) = 1 modulo q^w. Hence k short primes
with the same exponent have valuations summing to at least k (k + 1) / 2. For e = 2 only a
weaker statement holds: below a short prime s at most one prime has valuation at least that
of s; at q = 61 the primes 13 and 47 are both short with valuation one. These are statements
about divisor sums of prime powers; no odd perfect number enters, and nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma srp_root_of_valuation {p q e w : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hw : w ≤ (σ 1 (p ^ e)).factorization q) : p ^ (e + 1) ≡ 1 [MOD q ^ w] := by
  have : Fact q.Prime := ⟨hq⟩
  have hfull : q ^ (σ 1 (p ^ e)).factorization q ∣ σ 1 (p ^ e) := by
    rw [Nat.factorization_def _ hq]
    exact pow_multiplicity_dvd _ _
  have hd := (pow_dvd_pow q hw).trans hfull
  have hpow : 1 ≤ p ^ (e + 1) := pow_pos hp.pos _
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' hpow).mpr
  rw [← sigma_prime_pow_mul_pred hp e]
  exact hd.mul_right _

private lemma srp_valuation_pos {p q e w : ℕ} (hp : 0 < p)
    (hshort : p ^ e < q ^ (2 * w)) : 0 < w := by
  by_contra hw
  have hw0 : w = 0 := by omega
  rw [hw0, mul_zero, pow_zero] at hshort
  have hp' : 0 < p ^ e := pow_pos hp e
  omega

private lemma srp_lt_of_short_power {p q h w : ℕ}
    (hshort : p ^ (2 * h) < q ^ (2 * w)) : p ^ h < q ^ w := by
  simp only [pow_mul'] at hshort
  by_contra hnot
  exact (not_lt_of_ge (Nat.pow_le_pow_left (le_of_not_gt hnot) 2)) hshort

private lemma srp_pow_difference {q x t : ℕ} (ht : q ∣ t) (n : ℕ) :
    ∃ c : ℕ, (x + t) ^ (n + 1) = x ^ (n + 1) + t * c ∧
      (c : ZMod q) = ((n + 1 : ℕ) : ZMod q) * (x : ZMod q) ^ n := by
  have ht0 := (ZMod.natCast_eq_zero_iff _ _).mpr ht
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, hcast⟩ := ih
    refine ⟨(x + t) * c + x ^ (n + 1), ?_, ?_⟩
    · rw [pow_succ (x + t) (n + 1), pow_succ x (n + 1), hc]
      ring
    · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, ht0, add_zero, hcast]
      rw [pow_succ (x : ZMod q) n]
      ring

private lemma srp_root_mod_prime {q w x d : ℕ} (hw : 0 < w)
    (hx : x ^ d ≡ 1 [MOD q ^ w]) : (x : ZMod q) ^ d = 1 := by
  have hm : x ^ d ≡ 1 [MOD q] := Nat.ModEq.of_dvd (dvd_pow_self q hw.ne') hx
  simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm

private lemma srp_lift_root_of_le {q w x y d : ℕ} (hq : q.Prime) (hd : ¬ q ∣ d)
    (hw : 0 < w) (hxy : x ≤ y) (hx : x ^ d ≡ 1 [MOD q ^ w])
    (hy : y ^ d ≡ 1 [MOD q ^ w]) (hmod : x ≡ y [MOD q]) : x ≡ y [MOD q ^ w] := by
  have : Fact q.Prime := ⟨hq⟩
  cases d with
  | zero => exact (hd (dvd_zero q)).elim
  | succ n =>
    let t := y - x
    have hyt : y = x + t := by dsimp [t]; omega
    have ht : q ∣ t := (Nat.modEq_iff_dvd' hxy).mp hmod
    obtain ⟨c, hc, hcast⟩ := srp_pow_difference ht n
    have hx0 : (x : ZMod q) ≠ 0 := by
      intro h0
      have hroot := srp_root_mod_prime hw hx
      rw [h0, zero_pow (Nat.succ_ne_zero n)] at hroot
      exact zero_ne_one hroot
    have hd0 : ((n + 1 : ℕ) : ZMod q) ≠ 0 :=
      fun h0 => hd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    have hc0 : ¬ q ∣ c := by
      intro hdiv
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      rw [hcast] at hz
      exact (mul_ne_zero hd0 (pow_ne_zero n hx0)) hz
    have hpow : x ^ (n + 1) ≤ y ^ (n + 1) := Nat.pow_le_pow_left hxy _
    have hyc : y ^ (n + 1) = x ^ (n + 1) + t * c := by
      calc
        _ = (x + t) ^ (n + 1) := congrArg (fun a => a ^ (n + 1)) hyt
        _ = _ := hc
    have hdiv : q ^ w ∣ t * c := by
      simpa only [hyc, Nat.add_sub_cancel_left] using
        (Nat.modEq_iff_dvd' hpow).mp (hx.trans hy.symm)
    have hcop := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hc0).pow_left w
    apply (Nat.modEq_iff_dvd' hxy).mpr
    show q ^ w ∣ t
    exact hcop.dvd_of_dvd_mul_right hdiv

private lemma srp_card_le_roots {ι : Type*} {q w d : ℕ} (hq : q.Prime) (hd : ¬ q ∣ d)
    (hw : 0 < w) (T : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f (↑T : Set ι))
    (hb : ∀ i ∈ T, f i < q ^ w) (hr : ∀ i ∈ T, f i ^ d ≡ 1 [MOD q ^ w]) :
    T.card ≤ d := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h => hd (h.symm ▸ dvd_zero q)
  let P : Polynomial (ZMod q) := Polynomial.X ^ d - 1
  have hlt : (1 : Polynomial (ZMod q)).natDegree <
      (Polynomial.X ^ d : Polynomial (ZMod q)).natDegree := by
    simpa using hdpos
  have hdegree : P.natDegree = d := by
    change (Polynomial.X ^ d - (1 : Polynomial (ZMod q))).natDegree = d
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using hlt
  have hP : P ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdegree
    omega
  let g (i : ι) : ZMod q := f i
  have hginj : Set.InjOn g (↑T : Set ι) := by
    intro i hi j hj hij
    have hmod : f i ≡ f j [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hij
    have hlift : f i ≡ f j [MOD q ^ w] := by
      rcases le_total (f i) (f j) with h | h
      · exact srp_lift_root_of_le hq hd hw h (hr i hi) (hr j hj) hmod
      · exact (srp_lift_root_of_le hq hd hw h (hr j hj) (hr i hi) hmod.symm).symm
    apply hf hi hj
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hb i hi), Nat.mod_eq_of_lt (hb j hj)] using hlift
  calc
    T.card = (T.image g).card := (Finset.card_image_of_injOn hginj).symm
    _ ≤ P.roots.toFinset.card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      change P.eval (g i) = 0
      have hroot := srp_root_mod_prime hw (hr i hi)
      simp [P, g, hroot]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ d := by simpa only [hdegree] using Polynomial.card_roots' P

private lemma srp_factorization_monomial {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (i j : ℕ) : (p ^ i * r ^ j).factorization p = i := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero),
    Finsupp.add_apply, hp.factorization_pow, hr.factorization_pow]
  simp [Ne.symm hpr]

private lemma srp_monomial_injective {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) :
    Function.Injective (fun a : ℕ × ℕ => p ^ a.1 * r ^ a.2) := by
  intro a b hab
  change p ^ a.1 * r ^ a.2 = p ^ b.1 * r ^ b.2 at hab
  have hi : a.1 = b.1 := by
    simpa only [srp_factorization_monomial hp hr hpr] using
      congrArg (fun n : ℕ => n.factorization p) hab
  have hj := congrArg (fun n : ℕ => n.factorization r) hab
  change (p ^ a.1 * r ^ a.2).factorization r = (p ^ b.1 * r ^ b.2).factorization r at hj
  rw [mul_comm (p ^ a.1), mul_comm (p ^ b.1),
    srp_factorization_monomial hr hp hpr.symm, srp_factorization_monomial hr hp hpr.symm] at hj
  exact Prod.ext hi hj

private lemma srp_disjoint_rows (a b i j : ℕ) (hij : i ≠ j) :
    Disjoint ((Finset.range a).product {i}) ((Finset.range b).product {j}) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  have hi := Finset.mem_singleton.mp (Finset.mem_product.mp hx).2
  have hj := Finset.mem_singleton.mp (Finset.mem_product.mp hy).2
  exact hij (hi.symm.trans hj)

/-- At a fixed even exponent of at least four, each prime below a short prime has strictly
smaller valuation in its divisor sum, provided the valuation prime does not divide the
exponent plus one.
No published source was checked; novelty not verified. -/
theorem factorization_sigma_prime_pow_lt_of_short {p r q e : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hq : q.Prime) (he : Even e) (he4 : 4 ≤ e) (hqe : ¬ q ∣ e + 1) (hpr : p < r)
    (hshort : r ^ e < q ^ (2 * (σ 1 (r ^ e)).factorization q)) :
    (σ 1 (p ^ e)).factorization q < (σ 1 (r ^ e)).factorization q := by
  let w := (σ 1 (r ^ e)).factorization q
  change (σ 1 (p ^ e)).factorization q < w
  have hw : 0 < w := srp_valuation_pos hr.pos hshort
  obtain ⟨h, hh⟩ := he
  have hh2 : 2 ≤ h := by omega
  have heq : e = 2 * h := by omega
  have hshort' : r ^ e < q ^ (2 * w) := hshort
  rw [heq] at hshort'
  have hbound : r ^ h < q ^ w := srp_lt_of_short_power hshort'
  by_contra hnot
  have hpRoot := srp_root_of_valuation hp hq (le_of_not_gt hnot)
  have hrRoot := srp_root_of_valuation hr hq (le_rfl : w ≤ (σ 1 (r ^ e)).factorization q)
  let A : Finset (ℕ × ℕ) := (Finset.range (h + 1)).product {0}
  let B : Finset (ℕ × ℕ) := (Finset.range h).product {1}
  let C : Finset (ℕ × ℕ) := (Finset.range (h - 1)).product {2}
  let T := (A ∪ B) ∪ C
  have hAB : Disjoint A B := srp_disjoint_rows _ _ _ _ (by decide)
  have hAC : Disjoint A C := srp_disjoint_rows _ _ _ _ (by decide)
  have hBC : Disjoint B C := srp_disjoint_rows _ _ _ _ (by decide)
  have hABC : Disjoint (A ∪ B) C := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hc
    rcases Finset.mem_union.mp hx with ha | hb
    · exact Finset.disjoint_left.mp hAC ha hc
    · exact Finset.disjoint_left.mp hBC hb hc
  have hcard : T.card = (h + 1) + h + (h - 1) := by
    dsimp only [T]
    rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
    simp [A, B, C]
  have hdegree : ∀ x ∈ T, x.1 + x.2 ≤ h := by
    intro x hx
    dsimp only [T] at hx
    have hrow {a j : ℕ} (hm : x ∈ (Finset.range a).product {j}) :
        x.1 < a ∧ x.2 = j :=
      ⟨Finset.mem_range.mp (Finset.mem_product.mp hm).1,
        Finset.mem_singleton.mp (Finset.mem_product.mp hm).2⟩
    rcases Finset.mem_union.mp hx with hab | hc
    · rcases Finset.mem_union.mp hab with ha | hb
      · have := hrow (a := h + 1) (j := 0) ha
        omega
      · have := hrow (a := h) (j := 1) hb
        omega
    · have := hrow (a := h - 1) (j := 2) hc
      omega
  let f (a : ℕ × ℕ) := p ^ a.1 * r ^ a.2
  have hf : Set.InjOn f (↑T : Set (ℕ × ℕ)) :=
    (srp_monomial_injective hp hr hpr.ne).injOn
  have hsmall : ∀ a ∈ T, f a < q ^ w := by
    intro a ha
    calc
      f a ≤ r ^ a.1 * r ^ a.2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpr.le _)
      _ = r ^ (a.1 + a.2) := (pow_add _ _ _).symm
      _ ≤ r ^ h := Nat.pow_le_pow_right hr.pos (hdegree a ha)
      _ < q ^ w := hbound
  have hroots : ∀ a ∈ T, f a ^ (e + 1) ≡ 1 [MOD q ^ w] := by
    intro a _
    dsimp only [f]
    rw [mul_pow, pow_right_comm p a.1 (e + 1), pow_right_comm r a.2 (e + 1)]
    simpa only [one_pow, mul_one] using (hpRoot.pow a.1).mul (hrRoot.pow a.2)
  have hle := srp_card_le_roots hq hqe hw T f hf hsmall hroots
  rw [hcard] at hle
  omega

private lemma srp_card_le_of_positive {T : Finset ℕ} {m : ℕ}
    (hpos : ∀ x ∈ T, 0 < x) (hle : ∀ x ∈ T, x ≤ m) : T.card ≤ m := by
  let f (x : ℕ) := x - 1
  have hf : Set.InjOn f (↑T : Set ℕ) := by
    intro x hx y hy heq
    have hx' := hpos x hx
    have hy' := hpos y hy
    change x - 1 = y - 1 at heq
    omega
  have hs : T.image f ⊆ Finset.range m := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := hpos y hy
    have hym := hle y hy
    exact Finset.mem_range.mpr (show y - 1 < m by omega)
  simpa only [Finset.card_image_of_injOn hf, Finset.card_range] using Finset.card_le_card hs

private lemma srp_sum_of_positive (n : ℕ) (T : Finset ℕ) (hcard : T.card = n)
    (hpos : ∀ x ∈ T, 0 < x) : n * (n + 1) ≤ 2 * ∑ x ∈ T, x := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    have hT : T.Nonempty := Finset.card_pos.mp (by omega)
    let m := T.max' hT
    have hm : m ∈ T := Finset.max'_mem T hT
    have hsize : T.card ≤ m := srp_card_le_of_positive hpos fun x hx => Finset.le_max' T x hx
    have hm' : n + 1 ≤ m := by omega
    have hcard' : (T.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm]
      omega
    have hind := ih (T.erase m) hcard' fun x hx => hpos x (Finset.mem_erase.mp hx).2
    have hsum : (∑ x ∈ T.erase m, x) + m = ∑ x ∈ T, x :=
      Finset.sum_erase_add _ _ hm
    rw [← hsum]
    change (n + 1) * (n + 1 + 1) ≤ _
    nlinarith only [hind, hm']

/-- For a finite set of short primes at a fixed even exponent of at least four, twice the sum
of the divisor sum valuations is at least the cardinality times its successor, provided the
valuation prime does not divide the exponent plus one.
No published source was checked; novelty not verified. -/
theorem card_mul_succ_le_two_mul_sum_factorization_of_short {q e : ℕ} (hq : q.Prime)
    (he : Even e) (he4 : 4 ≤ e) (hqe : ¬ q ∣ e + 1) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ^ e < q ^ (2 * (σ 1 (p ^ e)).factorization q)) :
    S.card * (S.card + 1) ≤ 2 * ∑ p ∈ S, (σ 1 (p ^ e)).factorization q := by
  let w (p : ℕ) := (σ 1 (p ^ e)).factorization q
  have hinc : ∀ p ∈ S, ∀ r ∈ S, p < r → w p < w r := by
    intro p hp r hr hpr
    exact factorization_sigma_prime_pow_lt_of_short
      (hS p hp).1 (hS r hr).1 hq he he4 hqe hpr (hS r hr).2
  have hinj : Set.InjOn w (↑S : Set ℕ) := by
    intro p hp r hr heq
    rcases lt_trichotomy p r with h | h | h
    · exact (ne_of_lt (hinc p hp r hr h) heq).elim
    · exact h
    · exact (ne_of_lt (hinc r hr p hp h) heq.symm).elim
  have hpos : ∀ v ∈ S.image w, 0 < v := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact srp_valuation_pos (hS p hp).1.pos (hS p hp).2
  have hcard := Finset.card_image_of_injOn hinj
  have hsum : ∑ v ∈ S.image w, v = ∑ p ∈ S, w p := by
    apply Finset.sum_image
    intro p hp r hr heq
    exact hinj hp hr heq
  change S.card * (S.card + 1) ≤ 2 * ∑ p ∈ S, w p
  rw [← hsum]
  exact srp_sum_of_positive S.card (S.image w) hcard hpos

/-- Below a short prime at exponent two, an intermediate prime has strictly smaller divisor
sum valuation if a smaller prime has valuation at least that of the short prime and the
valuation prime is different from three.
No published source was checked; novelty not verified. -/
theorem factorization_sigma_prime_sq_lt_of_short {p r s q : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hs : s.Prime) (hq : q.Prime) (hq3 : q ≠ 3) (hpr : p < r) (hrs : r < s)
    (hshort : s ^ 2 < q ^ (2 * (σ 1 (s ^ 2)).factorization q))
    (hle : (σ 1 (s ^ 2)).factorization q ≤ (σ 1 (p ^ 2)).factorization q) :
    (σ 1 (r ^ 2)).factorization q < (σ 1 (s ^ 2)).factorization q := by
  let w := (σ 1 (s ^ 2)).factorization q
  change (σ 1 (r ^ 2)).factorization q < w
  have hw : 0 < w := srp_valuation_pos hs.pos hshort
  have hbound : s < q ^ w := by
    rw [pow_mul'] at hshort
    by_contra hnot
    exact (not_lt_of_ge (Nat.pow_le_pow_left (le_of_not_gt hnot) 2)) hshort
  have hqnd : ¬ q ∣ 3 := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd)
  by_contra hnot
  have hpRoot : p ^ 3 ≡ 1 [MOD q ^ w] := srp_root_of_valuation hp hq hle
  have hrRoot : r ^ 3 ≡ 1 [MOD q ^ w] :=
    srp_root_of_valuation hr hq (le_of_not_gt hnot)
  have hsRoot : s ^ 3 ≡ 1 [MOD q ^ w] := srp_root_of_valuation hs hq le_rfl
  let T : Finset ℕ := {1, p, r, s}
  have hp1 := hp.one_lt
  have hcard : T.card = 4 := by
    have h1 : (1 : ℕ) ∉ ({p, r, s} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hp' : p ∉ ({r, s} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hr' : r ∉ ({s} : Finset ℕ) := by
      simpa only [Finset.mem_singleton] using hrs.ne
    dsimp only [T]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hp',
      Finset.card_insert_of_notMem hr', Finset.card_singleton]
  have hsmall : ∀ x ∈ T, x < q ^ w := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  have hroot : ∀ x ∈ T, x ^ 3 ≡ 1 [MOD q ^ w] := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [one_pow]
    · exact hpRoot
    · exact hrRoot
    · exact hsRoot
  have hid : Set.InjOn id (↑T : Set ℕ) := by
    intro _ _ _ _ h
    exact h
  have hle' := srp_card_le_roots hq hqnd hw T id hid hsmall hroot
  rw [hcard] at hle'
  omega

end OddPerfect

#print axioms OddPerfect.factorization_sigma_prime_pow_lt_of_short
#print axioms OddPerfect.card_mul_succ_le_two_mul_sum_factorization_of_short
#print axioms OddPerfect.factorization_sigma_prime_sq_lt_of_short
