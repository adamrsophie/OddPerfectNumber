import OddPerfect.CycloRootCount
import OddPerfect.AbundancyTail
import OddPerfect.ReceiverSqueeze

/-!
# Shell capacity: primes whose prime length row is supported on few receivers

Write `R_l(x) = ∑ i < l, x ^ i` for an odd prime `l`. Counting lemmas.

* `card_filter_pow_modEq_one_le`: at most `l` residues modulo `r ^ k` (`r ≠ l` prime,
  `k ≥ 1`) are `l`th roots of unity.
* `choose_le_of_prime_roots`: if every prime of a finite set `P` is at most `H` and an `l`th
  root of unity modulo `r ^ k`, and `H ^ D < r ^ k`, then `(|P| + D).choose D ≤ l`. The
  products of `D` elements of `P ∪ {1}` are distinct roots of unity below `r ^ k`.
* `card_shell_le`: if `R` has at most `w` primes, `2 D w ≤ l - 2`, `l < (t + 1 + D).choose D`
  and `l ≤ T`, then at most `w t` primes `p` of the shell `(T, T ^ 2]` have every prime factor
  of `R_l(p)` equal to `l` or in `R`.
* `sum_inv_pred_le_of_supported`, `prod_div_pred_le_of_supported`: the resulting tail bounds
  for the sum of `1 / (p - 1)` and the product of `p / (p - 1)` over such primes `p > B`.
* The closed instances with `D = 10`, `t = 2` for `l < 286`.

Restricted result; no published source was checked; novelty not verified.
-/

open Finset

namespace OddPerfect

namespace ShellCap

/-- If `n ∣ R_l(x)` then `x ^ l ≡ 1 (mod n)`. -/
private theorem sc_pow_modEq_one {n l x : ℕ} (h : n ∣ ∑ i ∈ range l, x ^ i) :
    x ^ l ≡ 1 [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have h0 : ((∑ i ∈ range l, x ^ i : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0 ⊢
  have h1 := geom_sum_mul (x : ZMod n) l
  rw [h0, zero_mul] at h1
  exact (sub_eq_zero.mp h1.symm)

/-- If the prime `r ≠ l` divides `R_l(x)` for a prime `l`, then `x ≠ 1` in `ZMod r`. -/
private theorem sc_ne_one {r l x : ℕ} (hl : l.Prime) (hr : r.Prime) (hrl : r ≠ l)
    (h : r ∣ ∑ i ∈ range l, x ^ i) : (x : ZMod r) ≠ 1 := by
  intro hx
  have h0 : ((∑ i ∈ range l, x ^ i : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0
  rw [hx] at h0
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h0
  have hdvd : r ∣ l := (ZMod.natCast_eq_zero_iff _ _).mp h0
  exact hrl ((Nat.prime_dvd_prime_iff_eq hr hl).mp hdvd)

/-- A product of `l`th roots of unity modulo `n` is one. -/
private theorem sc_prod_pow_modEq_one {l n : ℕ} (M : Multiset ℕ)
    (h : ∀ a ∈ M, a ^ l ≡ 1 [MOD n]) : M.prod ^ l ≡ 1 [MOD n] := by
  induction M using Multiset.induction_on with
  | empty =>
    show (0 : Multiset ℕ).prod ^ l % n = 1 % n
    rw [Multiset.prod_zero, one_pow]
  | cons a M ih =>
    rw [Multiset.prod_cons, mul_pow]
    have h1 := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have h2 := ih (fun b hb => h b (Multiset.mem_cons.mpr (Or.inr hb)))
    have h3 := h1.mul h2
    rwa [one_mul] at h3

/-- Two multisets of ones and primes with the same size and the same product are equal. -/
private theorem sc_ms_eq {M₁ M₂ : Multiset ℕ}
    (h₁ : ∀ a ∈ M₁, a = 1 ∨ a.Prime) (h₂ : ∀ a ∈ M₂, a = 1 ∨ a.Prime)
    (hc : Multiset.card M₁ = Multiset.card M₂) (hp : M₁.prod = M₂.prod) : M₁ = M₂ := by
  classical
  have hprod : ∀ M : Multiset ℕ, M.prod = (M.filter (fun a => ¬ a = 1)).prod := by
    intro M
    have h := (Multiset.prod_filter_mul_prod_filter_not (s := M) (fun a : ℕ => a = 1) :
      (M.filter (fun a => a = 1)).prod * (M.filter (fun a => ¬ a = 1)).prod = M.prod)
    rw [Multiset.prod_eq_one (fun x hx => (Multiset.mem_filter.mp hx).2), one_mul] at h
    exact h.symm
  have hsplit : ∀ M : Multiset ℕ,
      M.filter (fun a => a = 1) + M.filter (fun a => ¬ a = 1) = M :=
    fun M => Multiset.filter_add_not _ M
  have hG : ∀ M : Multiset ℕ, M.filter (fun a => a = 1) =
      Multiset.replicate (Multiset.card M - Multiset.card (M.filter (fun a => ¬ a = 1))) 1 := by
    intro M
    have hcard := congrArg Multiset.card (hsplit M)
    rw [Multiset.card_add] at hcard
    rw [Multiset.eq_replicate_of_mem (fun b hb => (Multiset.mem_filter.mp hb).2)]
    congr 1
    omega
  have hpr : ∀ M : Multiset ℕ, (∀ a ∈ M, a = 1 ∨ a.Prime) →
      ∀ x ∈ M.filter (fun a => ¬ a = 1), Prime x := by
    intro M hM x hx
    obtain ⟨hxM, hx1⟩ := Multiset.mem_filter.mp hx
    rcases hM x hxM with h | h
    · exact absurd h hx1
    · exact h.prime
  have hF : M₁.filter (fun a => ¬ a = 1) = M₂.filter (fun a => ¬ a = 1) := by
    have hrel := prime_factors_unique (hpr M₁ h₁) (hpr M₂ h₂)
      (associated_iff_eq.mpr (by rw [← hprod M₁, ← hprod M₂, hp]))
    exact Multiset.rel_eq.mp (hrel.mono fun a _ b _ hab => associated_iff_eq.mp hab)
  rw [← hsplit M₁, ← hsplit M₂, hG M₁, hG M₂, hF, hc]

/-- `n < r ^ n` for `r ≥ 2`. -/
private theorem sc_lt_pow {r : ℕ} (hr : 2 ≤ r) : ∀ n : ℕ, n < r ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := sc_lt_pow hr n
    nlinarith

end ShellCap

open ShellCap

/-- At most `l` residues modulo `r ^ k` are `l`th roots of unity, for primes `r ≠ l` and
`k ≥ 1`. Counting lemma. Restricted result; no published source was checked; novelty not
verified. -/
theorem card_filter_pow_modEq_one_le {l r k : ℕ} (hl : l.Prime) (hr : r.Prime) (hrl : r ≠ l)
    (hk : 0 < k) :
    ((Finset.range (r ^ k)).filter fun x => x ^ l ≡ 1 [MOD r ^ k]).card ≤ l := by
  classical
  have hU : 2 ≤ r ^ k :=
    calc 2 ≤ r := hr.two_le
      _ = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ k := Nat.pow_le_pow_right hr.pos hk
  have hsub : ((Finset.range (r ^ k)).filter fun x => x ^ l ≡ 1 [MOD r ^ k]) ⊆
      insert 1 ((Finset.Ioc 0 (0 + r ^ k)).filter
        (fun x => r ^ k ∣ ∑ i ∈ Finset.range l, x ^ i)) := by
    intro x hx
    rw [mem_filter, mem_range] at hx
    obtain ⟨hxU, hxl⟩ := hx
    rw [mem_insert, mem_filter, mem_Ioc]
    obtain _ | y := x
    · exfalso
      rw [zero_pow hl.ne_zero] at hxl
      have h1 : r ^ k ∣ 1 - 0 := (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp hxl
      have := Nat.le_of_dvd one_pos h1
      omega
    · have hgeom := geom_sum_mul_add y l
      have hd : r ^ k ∣ (y + 1) ^ l - 1 :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Nat.succ_pos y))).mp hxl.symm
      rw [← hgeom, Nat.add_sub_cancel] at hd
      by_cases hry : r ∣ y
      · left
        have hS : ¬ r ∣ ∑ i ∈ range l, (y + 1) ^ i := by
          intro h
          apply sc_ne_one hl hr hrl h
          have h0 : (y : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hry
          push_cast
          rw [h0, zero_add]
        have hcop : Nat.Coprime (r ^ k) (∑ i ∈ range l, (y + 1) ^ i) :=
          Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hr).mpr hS)
        have hy : r ^ k ∣ y := Nat.Coprime.dvd_of_dvd_mul_left hcop hd
        have := Nat.eq_zero_of_dvd_of_lt hy (by omega)
        omega
      · right
        have hcop : Nat.Coprime (r ^ k) y :=
          Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hr).mpr hry)
        exact ⟨⟨Nat.succ_pos y, by omega⟩, Nat.Coprime.dvd_of_dvd_mul_right hcop hd⟩
  have hc := card_filter_pow_dvd_geom_sum_le (a := 0) hl hr hrl hk
  have h2 := hl.two_le
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_insert_le _ _
    _ ≤ l := by omega

/-- Let `P` be a finite set of primes, all at most `H`, that are `l`th roots of unity modulo
`r ^ k`, with `H ^ D < r ^ k`. Then `(|P| + D).choose D ≤ l`: the products of `D` elements of
`P ∪ {1}` are distinct `l`th roots of unity below `r ^ k`. Counting lemma. Restricted result;
no published source was checked; novelty not verified. -/
theorem choose_le_of_prime_roots {l r k D H : ℕ} (hl : l.Prime) (hr : r.Prime) (hrl : r ≠ l)
    (hk : 0 < k) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ H ∧ p ^ l ≡ 1 [MOD r ^ k])
    (hH : H ^ D < r ^ k) : (P.card + D).choose D ≤ l := by
  classical
  rcases P.eq_empty_or_nonempty with hPe | ⟨p₀, hp₀⟩
  · rw [hPe, card_empty, zero_add, Nat.choose_self]
    exact hl.one_lt.le
  have hH1 : 1 ≤ H := le_trans (hP p₀ hp₀).1.one_lt.le (hP p₀ hp₀).2.1
  set s : Finset ℕ := insert 1 P with hs
  have h1P : 1 ∉ P := fun h => Nat.not_prime_one (hP 1 h).1
  have hscard : s.card = P.card + 1 := card_insert_of_notMem h1P
  have hmem : ∀ a ∈ s, (a = 1 ∨ a.Prime) ∧ a ≤ H ∧ a ^ l ≡ 1 [MOD r ^ k] := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · refine ⟨Or.inl rfl, hH1, ?_⟩
      show 1 ^ l % r ^ k = 1 % r ^ k
      rw [one_pow]
    · exact ⟨Or.inr (hP a ha).1, (hP a ha).2.1, (hP a ha).2.2⟩
  let f : Sym s D → ℕ := fun m => ((m : Multiset s).map Subtype.val).prod
  have hval : ∀ m : Sym s D, ∀ a ∈ (m : Multiset s).map Subtype.val,
      (a = 1 ∨ a.Prime) ∧ a ≤ H ∧ a ^ l ≡ 1 [MOD r ^ k] := by
    intro m a ha
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp ha
    exact hmem b b.2
  have hinj : Function.Injective f := by
    intro m₁ m₂ h
    apply Sym.coe_injective
    apply Multiset.map_injective Subtype.val_injective
    refine sc_ms_eq (fun a ha => (hval m₁ a ha).1) (fun a ha => (hval m₂ a ha).1) ?_ h
    rw [Multiset.card_map, Multiset.card_map, Sym.card_coe, Sym.card_coe]
  have himg : (Finset.univ.image f) ⊆
      (Finset.range (r ^ k)).filter fun x => x ^ l ≡ 1 [MOD r ^ k] := by
    intro x hx
    obtain ⟨m, -, rfl⟩ := mem_image.mp hx
    rw [mem_filter, mem_range]
    constructor
    · calc f m ≤ H ^ Multiset.card ((m : Multiset s).map Subtype.val) :=
            Multiset.prod_le_pow_card _ _ (fun a ha => (hval m a ha).2.1)
        _ = H ^ D := by rw [Multiset.card_map, Sym.card_coe]
        _ < r ^ k := hH
    · exact sc_prod_pow_modEq_one _ (fun a ha => (hval m a ha).2.2)
  have hcard : (Finset.univ.image f).card = (P.card + D).choose D := by
    rw [card_image_of_injective _ hinj, card_univ, Sym.card_sym_eq_choose, Fintype.card_coe,
      hscard]
    congr 1
    omega
  rw [← hcard]
  exact (card_le_card himg).trans (card_filter_pow_modEq_one_le hl hr hrl hk)

/-- Shell capacity. Let `R` be a set of at most `w` primes other than the odd prime `l`, with
`2 D w ≤ l - 2` and `l < (t + 1 + D).choose D`, and let `l ≤ T`. At most `w t` primes `p` with
`T < p ≤ T ^ 2` have every prime factor of `R_l(p)` equal to `l` or in `R`. Counting lemma.
Restricted result; no published source was checked; novelty not verified. -/
theorem card_shell_le {l w D t T : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (R P : Finset ℕ)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hw : R.card ≤ w) (hw1 : 1 ≤ w) (hD1 : 1 ≤ D)
    (hD : 2 * D * w ≤ l - 2) (ht : l < (t + 1 + D).choose D) (hT : l ≤ T)
    (hP : ∀ p ∈ P, p.Prime ∧ T < p ∧ p ≤ T ^ 2 ∧
      ∀ s, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    P.card ≤ w * t := by
  classical
  have hl3 := hl.two_le
  have hT1 : 1 ≤ T := by omega
  set A := T ^ (2 * D) with hA
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ hT1
  have hrecv : ∀ p ∈ P, ∃ r ∈ R, A < r ^ (∑ i ∈ range l, p ^ i).factorization r := by
    intro p hp
    obtain ⟨hpp, hTp, -, hsupp⟩ := hP p hp
    by_contra hno
    push Not at hno
    have hlt : p ^ (l - 1) < ∑ i ∈ range l, p ^ i :=
      OddPerfect.ExcUniform.pow_lt_R hl.two_le hpp.one_lt.le
    set n := ∑ i ∈ range l, p ^ i with hn
    have hn0 : n ≠ 0 := by omega
    have hvl : n.factorization l ≤ 1 := by
      by_contra hv
      push Not at hv
      have h2 : l ^ 2 ∣ n := (hl.pow_dvd_iff_le_factorization hn0).mpr hv
      rw [hn, OddPerfect.TwoExcGen.R_eq_sigma hl.one_lt.le hpp] at h2
      exact not_sq_dvd_sigma_pow_pred hl hl2 hpp h2
    have hsupp' : n.factorization.support ⊆ insert l R := by
      rw [Nat.support_factorization]
      intro s hs
      have hs' := Nat.mem_primeFactors.mp hs
      rcases hsupp s hs'.1 hs'.2.1 with h | h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem h
    have hprod : n = ∏ s ∈ insert l R, s ^ n.factorization s :=
      (Nat.prod_factorization_pow_eq_self hn0).symm.trans
        (Finsupp.prod_of_support_subset _ hsupp' _ (fun _ _ => pow_zero _))
    have hlR : l ∉ R := fun h => (hR l h).2 rfl
    rw [prod_insert hlR] at hprod
    have h1 : l ^ n.factorization l ≤ l :=
      calc l ^ n.factorization l ≤ l ^ 1 := Nat.pow_le_pow_right hl.pos hvl
        _ = l := pow_one l
    have h2 : ∏ s ∈ R, s ^ n.factorization s ≤ A ^ R.card := prod_le_pow_card _ _ _ hno
    have h3 : A ^ R.card ≤ T ^ (l - 2) :=
      calc A ^ R.card ≤ A ^ w := Nat.pow_le_pow_right hA1 hw
        _ = T ^ (2 * D * w) := by rw [hA, ← pow_mul]
        _ ≤ T ^ (l - 2) := Nat.pow_le_pow_right hT1 hD
    have h4 : l * T ^ (l - 2) ≤ T ^ (l - 1) := by
      have hl12 : l - 1 = (l - 2) + 1 := by omega
      rw [hl12, pow_succ, mul_comm (T ^ (l - 2)) T]
      exact Nat.mul_le_mul_right _ hT
    have h5 : T ^ (l - 1) < p ^ (l - 1) := Nat.pow_lt_pow_left hTp (by omega)
    have h6 : n ≤ l * T ^ (l - 2) := by
      rw [hprod]
      exact Nat.mul_le_mul h1 (h2.trans h3)
    exact absurd hlt (not_lt.mpr ((h6.trans h4).trans h5.le))
  have hfib : ∀ r ∈ R,
      (P.filter fun p => A < r ^ (∑ i ∈ range l, p ^ i).factorization r).card ≤ t := by
    intro r hr
    obtain ⟨hrp, hrl⟩ := hR r hr
    have hex : ∃ k, A < r ^ k := ⟨A, sc_lt_pow hrp.two_le A⟩
    have hkA : A < r ^ Nat.find hex := Nat.find_spec hex
    have hk0 : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
      · rw [h, pow_zero] at hkA
        omega
      · exact h
    by_contra hc
    push Not at hc
    have hchoose := choose_le_of_prime_roots (D := D) (H := T ^ 2) hl hrp hrl hk0
      (P.filter fun p => A < r ^ (∑ i ∈ range l, p ^ i).factorization r) ?_ ?_
    · have := Nat.choose_le_choose D (show t + 1 + D ≤
        (P.filter fun p => A < r ^ (∑ i ∈ range l, p ^ i).factorization r).card + D by omega)
      omega
    · intro p hp
      obtain ⟨hpP, hpA⟩ := mem_filter.mp hp
      obtain ⟨hpp, -, hpT, -⟩ := hP p hpP
      refine ⟨hpp, hpT, ?_⟩
      have hkv : Nat.find hex ≤ (∑ i ∈ range l, p ^ i).factorization r :=
        Nat.find_min' hex hpA
      exact sc_pow_modEq_one ((pow_dvd_pow r hkv).trans (Nat.ordProj_dvd _ r))
    · rw [← pow_mul]
      exact hkA
  have hsub : P ⊆ R.biUnion
      (fun r => P.filter fun p => A < r ^ (∑ i ∈ range l, p ^ i).factorization r) := by
    intro p hp
    obtain ⟨r, hr, hA'⟩ := hrecv p hp
    exact mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hp, hA'⟩⟩
  calc P.card ≤ _ := card_le_card hsub
    _ ≤ R.card * t := card_biUnion_le_card_mul _ _ _ hfib
    _ ≤ w * t := Nat.mul_le_mul_right _ hw

/-- Tail sum. With `R`, `w`, `D`, `t` as in `card_shell_le` and `l ≤ B`, the sum of
`1 / (p - 1)` over a finite set of primes `p > B` whose `R_l(p)` has every prime factor equal
to `l` or in `R` is at most `w t / (B - 1)`. Restricted result; no published source was
checked; novelty not verified. -/
theorem sum_inv_pred_le_of_supported {l w D t B : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (R P : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hw : R.card ≤ w) (hw1 : 1 ≤ w)
    (hD1 : 1 ≤ D) (hD : 2 * D * w ≤ l - 2) (ht : l < (t + 1 + D).choose D) (hB : l ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ B < p ∧
      ∀ s, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) - 1) ≤ ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1) := by
  classical
  have hl3 := hl.two_le
  refine sum_inv_pred_le_of_interval_card (by omega) (fun p hp => (hP p hp).2.1) ?_
  intro j hj
  have hBj : l ≤ B ^ j :=
    calc l ≤ B := hB
      _ = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ j := Nat.pow_le_pow_right (by omega) hj
  refine card_shell_le hl hl2 R _ hR hw hw1 hD1 hD ht hBj ?_
  intro p hp
  obtain ⟨hpP, h1, h2⟩ := mem_filter.mp hp
  obtain ⟨hpp, -, hsupp⟩ := hP p hpP
  refine ⟨hpp, h1, ?_, hsupp⟩
  rw [← pow_mul]
  exact h2.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- Tail product. Under the hypotheses of `sum_inv_pred_le_of_supported` and `w t < B - 1`,
the product of `p / (p - 1)` is at most `1 / (1 - w t / (B - 1))`. Restricted result; no
published source was checked; novelty not verified. -/
theorem prod_div_pred_le_of_supported {l w D t B : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (R P : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hw : R.card ≤ w) (hw1 : 1 ≤ w)
    (hD1 : 1 ≤ D) (hD : 2 * D * w ≤ l - 2) (ht : l < (t + 1 + D).choose D) (hB : l ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ B < p ∧
      ∀ s, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hwt : w * t < B - 1) :
    ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) ≤ 1 / (1 - ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1)) := by
  have hsum := sum_inv_pred_le_of_supported hl hl2 R P hR hw hw1 hD1 hD ht hB hP
  have hl3 := hl.two_le
  have hB1 : (1 : ℚ) < B := by exact_mod_cast (show 1 < B by omega)
  have hwtq : ((w * t : ℕ) : ℚ) < (B : ℚ) - 1 := by
    have : ((w * t : ℕ) : ℚ) < ((B - 1 : ℕ) : ℚ) := by exact_mod_cast hwt
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hlt1 : ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1) < 1 := (div_lt_one (by linarith)).mpr hwtq
  have hrw : ∀ p ∈ P, (p : ℚ) / ((p : ℚ) - 1) = 1 + 1 / ((p : ℚ) - 1) := by
    intro p hp
    have h1p : (1 : ℚ) < p := by exact_mod_cast (hP p hp).1.one_lt
    have hne : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1p)
    rw [one_add_div hne, sub_add_cancel]
  have hx : ∀ p ∈ P, 0 ≤ (fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1)) p := by
    intro p hp
    have h1p : (1 : ℚ) < p := by exact_mod_cast (hP p hp).1.one_lt
    exact div_nonneg zero_le_one (by linarith)
  rw [prod_congr rfl hrw]
  calc ∏ p ∈ P, (1 + (1 : ℚ) / ((p : ℚ) - 1))
      ≤ 1 / (1 - ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) - 1)) :=
        prod_one_add_le_inv_one_sub P (fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1)) hx
          (lt_of_le_of_lt hsum hlt1)
    _ ≤ 1 / (1 - ((w * t : ℕ) : ℚ) / ((B : ℚ) - 1)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)

/-- `(2 + 1 + 10).choose 10 = 286`. -/
theorem choose_thirteen_ten : (2 + 1 + 10).choose 10 = 286 := by decide

/-- The shell capacity with `D = 10`, `t = 2`, for `l < 286`. Restricted result; no
published source was checked; novelty not verified. -/
theorem card_shell_le_of_lt_286 {l w T : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hl286 : l < 286)
    (R P : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hw : R.card ≤ w) (hw1 : 1 ≤ w)
    (hD : 20 * w ≤ l - 2) (hT : l ≤ T)
    (hP : ∀ p ∈ P, p.Prime ∧ T < p ∧ p ≤ T ^ 2 ∧
      ∀ s, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    P.card ≤ w * 2 :=
  card_shell_le (D := 10) (t := 2) hl hl2 R P hR hw hw1 (by norm_num) (by omega)
    (by rw [choose_thirteen_ten]; exact hl286) hT hP

/-- The tail sum with `D = 10`, `t = 2`, for `l < 286`. Restricted result; no published
source was checked; novelty not verified. -/
theorem sum_inv_pred_le_of_supported_of_lt_286 {l w B : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (hl286 : l < 286) (R P : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hw : R.card ≤ w)
    (hw1 : 1 ≤ w) (hD : 20 * w ≤ l - 2) (hB : l ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ B < p ∧
      ∀ s, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) :
    ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) - 1) ≤ ((w * 2 : ℕ) : ℚ) / ((B : ℚ) - 1) :=
  sum_inv_pred_le_of_supported (D := 10) (t := 2) hl hl2 R P hR hw hw1 (by norm_num)
    (by omega) (by rw [choose_thirteen_ten]; exact hl286) hB hP

/-- The tail product with `D = 10`, `t = 2`, for `l < 286`. Restricted result; no published
source was checked; novelty not verified. -/
theorem prod_div_pred_le_of_supported_of_lt_286 {l w B : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (hl286 : l < 286) (R P : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ l) (hw : R.card ≤ w)
    (hw1 : 1 ≤ w) (hD : 20 * w ≤ l - 2) (hB : l ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ B < p ∧
      ∀ s, s.Prime → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R)
    (hwt : w * 2 < B - 1) :
    ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) ≤ 1 / (1 - ((w * 2 : ℕ) : ℚ) / ((B : ℚ) - 1)) :=
  prod_div_pred_le_of_supported (D := 10) (t := 2) hl hl2 R P hR hw hw1 (by norm_num)
    (by omega) (by rw [choose_thirteen_ten]; exact hl286) hB hP hwt

end OddPerfect

#print axioms OddPerfect.card_filter_pow_modEq_one_le
#print axioms OddPerfect.choose_le_of_prime_roots
#print axioms OddPerfect.card_shell_le
#print axioms OddPerfect.sum_inv_pred_le_of_supported
#print axioms OddPerfect.prod_div_pred_le_of_supported
#print axioms OddPerfect.choose_thirteen_ten
#print axioms OddPerfect.card_shell_le_of_lt_286
#print axioms OddPerfect.sum_inv_pred_le_of_supported_of_lt_286
#print axioms OddPerfect.prod_div_pred_le_of_supported_of_lt_286
