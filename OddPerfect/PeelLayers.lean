import OddPerfect.PeelBudget
import OddPerfect.IndexCoreSharp
import OddPerfect.IndexCoreMenu

/-!
# The peel and the index core: a ranked product over the removed layers

Setting: `X` odd, `q` an odd prime, `Y` the peel of `X` at `q` (every exponent `e` is replaced
by `t − 1`, where `e + 1 = t q^j` with `t` prime to `q`), and `b` the drop of the valuation of
`σ` at `q` from `X` to `Y`. For a prime `p` of `X` with `p^t ≡ 1` modulo `q` the `j` numbers
`p^(t q^k)`, `k < j`, are odd, greater than 1 and 1 modulo `q`; over all such primes they are
`b` distinct numbers, and the product of their powers with exponent `q − 1`, times `Y`,
divides `X`. The `i`-th smallest of `b` distinct numbers that are greater than 1 and 1 modulo
`2 q` is at least `2 q i + 1`. Hence `Y (∏_{i = 1}^{b} (2 q i + 1))^(q − 1) ≤ X`. The landed
bound of `PeelBudget` has `(2 q + 1)^b` in place of the product.

For an odd perfect `N = q^a m^2` with index core `D` and `c = v_q(σ(D))`:
`D (∏_{i = 1}^{a − c} (2 q i + 1))^(q − 1) ≤ m^2`. If `m ≤ q^a` then
`q^c (∏_{i = 1}^{a − c} (2 q i + 1))^(q − 1) < 2 q^(2a)`. If `q − 1` is a power of two, then
`c = 0` and `D (∏_{i = 1}^{a} (2 q i + 1))^(q − 1) ≤ m^2`. The drop `a − c` is not bounded
below, and the inequality `q^a < m` is not proved for a general special prime. Statements
about a hypothetical odd perfect number; nothing is excluded. No published source was
checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma pl_Icc_empty : Finset.Icc (1 : ℕ) 0 = ∅ := by decide

/-- The product of distinct numbers greater than one and congruent to one modulo twice `q`
is at least the product of the same number of smallest such numbers.
No published source was checked; novelty not verified. -/
theorem prod_Icc_two_mul_mul_add_one_le_prod {q : ℕ} (hq : 0 < q) (L : Finset ℕ)
    (hL : ∀ x ∈ L, 1 < x ∧ x % (2 * q) = 1) :
    ∏ i ∈ Finset.Icc 1 L.card, (2 * q * i + 1) ≤ ∏ x ∈ L, x := by
  have step (n : ℕ) (S : Finset ℕ) (hn : S.card = n)
      (hS : ∀ x ∈ S, 1 < x ∧ x % (2 * q) = 1) :
      ∏ i ∈ Finset.Icc 1 n, (2 * q * i + 1) ≤ ∏ x ∈ S, x := by
    induction n generalizing S with
    | zero =>
      simp only [Finset.card_eq_zero.mp hn, pl_Icc_empty, Finset.prod_empty, le_refl]
    | succ n ih =>
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let M := S.max' hne
      have hM : M ∈ S := Finset.max'_mem S hne
      let f (x : ℕ) := x / (2 * q)
      have hrep (x : ℕ) (hx : x ∈ S) : 1 + 2 * q * f x = x := by
        simpa only [f, (hS x hx).2] using Nat.mod_add_div x (2 * q)
      have hinj : Set.InjOn f (↑S : Set ℕ) := by
        intro x hx y hy he
        rw [← hrep x hx, ← hrep y hy, he]
      have himage : S.image f ⊆ Finset.Icc 1 (f M) := by
        intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right (Finset.le_max' S x hx)⟩
        have hle : 2 * q ≤ x := by
          by_contra hlt
          have he := (hS x hx).2
          rw [Nat.mod_eq_of_lt (lt_of_not_ge hlt)] at he
          exact (ne_of_gt (hS x hx).1) he
        exact Nat.div_pos hle (Nat.mul_pos (by decide) hq)
      have hcard : n + 1 ≤ f M := by
        have hc := Finset.card_le_card himage
        rw [Finset.card_image_of_injOn hinj, hn, Nat.card_Icc] at hc
        omega
      have hlast : 2 * q * (n + 1) + 1 ≤ M := by
        calc
          _ ≤ 2 * q * f M + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left (2 * q) hcard) 1
          _ = M := (add_comm _ _).trans (hrep M hM)
      have hcardErase : (S.erase M).card = n := by
        have he := Finset.card_erase_of_mem hM
        omega
      have hIcc : Finset.Icc (1 : ℕ) (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc (1 : ℕ) n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.prod_insert hnot]
      calc
        _ ≤ M * ∏ x ∈ S.erase M, x := Nat.mul_le_mul hlast
          (ih _ hcardErase fun x hx => hS x (Finset.mem_erase.mp hx).2)
        _ = ∏ x ∈ insert M (S.erase M), x := by
          rw [Finset.prod_insert (by simp : M ∉ S.erase M)]
        _ = _ := by rw [Finset.insert_erase hM]
  exact step L.card L rfl hL

private lemma pl_mod_two_mul {q x : ℕ} (hq : 1 < q) (hqodd : q % 2 = 1)
    (hxodd : x % 2 = 1) (hm : x % q = 1) : x % (2 * q) = 1 := by
  let u := x / q
  have he : 1 + q * u = x := by simpa only [u, hm] using Nat.mod_add_div x q
  have hq' : q = 2 * (q / 2) + 1 := by omega
  have hx' : x = 1 + u + 2 * (q / 2 * u) := by
    calc
      x = 1 + q * u := he.symm
      _ = 1 + ((2 * (q / 2) + 1) * u) := by rw [← hq']
      _ = _ := by ring
  have hu : u = 2 * (u / 2) := by omega
  have hx : x = 1 + 2 * q * (u / 2) := by
    calc
      x = 1 + q * u := he.symm
      _ = 1 + q * (2 * (u / 2)) := by rw [← hu]
      _ = _ := by ring
  have hz : (2 * q * (u / 2)) % (2 * q) = 0 := Nat.mod_eq_zero_of_dvd ⟨_, rfl⟩
  rw [hx, Nat.add_mod, hz, add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hq (by omega : q ≤ 2 * q))

private lemma pl_geom_sum {q : ℕ} (hq : 0 < q) (j : ℕ) :
    (q - 1) * (∑ k ∈ Finset.range j, q ^ k) = q ^ j - 1 := by
  have h (n : ℕ) : (q - 1) * (∑ k ∈ Finset.range n, q ^ k) + 1 = q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
      calc
        _ = ((q - 1) + 1) * q ^ n := by ring
        _ = _ := by rw [Nat.sub_add_cancel hq, pow_succ, mul_comm]
  have hj := h j
  omega

private lemma pl_ranked_layers {q : ℕ} (hq : q.Prime) (hqodd : Odd q) (s : Finset ℕ)
    (t j : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Odd p) (ht : ∀ p, 0 < t p) :
    (∏ i ∈ Finset.Icc 1 (∑ p ∈ s, if p ^ t p % q = 1 then j p else 0),
      (2 * q * i + 1)) ^ (q - 1) ≤ ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := by
  let A := s.filter fun p => p ^ t p % q = 1
  let y (p k : ℕ) := (p ^ t p) ^ (q ^ k)
  let R (p : ℕ) := (Finset.range (j p)).image (y p)
  let L := A.biUnion R
  have hpA (p : ℕ) (hp : p ∈ A) : p.Prime ∧ Odd p := hs p (Finset.mem_filter.mp hp).1
  have hbase (p : ℕ) (hp : p ∈ A) : 1 < p ^ t p :=
    Nat.one_lt_pow (ht p).ne' (hpA p hp).1.one_lt
  have hinj (p : ℕ) (hp : p ∈ A) : Set.InjOn (y p) (↑(Finset.range (j p)) : Set ℕ) := by
    have hmono : StrictMono (y p) := by
      intro k l hkl
      exact (Nat.pow_lt_pow_iff_right (hbase p hp)).mpr
        ((Nat.pow_lt_pow_iff_right hq.one_lt).mpr hkl)
    intro k _ l _ hkl
    exact hmono.injective hkl
  have hdis : (↑A : Set ℕ).PairwiseDisjoint R := by
    intro p hp r hr hpr
    refine Finset.disjoint_left.mpr ?_
    intro x hxp hxr
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hxp
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hxr
    have hd : p ∣ y p k := (dvd_pow_self p (ht p).ne').trans
      (dvd_pow_self _ (pow_ne_zero k hq.ne_zero))
    rw [hk, ← hl] at hd
    change p ∣ (r ^ t r) ^ (q ^ l) at hd
    have hpp := (hpA p hp).1
    have hrr := (hpA r hr).1
    exact hpr ((Nat.prime_dvd_prime_iff_eq hpp hrr).mp
      (hpp.dvd_of_dvd_pow (hpp.dvd_of_dvd_pow hd)))
  have hL (x : ℕ) (hx : x ∈ L) : 1 < x ∧ x % (2 * q) = 1 := by
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨Nat.one_lt_pow (pow_ne_zero k hq.ne_zero) (hbase p hp), ?_⟩
    have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hpA p hp).2
    have hone : (1 : ℕ) % 2 = 1 := by decide
    have hpo : p ^ t p % 2 = 1 := by rw [Nat.pow_mod, hpodd, one_pow, hone]
    have hyo : y p k % 2 = 1 := by
      change (p ^ t p) ^ (q ^ k) % 2 = 1
      rw [Nat.pow_mod, hpo, one_pow, hone]
    have hym : y p k % q = 1 := by
      change (p ^ t p) ^ (q ^ k) % q = 1
      rw [Nat.pow_mod, (Finset.mem_filter.mp hp).2, one_pow, Nat.mod_eq_of_lt hq.one_lt]
    exact pl_mod_two_mul hq.one_lt (Nat.odd_iff.mp hqodd) hyo hym
  have hcard : L.card = ∑ p ∈ s, if p ^ t p % q = 1 then j p else 0 := by
    change (A.biUnion R).card = _
    rw [Finset.card_biUnion hdis, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun p hp => by
      change ((Finset.range (j p)).image (y p)).card = j p
      rw [Finset.card_image_of_injOn (hinj p hp), Finset.card_range]
  have hprod : ∏ x ∈ L, x = ∏ p ∈ A, ∏ k ∈ Finset.range (j p), y p k := by
    change (∏ x ∈ A.biUnion R, x) = _
    rw [Finset.prod_biUnion hdis]
    refine Finset.prod_congr rfl fun p hp => ?_
    change (∏ x ∈ (Finset.range (j p)).image (y p), x) = _
    rw [Finset.prod_image]
    intro k hk l hl he
    exact hinj p hp hk hl he
  have hrow (p : ℕ) :
      (∏ k ∈ Finset.range (j p), y p k) ^ (q - 1) = (p ^ t p) ^ (q ^ j p - 1) := by
    dsimp only [y]
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm _ (q - 1), pl_geom_sum hq.pos]
  rw [← hcard]
  calc
    _ ≤ (∏ x ∈ L, x) ^ (q - 1) :=
      Nat.pow_le_pow_left (prod_Icc_two_mul_mul_add_one_le_prod hq.pos L hL) _
    _ = ∏ p ∈ A, (p ^ t p) ^ (q ^ j p - 1) := by
      rw [hprod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun p _ => hrow p
    _ ≤ ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := by
      change (∏ p ∈ s.filter (fun p => p ^ t p % q = 1), (p ^ t p) ^ (q ^ j p - 1)) ≤ _
      rw [Finset.prod_filter]
      refine Finset.prod_le_prod fun p hp => ?_
      by_cases hm : p ^ t p % q = 1
      · simp [hm]
      · rw [ite_eq_right hm]
        exact pow_pos (pow_pos (hs p hp).1.pos _) _

private lemma pl_geom_sum_pos (y : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < ∑ i ∈ Finset.range n, y ^ i := by
  cases n with
  | zero => omega
  | succ n => rw [Finset.sum_range_succ', pow_zero]; omega

private lemma pl_factorization_prod_apply (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).factorization q = ∑ p ∈ s, (f p).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ r ∈ s, f r ≠ 0 := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul (hf p (Finset.mem_insert_self p s)) (Finset.prod_ne_zero_iff.mpr hs),
      Finsupp.add_apply, ih hs]

private lemma pl_prod_self {X : ℕ} (hX : X ≠ 0) :
    X = ∏ p ∈ X.primeFactors, p ^ X.factorization p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hX]
  rw [Finsupp.prod, Nat.support_factorization]

private lemma pl_tail_ne_zero {q : ℕ} (hq : q.Prime) (p e : ℕ) :
    indexCoreTail q p e ≠ 0 :=
  (pl_geom_sum_pos (p ^ ordCompl[q] (e + 1)) (pow_pos hq.pos ((e + 1).factorization q))).ne'

private lemma pl_peel_ne_zero (q X : ℕ) : peel q X ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma pl_sigma_split {q X : ℕ} (hX : X ≠ 0) :
    σ 1 X = σ 1 (peel q X) * ∏ p ∈ X.primeFactors, indexCoreTail q p (X.factorization p) := by
  conv_lhs => rw [pl_prod_self hX]
  rw [sigma_prod_prime_powers X.primeFactors (X.factorization ·)
      (fun _ hp => Nat.prime_of_mem_primeFactors hp), peel,
    sigma_prod_prime_powers X.primeFactors
      (fun p => ordCompl[q] (X.factorization p + 1) - 1)
      (fun _ hp => Nat.prime_of_mem_primeFactors hp), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ hp =>
    sigma_prime_pow_eq_mul_indexCoreTail (Nat.prime_of_mem_primeFactors hp)

/-- For an odd number and an odd prime `q`, the peel times the ranked product raised to
one less than `q` is at most the original number. The valuation drop counts the product terms.
No published source was checked; novelty not verified. -/
theorem peel_mul_prod_layers_pow_le {X q : ℕ} (hX : Odd X) (hq : q.Prime) (hq2 : q ≠ 2) :
    peel q X * (∏ i ∈ Finset.Icc 1
      ((σ 1 X).factorization q - (σ 1 (peel q X)).factorization q),
        (2 * q * i + 1)) ^ (q - 1) ≤ X := by
  have hX0 : X ≠ 0 := hX.pos.ne'
  let s := X.primeFactors
  let t (p : ℕ) := ordCompl[q] (X.factorization p + 1)
  let j (p : ℕ) := (X.factorization p + 1).factorization q
  let b (p : ℕ) := if p ^ t p % q = 1 then j p else 0
  have ht (p : ℕ) : 0 < t p := Nat.ordCompl_pos q (Nat.succ_ne_zero _)
  have hsplit : X = peel q X * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := by
    conv_lhs => rw [pl_prod_self hX0]
    unfold peel
    change (∏ p ∈ s, p ^ X.factorization p) =
      (∏ p ∈ s, p ^ (t p - 1)) * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hlen : X.factorization p + 1 = t p * q ^ j p := by
      change X.factorization p + 1 =
        ordCompl[q] (X.factorization p + 1) * q ^ (X.factorization p + 1).factorization q
      rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
    have hsum : (t p - 1) + t p * (q ^ j p - 1) + 1 = t p * q ^ j p := by
      calc
        _ = t p * ((q ^ j p - 1) + 1) := by
          rw [mul_add, mul_one]
          have := ht p
          omega
        _ = _ := by rw [Nat.sub_add_cancel (pow_pos hq.pos (j p))]
    have he : X.factorization p = (t p - 1) + t p * (q ^ j p - 1) := by omega
    conv_lhs => rw [he, pow_add, pow_mul]
  have htail : ∀ p ∈ s, indexCoreTail q p (X.factorization p) ≠ 0 :=
    fun p _ => pl_tail_ne_zero hq p _
  have hC := (sigma_pos 1 _ (pl_peel_ne_zero q X)).ne'
  have hval : (σ 1 X).factorization q = (σ 1 (peel q X)).factorization q + ∑ p ∈ s, b p := by
    rw [pl_sigma_split (q := q) hX0, Nat.factorization_mul hC (Finset.prod_ne_zero_iff.mpr htail),
      Finsupp.add_apply, pl_factorization_prod_apply _ _ _ htail]
    congr 1
    exact Finset.sum_congr rfl fun p _ =>
      factorization_geom_sum_prime_pow hq hq2 (p ^ t p) (j p)
  have hsub : (σ 1 X).factorization q - (σ 1 (peel q X)).factorization q = ∑ p ∈ s, b p := by
    omega
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ Odd p :=
    ⟨Nat.prime_of_mem_primeFactors hp, hX.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩
  have hprod := pl_ranked_layers hq (hq.odd_of_ne_two hq2) s t j hs ht
  rw [hsub]
  calc
    _ ≤ peel q X * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := Nat.mul_le_mul_left _ hprod
    _ = X := hsplit.symm

/-- The square part bounds the index core times the ranked product raised to one less than `q`.
The special exponent minus the core divisor sum valuation counts the terms in the product.
No published source was checked; novelty not verified. -/
theorem indexCore_mul_prod_layers_pow_le_sq {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    indexCore N q * (∏ i ∈ Finset.Icc 1 (a - (σ 1 (indexCore N q)).factorization q),
      (2 * q * i + 1)) ^ (q - 1) ≤ m ^ 2 := by
  by_cases hq2 : q = 2
  · subst q
    have ha : a = 0 := by
      by_contra ha
      apply h.not_two_dvd
      rw [hN]
      exact (dvd_pow_self 2 ha).mul_right (m ^ 2)
    have hm : 0 < m ^ 2 :=
      Nat.pos_of_ne_zero (fun he => h.ne_zero (by rw [hN, he, mul_zero]))
    have hdrop : a - (σ 1 (indexCore N 2)).factorization 2 = 0 := by omega
    rw [hdrop, pl_Icc_empty, Finset.prod_empty, one_pow, mul_one]
    exact Nat.le_of_dvd hm (indexCore_dvd_sq h hq hN hqm)
  · let s := N.primeFactors.erase q
    let t (p : ℕ) := ordCompl[q] (N.factorization p + 1)
    let j (p : ℕ) := (N.factorization p + 1).factorization q
    have ht (p : ℕ) : 0 < t p := Nat.ordCompl_pos q (Nat.succ_ne_zero _)
    have hsplit : m ^ 2 = indexCore N q * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := by
      rw [sq_eq_ordinary_prod h hq hN hqm]
      unfold indexCore
      change (∏ p ∈ s, p ^ N.factorization p) =
        (∏ p ∈ s, p ^ (t p - 1)) * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hlen : N.factorization p + 1 = t p * q ^ j p := by
        change N.factorization p + 1 =
          ordCompl[q] (N.factorization p + 1) * q ^ (N.factorization p + 1).factorization q
        rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
      have hsum : (t p - 1) + t p * (q ^ j p - 1) + 1 = t p * q ^ j p := by
        calc
          _ = t p * ((q ^ j p - 1) + 1) := by
            rw [mul_add, mul_one]
            have := ht p
            omega
          _ = _ := by rw [Nat.sub_add_cancel (pow_pos hq.pos (j p))]
      have he : N.factorization p = (t p - 1) + t p * (q ^ j p - 1) := by omega
      conv_lhs => rw [he, pow_add, pow_mul]
    let b (p : ℕ) := if p ^ t p % q = 1 then j p else 0
    have hsub : a - (σ 1 (indexCore N q)).factorization q = ∑ p ∈ s, b p := by
      have he : a = (σ 1 (indexCore N q)).factorization q + ∑ p ∈ s, b p := by
        simpa only [activePrimes, Finset.sum_filter] using special_exponent_eq_add_sum h hq hN hqm
      omega
    have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ Odd p := by
      have hpN := (Finset.mem_erase.mp hp).2
      exact ⟨Nat.prime_of_mem_primeFactors hpN,
        h.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpN)⟩
    have hprod := pl_ranked_layers hq (hq.odd_of_ne_two hq2) s t j hs ht
    rw [hsub]
    calc
      _ ≤ indexCore N q * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := Nat.mul_le_mul_left _ hprod
      _ = m ^ 2 := hsplit.symm

/-- If the square root of the square part is at most the special power, the special prime to
the core valuation times the powered ranked product is less than twice the squared special power.
No published source was checked; novelty not verified. -/
theorem special_pow_mul_prod_layers_pow_lt_of_le_special_pow {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hle : m ≤ q ^ a) :
    q ^ (σ 1 (indexCore N q)).factorization q *
      (∏ i ∈ Finset.Icc 1 (a - (σ 1 (indexCore N q)).factorization q),
        (2 * q * i + 1)) ^ (q - 1) < 2 * q ^ (2 * a) := by
  let D := indexCore N q
  let c := (σ 1 D).factorization q
  let F := ∏ i ∈ Finset.Icc 1 (a - c), (2 * q * i + 1)
  change q ^ c * F ^ (q - 1) < 2 * q ^ (2 * a)
  have hCpos := sigma_pos 1 _ (indexCore_ne_zero N q)
  have hqD : q ^ c < 2 * D :=
    (Nat.le_of_dvd hCpos (Nat.ordProj_dvd (σ 1 D) q)).trans_lt
      (sigma_indexCore_lt_two_mul h hq hN hqm)
  have hF : 0 < F := Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => (Nat.succ_pos (2 * q * i)).ne')
  have hmass : D * F ^ (q - 1) ≤ m ^ 2 := indexCore_mul_prod_layers_pow_le_sq h hq hN hqm
  have hbound : m ^ 2 ≤ q ^ (2 * a) := by
    rw [mul_comm 2 a, pow_mul]
    exact Nat.pow_le_pow_left hle 2
  calc
    _ < (2 * D) * F ^ (q - 1) := mul_lt_mul_of_pos_right hqD (pow_pos hF _)
    _ = 2 * (D * F ^ (q - 1)) := mul_assoc _ _ _
    _ ≤ 2 * q ^ (2 * a) := Nat.mul_le_mul_left 2 (hmass.trans hbound)

/-- When the predecessor of the special prime is a power of two, the index core times the
powered ranked product for the full special exponent is at most the square part.
No published source was checked; novelty not verified. -/
theorem indexCore_mul_prod_layers_pow_le_sq_of_pred_two_pow {N q a m k : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hk : q - 1 = 2 ^ k) :
    indexCore N q * (∏ i ∈ Finset.Icc 1 a, (2 * q * i + 1)) ^ (q - 1) ≤ m ^ 2 := by
  have hc := Nat.factorization_eq_zero_of_not_dvd
    (not_dvd_sigma_indexCore_of_pred_two_pow h hq hN hqm hk)
  simpa only [hc, Nat.sub_zero] using indexCore_mul_prod_layers_pow_le_sq h hq hN hqm

end OddPerfect

#print axioms OddPerfect.prod_Icc_two_mul_mul_add_one_le_prod
#print axioms OddPerfect.peel_mul_prod_layers_pow_le
#print axioms OddPerfect.indexCore_mul_prod_layers_pow_le_sq
#print axioms OddPerfect.special_pow_mul_prod_layers_pow_lt_of_le_special_pow
#print axioms OddPerfect.indexCore_mul_prod_layers_pow_le_sq_of_pred_two_pow
