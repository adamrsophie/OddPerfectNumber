import OddPerfect.EulerIndexOmegaSigned

/-!
# A prime of odd valuation above every prime power of the half index

Setting: `q` a prime that is 1 modulo 4, `L` odd, `H = σ(q ^ (2 L - 1)) / 2`. For a prime power
`s ^ j` dividing `L` the negative row `(X ^ s + 1) / (X + 1)` with `X = q ^ (s ^ (j - 1))` is
neither a square nor `s` times a square, so it has a prime `r ≠ s` of odd valuation; `q` has
order `2 s ^ j` modulo `r` and `v_r(H) = v_r(row) + v_r(L)`. If `v_r(H)` is even then `r`
divides `L` and the row of `r` at level one gives a larger prime; the chain of primes increases
inside the prime factors of `L`, so it ends at a prime of odd valuation in `H` that is at least
`2 s ^ j + 1`. For an odd perfect number `N = q ^ a m ^ 2` with `L = (a + 1) / 2` the Euler
index `J` satisfies `J H = m ^ 2`, so the same prime has odd valuation in `J`. Consequence:
every prime power dividing `(a + 1) / 2` is below half of some prime factor of `J`. The prime
found need not have order `2 s ^ j`. Neither `a` nor the primes of `J` are bounded by this;
nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

variable {N q a m : ℕ}

/-! ## Helpers -/

/-- A nonzero number that is neither a square nor `p` times a square, `p` prime, has a prime
factor `r ≠ p` of odd valuation. -/
private lemma eitp_exists_odd_val_ne {B p : ℕ} (hp : p.Prime) (hB : B ≠ 0)
    (hns : ∀ y : ℕ, B ≠ y ^ 2) (hpm : ∀ y : ℕ, B ≠ p * y ^ 2) :
    ∃ t, t.Prime ∧ t ≠ p ∧ t ∣ B ∧ Odd (padicValNat t B) := by
  obtain ⟨d₁, d₂, hd, hsf⟩ := exists_sq_mul_squarefree B
  have hd₁ : d₁ ≠ 0 := by rintro rfl; apply hB; rw [← hd]; simp
  have hd₂ : d₂ ≠ 1 := by rintro rfl; exact hns d₁ (by rw [← hd, mul_one])
  have hd₂p : d₂ ≠ p := by rintro rfl; exact hpm d₁ (by rw [← hd, mul_comm])
  have hd₂0 : d₂ ≠ 0 := hsf.ne_zero
  obtain ⟨t, ht, htd, htp⟩ : ∃ t, t.Prime ∧ t ∣ d₂ ∧ t ≠ p := by
    by_cases hpd : p ∣ d₂
    · obtain ⟨e, he⟩ := hpd
      have he1 : e ≠ 1 := by rintro rfl; exact hd₂p (by rw [he, mul_one])
      refine ⟨e.minFac, Nat.minFac_prime he1, (Nat.minFac_dvd e).trans ⟨p, by rw [he]; ring⟩,
        fun hep => ?_⟩
      have hpe : p ∣ e := hep ▸ Nat.minFac_dvd e
      have hu := hsf p (by rw [he]; exact Nat.mul_dvd_mul_left p hpe)
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp hu)
    · have hm := Nat.minFac_dvd d₂
      exact ⟨d₂.minFac, Nat.minFac_prime hd₂, hm, fun h => hpd (h ▸ hm)⟩
  refine ⟨t, ht, htp, ?_, ?_⟩
  · rw [← hd]; exact dvd_mul_of_dvd_right htd _
  · rw [Nat.padicValNat_def, ← Nat.factorization_def B ht, ← hd,
      Nat.factorization_mul (pow_ne_zero 2 hd₁) hd₂0,
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_one_of_squarefree hsf ht htd]
    exact ⟨_, rfl⟩

/-- The geometric sum identity in `ℕ`. -/
private lemma eitp_geom_nat (u n : ℕ) (hu : 1 ≤ u) :
    (∑ i ∈ Finset.range n, u ^ i) * (u - 1) = u ^ n - 1 := by
  have h1 : 1 ≤ u ^ n := Nat.one_le_pow _ _ hu
  zify [hu, h1]
  exact geom_sum_mul (u : ℤ) n

/-- The alternating sum: `B (u + 1) = u ^ p + 1` with `p` odd gives `B = Σ_{i < p} (-u) ^ i`. -/
private lemma eitp_neg_sum {B u p : ℕ} (hp : Odd p) (hmul : B * (u + 1) = u ^ p + 1) :
    (B : ℤ) = ∑ i ∈ Finset.range p, (-(u : ℤ)) ^ i := by
  have hg := geom_sum_mul (-(u : ℤ)) p
  rw [Odd.neg_pow hp] at hg
  have hne : (u : ℤ) + 1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hne
  have h : (B : ℤ) * ((u : ℤ) + 1) = (u : ℤ) ^ p + 1 := by exact_mod_cast hmul
  rw [h]
  linear_combination hg

/-- If `Σ_{i < p} z ^ i = 0` modulo a prime `r ≠ p` with `p` an odd prime, then `z ^ p = 1`,
`z ^ 2 ≠ 1` and `p < r`. -/
private lemma eitp_core {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hp2 : p ≠ 2) (hrp : r ≠ p)
    (z : ZMod r) (hS : ∑ i ∈ Finset.range p, z ^ i = 0) :
    z ^ p = 1 ∧ z ^ 2 ≠ 1 ∧ p < r := by
  have := Fact.mk hr
  have := Fact.mk hp
  have hz1 : z ≠ 1 := by
    intro h1
    rw [h1] at hS
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hS
    exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp ((ZMod.natCast_eq_zero_iff p r).mp hS))
  have hzp : z ^ p = 1 := by
    have hg := geom_sum_mul z p
    rw [hS, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  have hord : orderOf z = p := orderOf_eq_prime hzp hz1
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hzp
    exact zero_ne_one hzp
  refine ⟨hzp, fun h2 => ?_, ?_⟩
  · have hd := orderOf_dvd_of_pow_eq_one h2
    rw [hord] at hd
    have := Nat.le_of_dvd two_pos hd
    have := hp.two_le
    exact hp2 (by omega)
  · have hd := ZMod.orderOf_dvd_card_sub_one hz0
    rw [hord] at hd
    have := Nat.le_of_dvd (by have := hr.two_le; omega) hd
    omega

/-- `(q - 1) (2 H) = (q ^ L - 1) (q ^ L + 1)` for `H = σ(q ^ (2 L - 1)) / 2`. -/
private lemma eitp_sigma_two_mul {q L : ℕ} (hq : q.Prime) (hqo : Odd q) (hL : 1 ≤ L) :
    (q - 1) * (2 * (σ 1 (q ^ (2 * L - 1)) / 2)) = (q ^ L - 1) * (q ^ L + 1) := by
  rw [sigma_one_apply_prime_pow hq, show 2 * L - 1 + 1 = 2 * L by omega]
  have h2 : 2 ∣ ∑ i ∈ Finset.range (2 * L), q ^ i := by
    rw [Nat.dvd_iff_mod_eq_zero, Finset.sum_nat_mod]
    have : ∀ i ∈ Finset.range (2 * L), q ^ i % 2 = 1 := fun i _ => by
      simp [Nat.pow_mod, Nat.odd_iff.mp hqo]
    rw [Finset.sum_congr rfl this]
    simp
  rw [Nat.mul_div_cancel' h2, mul_comm, eitp_geom_nat q _ hq.one_le]
  have hA : 1 ≤ q ^ L := Nat.one_le_pow _ _ hq.pos
  rw [two_mul, pow_add]
  generalize q ^ L = A at hA ⊢
  have hAA : 1 ≤ A * A := by nlinarith
  zify [hA, hAA]
  ring

/-- For an odd prime `t ∤ q - 1`, `v_t(H) = v_t(q ^ L - 1) + v_t(q ^ L + 1)`. -/
private lemma eitp_val_H {q L t : ℕ} (hq : q.Prime) (hqo : Odd q) (hL : 1 ≤ L) (ht : t.Prime)
    (ht2 : t ≠ 2) (htq : ¬ t ∣ q - 1) :
    padicValNat t (σ 1 (q ^ (2 * L - 1)) / 2) =
      padicValNat t (q ^ L - 1) + padicValNat t (q ^ L + 1) := by
  have := Fact.mk ht
  have e := eitp_sigma_two_mul hq hqo hL
  have hA : 1 < q ^ L := Nat.one_lt_pow (by omega) hq.one_lt
  have hne1 : q ^ L - 1 ≠ 0 := by omega
  have hne2 : q ^ L + 1 ≠ 0 := by omega
  have hq1 : q - 1 ≠ 0 := by have := hq.two_le; omega
  have hprod : (q - 1) * (2 * (σ 1 (q ^ (2 * L - 1)) / 2)) ≠ 0 := by
    rw [e]; exact mul_ne_zero hne1 hne2
  have hH : σ 1 (q ^ (2 * L - 1)) / 2 ≠ 0 := fun h0 => hprod (by rw [h0]; simp)
  have ht2' : ¬ t ∣ 2 := fun h => ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h)
  have h := congrArg (padicValNat t) e
  simp only [Nat.padicValNat_def] at h ⊢
  rw [Nat.multiplicity_mul hq1 (mul_ne_zero two_ne_zero hH), Nat.multiplicity_mul two_ne_zero hH,
    Nat.multiplicity_mul hne1 hne2, multiplicity_eq_zero_of_not_dvd htq,
    multiplicity_eq_zero_of_not_dvd ht2'] at h
  omega

/-- Valuation of a negative witness in `H`. -/
private lemma eitp_val_H_minus {q L t d : ℕ} (hq : q.Prime) (hqo : Odd q) (hL : Odd L)
    (ht : t.Prime) (ht2 : t ≠ 2) (htq : ¬ t ∣ q - 1) (hdL : d ∣ L) (htd : ¬ t ∣ d)
    (hdt : t ∣ q ^ d + 1) :
    padicValNat t (σ 1 (q ^ (2 * L - 1)) / 2) = padicValNat t (q ^ d + 1) + padicValNat t L := by
  have := Fact.mk ht
  have hL1 : 1 ≤ L := hL.pos
  rw [eitp_val_H hq hqo hL1 ht ht2 htq]
  obtain ⟨m, hm⟩ := hdL
  have hd0 : d ≠ 0 := by rintro rfl; omega
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hmo : Odd m := by rw [hm] at hL; exact (Nat.odd_mul.mp hL).2
  have hLeq : q ^ L = (q ^ d) ^ m := by rw [hm, pow_mul]
  have htL : t ∣ q ^ L + 1 := by
    rw [hLeq]; exact hdt.trans (by simpa using Odd.nat_add_dvd_pow_add_pow (q ^ d) 1 hmo)
  have htL' : ¬ t ∣ q ^ L - 1 := by
    intro h
    have h2 : t ∣ (q ^ L + 1) - (q ^ L - 1) := Nat.dvd_sub htL h
    rw [show (q ^ L + 1) - (q ^ L - 1) = 2 by have := Nat.one_le_pow L q hq.pos; omega] at h2
    exact ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2)
  have htqd : ¬ t ∣ q ^ d := by
    intro h
    have h1 : t ∣ (q ^ d + 1) - q ^ d := Nat.dvd_sub hdt h
    rw [show q ^ d + 1 - q ^ d = 1 by omega] at h1
    exact ht.one_lt.ne' (Nat.dvd_one.mp h1)
  have hlte := Nat.multiplicity_pow_add_pow (p := t) (ht.odd_of_ne_two ht2) (x := q ^ d) (y := 1)
    hdt htqd hmo
  rw [one_pow] at hlte
  simp only [Nat.padicValNat_def]
  rw [multiplicity_eq_zero_of_not_dvd htL', zero_add, hLeq, hlte, hm, Nat.multiplicity_mul hd0 hm0,
    multiplicity_eq_zero_of_not_dvd htd, zero_add]

/-- The special prime is `1 (mod 4)` and so is its exponent. -/
private lemma eitp_special_facts (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) : q % 4 = 1 ∧ a % 4 = 1 := by
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  have hfac : N.factorization q = a := by
    rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
      Finsupp.smul_apply, hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqm]
    simp
  have ha : Odd a := by
    rcases Nat.even_or_odd a with ⟨j, hj⟩ | ho
    · exact absurd ⟨q ^ j * m, by rw [hN, hj]; ring⟩ (not_isSquare h)
    · exact ho
  have h4 := special_mod_four h hq (hfac ▸ ha)
  rwa [hfac] at h4

/-- A prime of odd valuation is a prime factor. -/
private lemma eitp_mem_of_odd {n t : ℕ} (ho : Odd (n.factorization t)) :
    t ∈ n.primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  intro h0
  rw [h0] at ho
  exact Nat.not_odd_zero ho

/-- If `J H = M ^ 2`, then `J` and `H` have the same primes of odd valuation. -/
private lemma eitp_odd_iff {J H M t : ℕ} (hJ : J ≠ 0) (hH : H ≠ 0) (he : J * H = M ^ 2) :
    Odd (J.factorization t) ↔ Odd (H.factorization t) := by
  have h2 := congrArg (fun n => n.factorization t) he
  simp only [Nat.factorization_mul hJ hH, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at h2
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

/-! ## The prime of a row -/

/-- Let `q` be a prime that is 1 modulo 4, `L` odd and `s ^ j` a prime power dividing `L` with
`j ≥ 1`. Then some prime `r ≠ s` has `q` of order `2 s ^ j` modulo `r`, so `2 s ^ j + 1 ≤ r`,
and `v_r(σ(q ^ (2 L - 1)) / 2) + v_r(L)` is odd. The prime `r` comes from the negative row
`(X ^ s + 1) / (X + 1)` with `X = q ^ (s ^ (j - 1))`. Arithmetic only.
No published source was checked; novelty not verified. -/
theorem exists_prime_orderOf_two_mul_prime_pow {q L s j : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hL : Odd L) (hs : s.Prime) (hj : 1 ≤ j) (hd : s ^ j ∣ L) :
    ∃ r, r.Prime ∧ r ≠ s ∧ orderOf (q : ZMod r) = 2 * s ^ j ∧ 2 * s ^ j + 1 ≤ r ∧
      Odd (padicValNat r (σ 1 (q ^ (2 * L - 1)) / 2) + padicValNat r L) := by
  have hsL : s ∣ L := (dvd_pow_self s (by omega)).trans hd
  have hs2 : s ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hL) (even_iff_two_dvd.mpr hsL)
  have hso : Odd s := hs.odd_of_ne_two hs2
  have hs3 : 3 ≤ s := by have := hs.two_le; omega
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  have hqo : Odd q := Nat.odd_iff.mpr (by omega)
  obtain ⟨X, hXdef⟩ : ∃ X, X = q ^ s ^ (j - 1) := ⟨_, rfl⟩
  have hX4 : X % 4 = 1 := by rw [hXdef, Nat.pow_mod, hq4, one_pow]; norm_num
  have hdvd : X + 1 ∣ X ^ s + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow X 1 hso
  obtain ⟨F, hmul⟩ := hdvd
  have hF0 : F ≠ 0 := by rintro rfl; rw [mul_zero] at hmul; omega
  have hns : ∀ y : ℕ, F ≠ y ^ 2 := by
    intro y hy
    apply alternating_sum_prime_pow_ne_sq hq hq5 (pow_ne_zero _ hs.ne_zero)
      (by rw [← hXdef]; exact hX4) hso hs3 (y := y)
    rw [← hXdef, hmul, hy]
  have hpm : ∀ y : ℕ, F ≠ s * y ^ 2 := by
    intro y hy
    exact alternating_sum_ne_prime_mul_sq hX4 hs hs2 (y := y) (by rw [hmul, hy])
  obtain ⟨r, hr, hrs, hrF, hodd⟩ := eitp_exists_odd_val_ne hs hF0 hns hpm
  have hS : ∑ i ∈ Finset.range s, (-(X : ZMod r)) ^ i = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod r)
      (eitp_neg_sum hso ((mul_comm _ _).trans hmul.symm))
    push_cast at h
    rw [← h]
    exact (ZMod.natCast_eq_zero_iff F r).mpr hrF
  obtain ⟨hzs, hz2, hsr⟩ := eitp_core hr hs hs2 hrs _ hS
  rw [Odd.neg_pow hso] at hzs
  rw [neg_sq] at hz2
  have hXs : (X : ZMod r) ^ s = -1 := neg_eq_iff_eq_neg.mp hzs
  have hr2 : r ≠ 2 := by omega
  have := Fact.mk hr
  have : Fact (2 < r) := ⟨by omega⟩
  have hy : ∀ k, (q : ZMod r) ^ (s ^ (j - 1) * k) = (X : ZMod r) ^ k := by
    intro k
    rw [pow_mul, hXdef, Nat.cast_pow]
  have hsj : s ^ j = s ^ (j - 1) * s := by
    rw [← pow_succ]
    congr 1
    omega
  have hqsj : (q : ZMod r) ^ s ^ j = -1 := by rw [hsj, hy, hXs]
  have hq2 : (q : ZMod r) ^ (2 * s ^ (j - 1)) ≠ 1 := by
    rw [mul_comm, hy]
    exact hz2
  have hord : orderOf (q : ZMod r) = 2 * s ^ j := by
    have hdv : orderOf (q : ZMod r) ∣ 2 * s ^ j :=
      orderOf_dvd_of_pow_eq_one (by rw [pow_mul', hqsj, neg_one_sq])
    obtain ⟨u, v, hu, hv, huv⟩ := dvd_mul.mp hdv
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hs).mp hv
    rcases (Nat.dvd_prime Nat.prime_two).mp hu with rfl | rfl
    · exfalso
      have h1 : (q : ZMod r) ^ s ^ j = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by rw [huv, one_mul]; exact pow_dvd_pow s hi)
      rw [hqsj] at h1
      exact ZMod.neg_one_ne_one h1
    · rcases eq_or_lt_of_le hi with rfl | hlt
      · exact huv
      · exfalso
        apply hq2
        exact orderOf_dvd_iff_pow_eq_one.mp
          (by rw [huv]; exact Nat.mul_dvd_mul_left 2 (pow_dvd_pow s (by omega)))
  have hq0 : (q : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero _ hs.ne_zero)] at hqsj
    exact one_ne_zero (neg_eq_zero.mp hqsj.symm)
  have hle : 2 * s ^ j ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hq0
  have hrle : 2 * s ^ j + 1 ≤ r := by
    have := Nat.le_of_dvd (by omega) hle
    omega
  have hrq1 : ¬ r ∣ q - 1 := by
    intro h
    have h0 := (ZMod.natCast_eq_zero_iff (q - 1) r).mpr h
    rw [Nat.cast_sub hq.one_le, Nat.cast_one, sub_eq_zero] at h0
    rw [h0, orderOf_one] at hord
    have : 2 ∣ 1 := ⟨_, hord⟩
    omega
  have hrsj : ¬ r ∣ s ^ j := fun h =>
    hrs ((Nat.prime_dvd_prime_iff_eq hr hs).mp (hr.dvd_of_dvd_pow h))
  have hqX : q ^ s ^ j = X ^ s := by rw [hsj, pow_mul, hXdef]
  have hrd : r ∣ q ^ s ^ j + 1 := by
    rw [hqX, hmul]
    exact dvd_mul_of_dvd_right hrF _
  have hval := eitp_val_H_minus hq hqo hL hr hr2 hrq1 hd hrsj hrd
  have hrX : ¬ r ∣ X + 1 := by
    intro h
    have h0 := (ZMod.natCast_eq_zero_iff (X + 1) r).mpr h
    push_cast at h0
    apply hz2
    rw [eq_neg_of_add_eq_zero_left h0, neg_one_sq]
  have hvF : padicValNat r (q ^ s ^ j + 1) = padicValNat r F := by
    simp only [Nat.padicValNat_def]
    rw [hqX, hmul, Nat.multiplicity_mul (by omega) hF0, multiplicity_eq_zero_of_not_dvd hrX,
      zero_add]
  refine ⟨r, hr, hrs, hord, hrle, ?_⟩
  rw [hval, hvF]
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k + padicValNat r L, by omega⟩

/-- Let `q` be a prime that is 1 modulo 4, `L` odd and `s ^ j` a prime power dividing `L` with
`j ≥ 1`. Then some prime `r ≥ 2 s ^ j + 1` has odd valuation in `σ(q ^ (2 L - 1)) / 2`. The
proof follows a chain of row primes that increases inside the prime factors of `L`.
Arithmetic only. No published source was checked; novelty not verified. -/
theorem exists_odd_valuation_half_sigma_ge_of_prime_pow_dvd {q L s j : ℕ} (hq : q.Prime)
    (hq4 : q % 4 = 1) (hL : Odd L) (hs : s.Prime) (hj : 1 ≤ j) (hd : s ^ j ∣ L) :
    ∃ r, r.Prime ∧ Odd (padicValNat r (σ 1 (q ^ (2 * L - 1)) / 2)) ∧ 2 * s ^ j + 1 ≤ r := by
  have hL0 : 0 < L := hL.pos
  suffices H : ∀ n t i, L - t = n → t.Prime → 1 ≤ i → t ^ i ∣ L →
      ∃ r, r.Prime ∧ Odd (padicValNat r (σ 1 (q ^ (2 * L - 1)) / 2)) ∧ 2 * t ^ i + 1 ≤ r from
    H _ s j rfl hs hj hd
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t i hn ht hi htd
    obtain ⟨r, hr, -, -, hrle, hodd⟩ :=
      exists_prime_orderOf_two_mul_prime_pow hq hq4 hL ht hi htd
    by_cases he : Even (padicValNat r L)
    · exact ⟨r, hr, (Nat.odd_add.mp hodd).mpr he, hrle⟩
    · have hrL : r ∣ L := by
        have h0 : multiplicity r L ≠ 0 := by
          rw [← Nat.padicValNat_def]
          intro h0
          exact he (by rw [h0]; exact ⟨0, rfl⟩)
        exact Nat.multiplicity_dvd_of_ne_zero h0
      have hrLe : r ≤ L := Nat.le_of_dvd hL0 hrL
      have hti : t ≤ t ^ i := Nat.le_self_pow (by omega) t
      obtain ⟨r', hr', hodd', hle'⟩ :=
        ih (L - r) (by omega) r 1 rfl hr le_rfl (by rwa [pow_one])
      rw [pow_one] at hle'
      exact ⟨r', hr', hodd', by omega⟩

/-! ## The Euler index -/

/-- For every odd perfect number `q ^ a * m ^ 2` with special prime `q` and `q ∤ m`, and every
prime power `s ^ j` with `j ≥ 1` dividing `(a + 1) / 2`, some prime `r ≥ 2 s ^ j + 1` has odd
valuation in the Euler index. A necessary condition only; nothing is excluded.
No published source was checked; novelty not verified. -/
theorem exists_odd_valuation_eulerIndex_ge_of_prime_pow_dvd (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) {s j : ℕ} (hs : s.Prime) (hj : 1 ≤ j)
    (hd : s ^ j ∣ (a + 1) / 2) :
    ∃ r, r.Prime ∧ Odd ((eulerIndex q a m).factorization r) ∧ 2 * s ^ j + 1 ≤ r := by
  obtain ⟨hq4, ha4⟩ := eitp_special_facts h hq hN hqm
  have hL : Odd ((a + 1) / 2) := ⟨a / 4, by omega⟩
  obtain ⟨r, hr, hodd, hle⟩ :=
    exists_odd_valuation_half_sigma_ge_of_prime_pow_dvd hq hq4 hL hs hj hd
  rw [show 2 * ((a + 1) / 2) - 1 = a by omega] at hodd
  have hJ3 := three_le_eulerIndex h hq hN hqm
  have he : eulerIndex q a m * (σ 1 (q ^ a) / 2) = m ^ 2 := by
    rw [sigma_special_div_two h hq hN hqm, mul_comm]
    exact Nat.div_mul_cancel (eulerIndex_dvd_sq h hq hN hqm)
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  have hm2 : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm) 2
  have hH : σ 1 (q ^ a) / 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at he
    omega
  have hJ : eulerIndex q a m ≠ 0 := by omega
  refine ⟨r, hr, (eitp_odd_iff hJ hH he).mpr ?_, hle⟩
  rw [Nat.factorization_def _ hr, ← Nat.padicValNat_def]
  exact hodd

/-- For every odd perfect number `q ^ a * m ^ 2` with special prime `q` and `q ∤ m`: if every
prime factor of the Euler index is at most `P`, then `2 s ^ j + 1 ≤ P` for every prime power
`s ^ j` with `j ≥ 1` dividing `(a + 1) / 2`. A necessary condition only; nothing is excluded.
No published source was checked; novelty not verified. -/
theorem two_mul_prime_pow_add_one_le_of_forall_le_eulerIndex (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) {s j P : ℕ} (hs : s.Prime)
    (hj : 1 ≤ j) (hd : s ^ j ∣ (a + 1) / 2)
    (hP : ∀ r ∈ (eulerIndex q a m).primeFactors, r ≤ P) : 2 * s ^ j + 1 ≤ P := by
  obtain ⟨r, -, hodd, hle⟩ :=
    exists_odd_valuation_eulerIndex_ge_of_prime_pow_dvd h hq hN hqm hs hj hd
  exact le_trans hle (hP r (eitp_mem_of_odd hodd))

end OddPerfect

#print axioms OddPerfect.exists_prime_orderOf_two_mul_prime_pow
#print axioms OddPerfect.exists_odd_valuation_half_sigma_ge_of_prime_pow_dvd
#print axioms
  OddPerfect.exists_odd_valuation_eulerIndex_ge_of_prime_pow_dvd
#print axioms
  OddPerfect.two_mul_prime_pow_add_one_le_of_forall_le_eulerIndex
