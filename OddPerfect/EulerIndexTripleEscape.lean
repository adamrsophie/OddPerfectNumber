import OddPerfect.SquareRow
import OddPerfect.Reciprocity
import OddPerfect.EulerPart
import OddPerfect.SpecialPrime

/-!
# Divisor sums supported on three primes

The first theorem is a statement about ordinary integers. The others concern a hypothetical odd
perfect number whose Euler index has exactly three prime factors; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma escape_self_not_dvd {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ¬ p ∣ σ 1 (p ^ e) := by
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [sigma_prime_pow_mod_self hp e] at hz
  omega

private lemma escape_cast_of_mod_eq {n x y : ℕ} (h : x % n = y % n) :
    (x : ZMod n) = (y : ZMod n) :=
  (ZMod.natCast_eq_natCast_iff' x y n).mpr h

private lemma escape_cast_row {p e n : ℕ} (hp : p.Prime) :
    ((σ 1 (p ^ e) : ℕ) : ZMod n) = ∑ i ∈ Finset.range (e + 1), (p : ZMod n) ^ i := by
  simp only [sigma_one_apply_prime_pow hp, Nat.cast_sum, Nat.cast_pow]

private lemma escape_cast_row_of_neg_one {p e n : ℕ} (hp : p.Prime) (he : Even e)
    (hn : (p : ZMod n) = -1) : ((σ 1 (p ^ e) : ℕ) : ZMod n) = 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [escape_cast_row hp, hn]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k.succ + k.succ + 1 = (k + k + 1 + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ (-1 : ZMod n) (k + k + 1)]
    ring

private lemma escape_power_of_single_prime {n z : ℕ} (hn : n ≠ 0) (hz : z.Prime)
    (hs : ∀ r : ℕ, r.Prime → r ∣ n → r = z) : n = z ^ n.factorization z := by
  have hzFactors : z.primeFactors = {z} := by
    ext r
    rw [Finset.mem_singleton]
    constructor
    · intro hr
      obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
      exact (Nat.prime_dvd_prime_iff_eq hrp hz).mp hrd
    · intro hr
      subst r
      exact Nat.mem_primeFactors.mpr ⟨hz, dvd_refl z, hz.ne_zero⟩
  calc
    n = ∏ r ∈ n.primeFactors, r ^ n.factorization r := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hn).symm
    _ = ∏ r ∈ z.primeFactors, r ^ n.factorization r := by
      apply Finset.prod_subset
      · intro r hr
        obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
        rw [hzFactors]
        exact Finset.mem_singleton.mpr (hs r hrp hrd)
      · intro r _ hr
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hr
        rw [hr, pow_zero]
    _ = z ^ n.factorization z := by rw [hzFactors, Finset.prod_singleton]

private lemma escape_single_prime_row {p e z : ℕ} (hp : p.Prime) (hz : z.Prime) (hp4 : p % 4 = 3)
    (he : Even e) (he0 : e ≠ 0) (hz4 : z % 4 = 3)
    (hs : ∀ r : ℕ, r.Prime → r ∣ σ 1 (p ^ e) → r = z) : p = 3 ∧ e = 4 := by
  have hcast (b : ℕ) (hb : b % 4 = 3) : (b : ZMod 4) = -1 :=
    (escape_cast_of_mod_eq (n := 4) (x := b) (y := 3) (by omega)).trans (by decide)
  have hrow := escape_cast_row_of_neg_one hp he (hcast p hp4)
  have hpos := sigma_pos 1 _ (pow_ne_zero e hp.ne_zero)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, σ 1 (p ^ e) = z ^ k :=
    ⟨_, escape_power_of_single_prime hpos.ne' hz hs⟩
  rw [hk, Nat.cast_pow, hcast z hz4] at hrow
  apply (isSquare_sigma_prime_pow_iff hp (by omega) he he0).mp
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨z ^ j, by rw [hk, hj, pow_add]⟩
  · exfalso
    have hneg : (-1 : ZMod 4) ^ k = -1 := by
      rw [show k = 2 * j + 1 by omega, pow_succ, pow_mul]
      rw [show (-1 : ZMod 4) ^ 2 = 1 by decide, one_pow, one_mul]
    exact (by decide : (1 : ZMod 4) ≠ -1) (hrow.symm.trans hneg)

private lemma escape_three_dvd_sum (p t : ℕ) :
    p ^ 2 + p + 1 ∣ ∑ i ∈ Finset.range (3 * t), p ^ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hblock : p ^ (3 * t) + p ^ (3 * t + 1) + p ^ (3 * t + 2) =
        (p ^ 2 + p + 1) * p ^ (3 * t) := by
      rw [pow_add p (3 * t) 1, pow_add p (3 * t) 2]
      ring
    have hsplit : (∑ i ∈ Finset.range (3 * t.succ), p ^ i) =
        (∑ i ∈ Finset.range (3 * t), p ^ i) +
          (p ^ (3 * t) + p ^ (3 * t + 1) + p ^ (3 * t + 2)) := by
      conv_lhs =>
        rw [show 3 * t.succ = ((3 * t + 1) + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    rw [hsplit, hblock]
    exact dvd_add ih ⟨_, rfl⟩

private lemma escape_not_eleven_dvd (y : ℕ) : ¬ 11 ∣ y ^ 2 + y + 1 := by
  intro hd
  have hcheck (b : ℕ) (hb : b < 11) : (b ^ 2 + b + 1) % 11 ≠ 0 := by
    interval_cases b <;> decide
  have hmod : (y ^ 2 + y + 1) % 11 = ((y % 11) ^ 2 + y % 11 + 1) % 11 := by
    conv_lhs => rw [Nat.add_mod _ 1, Nat.add_mod (y ^ 2) y, Nat.pow_mod]
    conv_rhs => rw [Nat.add_mod _ 1, Nat.add_mod ((y % 11) ^ 2) (y % 11)]
    simp only [Nat.mod_mod]
  exact hcheck (y % 11) (Nat.mod_lt y (by decide)) (hmod.symm.trans (Nat.mod_eq_zero_of_dvd hd))

private lemma escape_not_three_eleven_row {y e : ℕ} (hy : y.Prime) (hy3 : y ≠ 3)
    (he : Even e) (hd : 3 ∣ σ 1 (y ^ e))
    (hs : ∀ r : ℕ, r.Prime → r ∣ σ 1 (y ^ e) → r = 3 ∨ r = 11) : False := by
  have hnd : ¬ 3 ∣ y := fun h => hy3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hy).mp h).symm
  have hz := (ZMod.natCast_eq_zero_iff _ 3).mpr hd
  have h1 : y % 3 = 1 := by
    by_contra hn
    have hc : (y : ZMod 3) = -1 :=
      (escape_cast_of_mod_eq (n := 3) (x := y) (y := 2) (by omega)).trans (by decide)
    exact one_ne_zero ((escape_cast_row_of_neg_one hy he hc).symm.trans hz)
  have hc : (y : ZMod 3) = 1 := by
    simpa using (escape_cast_of_mod_eq (n := 3) (x := y) (y := 1) (by omega))
  rw [escape_cast_row hy, hc] at hz
  have hz' : ((e + 1 : ℕ) : ZMod 3) = 0 := by
    simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hz
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ 3).mp hz'
  have hdiv : y ^ 2 + y + 1 ∣ σ 1 (y ^ e) := by
    rw [sigma_one_apply_prime_pow hy, ht]
    exact escape_three_dvd_sum y t
  obtain ⟨s, hs'⟩ : ∃ s : ℕ, y = 3 * s + 1 := ⟨y / 3, by omega⟩
  have hprod : y ^ 2 + y + 1 = 3 * (3 * s ^ 2 + 3 * s + 1) := by
    rw [hs']
    ring
  have ht1 : 3 * s ^ 2 + 3 * s + 1 ≠ 1 := by
    have := hy.two_le
    omega
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd ht1
  have hr3 : r ≠ 3 := by
    rintro rfl
    omega
  have hrpoly : r ∣ y ^ 2 + y + 1 := hprod ▸ hrd.mul_left 3
  have hr11 := (hs r hr (hrpoly.trans hdiv)).resolve_left hr3
  exact escape_not_eleven_dvd y (hr11 ▸ hrpoly)

private lemma escape_rows_of_no_edge {x y z ex ey : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hz : z.Prime) (hxy : x ≠ y) (hx4 : x % 4 = 3) (hy4 : y % 4 = 3) (hz4 : z % 4 = 3)
    (hex : Even ex) (hex0 : ex ≠ 0) (hey : Even ey) (hey0 : ey ≠ 0)
    (hsx : ∀ r : ℕ, r.Prime → r ∣ σ 1 (x ^ ex) → r = x ∨ r = y ∨ r = z)
    (hsy : ∀ r : ℕ, r.Prime → r ∣ σ 1 (y ^ ey) → r = x ∨ r = y ∨ r = z)
    (hn : ¬ y ∣ σ 1 (x ^ ex)) : False := by
  have hs (r : ℕ) (hr : r.Prime) (hd : r ∣ σ 1 (x ^ ex)) : r = z := by
    rcases hsx r hr hd with rfl | rfl | hrz
    · exact (escape_self_not_dvd hx ex hd).elim
    · exact (hn hd).elim
    · exact hrz
  obtain ⟨rfl, rfl⟩ := escape_single_prime_row hx hz hx4 hex hex0 hz4 hs
  have h121 : σ 1 (3 ^ 4) = 121 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    decide
  have hzEq : (11 : ℕ) = z := hs 11 (by decide) (by rw [h121]; decide)
  subst z
  have hsy' (r : ℕ) (hr : r.Prime) (hd : r ∣ σ 1 (y ^ ey)) : r = 3 ∨ r = 11 := by
    rcases hsy r hr hd with hr3 | rfl | hr11
    · exact Or.inl hr3
    · exact (escape_self_not_dvd hy ey hd).elim
    · exact Or.inr hr11
  by_cases hd : 3 ∣ σ 1 (y ^ ey)
  · exact escape_not_three_eleven_row hy (Ne.symm hxy) hey hd hsy'
  · have hyEq := (escape_single_prime_row hy hz hy4 hey hey0 hz4 fun r hr hrd =>
      (hsy' r hr hrd).resolve_left fun hr3 => hd (hr3 ▸ hrd)).1
    exact hxy hyEq.symm

/-- Two distinct primes that are three modulo four cannot both have their even exponent divisor
sums supported on themselves and one other prime that is three modulo four.
Restricted result; no published source was checked; novelty not verified. -/
theorem not_two_rows_supported_of_mod_four {x y z ex ey : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hz : z.Prime) (hxy : x ≠ y) (hx4 : x % 4 = 3) (hy4 : y % 4 = 3) (hz4 : z % 4 = 3)
    (hex : Even ex) (hex0 : ex ≠ 0) (hey : Even ey) (hey0 : ey ≠ 0)
    (hsx : ∀ r : ℕ, r.Prime → r ∣ σ 1 (x ^ ex) → r = x ∨ r = y ∨ r = z)
    (hsy : ∀ r : ℕ, r.Prime → r ∣ σ 1 (y ^ ey) → r = x ∨ r = y ∨ r = z) : False := by
  by_cases hdy : y ∣ σ 1 (x ^ ex)
  · have : Fact x.Prime := ⟨hx⟩
    have : Fact y.Prime := ⟨hy⟩
    have hdx : ¬ x ∣ σ 1 (y ^ ey) := by
      intro hd
      have hone : legendreSym x y = 1 := legendreSym_eq_one_of_dvd_sigma_even hy hey hd
      have hneg : legendreSym x y = -1 := by
        have hrec := legendreSym_receiver_of_dvd_sigma_even (p := x) (r := y)
          (by omega) (by omega) hex hdy
        simpa [hx4, hy4] using hrec
      rw [hone] at hneg
      norm_num at hneg
    exact escape_rows_of_no_edge hy hx hz hxy.symm hy4 hx4 hz4 hey hey0 hex hex0
      (fun r hr hd => by simpa only [or_left_comm] using hsy r hr hd)
      (fun r hr hd => by simpa only [or_left_comm] using hsx r hr hd) hdx
  · exact escape_rows_of_no_edge hx hy hz hxy hx4 hy4 hz4 hex hex0 hey hey0 hsx hsy hdy

private lemma escape_factorization_special {N q a m : ℕ} (hq : q.Prime)
    (hN : N = q ^ a * m) (hm : m ≠ 0) (hqm : ¬ q ∣ m) : N.factorization q = a := by
  rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm, Finsupp.add_apply,
    Nat.Prime.factorization_pow hq, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hqm, add_zero]

private lemma escape_sigma_component_dvd {M p : ℕ} (hM : M ≠ 0) (hp : p.Prime) :
    σ 1 (p ^ M.factorization p) ∣ σ 1 M := by
  have hc : Nat.Coprime (p ^ M.factorization p) (ordCompl[p] M) :=
    (Nat.coprime_ordCompl hp hM).pow_left _
  have he : p ^ M.factorization p * ordCompl[p] M = M :=
    Nat.ordProj_mul_ordCompl_eq_self M p
  calc
    σ 1 (p ^ M.factorization p) ∣ σ 1 (p ^ M.factorization p) * σ 1 (ordCompl[p] M) :=
      ⟨_, rfl⟩
    _ = σ 1 M := by rw [← isMultiplicative_sigma.map_mul_of_coprime hc, he]

private lemma escape_sigma_pair_dvd {M u v : ℕ} (hM : M ≠ 0) (hu : u.Prime) (hv : v.Prime)
    (huv : u ≠ v) : σ 1 (u ^ M.factorization u) * σ 1 (v ^ M.factorization v) ∣ σ 1 M := by
  let C := ordCompl[u] M
  have hC : C ≠ 0 := (Nat.ordCompl_pos u hM).ne'
  have hf : C.factorization v = M.factorization v := by
    change (ordCompl[u] M).factorization v = _
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne huv.symm]
  have hd : σ 1 (v ^ M.factorization v) ∣ σ 1 C := by
    rw [← hf]
    exact escape_sigma_component_dvd hC hv
  have hc : Nat.Coprime (u ^ M.factorization u) C := (Nat.coprime_ordCompl hu hM).pow_left _
  have he : u ^ M.factorization u * C = M := Nat.ordProj_mul_ordCompl_eq_self M u
  calc
    σ 1 (u ^ M.factorization u) * σ 1 (v ^ M.factorization v) ∣
        σ 1 (u ^ M.factorization u) * σ 1 C := mul_dvd_mul (dvd_refl _) hd
    _ = σ 1 M := by rw [← isMultiplicative_sigma.map_mul_of_coprime hc, he]

/-- If the three prime factors of the Euler index are all three modulo four, the special
exponent is at least five.
Restricted result; no published source was checked; novelty not verified. -/
theorem five_le_special_exponent_of_three_primeFactors_mod_four {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (h3 : (eulerIndex q a m).primeFactors.card = 3)
    (h4 : ∀ p ∈ (eulerIndex q a m).primeFactors, p % 4 = 3) : 5 ≤ a := by
  let J := eulerIndex q a m
  have hJ : J ∣ m ^ 2 := eulerIndex_dvd_sq h hq hN hqm
  have hm : m ≠ 0 := fun hm => hqm (hm ▸ dvd_zero q)
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm
  have hqJ : ¬ q ∣ J := fun hd => hqm (hq.dvd_of_dvd_pow (hd.trans hJ))
  have hJ0 : J ≠ 0 := by
    intro hz
    exact hm2 (Nat.eq_zero_of_zero_dvd (hz ▸ hJ))
  have hqa : N.factorization q = a :=
    escape_factorization_special hq hN hm2 (fun hd => hqm (hq.dvd_of_dvd_pow hd))
  have haOdd : Odd a := by
    rcases Nat.even_or_odd a with ⟨j, hj⟩ | ho
    · exact (not_isSquare h ⟨q ^ j * m, by rw [hN, hj]; ring⟩).elim
    · exact ho
  have ha4 : a % 4 = 1 := by
    have hOdd : Odd (N.factorization q) := by rwa [hqa]
    simpa only [hqa] using (special_mod_four h hq hOdd).2
  have hSig : σ 1 (m ^ 2) = q ^ a * J := sigma_sq_eq_mul_eulerIndex h hq hN hqm
  let R (p : ℕ) := σ 1 (p ^ N.factorization p)
  have hf {p : ℕ} (hp : p ∈ J.primeFactors) : N.factorization p = (m ^ 2).factorization p := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpq : p ≠ q := by
      rintro rfl
      exact hqJ (Nat.dvd_of_mem_primeFactors hp)
    have hpd : ¬ p ∣ q ^ a := fun hd =>
      hpq ((Nat.prime_dvd_prime_iff_eq hp' hq).mp (hp'.dvd_of_dvd_pow hd))
    rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm2, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpd, zero_add]
  have he {p : ℕ} (hp : p ∈ J.primeFactors) : Even (N.factorization p) := by
    rw [hf hp, pow_two, Nat.factorization_mul hm hm, Finsupp.add_apply]
    exact ⟨m.factorization p, rfl⟩
  have he0 {p : ℕ} (hp : p ∈ J.primeFactors) : N.factorization p ≠ 0 := by
    have hd := (Nat.dvd_of_mem_primeFactors hp).trans hJ
    have hle := ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hm2).mp hd
    rw [hf hp]
    omega
  have hsupport {p r : ℕ} (hp : p ∈ J.primeFactors) (hr : r.Prime) (hd : r ∣ R p)
      (hnq : ¬ q ∣ R p) : r ∈ J.primeFactors := by
    have hRow : R p ∣ σ 1 (m ^ 2) := by
      dsimp only [R]
      rw [hf hp]
      exact escape_sigma_component_dvd hm2 (Nat.prime_of_mem_primeFactors hp)
    have hd' := hd.trans hRow
    rw [hSig] at hd'
    rcases (Nat.Prime.dvd_mul hr).mp hd' with hqpow | hJdvd
    · have hrq := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hqpow)
      exact (hnq (hrq ▸ hd)).elim
    · exact Nat.mem_primeFactors.mpr ⟨hr, hJdvd, hJ0⟩
  have hpair {u v w : ℕ} (hu : u ∈ J.primeFactors) (hv : v ∈ J.primeFactors)
      (hw : w ∈ J.primeFactors) (huv : u ≠ v)
      (hc : ∀ r ∈ J.primeFactors, r = u ∨ r = v ∨ r = w) : q ∣ R u ∨ q ∣ R v := by
    by_cases hqu : q ∣ R u
    · exact Or.inl hqu
    · right
      by_contra hqv
      exact not_two_rows_supported_of_mod_four (Nat.prime_of_mem_primeFactors hu)
        (Nat.prime_of_mem_primeFactors hv) (Nat.prime_of_mem_primeFactors hw) huv
        (h4 u hu) (h4 v hv) (h4 w hw) (he hu) (he0 hu) (he hv) (he0 hv)
        (fun r hr hd => hc r (hsupport hu hr hd hqu)) (fun r hr hd => hc r (hsupport hv hr hd hqv))
  have hbound {u v : ℕ} (hu : u ∈ J.primeFactors) (hv : v ∈ J.primeFactors) (huv : u ≠ v)
      (hqu : q ∣ R u) (hqv : q ∣ R v) : 5 ≤ a := by
    have hRows : R u * R v ∣ σ 1 (m ^ 2) := by
      dsimp only [R]
      rw [hf hu, hf hv]
      exact escape_sigma_pair_dvd hm2 (Nat.prime_of_mem_primeFactors hu)
        (Nat.prime_of_mem_primeFactors hv) huv
    have hq2 : q ^ 2 ∣ σ 1 (m ^ 2) := by
      rw [pow_two]
      exact (mul_dvd_mul hqu hqv).trans hRows
    have ha2 := (hq.pow_dvd_iff_le_factorization (sigma_pos 1 _ hm2).ne').mp hq2
    rw [escape_factorization_special hq hSig hJ0 hqJ] at ha2
    omega
  change J.primeFactors.card = 3 at h3
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp h3
  have hc (p : ℕ) : p ∈ J.primeFactors ↔ p = x ∨ p = y ∨ p = z := by
    rw [hxyz, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  have hx : x ∈ J.primeFactors := (hc x).mpr (Or.inl rfl)
  have hy : y ∈ J.primeFactors := (hc y).mpr (Or.inr (Or.inl rfl))
  have hz : z ∈ J.primeFactors := (hc z).mpr (Or.inr (Or.inr rfl))
  by_cases hqx : q ∣ R x
  · have hcyz (p : ℕ) (hp : p ∈ J.primeFactors) : p = y ∨ p = z ∨ p = x := by
      rcases (hc p).mp hp with hp | hp | hp
      · exact Or.inr (Or.inr hp)
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
    rcases hpair hy hz hx hyz hcyz with hqy | hqz
    · exact hbound hx hy hxy hqx hqy
    · exact hbound hx hz hxz hqx hqz
  · have hcxz (p : ℕ) (hp : p ∈ J.primeFactors) : p = x ∨ p = z ∨ p = y := by
      rcases (hc p).mp hp with hp | hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inr hp)
      · exact Or.inr (Or.inl hp)
    have hqy := (hpair hx hy hz hxy (fun p hp => (hc p).mp hp)).resolve_left hqx
    have hqz := (hpair hx hz hy hxz hcxz).resolve_left hqx
    exact hbound hy hz hyz hqy hqz

/-- With exactly three prime factors in the Euler index and special exponent below five, some
prime factor of the index is one modulo four.
Restricted result; no published source was checked; novelty not verified. -/
theorem exists_mod_four_eq_one_of_three_primeFactors {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (h3 : (eulerIndex q a m).primeFactors.card = 3) (ha : a < 5) :
    ∃ p ∈ (eulerIndex q a m).primeFactors, p % 4 = 1 := by
  by_contra hn
  have h4 (p : ℕ) (hp : p ∈ (eulerIndex q a m).primeFactors) : p % 4 = 3 := by
    have hd := (Nat.dvd_of_mem_primeFactors hp).trans (eulerIndex_dvd_sq h hq hN hqm)
    have hpN : p ∣ N := hN ▸ hd.mul_left (q ^ a)
    have hpo := Nat.odd_iff.mp (h.odd.of_dvd_nat hpN)
    have hp1 : p % 4 ≠ 1 := fun h1 => hn ⟨p, hp, h1⟩
    omega
  exact (not_lt_of_ge (five_le_special_exponent_of_three_primeFactors_mod_four h hq hN hqm h3 h4))
    ha

end OddPerfect

#print axioms OddPerfect.not_two_rows_supported_of_mod_four
#print axioms OddPerfect.five_le_special_exponent_of_three_primeFactors_mod_four
#print axioms OddPerfect.exists_mod_four_eq_one_of_three_primeFactors
