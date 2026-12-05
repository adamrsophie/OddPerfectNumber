import OddPerfect.SpecialShortRow

/-!
# Where the mass sits when q^a < m fails

For a row x = p^e of an odd perfect number N = q^a m^2 let z be σ(x) with every factor q
removed. Fix k and a set T of ordinary primes such that x^(k - 1) ≤ z^k for every ordinary
prime outside T. If m ≤ q^a, then N^k Z^(3k) < 2^(3k) N^2 X^(3(k - 1)), where X is the
product of the rows of T and Z the product of their z. A row with z^3 < x^2 has index e + 1
equal to the order of p modulo q (for q at least 5). So with T the rows whose index is the
order: N Z^9 < 512 X^6; these rows carry more than the sixth root of N / 512. The inequality
q^a < m is not proved for a general special prime. Statements about a hypothetical odd
perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma rcc_dvd_sub_one_iff {q x : ℕ} (hx : 1 ≤ x) :
    q ∣ x - 1 ↔ (x : ZMod q) = 1 := by
  rw [← Nat.modEq_iff_dvd' hx, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]

private lemma rcc_pow_padicValNat_dvd {q n : ℕ} [Fact q.Prime] :
    q ^ padicValNat q n ∣ n := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd _ _

private lemma rcc_lt_sigma_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    p ^ e < σ 1 (p ^ e) := by
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  have hs : σ 1 (p ^ (j + 1)) = σ 1 (p ^ j) + p ^ (j + 1) := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
      Finset.sum_range_succ _ (j + 1)]
  have hpos := sigma_pos 1 (p ^ j) (pow_ne_zero _ hp.ne_zero)
  rw [hs]
  omega

private lemma rcc_succ_cube_le_pow (e : ℕ) (he : 2 ≤ e) : (e + 1) ^ 3 ≤ 11 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    calc
      (k + 1 + 1) ^ 3 ≤ (2 * (k + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (k + 1) ^ 3 := by ring
      _ ≤ 8 * 11 ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ 11 * 11 ^ k := Nat.mul_le_mul_right _ (by decide)
      _ = 11 ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma rcc_large_index_cube_le_pow (t : ℕ) (ht : 5 ≤ t) :
    t ^ 3 ≤ 3 ^ (3 * (t - 3) + 2) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hexp : 3 * (k + 1 - 3) + 2 = (3 * (k - 3) + 2) + 3 := by omega
    calc
      (k + 1) ^ 3 ≤ (k * 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = k ^ 3 * 3 ^ 3 := mul_pow _ _ _
      _ ≤ 3 ^ (3 * (k - 3) + 2) * 3 ^ 3 := Nat.mul_le_mul_right _ ih
      _ = 3 ^ (3 * (k + 1 - 3) + 2) := by
        rw [hexp, pow_add 3 (3 * (k - 3) + 2) 3]

private lemma rcc_geom_mul_pred {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) * (p - 1) = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    have hn : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
    have hs : p ^ n * (p - 1) + p ^ n = p ^ n * p := by
      calc
        _ = p ^ n * (p - 1 + 1) := by rw [mul_add, mul_one]
        _ = _ := by rw [Nat.sub_add_cancel hp]
    omega

/-- If the cube of the part of a row divisor sum prime to `q` is below the square of the
row, then the order of `p` modulo `q` is the row index `e + 1`.
No published source was checked; novelty not verified. -/
theorem orderOf_eq_of_ordCompl_sigma_pow_three_lt {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq5 : 5 ≤ q) (hpq : p ≠ q) (he : Even e) (he0 : 0 < e)
    (hsel : (ordCompl[q] (σ 1 (p ^ e))) ^ 3 < (p ^ e) ^ 2) :
    orderOf (p : ZMod q) = e + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  by_contra hne
  let x := p ^ e
  let s := σ 1 (p ^ e)
  let z := ordCompl[q] s
  change z ^ 3 < x ^ 2 at hsel
  have hx : 0 < x := pow_pos hp.pos _
  have hs : x < s := rcc_lt_sigma_prime_pow hp he0
  have hzs : q ^ padicValNat q s * z = s := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hq]
    change q ^ s.factorization q * ordCompl[q] s = s
    rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hq2 : q ≠ 2 := by omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases hdp : q ∣ p - 1
  · have he2 : 2 ≤ e := by obtain ⟨j, hj⟩ := he; omega
    have hp11 : 11 ≤ p := by
      obtain ⟨r, hr⟩ := hdp
      have hr2 : 2 ≤ r := by
        by_cases hr0 : r = 0
        · rw [hr0, mul_zero] at hr
          omega
        by_cases hr1 : r = 1
        · rw [hr1, mul_one] at hr
          have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
          have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
          omega
        omega
      have hqr := Nat.mul_le_mul_left q hr2
      omega
    have hw : padicValNat q s = padicValNat q (e + 1) :=
      padicValNat_sigma_prime_pow_of_dvd_pred hp hq hq2 hdp
    rw [hw] at hzs
    have hqle : q ^ padicValNat q (e + 1) ≤ e + 1 :=
      Nat.le_of_dvd (by omega) rcc_pow_padicValNat_dvd
    have hz : x ≤ z * (e + 1) := calc
      x ≤ s := hs.le
      _ = z * q ^ padicValNat q (e + 1) := hzs.symm.trans (Nat.mul_comm _ _)
      _ ≤ _ := Nat.mul_le_mul_left _ hqle
    have hbound : (e + 1) ^ 3 ≤ x :=
      (rcc_succ_cube_le_pow e he2).trans (Nat.pow_le_pow_left hp11 e)
    have hmul : x ^ 2 * x ≤ z ^ 3 * x := calc
      _ = x ^ 3 := by ring
      _ ≤ (z * (e + 1)) ^ 3 := Nat.pow_le_pow_left hz 3
      _ = z ^ 3 * (e + 1) ^ 3 := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hbound
    exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_right hsel hx)
  let d := orderOf (p : ZMod q)
  change d ≠ e + 1 at hne
  by_cases hdv : d ∣ e + 1
  swap
  · have hw : padicValNat q s = 0 :=
      padicValNat_sigma_prime_pow_of_not_orderOf_dvd hp hq hdv
    have hz : z = s := by simpa only [hw, pow_zero, one_mul] using hzs
    refine (not_lt_of_ge ?_) hsel
    calc
      x ^ 2 = x ^ 2 * 1 := (mul_one _).symm
      _ ≤ x ^ 2 * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 3 := by ring
      _ ≤ z ^ 3 := Nat.pow_le_pow_left (by rw [hz]; exact hs.le) 3
  have hd1 : d ≠ 1 := by
    intro h1
    apply hdp
    rw [rcc_dvd_sub_one_iff hp.one_lt.le]
    exact orderOf_eq_one_iff.mp h1
  have hd0 : d ≠ 0 := by rintro h0; rw [h0] at hdv; simp at hdv
  have hw := padicValNat_sigma_prime_pow_of_orderOf_dvd hp hq hq2 hpq
    (show 1 < d by omega) hdv
  obtain ⟨t, ht⟩ := hdv
  change padicValNat q s =
    padicValNat q (p ^ d - 1) + padicValNat q ((e + 1) / d) at hw
  rw [ht, Nat.mul_div_cancel_left _ (by omega)] at hw
  rw [hw] at hzs
  have hodd : Odd (d * t) := by rw [← ht]; exact he.add_one
  have ht1 : t ≠ 1 := by rintro rfl; exact hne (by rw [ht, mul_one])
  have hd3 : 3 ≤ d := by obtain ⟨j, hj⟩ := (Nat.odd_mul.mp hodd).1; omega
  have ht3 : 3 ≤ t := by obtain ⟨j, hj⟩ := (Nat.odd_mul.mp hodd).2; omega
  let v := padicValNat q (p ^ d - 1)
  let u := padicValNat q t
  let G := ∑ i ∈ Finset.range t, (p ^ d) ^ i
  have hcop : Nat.Coprime (q ^ v) (p - 1) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hdp)
  obtain ⟨c, hc⟩ := hcop.mul_dvd_of_dvd_of_dvd
    (show q ^ v ∣ p ^ d - 1 from rcc_pow_padicValNat_dvd)
    (show p - 1 ∣ p ^ d - 1 by simpa using Nat.sub_dvd_pow_sub_pow p 1 d)
  have hcpos : 0 < c := by
    have hpd : 1 < p ^ d := Nat.one_lt_pow hd0 hp.one_lt
    apply Nat.pos_of_ne_zero
    intro hc0
    rw [hc0, mul_zero] at hc
    omega
  let A := ∑ i ∈ Finset.range d, p ^ i
  have hsG : s = A * G := by
    change σ 1 (p ^ e) = A * G
    rw [sigma_one_apply_prime_pow hp, ht]
    exact geom_sum_mul_index p d t
  have hA : A = q ^ v * c := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p - 1 by omega)
    calc
      (p - 1) * A = A * (p - 1) := Nat.mul_comm _ _
      _ = p ^ d - 1 := rcc_geom_mul_pred hp.one_lt.le d
      _ = (p - 1) * (q ^ v * c) := hc.trans (by ac_rfl)
  have hzc : q ^ u * z = c * G := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos v)
    calc
      _ = q ^ (v + u) * z := by rw [pow_add, mul_assoc]
      _ = s := hzs
      _ = _ := by rw [hsG, hA, mul_assoc]
  have hG : p ^ (d * (t - 1)) ≤ G := by
    rw [pow_mul]
    exact Finset.single_le_sum (f := fun i => (p ^ d) ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hudvd : q ^ u ∣ t := rcc_pow_padicValNat_dvd
  have hu3 : (q ^ u) ^ 3 ≤ p ^ (d * (t - 3) + 2) := by
    by_cases hu : u = 0
    · rw [hu, pow_zero, one_pow]
      exact Nat.one_le_pow _ _ hp.pos
    · have ht5 := hq5.trans (Nat.le_of_dvd (by omega) ((dvd_pow_self q hu).trans hudvd))
      calc
        _ ≤ t ^ 3 := Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hudvd) 3
        _ ≤ 3 ^ (3 * (t - 3) + 2) := rcc_large_index_cube_le_pow t ht5
        _ ≤ p ^ (3 * (t - 3) + 2) := Nat.pow_le_pow_left hp3 _
        _ ≤ _ := Nat.pow_le_pow_right hp.pos
          (Nat.add_le_add_right (Nat.mul_le_mul_right (t - 3) hd3) 2)
  have hgap : d * (t - 1) * 3 = e * 2 + (d * (t - 3) + 2) := by
    have h1 : d * (t - 1) + d = d * t := by
      calc
        _ = d * (t - 1 + 1) := by rw [mul_add, mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
    have h3 : d * (t - 3) + d * 3 = d * t := by
      rw [← Nat.mul_add, Nat.sub_add_cancel ht3]
    omega
  have hmul : x ^ 2 * (q ^ u) ^ 3 ≤ z ^ 3 * (q ^ u) ^ 3 := calc
    _ ≤ x ^ 2 * p ^ (d * (t - 3) + 2) := Nat.mul_le_mul_left _ hu3
    _ = (p ^ (d * (t - 1))) ^ 3 := by
      dsimp only [x]
      rw [← pow_mul p e 2, ← pow_add, ← hgap, pow_mul]
    _ ≤ (q ^ u * z) ^ 3 := Nat.pow_le_pow_left
      (hG.trans (by rw [hzc, mul_comm]; exact Nat.le_mul_of_pos_right _ hcpos)) 3
    _ = _ := by rw [mul_pow, mul_comm]
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_right hsel (pow_pos (pow_pos hq.pos u) 3))

private lemma rcc_ordCompl_prod {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[q] (∏ p ∈ S, f p) = ∏ p ∈ S, ordCompl[q] (f p) := by
  have : Fact q.Prime := ⟨hq⟩
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, pow_zero] using
      (show ordCompl[q] (q ^ 0) = 1 by rw [Nat.ordCompl_self_pow hq])
  | @insert p S hp ih =>
    simp only [Finset.prod_insert hp, Nat.ordCompl_mul, ih]

/-- Suppose the square root of the ordinary part is at most the special power. For every
ordinary row outside `T`, suppose the row to the power `k - 1` is at most its divisor sum
with factors of `q` removed to the power `k`. Then `N` to the power `k` times the product
of those reduced divisor sums over `T` to the power `3 * k` is strictly below 2 to the
power `3 * k` times `N` squared and the product of rows over `T` to the power `3 * (k - 1)`.
No published source was checked; novelty not verified. -/
theorem pow_mul_prod_ordCompl_pow_lt_of_le_special_pow {N q a m k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a)
    (T : Finset ℕ) (hT : T ⊆ N.primeFactors.erase q)
    (hun : ∀ p ∈ N.primeFactors.erase q, p ∉ T →
      (p ^ N.factorization p) ^ (k - 1) ≤ (ordCompl[q] (σ 1 (p ^ N.factorization p))) ^ k) :
    N ^ k * (∏ p ∈ T, ordCompl[q] (σ 1 (p ^ N.factorization p))) ^ (3 * k) <
      2 ^ (3 * k) * N ^ 2 * (∏ p ∈ T, p ^ N.factorization p) ^ (3 * (k - 1)) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hm0, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  by_cases hk : k = 0
  · subst k
    have hQ : 1 < q ^ a := Nat.one_lt_pow (by have := ha.pos; omega) hq.one_lt
    have hN1 : 1 < N := by
      rw [hN]
      exact hQ.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hm 2))
    simpa only [Nat.zero_sub, mul_zero, pow_zero, one_mul, mul_one] using
      (Nat.one_lt_pow (by decide : (2 : ℕ) ≠ 0) hN1)
  let O := N.primeFactors.erase q
  let x (p : ℕ) := p ^ N.factorization p
  let z (p : ℕ) := ordCompl[q] (σ 1 (x p))
  let X := ∏ p ∈ T, x p
  let Z := ∏ p ∈ T, z p
  let Y := ∏ p ∈ O \ T, x p
  let W := ∏ p ∈ O \ T, z p
  let Q := q ^ a
  let J := eulerIndex q a m
  change N ^ k * Z ^ (3 * k) < 2 ^ (3 * k) * N ^ 2 * X ^ (3 * (k - 1))
  have hN' : N = Q * m ^ 2 := hN
  have hsplit (f : ℕ → ℕ) :
      (∏ p ∈ T, f p) * (∏ p ∈ O \ T, f p) = ∏ p ∈ O, f p := by
    rw [mul_comm, Finset.prod_sdiff hT]
  have hmass : m ^ 2 = X * Y := (sq_eq_ordinary_prod h hq hN hqm).trans (hsplit x).symm
  have hprime : ∀ p ∈ O, p.Prime :=
    fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hrows : σ 1 (m ^ 2) = ∏ p ∈ O, σ 1 (x p) := by
    rw [sq_eq_ordinary_prod h hq hN hqm]
    exact sigma_prod_prime_powers O (fun p => N.factorization p) hprime
  have hZJ : Z * W ≤ J := calc
    _ = ∏ p ∈ O, z p := hsplit z
    _ = ordCompl[q] (σ 1 (m ^ 2)) := by
      rw [hrows, rcc_ordCompl_prod hq]
    _ = ordCompl[q] J := by
      rw [sigma_sq_eq_mul_eulerIndex h hq hN hqm, Nat.ordCompl_mul,
        Nat.ordCompl_self_pow hq, one_mul]
    _ ≤ J := Nat.div_le_self _ _
  have hdef : Q * J < 2 * m ^ 2 := by
    simpa only [sigma_sq_eq_mul_eulerIndex h hq hN hqm] using sigma_sq_lt h hq hN hqm
  have hYW : Y ^ (k - 1) ≤ W ^ k := by
    have hrow : ∀ p ∈ O \ T, x p ^ (k - 1) ≤ z p ^ k := fun p hp =>
      hun p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
    dsimp only [Y, W]
    simpa only [Finset.prod_pow] using Finset.prod_le_prod hrow
  have hA : (Z * Q) ^ k < 2 ^ k * m ^ 2 * X ^ (k - 1) := by
    have hmul : (Z * Q) ^ k * Y ^ (k - 1) <
        (2 ^ k * m ^ 2 * X ^ (k - 1)) * Y ^ (k - 1) := calc
      _ ≤ (Z * Q) ^ k * W ^ k := Nat.mul_le_mul_left _ hYW
      _ = (Q * (Z * W)) ^ k := by
        simp only [mul_pow]
        exact (mul_right_comm (Z ^ k) (Q ^ k) (W ^ k)).trans (mul_comm _ _)
      _ ≤ (Q * J) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hZJ) _
      _ < (2 * m ^ 2) ^ k := Nat.pow_lt_pow_left hdef (by omega)
      _ = 2 ^ k * (m ^ 2 * (m ^ 2) ^ (k - 1)) := by
        rw [mul_pow, ← pow_succ', show k - 1 + 1 = k by omega]
      _ = _ := by
        have hmasspow : (m ^ 2) ^ (k - 1) = X ^ (k - 1) * Y ^ (k - 1) := by
          rw [hmass, mul_pow]
        rw [hmasspow]
        ac_rfl
    exact lt_of_not_ge fun hge => (not_le_of_gt hmul) (Nat.mul_le_mul_right _ hge)
  have hcube : Z ^ (3 * k) * Q ^ (3 * k) < 2 ^ (3 * k) * m ^ 6 * X ^ (3 * (k - 1)) := by
    have h3 : ((Z * Q) ^ k) ^ 3 < (2 ^ k * m ^ 2 * X ^ (k - 1)) ^ 3 :=
      Nat.pow_lt_pow_left hA (by decide)
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm k 3, Nat.mul_comm (k - 1) 3] using h3
  have hmassle : m ^ 6 * (m ^ 2) ^ k ≤ N ^ 2 * Q ^ (2 * k) := calc
    _ = m ^ 4 * m ^ (2 * k + 2) := by
      simp only [← pow_mul, ← pow_add, show 6 + 2 * k = 4 + (2 * k + 2) by omega]
    _ ≤ m ^ 4 * Q ^ (2 * k + 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
    _ = _ := by
      rw [hN', mul_pow, ← pow_mul m 2 2, pow_add Q (2 * k) 2]
      calc
        _ = (m ^ 4 * Q ^ (2 * k)) * Q ^ 2 := (mul_assoc _ _ _).symm
        _ = Q ^ 2 * (m ^ 4 * Q ^ (2 * k)) := mul_comm _ _
        _ = _ := (mul_assoc _ _ _).symm
  have hmul : (N ^ k * Z ^ (3 * k)) * Q ^ (2 * k) <
      (2 ^ (3 * k) * N ^ 2 * X ^ (3 * (k - 1))) * Q ^ (2 * k) := calc
    _ = (Z ^ (3 * k) * Q ^ (3 * k)) * (m ^ 2) ^ k := by
      rw [hN', mul_pow]
      calc
        _ = Z ^ (3 * k) * (Q ^ k * Q ^ (2 * k)) * (m ^ 2) ^ k := by
          rw [mul_comm (Q ^ k * (m ^ 2) ^ k) (Z ^ (3 * k)), mul_assoc,
            mul_right_comm (Q ^ k) ((m ^ 2) ^ k) (Q ^ (2 * k)), ← mul_assoc]
        _ = _ := by rw [← pow_add, show k + 2 * k = 3 * k by omega]
    _ < (2 ^ (3 * k) * m ^ 6 * X ^ (3 * (k - 1))) * (m ^ 2) ^ k :=
      Nat.mul_lt_mul_of_pos_right hcube (pow_pos (pow_pos hm 2) k)
    _ = (2 ^ (3 * k) * X ^ (3 * (k - 1))) * (m ^ 6 * (m ^ 2) ^ k) := by ac_rfl
    _ ≤ (2 ^ (3 * k) * X ^ (3 * (k - 1))) * (N ^ 2 * Q ^ (2 * k)) :=
      Nat.mul_le_mul_left _ hmassle
    _ = _ := by ac_rfl
  exact lt_of_not_ge fun hge => (not_le_of_gt hmul) (Nat.mul_le_mul_right _ hge)

private lemma rcc_ordinary {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p ∈ N.primeFactors) (hpq : p ≠ q) :
    p.Prime ∧ p ≠ 2 ∧ Even (N.factorization p) ∧ 0 < N.factorization p := by
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hpp := Nat.prime_of_mem_primeFactors hp
  refine ⟨hpp, fun h2 => h.not_two_dvd (h2 ▸ Nat.dvd_of_mem_primeFactors hp), ?_, ?_⟩
  · rw [hfac p hpq, Nat.factorization_pow]
    exact ⟨m.factorization p, by simp [two_mul]⟩
  · rw [← Nat.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

/-- When the square root of the ordinary part is at most the special power, the sixth power
of the product of rows whose indices equal their orders modulo `q`, times 512, exceeds
`N` times the ninth power of the product of their divisor sums with factors of `q` removed.
No published source was checked; novelty not verified. -/
theorem mul_prod_ordCompl_pow_nine_lt_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    N * (∏ p ∈ (N.primeFactors.erase q).filter
        (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1),
        ordCompl[q] (σ 1 (p ^ N.factorization p))) ^ 9 <
      512 * (∏ p ∈ (N.primeFactors.erase q).filter
        (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1),
        p ^ N.factorization p) ^ 6 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  let T := (N.primeFactors.erase q).filter
    (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1)
  have hT : T ⊆ N.primeFactors.erase q := Finset.filter_subset _ _
  have hun : ∀ p ∈ N.primeFactors.erase q, p ∉ T →
      (p ^ N.factorization p) ^ 2 ≤ (ordCompl[q] (σ 1 (p ^ N.factorization p))) ^ 3 := by
    intro p hp hpT
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpp, hp2, he, he0⟩ := rcc_ordinary h hq hN hqm hpN hpq
    exact le_of_not_gt fun hrow =>
      hpT (Finset.mem_filter.mpr
        ⟨hp, orderOf_eq_of_ordCompl_sigma_pow_three_lt hpp hq hp2 hq5 hpq he he0 hrow⟩)
  have hbound := pow_mul_prod_ordCompl_pow_lt_of_le_special_pow (k := 3) h hq hN hqm hle T hT hun
  let Z := ∏ p ∈ T, ordCompl[q] (σ 1 (p ^ N.factorization p))
  let X := ∏ p ∈ T, p ^ N.factorization p
  change N ^ 3 * Z ^ 9 < 512 * N ^ 2 * X ^ 6 at hbound
  change N * Z ^ 9 < 512 * X ^ 6
  apply lt_of_not_ge
  intro hge
  apply not_le_of_gt hbound
  calc
    512 * N ^ 2 * X ^ 6 = (512 * X ^ 6) * N ^ 2 := by ac_rfl
    _ ≤ (N * Z ^ 9) * N ^ 2 := Nat.mul_le_mul_right _ hge
    _ = N ^ 3 * Z ^ 9 := by ring

end OddPerfect

#print axioms OddPerfect.orderOf_eq_of_ordCompl_sigma_pow_three_lt
#print axioms OddPerfect.pow_mul_prod_ordCompl_pow_lt_of_le_special_pow
#print axioms OddPerfect.mul_prod_ordCompl_pow_nine_lt_of_le_special_pow
