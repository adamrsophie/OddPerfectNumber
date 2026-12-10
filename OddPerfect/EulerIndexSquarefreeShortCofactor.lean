import OddPerfect.EulerIndexSquarefreeReturn

/-!
# Squarefree Euler index, special prime 2 mod 3: a common prime with a short cofactor

For distinct odd primes r, q with q ≥ 5 and even e > 0: if the part of σ(r^e) prime to q is
less than r^2 + r + 1, then e + 1 is prime and equals the order of r modulo q.

Setting: N = q^a m^2 odd perfect, J = σ(m^2)/q^a the Euler index, σ(q^a)/2 = b^2 u with u
squarefree, n = (a + 1)/2. Assume J squarefree and q ≡ 2 mod 3. Let c_r be the part of the
row of r prime to q. The c_r of the primes of u multiply to a divisor of u, and c_r > r^2
whenever c_r ≥ r^2 + r + 1, so the product of the primes of u with c_r ≥ r^2 + r + 1 is at
most the product of the primes of u with c_r < r^2 + r + 1; the latter are common primes of
b and u. With the primitive primes of the divisors of a + 1 that are multiples of the
largest prime p of n:

  (p + 1)^M ≤ (p + 1)^t rad(n) Y^2,

M the number of those divisors, t the number of common primes whose row is a power of q, Y
the product of the common primes r outside n with c_r < r^2 + r + 1. Hence Y > 1: some
common prime r of b and u outside n has 1 < c_r < r^2 + r + 1; its row length e_r + 1 is a
prime k, the order of r modulo q is k, and k divides q - 1.

These are necessary conditions. A squarefree Euler index is not excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eissc_sigma_ne_zero {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) ≠ 0 :=
  (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'

private lemma eissc_sigma_special {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    σ 1 (q ^ a) = 2 * (b ^ 2 * u) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have he : σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by omega
  rw [hT] at he
  exact he

private lemma eissc_half_data {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    a + 1 = 2 * ((a + 1) / 2) ∧ Odd ((a + 1) / 2) := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd := Nat.odd_iff.mp ha
  have h4 := (mod_four_special h hq (hqa ▸ ha)).2
  rw [hqa] at h4
  exact ⟨by omega, Nat.odd_iff.mpr (by omega)⟩

private lemma eissc_ne_two_dvd {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : ¬ r ∣ 2 :=
  fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)

private lemma eissc_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma eissc_common_mem {b u r : ℕ} (hb : b ≠ 0) :
    r ∈ (Nat.gcd b u).primeFactors ↔ r.Prime ∧ r ∣ b ∧ r ∣ u := by
  constructor
  · intro hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    exact ⟨Nat.prime_of_mem_primeFactors hr, hd.trans (Nat.gcd_dvd_left b u),
      hd.trans (Nat.gcd_dvd_right b u)⟩
  · rintro ⟨hr, hrb, hru⟩
    have hg : Nat.gcd b u ≠ 0 := by
      intro hz
      exact hb (Nat.eq_zero_of_zero_dvd (hz ▸ Nat.gcd_dvd_left b u))
    exact Nat.mem_primeFactors.mpr ⟨hr, Nat.dvd_gcd hrb hru, hg⟩

private lemma eissc_factorization_pos {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : n ≠ 0) :
    0 < n.factorization p := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
  exact Nat.pos_of_ne_zero hm

private lemma eissc_val_dvd_iff {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_dvd_iff_le hn

private lemma eissc_pure_dvd_half {N q a m b u r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrb : r ∣ b) (hb : b ≠ 0)
    (hc : ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1) : r ∣ (a + 1) / 2 := by
  obtain ⟨w, hw⟩ := (ordCompl_eq_one_iff_exists_eq_pow hq (eissc_sigma_ne_zero hr _)).mp hc
  have hrs : r ∣ σ 1 (q ^ a) := by
    rw [eissc_sigma_special h hq hN hqm hT]
    exact ((hrb.trans (dvd_pow_self b two_ne_zero)).mul_right u).mul_left 2
  have hv := padicValNat_half_succ_add_of_sigma_eq_special_pow h hq hN hqm hT hr hr2 hrs hw
  have hbv : 1 ≤ padicValNat r b :=
    (eissc_val_dvd_iff hr hb).mp (by simpa only [pow_one] using hrb)
  have hnv : 1 ≤ padicValNat r ((a + 1) / 2) := by
    split_ifs at hv <;> omega
  have hn0 : (a + 1) / 2 ≠ 0 := by
    have := (eissc_half_data h hq hN hqm).1
    omega
  simpa only [pow_one] using (eissc_val_dvd_iff hr hn0).mpr hnv

private lemma eissc_ordCompl_eq_self {q x : ℕ} (hq : ¬ q ∣ x) : ordCompl[q] x = x := by
  rw [Nat.factorization_eq_zero_of_not_dvd hq, pow_zero, Nat.div_one]

private lemma eissc_prod_dvd {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ r ∈ S, f r) ∣ ∏ r ∈ T, f r := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma eissc_prod_pos {S : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ r ∈ S, 0 < f r) :
    0 < ∏ r ∈ S, f r :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun r hr => (hf r hr).ne')

private lemma eissc_prod_le_of_subset {S T : Finset ℕ} {f : ℕ → ℕ} (hST : S ⊆ T)
    (hf : ∀ r ∈ T, 0 < f r) : (∏ r ∈ S, f r) ≤ ∏ r ∈ T, f r :=
  Nat.le_of_dvd (eissc_prod_pos hf) (eissc_prod_dvd hST f)

private lemma eissc_prod_lt {S : Finset ℕ} {f g : ℕ → ℕ} (hS : S.Nonempty)
    (hf : ∀ r ∈ S, 0 < f r) (hfg : ∀ r ∈ S, f r < g r) :
    (∏ r ∈ S, f r) < ∏ r ∈ S, g r := by
  obtain ⟨r, hr⟩ := hS
  have hnr : r ∉ S.erase r := by simp
  have he (k : ℕ → ℕ) : (∏ x ∈ S, k x) = k r * ∏ x ∈ S.erase r, k x := by
    calc
      (∏ x ∈ S, k x) = ∏ x ∈ insert r (S.erase r), k x := by rw [Finset.insert_erase hr]
      _ = _ := Finset.prod_insert hnr
  rw [he f, he g]
  have hpos := eissc_prod_pos (S := S.erase r) (fun x hx => hf x (Finset.mem_erase.mp hx).2)
  have hle : (∏ x ∈ S.erase r, f x) ≤ ∏ x ∈ S.erase r, g x :=
    Finset.prod_le_prod fun x hx => (hfg x (Finset.mem_erase.mp hx).2).le
  exact (Nat.mul_lt_mul_of_pos_right (hfg r hr) hpos).trans_le (Nat.mul_le_mul_left _ hle)

private lemma eissc_pow_card_le_prod {S : Finset ℕ} {k : ℕ} (hk : ∀ r ∈ S, k ≤ r) :
    k ^ S.card ≤ ∏ r ∈ S, r := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod hk

private lemma eissc_ordCompl_pos {q x : ℕ} (hx : x ≠ 0) : 0 < ordCompl[q] x := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := Nat.ordProj_mul_ordCompl_eq_self x q
  rw [hz, mul_zero] at h
  exact hx h.symm

private lemma eissc_ordCompl_mul {q x y : ℕ} (hq : q.Prime) (hx : x ≠ 0) (hy : y ≠ 0) :
    ordCompl[q] (x * y) = ordCompl[q] x * ordCompl[q] y := by
  have h := Nat.ordProj_mul_ordCompl_eq_self (x * y) q
  change q ^ (x * y).factorization q * ordCompl[q] (x * y) = x * y at h
  have hpow : q ^ (x * y).factorization q = q ^ x.factorization q * q ^ y.factorization q := by
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply, pow_add]
  have hpos : 0 < q ^ x.factorization q * q ^ y.factorization q :=
    Nat.mul_pos (pow_pos hq.pos _) (pow_pos hq.pos _)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    _ = x * y := (congrArg (fun z => z * ordCompl[q] (x * y)) hpow.symm).trans h
    _ = (ordProj[q] x * ordCompl[q] x) * (ordProj[q] y * ordCompl[q] y) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]
    _ = _ := by
      ac_rfl

private lemma eissc_geom_pos {x k : ℕ} (hk : 0 < k) :
    0 < ∑ i ∈ Finset.range k, x ^ i := by
  have h : x ^ 0 ≤ ∑ i ∈ Finset.range k, x ^ i :=
    Finset.single_le_sum (f := fun i => x ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk)
  rw [pow_zero] at h
  omega

private lemma eissc_geom_three_le {x k : ℕ} (hk : 3 ≤ k) :
    x ^ 2 + x + 1 ≤ ∑ i ∈ Finset.range k, x ^ i := by
  have h : (∑ i ∈ Finset.range 3, x ^ i) = x ^ 2 + x + 1 := by
    rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
      Finset.sum_range_zero]
    ring
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun _ _ _ => Nat.zero_le _)

private lemma eissc_sigma_ge {r e : ℕ} (hr : r.Prime) (he : 2 ≤ e) :
    r ^ 2 + r + 1 ≤ σ 1 (r ^ e) := by
  rw [sigma_one_apply_prime_pow hr]
  exact eissc_geom_three_le (by omega)

private lemma eissc_dvd_sigma_of_short {r q e : ℕ} (hr : r.Prime) (he : 2 ≤ e)
    (hc : ordCompl[q] (σ 1 (r ^ e)) < r ^ 2 + r + 1) : q ∣ σ 1 (r ^ e) := by
  by_contra hn
  rw [eissc_ordCompl_eq_self hn] at hc
  exact (not_lt_of_ge (eissc_sigma_ge hr he)) hc

private lemma eissc_geom_mul_pred {x : ℕ} (hx : 1 ≤ x) (k : ℕ) :
    (∑ i ∈ Finset.range k, x ^ i) * (x - 1) = x ^ k - 1 := by
  zify [hx, Nat.one_le_pow _ _ hx]
  exact geom_sum_mul _ _

private lemma eissc_geom_split {x : ℕ} (hx : 1 < x) (k v : ℕ) :
    (∑ i ∈ Finset.range (k * v), x ^ i) =
      (∑ i ∈ Finset.range k, x ^ i) * (∑ i ∈ Finset.range v, (x ^ k) ^ i) := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x - 1)
  calc
    (x - 1) * (∑ i ∈ Finset.range (k * v), x ^ i) = x ^ (k * v) - 1 := by
      rw [mul_comm, eissc_geom_mul_pred hx.le]
    _ = (∑ i ∈ Finset.range v, (x ^ k) ^ i) * (x ^ k - 1) := by
      rw [eissc_geom_mul_pred (Nat.one_le_pow _ _ hx.le), pow_mul]
    _ = _ := by
      rw [← eissc_geom_mul_pred hx.le k]
      ac_rfl

private lemma eissc_dvd_sub_one_iff {q x : ℕ} (hx : 1 ≤ x) :
    q ∣ x - 1 ↔ (x : ZMod q) = 1 := by
  rw [← Nat.modEq_iff_dvd' hx, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]

private lemma eissc_dvd_geom_iff {q x k : ℕ} (hx : (x : ZMod q) = 1) :
    q ∣ (∑ i ∈ Finset.range k, x ^ i) ↔ q ∣ k := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  simp only [hx, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma eissc_geom_prime_factorization {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hx : 1 < x) (hd : q ∣ x - 1) :
    (∑ i ∈ Finset.range q, x ^ i).factorization q = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqx : ¬ q ∣ x := by
    intro h
    have h1 := (Nat.dvd_sub_iff_right (Nat.sub_le x 1) h).mpr hd
    rw [Nat.sub_sub_self hx.le] at h1
    exact hq.ne_one (Nat.dvd_one.mp h1)
  have hlte := Nat.multiplicity_pow_sub_pow (p := q) (x := x) (y := 1)
    (hq.odd_of_ne_two hq2) hx hd hqx (n := q) hq.ne_zero
  rw [one_pow, ← eissc_geom_mul_pred hx.le q] at hlte
  have hB := (eissc_geom_pos (x := x) hq.pos).ne'
  have hpred : x - 1 ≠ 0 := by omega
  simp only [← Nat.factorization_def _ hq, Nat.factorization_mul hB hpred,
    Finsupp.add_apply, hq.factorization_self] at hlte
  omega

private lemma eissc_large_geom_cofactor {r q x : ℕ} (hr : 3 ≤ r) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hrx : r ≤ x) (hd : q ∣ x - 1) :
    r ^ 2 + r + 1 ≤ ordCompl[q] (∑ i ∈ Finset.range q, x ^ i) := by
  let B := ∑ i ∈ Finset.range q, x ^ i
  have hqx : q ≤ x := (Nat.le_of_dvd (by omega : 0 < x - 1) hd).trans (Nat.sub_le _ _)
  have hfac : B.factorization q = 1 :=
    eissc_geom_prime_factorization hq (by omega) (by omega) hd
  have heq : q * ordCompl[q] B = B := by
    calc
      q * ordCompl[q] B = q ^ B.factorization q * ordCompl[q] B := by rw [hfac, pow_one]
      _ = B := Nat.ordProj_mul_ordCompl_eq_self B q
  have hr2 : r ≤ r ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 2)
  have hr1 : 1 ≤ r ^ 2 := (by omega : 1 ≤ r).trans hr2
  have hr3 : 3 * r ^ 2 ≤ r ^ 3 := by
    rw [pow_succ, mul_comm (3 : ℕ)]
    exact Nat.mul_le_mul_left _ hr
  have hbound : r ^ 2 + r + 1 ≤ x ^ (q - 2) := by
    calc
      _ ≤ r ^ 3 := by omega
      _ ≤ x ^ 3 := by
        rw [pow_succ r 2, pow_succ x 2, pow_two r, pow_two x]
        exact Nat.mul_le_mul (Nat.mul_le_mul hrx hrx) hrx
      _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < x) (by omega)
  have hlast : x ^ (q - 1) ≤ B :=
    Finset.single_le_sum (f := fun i => x ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hmul : q * (r ^ 2 + r + 1) ≤ q * ordCompl[q] B := by
    rw [heq]
    calc
      _ ≤ x * x ^ (q - 2) := Nat.mul_le_mul hqx hbound
      _ = x ^ (q - 1) := by
        rw [mul_comm, ← pow_succ, show q - 2 + 1 = q - 1 by omega]
      _ ≤ B := hlast
  change r ^ 2 + r + 1 ≤ ordCompl[q] B
  exact le_of_not_gt fun hn => (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hn hq.pos)

/-- Distinct odd primes `r`, `q` with `5 ≤ q`, `e` even and positive: if the part of
`σ(r ^ e)` prime to `q` is less than `r ^ 2 + r + 1`, then `e + 1` is prime and is the order
of `r` modulo `q`.
No published source was checked; novelty not verified. -/
theorem prime_succ_and_orderOf_eq_of_ordCompl_sigma_lt {r q e : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hq : q.Prime) (hq5 : 5 ≤ q) (hrq : r ≠ q) (he : Even e) (he0 : 0 < e)
    (hc : ordCompl[q] (σ 1 (r ^ e)) < r ^ 2 + r + 1) :
    (e + 1).Prime ∧ orderOf (r : ZMod q) = e + 1 := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have htwo : ¬ 2 ∣ e + 1 := by obtain ⟨j, hj⟩ := he; omega
  have he2 : 2 ≤ e := by obtain ⟨j, hj⟩ := he; omega
  have hp : (e + 1).Prime := by
    by_contra hn
    obtain ⟨v, hv, hvd⟩ := Nat.exists_prime_and_dvd (show e + 1 ≠ 1 by omega)
    obtain ⟨k, hk⟩ := hvd
    have hv2 : v ≠ 2 := fun h => htwo ⟨k, hk.trans (by rw [h])⟩
    have hv3 : 3 ≤ v := by have := hv.two_le; omega
    have hk0 : k ≠ 0 := by
      intro h
      rw [h, mul_zero] at hk
      omega
    have hk1 : k ≠ 1 := by
      intro h
      rw [h, mul_one] at hk
      apply hn
      rw [hk]
      exact hv
    have hk2 : k ≠ 2 := by
      intro h
      apply htwo
      exact ⟨v, hk.trans (by rw [h, mul_comm])⟩
    have hk3 : 3 ≤ k := by omega
    have hkv : e + 1 = k * v := hk.trans (Nat.mul_comm _ _)
    let x := r ^ k
    let A := ∑ i ∈ Finset.range k, r ^ i
    let B := ∑ i ∈ Finset.range v, x ^ i
    have hrx : r ≤ x := by
      simpa only [pow_one] using Nat.pow_le_pow_right hr.pos (show 1 ≤ k by omega)
    have hA : r ^ 2 + r + 1 ≤ A := eissc_geom_three_le hk3
    have hB : r ^ 2 + r + 1 ≤ B := by
      calc
        _ ≤ x ^ 2 + x + 1 := by
          have hs : r ^ 2 ≤ x ^ 2 := by
            simpa only [pow_two] using Nat.mul_le_mul hrx hrx
          omega
        _ ≤ _ := eissc_geom_three_le hv3
    have hApos : 0 < A := eissc_geom_pos (by omega)
    have hBpos : 0 < B := eissc_geom_pos (by omega)
    have hsplit : σ 1 (r ^ e) = A * B := by
      rw [sigma_one_apply_prime_pow hr, hkv]
      exact eissc_geom_split hr.one_lt k v
    have hlt : ordCompl[q] A * ordCompl[q] B < r ^ 2 + r + 1 := by
      rw [← eissc_ordCompl_mul hq hApos.ne' hBpos.ne', ← hsplit]
      exact hc
    have hCA : 1 ≤ ordCompl[q] A := eissc_ordCompl_pos hApos.ne'
    have hCB : 1 ≤ ordCompl[q] B := eissc_ordCompl_pos hBpos.ne'
    have hAd : q ∣ A := by
      by_contra hnd
      have hle := Nat.mul_le_mul hA hCB
      rw [mul_one] at hle
      rw [eissc_ordCompl_eq_self hnd] at hlt
      exact (not_lt_of_ge hle) hlt
    have hBd : q ∣ B := by
      by_contra hnd
      have hle := Nat.mul_le_mul hCA hB
      rw [one_mul] at hle
      rw [eissc_ordCompl_eq_self hnd] at hlt
      exact (not_lt_of_ge hle) hlt
    have hxd : q ∣ x - 1 := by
      change q ∣ r ^ k - 1
      rw [← eissc_geom_mul_pred hr.one_lt.le]
      exact hAd.mul_right _
    have hxcast : (x : ZMod q) = 1 :=
      (eissc_dvd_sub_one_iff (by omega : 1 ≤ x)).mp hxd
    have hdv : q ∣ v := (eissc_dvd_geom_iff hxcast).mp hBd
    have hqv := (Nat.prime_dvd_prime_iff_eq hq hv).mp hdv
    have hlarge : r ^ 2 + r + 1 ≤ ordCompl[q] B := by
      change r ^ 2 + r + 1 ≤ ordCompl[q] (∑ i ∈ Finset.range v, x ^ i)
      rw [← hqv]
      exact eissc_large_geom_cofactor hr3 hq hq5 hrx hxd
    have hle := Nat.mul_le_mul hCA hlarge
    rw [one_mul] at hle
    exact (not_lt_of_ge hle) hlt
  refine ⟨hp, ?_⟩
  have hrow := eissc_dvd_sigma_of_short hr he2 hc
  have hd := (dvd_sigma_prime_pow_iff hr hq hrq).mp hrow
  by_cases hord : orderOf (r : ZMod q) = 1
  · have hlen : q ∣ e + 1 := by simpa [hord] using hd
    have hqeq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hlen
    have hpred : q ∣ r - 1 :=
      (eissc_dvd_sub_one_iff hr.one_lt.le).mpr (orderOf_eq_one_iff.mp hord)
    rw [sigma_one_apply_prime_pow hr, ← hqeq] at hc
    exact ((not_lt_of_ge (eissc_large_geom_cofactor hr3 hq hq5 le_rfl hpred)) hc).elim
  · have hlen : orderOf (r : ZMod q) ∣ e + 1 := by simpa [hord] using hd
    exact ((Nat.dvd_prime hp).mp hlen).resolve_left hord

private lemma eissc_not_dvd_sigma_sq {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hq3 : q % 3 = 2) :
    ¬ q ∣ σ 1 (r ^ 2) := by
  intro hd
  rcases (prime_dvd_sigma_prime_pow hr hq hd).2 with ⟨-, h⟩ | ⟨ho, hlen, hpred⟩
  · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h
    omega
  · have he := ((Nat.dvd_prime Nat.prime_three).mp hlen).resolve_left ho.ne'
    rw [he] at hpred
    omega

/-- Squarefree Euler index, `q % 3 = 2`, `p` the largest prime of `n = (a + 1) / 2`, `M` the
number of divisors of `a + 1` that are multiples of `p`, `t` the number of common primes of
`b` and `u` whose row is a power of `q`, `Y` the product of the common primes outside `n`
whose row has a part prime to `q` below `r ^ 2 + r + 1`:
`(p + 1) ^ M ≤ (p + 1) ^ t * rad(n) * Y ^ 2`.
No published source was checked; novelty not verified. -/
theorem succ_pow_card_divisors_le_of_squarefree_eulerIndex_short_cofactor
    {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2)
    (hp : p.Prime) (hpn : p ∣ (a + 1) / 2)
    (hmax : ∀ s, s.Prime → s ∣ (a + 1) / 2 → s ≤ p) :
    (p + 1) ^ ((a + 1).divisors.filter (fun D => p ∣ D)).card ≤
      (p + 1) ^ ((Nat.gcd b u).primeFactors.filter
        (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card *
        (∏ s ∈ ((a + 1) / 2).primeFactors, s) *
        (∏ r ∈ (Nat.gcd b u).primeFactors.filter
        (fun r => ¬ r ∣ (a + 1) / 2 ∧
          ordCompl[q] (σ 1 (r ^ N.factorization r)) < r ^ 2 + r + 1), r) ^ 2 := by
  classical
  let n := (a + 1) / 2
  let row (r : ℕ) := σ 1 (r ^ N.factorization r)
  let c (r : ℕ) := ordCompl[q] (row r)
  let U := u.primeFactors
  let A := U.filter (fun r => ¬ c r < r ^ 2 + r + 1)
  let G := U.filter (fun r => c r < r ^ 2 + r + 1)
  let T := (Nat.gcd b u).primeFactors.filter (fun r => c r = 1)
  let B := (Nat.gcd b u).primeFactors.filter (fun r => ¬ r ∣ n ∧ c r < r ^ 2 + r + 1)
  let Y := ∏ r ∈ B, r
  let Dset := (a + 1).divisors.filter (fun D => p ∣ D)
  have hhalf := eissc_half_data h hq hN hqm
  have hn0 : n ≠ 0 := by
    change (a + 1) / 2 ≠ 0
    have := hhalf.1
    omega
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hσ := eissc_sigma_special h hq hN hqm hT
  have hp2 : p ≠ 2 := fun he => hhalf.2.not_two_dvd_nat (he ▸ hpn)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3' : 3 ≤ q :=
    le_trans (by decide) (forty_one_le_special_of_squarefree_eulerIndex_two_mod_three
      h hq hN hqm hJ hq3)
  have hex (D : ℕ) : ∃ r, D ∈ Dset →
      r.Prime ∧ orderOf (q : ZMod r) = D ∧ p + 1 ≤ r ∧ (r ∣ b ∨ r ∣ u) := by
    by_cases hD : D ∈ Dset
    · obtain ⟨hDa, hpD⟩ := Finset.mem_filter.mp hD
      have hd := (Nat.mem_divisors.mp hDa).1
      have hD0 : 0 < D := Nat.pos_of_ne_zero fun he =>
        Nat.succ_ne_zero a (Nat.eq_zero_of_zero_dvd (he ▸ hd))
      have hpD' := Nat.le_of_dvd hD0 hpD
      obtain ⟨r, hr, hrs, hord, hrD⟩ :=
        exists_prime_dvd_sigma_orderOf_eq hq hq3' (hp3.trans hpD') hd
      have hDr : D < r := by
        by_contra hle
        have hle' : r ≤ D := by omega
        rcases lt_or_eq_of_le hle' with hlt | he
        · rw [Nat.mod_eq_of_lt hlt] at hrD
          exact hr.ne_one hrD
        · rw [he, Nat.mod_self] at hrD
          omega
      have hr2 : r ≠ 2 := by omega
      rw [hσ] at hrs
      have hrbu := (hr.dvd_mul.mp hrs).resolve_left (eissc_ne_two_dvd hr hr2)
      exact ⟨r, fun _ =>
        ⟨hr, hord, by omega, (hr.dvd_mul.mp hrbu).imp hr.dvd_of_dvd_pow id⟩⟩
    · exact ⟨0, fun hx => (hD hx).elim⟩
  choose r hr using hex
  let R := Dset.image r
  have hinj : Set.InjOn r (↑Dset : Set ℕ) := by
    intro D hD E hE he
    exact (hr D hD).2.1.symm.trans
      ((congrArg (fun s : ℕ => orderOf (q : ZMod s)) he).trans (hr E hE).2.1)
  have hRcard : R.card = Dset.card := Finset.card_image_iff.mpr hinj
  have hR {s : ℕ} (hs : s ∈ R) : s.Prime ∧ p + 1 ≤ s ∧ (s ∣ b ∨ s ∣ u) := by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp', -, hle, hd⟩ := hr D hD
    exact ⟨hp', hle, hd⟩
  have hRn {s : ℕ} (hs : s ∈ R) : ¬ s ∣ n := by
    intro hd
    have hle := hmax s (hR hs).1 hd
    have hge := (hR hs).2.1
    omega
  let L := R.filter (fun s => s ∣ u)
  let I := R.filter (fun s => ¬ s ∣ u)
  have hcard : L.card + I.card = Dset.card := by
    have hsplit : L.card + I.card = R.card :=
      Finset.card_filter_add_card_filter_not (fun s => s ∣ u)
    exact hsplit.trans hRcard
  have hI_sub : I ⊆ b.primeFactors.filter (fun s => ¬ s ∣ u ∧ c s ≠ 1) := by
    intro s hs
    obtain ⟨hsR, hsu⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsp, hsge, hsb | hsu'⟩ := hR hsR
    · refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hsp, hsb, hb0⟩, hsu, ?_⟩
      have hs2 : s ≠ 2 := by omega
      exact fun hc => hRn hsR (eissc_pure_dvd_half h hq hN hqm hT hsp hs2 hsb hb0 hc)
    · exact (hsu hsu').elim
  have hI : I.card ≤ T.card := by
    have hle := Finset.card_le_card hI_sub
    have hcnt := card_impure_add_le_card_pure_common_of_squarefree_eulerIndex_two_mod_three
      h hq hN hqm hT hu hJ hq3
    change (b.primeFactors.filter (fun s => ¬ s ∣ u ∧ c s ≠ 1)).card +
      (if 3 ∣ u then 1 else 0) ≤ T.card at hcnt
    omega
  have hGcommon {r : ℕ} (hr : r ∈ G) : r ∈ (Nat.gcd b u).primeFactors := by
    obtain ⟨hrU, hshort⟩ := Finset.mem_filter.mp hr
    have hrp := Nat.prime_of_mem_primeFactors hrU
    have hru := Nat.dvd_of_mem_primeFactors hrU
    have hrb : r ∣ b := by
      by_contra hnb
      obtain ⟨he, hrow⟩ := sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex
        h hq hN hqm hT hu hJ hrp hru hnb
      have hnq : ¬ q ∣ σ 1 (r ^ N.factorization r) := by
        rw [he]
        exact eissc_not_dvd_sigma_sq hrp hq hq3
      change ordCompl[q] (σ 1 (r ^ N.factorization r)) < r ^ 2 + r + 1 at hshort
      rw [eissc_ordCompl_eq_self hnq, hrow] at hshort
      exact (lt_irrefl _) hshort
    exact (eissc_common_mem hb0).mpr ⟨hrp, hrb, hru⟩
  have hU : (∏ r ∈ U, r) = u := by
    calc
      (∏ r ∈ U, r) = ∏ r ∈ U, r ^ u.factorization r := by
        apply Finset.prod_congr rfl
        intro r hr
        have hv := eissc_factorization_pos (Nat.prime_of_mem_primeFactors hr)
          (Nat.dvd_of_mem_primeFactors hr) hu0
        have hle := hu.natFactorization_le_one r
        rw [show u.factorization r = 1 by omega, pow_one]
      _ = u := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self hu0
  have hGAsplit : (∏ r ∈ G, r) * (∏ r ∈ A, r) = ∏ r ∈ U, r := by
    apply Finset.prod_filter_mul_prod_filter_not
  have hUm : U ⊆ m.primeFactors := by
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      hmul.symm ▸ (Nat.dvd_of_mem_primeFactors hr).mul_right b, hm⟩
  have hcU : (∏ r ∈ m.primeFactors, c r) = u :=
    (prod_ordCompl_sigma_eq_eulerIndex h hq hN hqm).trans
      (eulerIndex_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ)
  have hcu : (∏ r ∈ U, c r) ≤ u := by
    rw [← hcU]
    exact eissc_prod_le_of_subset hUm fun r hr =>
      eissc_ordCompl_pos (eissc_sigma_ne_zero (Nat.prime_of_mem_primeFactors hr) _)
  have hApos : 0 < ∏ r ∈ A, r :=
    eissc_prod_pos fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hAprod : (∏ r ∈ A, r) ≤ ∏ r ∈ G, r := by
    have hcross : (∏ r ∈ A, r) * (∏ r ∈ A, r) ≤ (∏ r ∈ A, r) * (∏ r ∈ G, r) := by
      calc
        _ = ∏ r ∈ A, r * r := by rw [Finset.prod_mul_distrib]
        _ ≤ ∏ r ∈ A, c r := by
          apply Finset.prod_le_prod
          intro r hr
          have hle : r ^ 2 + r + 1 ≤ c r := le_of_not_gt (Finset.mem_filter.mp hr).2
          rw [← pow_two]
          exact (by omega : r ^ 2 ≤ r ^ 2 + r + 1).trans hle
        _ ≤ ∏ r ∈ U, c r :=
          eissc_prod_le_of_subset (Finset.filter_subset _ _) fun r hr =>
            eissc_ordCompl_pos (eissc_sigma_ne_zero (Nat.prime_of_mem_primeFactors hr) _)
        _ ≤ u := hcu
        _ = _ := by rw [mul_comm, hGAsplit, hU]
    by_contra hh
    exact (not_lt_of_ge hcross) (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hh) hApos)
  have hGB : G.filter (fun r => ¬ r ∣ n) = B := by
    ext r
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hrG, hrn⟩
      exact Finset.mem_filter.mpr ⟨hGcommon hrG, hrn, (Finset.mem_filter.mp hrG).2⟩
    · intro hr
      obtain ⟨hrC, hrn, hc⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrp, -, hru⟩ := (eissc_common_mem hb0).mp hrC
      exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrp, hru, hu0⟩, hc⟩, hrn⟩
  have hGprod : (∏ r ∈ G, r) ≤ (∏ r ∈ n.primeFactors, r) * Y := by
    let Gn := G.filter (fun r => r ∣ n)
    have hsplit : (∏ r ∈ Gn, r) * Y = ∏ r ∈ G, r := by
      change (∏ r ∈ Gn, r) * (∏ r ∈ B, r) = _
      rw [← hGB]
      apply Finset.prod_filter_mul_prod_filter_not
    have hsub : Gn ⊆ n.primeFactors := by
      intro r hr
      obtain ⟨hrG, hrn⟩ := Finset.mem_filter.mp hr
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (hGcommon hrG), hrn, hn0⟩
    rw [← hsplit]
    exact Nat.mul_le_mul_right Y
      (eissc_prod_le_of_subset hsub fun r hr => (Nat.prime_of_mem_primeFactors hr).pos)
  have hsub : L ⊆ A ∪ B := by
    intro s hs
    obtain ⟨hsR, hsu⟩ := Finset.mem_filter.mp hs
    have hsU : s ∈ U := Nat.mem_primeFactors.mpr ⟨(hR hsR).1, hsu, hu0⟩
    by_cases hc : c s < s ^ 2 + s + 1
    · have hsG : s ∈ G := Finset.mem_filter.mpr ⟨hsU, hc⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hGcommon hsG, hRn hsR, hc⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hsU, hc⟩))
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2.2
  have hL : (∏ r ∈ L, r) ≤ (∏ r ∈ A, r) * Y := by
    have hprod := eissc_prod_le_of_subset (f := fun r => r) hsub (by
      intro r hr
      rcases Finset.mem_union.mp hr with hr | hr
      · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
      · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos)
    rw [Finset.prod_union hdis] at hprod
    exact hprod
  have hL' : (∏ r ∈ L, r) ≤ (∏ r ∈ n.primeFactors, r) * Y ^ 2 := by
    calc
      _ ≤ (∏ r ∈ A, r) * Y := hL
      _ ≤ (∏ r ∈ G, r) * Y := Nat.mul_le_mul_right Y hAprod
      _ ≤ ((∏ r ∈ n.primeFactors, r) * Y) * Y := Nat.mul_le_mul_right Y hGprod
      _ = _ := by rw [pow_two, mul_assoc]
  change (p + 1) ^ Dset.card ≤ (p + 1) ^ T.card * (∏ r ∈ n.primeFactors, r) * Y ^ 2
  calc
    (p + 1) ^ Dset.card = (p + 1) ^ I.card * (p + 1) ^ L.card := by
      rw [← hcard, pow_add, mul_comm]
    _ ≤ (p + 1) ^ T.card * (∏ r ∈ L, r) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos p) hI)
        (eissc_pow_card_le_prod fun r hr => (hR (Finset.mem_filter.mp hr).1).2.1)
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hL'

/-- Squarefree Euler index, `q % 3 = 2`: some common prime `r` of `b` and `u` outside
`(a + 1) / 2` has a row `q ^ w * c` with `1 < c < r ^ 2 + r + 1`; its row length `e_r + 1` is
prime, is the order of `r` modulo `q`, and divides `q - 1`.
No published source was checked; novelty not verified. -/
theorem exists_common_prime_short_cofactor_of_squarefree_eulerIndex {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ b ∧ r ∣ u ∧ ¬ r ∣ (a + 1) / 2 ∧
      (N.factorization r + 1).Prime ∧ orderOf (r : ZMod q) = N.factorization r + 1 ∧
      N.factorization r + 1 ∣ q - 1 ∧
      1 < ordCompl[q] (σ 1 (r ^ N.factorization r)) ∧
      ordCompl[q] (σ 1 (r ^ N.factorization r)) < r ^ 2 + r + 1 ∧
      q ∣ σ 1 (r ^ N.factorization r) := by
  classical
  let n := (a + 1) / 2
  let row (r : ℕ) := σ 1 (r ^ N.factorization r)
  let c (r : ℕ) := ordCompl[q] (row r)
  let G := (Nat.gcd b u).primeFactors
  let B := G.filter (fun r => ¬ r ∣ n ∧ c r < r ^ 2 + r + 1)
  obtain ⟨hhalf, hodd⟩ := eissc_half_data h hq hN hqm
  have hn0 : n ≠ 0 := by
    change (a + 1) / 2 ≠ 0
    omega
  obtain ⟨s, hs, -, hsd⟩ :=
    exists_sq_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hJ hq3
  have hs' : s ∣ n := (dvd_pow_self s two_ne_zero).trans hsd
  have hne : n.primeFactors.Nonempty := ⟨s, Nat.mem_primeFactors.mpr ⟨hs, hs', hn0⟩⟩
  let p := n.primeFactors.max' hne
  have hpMem : p ∈ n.primeFactors := Finset.max'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors hpMem
  have hpn := Nat.dvd_of_mem_primeFactors hpMem
  have hmax (r : ℕ) (hr : r.Prime) (hrn : r ∣ n) : r ≤ p :=
    Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩)
  have hB : B.Nonempty := by
    by_contra hnone
    have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    let T := G.filter (fun r => c r = 1)
    let Dset := (a + 1).divisors.filter (fun D => p ∣ D)
    let j := n.primeFactors.card
    have hpow := succ_pow_card_divisors_le_of_squarefree_eulerIndex_short_cofactor
      h hq hN hqm hT hu hJ hq3 hp hpn hmax
    change (p + 1) ^ Dset.card ≤
      (p + 1) ^ T.card * (∏ r ∈ n.primeFactors, r) * (∏ r ∈ B, r) ^ 2 at hpow
    rw [hBe, Finset.prod_empty, one_pow, mul_one] at hpow
    have ht : T.card ≤ j := card_pure_common_le_card_primeFactors_half_succ h hq hN hqm hT
    have hr : (∏ r ∈ n.primeFactors, r) < (p + 1) ^ j := by
      change (∏ r ∈ n.primeFactors, r) < (p + 1) ^ n.primeFactors.card
      rw [← Finset.prod_const]
      exact eissc_prod_lt hne (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos) fun r hr =>
        (hmax r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)).trans_lt
          (Nat.lt_succ_self p)
    have hv : 1 ≤ padicValNat p n :=
      (eissc_val_dvd_iff hp hn0).mp (by simpa only [pow_one] using hpn)
    have hdiv := two_mul_padicValNat_mul_card_le_card_divisors_filter hodd hp
    rw [← hhalf] at hdiv
    have hM : 2 * j ≤ Dset.card := by
      have hle := Nat.mul_le_mul_right j (Nat.mul_le_mul_left 2 hv)
      rw [mul_one] at hle
      exact hle.trans hdiv
    have htop : (p + 1) ^ T.card * (∏ r ∈ n.primeFactors, r) < (p + 1) ^ (2 * j) := by
      calc
        _ < (p + 1) ^ T.card * (p + 1) ^ j :=
          Nat.mul_lt_mul_of_pos_left hr (pow_pos (Nat.succ_pos p) _)
        _ ≤ (p + 1) ^ j * (p + 1) ^ j :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos p) ht)
        _ = _ := by rw [two_mul, pow_add]
    have hbot : (p + 1) ^ (2 * j) ≤ (p + 1) ^ Dset.card :=
      Nat.pow_le_pow_right (Nat.succ_pos p) hM
    exact (not_lt_of_ge hpow) (htop.trans_le hbot)
  obtain ⟨r, hrB⟩ := hB
  obtain ⟨hrG, hrn, hshort⟩ := Finset.mem_filter.mp hrB
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hb0 := (mul_ne_zero_iff.mp (hmul ▸ hm)).2
  obtain ⟨hr, hrb, hru⟩ := (eissc_common_mem hb0).mp hrG
  have hrm : r ∣ m := hmul.symm ▸ hru.mul_right b
  have hrq : r ≠ q := fun he => hqm (he ▸ hrm)
  have hr2 : r ≠ 2 := fun he => (eissc_odd_m h hN).not_two_dvd_nat (he ▸ hrm)
  have hq5 : 5 ≤ q :=
    le_trans (by decide) (forty_one_le_special_of_squarefree_eulerIndex_two_mod_three
      h hq hN hqm hJ hq3)
  have he := hfac r hrq
  rw [Nat.factorization_pow] at he
  change N.factorization r = 2 * m.factorization r at he
  have hev : Even (N.factorization r) := ⟨m.factorization r, by omega⟩
  have hv := eissc_factorization_pos hr hrm hm
  have he2 : 2 ≤ N.factorization r := by omega
  have hmin : 1 < c r := by
    have hpC : 0 < c r := eissc_ordCompl_pos (eissc_sigma_ne_zero hr _)
    have hnC : c r ≠ 1 := fun hc => hrn (eissc_pure_dvd_half h hq hN hqm hT hr hr2 hrb hb0 hc)
    omega
  obtain ⟨hprime, hord⟩ :=
    prime_succ_and_orderOf_eq_of_ordCompl_sigma_lt hr hr2 hq hq5 hrq hev (by omega) hshort
  have : Fact q.Prime := ⟨hq⟩
  have hcast : (r : ZMod q) ≠ 0 := by
    intro hz
    exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hz)).symm
  have horderDvd := ZMod.orderOf_dvd_card_sub_one hcast
  rw [hord] at horderDvd
  exact ⟨r, hr, hrb, hru, hrn, hprime, hord, horderDvd, hmin, hshort,
    eissc_dvd_sigma_of_short hr he2 hshort⟩

end OddPerfect

#print axioms OddPerfect.prime_succ_and_orderOf_eq_of_ordCompl_sigma_lt
#print axioms OddPerfect.succ_pow_card_divisors_le_of_squarefree_eulerIndex_short_cofactor
#print axioms OddPerfect.exists_common_prime_short_cofactor_of_squarefree_eulerIndex
