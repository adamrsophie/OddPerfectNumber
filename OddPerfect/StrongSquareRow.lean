import OddPerfect.RowConcentration
import OddPerfect.SquareRowLevels

/-!
# A strong square row when 3 does not divide N and m ≤ q^a

Setting: `N = q^a m^2` odd perfect with special prime `q`, `q − 1 = 3 · 2^k`, and 3 not
dividing `N`. If `m ≤ q^a`, then some prime `p` with `p^2` exactly dividing `N` is 2 modulo 3
and satisfies `p^(4q − 8) < (q^v)^(3q − 5)`, where `v` is the valuation of `q` in
`p^2 + p + 1`. The earlier row of `SquareRowTable` has `p < q^v`; here the exponent ratio is
`(4q − 8)/(3q − 5)`, close to `4/3`.

Proof. Split the ordinary primes into three sets. `P`: the order of `p` modulo `q` is the
index `e + 1`; then `e = 2` and `p` is 2 modulo 3. `R`: the primes that are 1 modulo 3; for
them `q` divides the row only if `r` is 1 modulo `q`, and then `(q^v)^((q − 1)/2)` is at
most `r^(e/2)`. `U`: the rest; their rows satisfy `q^(2v) < p^e`. The parts of the rows of `P`
that are prime to `q` are supported on primes that are 1 modulo 3, so their product divides
the part of `m^2` on `R`. Multiplying the inequalities gives
`(∏ p^2)^(4n − 2) < (∏ q^(2v))^(3n − 1)` over `P` with `n = (q − 1)/2`.

For `q = 769`: 5 and 7 divide `q + 1`, so they divide `N`, and 3 does not divide `N`.
Branch results: `m ≤ q^a` is a hypothesis and `q^a < m` is not proved. Statements about a
hypothetical odd perfect number; nothing is excluded. No published source was checked;
novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma stg_half_spec {q k : ℕ} (hq : q.Prime) (hk : q - 1 = 2 ^ k * 3) :
    q ≠ 2 ∧ 2 ≤ (q - 1) / 2 ∧ 2 * ((q - 1) / 2) = q - 1 := by
  have hkpos : 0 < (2 : ℕ) ^ k := pow_pos two_pos _
  have hq2 : q ≠ 2 := by omega
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  exact ⟨hq2, by omega, by omega⟩

private lemma stg_prime_cast_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : (p : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm

private lemma stg_dvd_three {d n k : ℕ} (hk : d ∣ 2 ^ k * 3) (hdn : d ∣ n) (hn : Odd n) :
    d ∣ 3 := by
  have hd : Odd d := Nat.not_even_iff_odd.mp fun ⟨i, hi⟩ =>
    hn.not_two_dvd_nat ((show 2 ∣ d from ⟨i, by omega⟩).trans hdn)
  have hc : Nat.Coprime (2 ^ k) d := (Nat.coprime_two_left.mpr hd).pow_left k
  exact hc.symm.dvd_of_dvd_mul_left hk

private lemma stg_three_not_dvd_index {N p : ℕ} (h : OddPerfect N) (h3 : ¬ 3 ∣ N)
    (hpN : p ∈ N.primeFactors) (hp1 : p % 3 = 1) : ¬ 3 ∣ N.factorization p + 1 := by
  intro hd
  have hp := Nat.prime_of_mem_primeFactors hpN
  have hp3 : p ≠ 3 := fun heq => h3 (heq ▸ Nat.dvd_of_mem_primeFactors hpN)
  have hc : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod, hp1, Nat.cast_one]
  have ho : orderOf (p : ZMod 3) = 1 := orderOf_eq_one_iff.mpr hc
  have hrow : 3 ∣ σ 1 (p ^ N.factorization p) := by
    apply (dvd_sigma_prime_pow_iff hp Nat.prime_three hp3).mpr
    rwa [ite_eq_left ho]
  have hprod := pow_mul_sigma_dvd h hp
  have htwo : 3 ∣ 2 * N := hrow.trans ((dvd_mul_left _ _).trans hprod)
  exact h3 ((show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left htwo)

private lemma stg_linear_le_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    (q - 1) * j ≤ q ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 1 ≤ q ^ j := pow_pos (by omega : 0 < q) _
    have he : q ^ (j + 1) = q ^ j + q ^ j * (q - 1) := by
      calc
        q ^ (j + 1) = q ^ j * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq, pow_succ]
        _ = _ := by ring
    have hm := Nat.mul_le_mul_right (q - 1) hpow
    rw [he, Nat.mul_succ]
    omega

/-- With three absent and the special prime minus one equal to three times a power of two,
the special prime contribution raised to the special prime minus one is bounded by the
ordinary prime power for an even exponent at a prime that is one modulo three.
No published source was checked; novelty not verified. -/
theorem special_pow_pow_le_prime_pow_of_mod_three {N q k r : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hk : q - 1 = 2 ^ k * 3) (h3 : ¬ 3 ∣ N)
    (hr : r ∈ N.primeFactors.erase q) (hr1 : r % 3 = 1) (he : Even (N.factorization r)) :
    (q ^ (2 * (σ 1 (r ^ N.factorization r)).factorization q)) ^ ((q - 1) / 2) ≤
      r ^ N.factorization r := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hq2, -, hn⟩ := stg_half_spec hq hk
  obtain ⟨hrq, hrN⟩ := Finset.mem_erase.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hrN
  let e := N.factorization r
  let v := (σ 1 (r ^ e)).factorization q
  let n := (q - 1) / 2
  change (q ^ (2 * v)) ^ n ≤ r ^ e
  by_cases hv : v = 0
  · rw [hv, mul_zero, pow_zero, one_pow]
    exact pow_pos hrp.pos _
  have hdvd : q ∣ σ 1 (r ^ e) := by
    by_contra hd
    exact hv (Nat.factorization_eq_zero_of_not_dvd hd)
  have hord : orderOf (r : ZMod q) = 1 := by
    by_contra hne
    have hd := (dvd_sigma_prime_pow_iff hrp hq hrq).mp hdvd
    rw [ite_eq_right hne] at hd
    have hcard := ZMod.orderOf_dvd_card_sub_one (stg_prime_cast_ne_zero hrp hq hrq)
    rw [hk] at hcard
    have hsmall := stg_dvd_three hcard hd he.add_one
    have hthree := (Nat.dvd_prime Nat.prime_three).mp hsmall |>.resolve_left hne
    exact stg_three_not_dvd_index h h3 hrN hr1 (hthree ▸ hd)
  have hpred : q ∣ r - 1 := by
    rw [← Nat.modEq_iff_dvd' hrp.one_lt.le, ← ZMod.natCast_eq_natCast_iff,
      Nat.cast_one, eq_comm]
    exact orderOf_eq_one_iff.mp hord
  have hpredpos : 0 < r - 1 := by have := hrp.one_lt; omega
  have hqr : q ≤ r := (Nat.le_of_dvd hpredpos hpred).trans (Nat.sub_le _ _)
  have hvd : q ^ v ∣ e + 1 := by
    dsimp only [v]
    rw [Nat.factorization_def _ hq, ← Nat.padicValNat_def,
      padicValNat_sigma_prime_pow_of_dvd_pred hrp hq hq2 hpred, Nat.padicValNat_def]
    exact pow_multiplicity_dvd _ _
  have hvle := Nat.le_of_dvd (Nat.succ_pos e) hvd
  have hexp : (q - 1) * v ≤ e :=
    (stg_linear_le_pow_sub_one hq.one_lt.le v).trans (by omega)
  have hmul : 2 * v * n = (q - 1) * v := calc
    _ = 2 * n * v := by ac_rfl
    _ = _ := congrArg (· * v) hn
  calc
    (q ^ (2 * v)) ^ n = q ^ ((q - 1) * v) := by rw [← pow_mul, hmul]
    _ ≤ q ^ e := pow_le_pow_right₀ hq.one_lt.le hexp
    _ ≤ r ^ e := Nat.pow_le_pow_left hqr _

private lemma stg_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  calc
    (∑ i ∈ Finset.range (2 + 1), p ^ i) = 1 + p + p ^ 2 := by
      norm_num [Finset.sum_range_succ]
    _ = p ^ 2 + p + 1 := by ac_rfl

private lemma stg_ordCompl_prod {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[q] (∏ p ∈ S, f p) = ∏ p ∈ S, ordCompl[q] (f p) := by
  have : Fact q.Prime := ⟨hq⟩
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, pow_zero] using
      (show ordCompl[q] (q ^ 0) = 1 by rw [Nat.ordCompl_self_pow hq])
  | @insert p S hp ih =>
    simp only [Finset.prod_insert hp, Nat.ordCompl_mul, ih]

private lemma stg_coprime {x y : ℕ} (h : ∀ p, p.Prime → p ∣ x → ¬ p ∣ y) :
    Nat.Coprime x y := by
  by_contra hc
  have hg : x.gcd y ≠ 1 := hc
  have hd := Nat.minFac_dvd (x.gcd y)
  exact h _ (Nat.minFac_prime hg) (hd.trans (Nat.gcd_dvd_left x y))
    (hd.trans (Nat.gcd_dvd_right x y))

private lemma stg_cancel_right {x y z : ℕ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y :=
  le_of_not_gt fun hgt => (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right hgt hz)

private lemma stg_power_bound {X Y R Q n : ℕ} (hX : 0 < X) (hR : 0 < R) (hn : 2 ≤ n)
    (hXR : X * R ≤ Y * Q) (hQR : Q ^ n ≤ R) (hstrict : X ^ 2 < Y * R ^ 2) :
    X ^ (4 * n - 2) < Y ^ (3 * n - 1) := by
  let j := n - 1
  have hn' : n = j + 1 := by dsimp [j]; omega
  have hj : j ≠ 0 := by dsimp [j]; omega
  have hcancel : X ^ n * R ^ j ≤ Y ^ n := by
    apply stg_cancel_right hR
    calc
      X ^ n * R ^ j * R = (X * R) ^ n := by rw [mul_assoc, ← pow_succ, ← hn', mul_pow]
      _ ≤ (Y * Q) ^ n := Nat.pow_le_pow_left hXR _
      _ ≤ Y ^ n * R := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hQR
  have hsq : X ^ (2 * n) * R ^ (2 * j) ≤ Y ^ (2 * n) := by
    simpa only [mul_pow, ← pow_mul'] using Nat.pow_le_pow_left hcancel 2
  have hpow : X ^ (2 * j) < Y ^ j * R ^ (2 * j) := by
    simpa only [mul_pow, ← pow_mul] using Nat.pow_lt_pow_left hstrict hj
  calc
    X ^ (4 * n - 2) = X ^ (2 * n) * X ^ (2 * j) := by
      rw [← pow_add, show 2 * n + 2 * j = 4 * n - 2 by omega]
    _ < X ^ (2 * n) * (Y ^ j * R ^ (2 * j)) :=
      Nat.mul_lt_mul_of_pos_left hpow (pow_pos hX _)
    _ = (X ^ (2 * n) * R ^ (2 * j)) * Y ^ j := by ac_rfl
    _ ≤ Y ^ (2 * n) * Y ^ j := Nat.mul_le_mul_right _ hsq
    _ = Y ^ (3 * n - 1) := by rw [← pow_add, show 2 * n + j = 3 * n - 1 by omega]

/-- With three absent and the special prime minus one equal to three times a power of two,
if the ordinary square root is at most the special prime power, some exact square row has
prime two modulo three and its power of exponent `4q − 8` is below the row's special
prime contribution raised to `3q − 5`.
No published source was checked; novelty not verified. -/
theorem exists_strong_square_row_of_le_special_pow {N q a m k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k * 3)
    (h3 : ¬ 3 ∣ N) (hle : m ≤ q ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ p % 3 = 2 ∧
      p ^ (4 * q - 8) < (q ^ (p ^ 2 + p + 1).factorization q) ^ (3 * q - 5) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hq2, hn, hn2⟩ := stg_half_spec hq hk
  obtain ⟨-, hqa, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  let n := (q - 1) / 2
  have hxe : 2 * (4 * n - 2) = 4 * q - 8 := by
    change 2 * (4 * ((q - 1) / 2) - 2) = _
    omega
  have hye : 2 * (3 * n - 1) = 3 * q - 5 := by
    change 2 * (3 * ((q - 1) / 2) - 1) = _
    omega
  let O := N.primeFactors.erase q
  let e (p : ℕ) := N.factorization p
  let x (p : ℕ) := p ^ e p
  let s (p : ℕ) := σ 1 (x p)
  let v (p : ℕ) := (s p).factorization q
  let w (p : ℕ) := q ^ (2 * v p)
  let z (p : ℕ) := ordCompl[q] (s p)
  let P := O.filter (fun p : ℕ => orderOf (p : ZMod q) = e p + 1)
  let R := O.filter (fun p => p % 3 = 1)
  let U := (O \ R) \ P
  let X := ∏ p ∈ P, x p
  let B := ∏ p ∈ R, x p
  let Y := ∏ p ∈ P, w p
  let Q := ∏ p ∈ R, w p
  let T := ∏ p ∈ P, q ^ v p
  let Z := ∏ p ∈ P, z p
  have hPO : P ⊆ O := fun _ hp => (Finset.mem_filter.mp hp).1
  have hRO : R ⊆ O := fun _ hp => (Finset.mem_filter.mp hp).1
  have hpO (p : ℕ) (hp : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hposprod (S : Finset ℕ) (hS : S ⊆ O) : 0 < ∏ p ∈ S, x p :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (hpO p (hS hp)).ne_zero)
  have hP (p : ℕ) (hp : p ∈ P) : e p = 2 ∧ p % 3 = 2 := by
    obtain ⟨hpOrd, hord⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hpOrd
    have hpp := hpO p hpOrd
    obtain ⟨he, he2⟩ : Even (e p) ∧ 2 ≤ e p :=
      SquareRowTable.even_factorization_of_mem_erase hq hN hpOrd
    have hcard : e p + 1 ∣ q - 1 :=
      hord ▸ ZMod.orderOf_dvd_card_sub_one (stg_prime_cast_ne_zero hpp hq hpq)
    rw [hk] at hcard
    have hd := stg_dvd_three hcard (dvd_refl (e p + 1)) he.add_one
    have heq := ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left (by omega)
    have hpe : e p = 2 := by omega
    have hp0 : p % 3 ≠ 0 := fun hm =>
      h3 ((Nat.dvd_of_mod_eq_zero hm).trans (Nat.dvd_of_mem_primeFactors hpN))
    have hp1 : p % 3 ≠ 1 := by
      intro hm
      have hnd := stg_three_not_dvd_index h h3 hpN hm
      change ¬ 3 ∣ e p + 1 at hnd
      exact hnd (hpe.symm ▸ (show 3 ∣ 2 + 1 by decide))
    exact ⟨hpe, by omega⟩
  have hPR : P ⊆ O \ R := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨hPO hp, ?_⟩
    intro hr
    have hr1 := (Finset.mem_filter.mp hr).2
    have hp2 := (hP p hp).2
    omega
  have hsplit (f : ℕ → ℕ) :
      (∏ p ∈ P, f p) * (∏ p ∈ R, f p) * (∏ p ∈ U, f p) = ∏ p ∈ O, f p := by
    calc
      _ = (∏ p ∈ U, f p) * (∏ p ∈ P, f p) * (∏ p ∈ R, f p) := by ac_rfl
      _ = (∏ p ∈ O \ R, f p) * (∏ p ∈ R, f p) := by
        dsimp only [U]
        rw [Finset.prod_sdiff hPR]
      _ = _ := Finset.prod_sdiff hRO
  have hUsub : U ⊆ O := fun _ hp => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hU (p : ℕ) (hp : p ∈ U) : w p ≤ x p := by
    have hpOrd := hUsub hp
    obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hpOrd
    have hp2 : p ≠ 2 := fun heq => h.not_two_dvd (heq ▸ Nat.dvd_of_mem_primeFactors hpN)
    obtain ⟨he, he2⟩ : Even (e p) ∧ 2 ≤ e p :=
      SquareRowTable.even_factorization_of_mem_erase hq hN hpOrd
    have hne : orderOf (p : ZMod q) ≠ e p + 1 := fun hd =>
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpOrd, hd⟩)
    exact (pow_two_mul_factorization_sigma_prime_pow_lt (hpO p hpOrd) hq hp2 hq2 hpq
      he (lt_of_lt_of_le (by decide : 0 < 2) he2) hne).le
  have hR (p : ℕ) (hp : p ∈ R) : w p ^ n ≤ x p := by
    obtain ⟨hpOrd, hp1⟩ := Finset.mem_filter.mp hp
    exact special_pow_pow_le_prime_pow_of_mod_three h hq hk h3 hpOrd hp1
      (SquareRowTable.even_factorization_of_mem_erase hq hN hpOrd).1
  have hmass : m ^ 2 = ∏ p ∈ O, x p := sq_eq_ordinary_prod h hq hN hqm
  have hrows : σ 1 (m ^ 2) = ∏ p ∈ O, s p := by
    rw [hmass]
    exact sigma_prod_prime_powers O e hpO
  have hsum : (∑ p ∈ O, v p) = a := by
    change (∑ p ∈ N.primeFactors.erase q, (σ 1 (p ^ N.factorization p)).factorization q) = a
    rw [← hqa, factorization_eq_sum_erase h.2 hq hq2]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Nat.factorization_def _ hq, ← Nat.padicValNat_def]
  have hwprod : (∏ p ∈ O, w p) = (q ^ a) ^ 2 := by
    dsimp only [w]
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum, pow_mul']
  have hXB : X * B ≤ Y * Q := by
    apply stg_cancel_right (hposprod U hUsub)
    calc
      X * B * (∏ p ∈ U, x p) = m ^ 2 := (hsplit x).trans hmass.symm
      _ ≤ (q ^ a) ^ 2 := Nat.pow_le_pow_left hle 2
      _ = Y * Q * (∏ p ∈ U, w p) := (hsplit w).trans hwprod |>.symm
      _ ≤ Y * Q * (∏ p ∈ U, x p) := Nat.mul_le_mul_left _ (Finset.prod_le_prod hU)
  have hQB : Q ^ n ≤ B := by
    dsimp only [Q, B]
    simpa only [Finset.prod_pow] using Finset.prod_le_prod hR
  have hZmass : Z ∣ m ^ 2 := by
    have hd : Z ∣ ∏ p ∈ O, z p := by
      rw [← Finset.prod_sdiff hPO]
      exact dvd_mul_left _ _
    have hfull : (∏ p ∈ O, z p) = ordCompl[q] (eulerIndex q a m) := calc
      _ = ordCompl[q] (σ 1 (m ^ 2)) := by rw [hrows, stg_ordCompl_prod hq]
      _ = _ := by rw [sigma_sq_eq_mul_eulerIndex h hq hN hqm, Nat.ordCompl_mul,
        Nat.ordCompl_self_pow hq, one_mul]
    rw [hfull] at hd
    exact hd.trans ((Nat.ordCompl_dvd _ _).trans (eulerIndex_dvd_sq h hq hN hqm))
  have hZsupp (t : ℕ) (ht : t.Prime) (htZ : t ∣ Z) : t % 3 = 1 := by
    change t ∣ ∏ p ∈ P, z p at htZ
    obtain ⟨p, hp, htz⟩ := (Prime.dvd_finsetProd_iff ht.prime _).mp htZ
    have hpp := hpO p (hPO hp)
    have hdp : t ∣ p ^ 2 + p + 1 := by
      have hd := htz.trans (Nat.ordCompl_dvd (s p) q)
      change t ∣ σ 1 (p ^ e p) at hd
      rwa [(hP p hp).1, stg_sigma_sq hpp] at hd
    have hgeom : t ∣ ∑ i ∈ Finset.range (3 ^ 1), p ^ i := by
      rw [show (3 : ℕ) ^ 1 = 2 + 1 by decide, ← sigma_one_apply_prime_pow hpp, stg_sigma_sq hpp]
      exact hdp
    rcases prime_dvd_geom_sum_prime_pow (j := 1) Nat.prime_three ht hgeom with hthree | hone
    · subst t
      exact (h3 (SquareRowTable.dvd_of_prime_dvd_square_row h hpp (hP p hp).1 Nat.prime_three
        (by decide) hdp)).elim
    · exact hone
  have hZB : Z ≤ B := by
    have hcop : Nat.Coprime Z (∏ p ∈ O \ R, x p) := by
      apply stg_coprime
      intro t ht htZ htd
      obtain ⟨p, hp, hpx⟩ := (Prime.dvd_finsetProd_iff ht.prime _).mp htd
      obtain ⟨hpOrd, hpR⟩ := Finset.mem_sdiff.mp hp
      have htp := (Nat.prime_dvd_prime_iff_eq ht (hpO p hpOrd)).mp (ht.dvd_of_dvd_pow hpx)
      apply hpR
      refine Finset.mem_filter.mpr ⟨hpOrd, ?_⟩
      rw [← htp]
      exact hZsupp t ht htZ
    have hfac : (∏ p ∈ O \ R, x p) * B = m ^ 2 :=
      (Finset.prod_sdiff hRO).trans hmass.symm
    rw [← hfac] at hZmass
    exact Nat.le_of_dvd (hposprod R hRO) (hcop.dvd_of_dvd_mul_left hZmass)
  have hrow (p : ℕ) (hp : p ∈ P) : x p < s p := by
    change p ^ e p < σ 1 (p ^ e p)
    rw [(hP p hp).1, stg_sigma_sq (hpO p (hPO hp))]
    omega
  obtain ⟨p₀, hpN, hpq, hord, -⟩ :=
    exists_row_index_eq_orderOf_of_le_special_pow h hq hN hqm hle
  have hp₀ : p₀ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpq, hpN⟩, hord⟩
  have hsingle : ({p₀} : Finset ℕ) ⊆ P := Finset.singleton_subset_iff.mpr hp₀
  have hsplitOne (f : ℕ → ℕ) :
      (∏ p ∈ P \ {p₀}, f p) * f p₀ = ∏ p ∈ P, f p := by
    simpa only [Finset.prod_singleton] using
      (show (∏ p ∈ P \ {p₀}, f p) * (∏ p ∈ ({p₀} : Finset ℕ), f p) =
        ∏ p ∈ P, f p from Finset.prod_sdiff hsingle)
  have hstrict : X < T * Z := by
    calc
      X = (∏ p ∈ P \ {p₀}, x p) * x p₀ := (hsplitOne x).symm
      _ < (∏ p ∈ P \ {p₀}, x p) * s p₀ := Nat.mul_lt_mul_of_pos_left (hrow p₀ hp₀)
        (hposprod _ fun _ hp => hPO (Finset.mem_sdiff.mp hp).1)
      _ ≤ (∏ p ∈ P \ {p₀}, s p) * s p₀ := by
        apply Nat.mul_le_mul_right
        exact Finset.prod_le_prod fun p hp => (hrow p (Finset.mem_sdiff.mp hp).1).le
      _ = ∏ p ∈ P, s p := hsplitOne s
      _ = T * Z := by
        dsimp only [T, Z]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ => by
          change s p = ordProj[q] (s p) * ordCompl[q] (s p)
          rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hT : T ^ 2 = Y := by
    have hpoint : (∏ p ∈ P, (q ^ v p) ^ 2) = ∏ p ∈ P, w p :=
      Finset.prod_congr rfl fun p _ => by dsimp only [w]; rw [pow_mul']
    dsimp only [T, Y]
    simpa only [Finset.prod_pow] using hpoint
  have hXsq : X ^ 2 < Y * B ^ 2 := calc
    _ < (T * Z) ^ 2 := Nat.pow_lt_pow_left hstrict two_ne_zero
    _ = Y * Z ^ 2 := by rw [mul_pow, hT]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hZB 2)
  have hstrong : X ^ (4 * n - 2) < Y ^ (3 * n - 1) :=
    stg_power_bound (hposprod P hPO) (hposprod R hRO) hn hXB hQB hXsq
  by_contra hnone
  have hreverse (p : ℕ) (hp : p ∈ P) : w p ^ (3 * n - 1) ≤ x p ^ (4 * n - 2) := by
    obtain ⟨he, hp3⟩ := hP p hp
    have hxpow : x p ^ (4 * n - 2) = p ^ (4 * q - 8) := by
      dsimp only [x]
      rw [he, ← pow_mul, hxe]
    have hwpow : w p ^ (3 * n - 1) = (q ^ v p) ^ (3 * q - 5) := by
      have hw : w p = (q ^ v p) ^ 2 := by dsimp only [w]; rw [pow_mul']
      rw [hw, ← pow_mul, hye]
    rw [hxpow, hwpow]
    apply le_of_not_gt
    intro hlt
    apply hnone
    refine ⟨p, (Finset.mem_erase.mp (hPO hp)).2, he, hp3, ?_⟩
    have hv : v p = (p ^ 2 + p + 1).factorization q := by
      change (σ 1 (p ^ e p)).factorization q = _
      rw [he, stg_sigma_sq (hpO p (hPO hp))]
    rwa [hv] at hlt
  have hleprod : Y ^ (3 * n - 1) ≤ X ^ (4 * n - 2) := by
    dsimp only [Y, X]
    simpa only [Finset.prod_pow] using Finset.prod_le_prod hreverse
  exact (not_lt_of_ge hleprod) hstrong

/-- An odd perfect number with special prime 769 is not divisible by three.
No published source was checked; novelty not verified. -/
theorem not_three_dvd_of_special_sevensixtynine {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 769 ^ a * m ^ 2) (hm : ¬ 769 ∣ m) : ¬ 3 ∣ N := by
  have hq : Nat.Prime 769 := by norm_num
  have h5mem := SquareRowTable.mem_erase_of_dvd_succ h hq hN hm Nat.prime_five
    (by decide) (by decide)
  have h7mem := SquareRowTable.mem_erase_of_dvd_succ h hq hN hm (show Nat.Prime 7 by decide)
    (by decide) (by decide)
  have h5 : 5 ∣ N := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h5mem).2
  have h7 : 7 ∣ N := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h7mem).2
  intro h3
  have h15 : 15 ∣ N := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h3 h5
  exact not_105_dvd h ((show Nat.Coprime 15 7 by decide).mul_dvd_of_dvd_of_dvd h15 h7)

/-- For special prime 769, if the ordinary square root is at most the special power,
some exact square row at a prime that is two modulo three satisfies the bound with
exponents 3068 and 2302.
No published source was checked; novelty not verified. -/
theorem exists_strong_square_row_sevensixtynine_of_le_special_pow {N a m : ℕ}
    (h : OddPerfect N) (hN : N = 769 ^ a * m ^ 2) (hm : ¬ 769 ∣ m) (hle : m ≤ 769 ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ p % 3 = 2 ∧
      p ^ 3068 < (769 ^ (p ^ 2 + p + 1).factorization 769) ^ 2302 := by
  obtain ⟨p, hp, he, hp3, hbound⟩ :=
    exists_strong_square_row_of_le_special_pow (q := 769) (k := 8) h (by norm_num) hN hm
      (by decide) (not_three_dvd_of_special_sevensixtynine h hN hm) hle
  rw [show 4 * (769 : ℕ) - 8 = 3068 by decide, show 3 * (769 : ℕ) - 5 = 2302 by decide]
    at hbound
  exact ⟨p, hp, he, hp3, hbound⟩

end OddPerfect

#print axioms OddPerfect.special_pow_pow_le_prime_pow_of_mod_three
#print axioms OddPerfect.exists_strong_square_row_of_le_special_pow
#print axioms OddPerfect.not_three_dvd_of_special_sevensixtynine
#print axioms OddPerfect.exists_strong_square_row_sevensixtynine_of_le_special_pow
