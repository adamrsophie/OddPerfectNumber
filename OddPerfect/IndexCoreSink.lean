import OddPerfect.IndexCoreMass
import OddPerfect.CoreValuation

/-!
# The index core: a row whose tail sends only into the core

Setting: `N` odd perfect, `q` an odd prime, `D` the index core of `N` at `q`. For a prime `u`
with exponent `e` in `N` write `e + 1 = t q^j` with `t` prime to `q`. The tail of the row of
`u` is the geometric sum of length `q^j` in `u^t`, so `σ(u^e) = σ(u^(t − 1))` times the tail,
and every prime factor of the tail other than `q` is 1 modulo `q`. Call the row a sink when
no prime factor `r ≠ q` of its tail has `q` dividing `e_r + 1`. For a sink, the tail with
every factor `q` removed divides `D`. If moreover `u` is 1 modulo `q` and `j ≥ 1`, then
`u^(e − v_u(D)) < q^j D` and `(2 q)^(q − 2) < D`.

The sink hypothesis is an assumption. It can fail at the level of congruences: for `q = 5`
the primes 61 and 131 are 1 modulo 5, and each divides the tail of length 5 of the other
(`61^5 ≡ 1` modulo 131 and `131^5 ≡ 1` modulo 61). Statements about a hypothetical odd
perfect number; nothing is excluded. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma icsk_geom_sum_pos (x : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < ∑ i ∈ Finset.range n, x ^ i := by
  cases n with
  | zero => omega
  | succ n => rw [Finset.sum_range_succ', pow_zero]; omega

private lemma icsk_prime_mod_two_eq_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    q % 2 = 1 := by
  by_contra hm
  have hz : q % 2 = 0 := by omega
  have hd : 2 ∣ q := Nat.dvd_of_mod_eq_zero hz
  exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd).symm

private lemma icsk_tail_odd {N q u : ℕ} (h : OddPerfect N) (hq : q.Prime) (hq2 : q ≠ 2) :
    Odd (indexCoreTail q u (N.factorization u)) := by
  by_cases he : N.factorization u = 0
  · apply Nat.odd_iff.mpr
    simp [indexCoreTail, he]
  have hud : u ∣ N := by
    by_contra hd
    exact he (Nat.factorization_eq_zero_of_not_dvd hd)
  have huZ : (u : ZMod 2) = 1 := by
    have hm : u % 2 = 1 % 2 := Nat.odd_iff.mp (h.odd.of_dvd_nat hud)
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' u 1 2).mpr hm
  have hqZ : (q : ZMod 2) = 1 := by
    have hm : q % 2 = 1 % 2 := icsk_prime_mod_two_eq_one hq hq2
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' q 1 2).mpr hm
  have htZ : (indexCoreTail q u (N.factorization u) : ZMod 2) = 1 := by
    rw [indexCoreTail]
    simp only [Nat.cast_sum, Nat.cast_pow, huZ, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_one, hqZ]
  apply Nat.odd_iff.mpr
  exact (ZMod.natCast_eq_natCast_iff' _ 1 2).mp (by simpa only [Nat.cast_one] using htZ)

private lemma icsk_ordCompl_eq_self_of_not_dvd {q n : ℕ} (h : ¬ q ∣ n) :
    ordCompl[q] n = n := by
  rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero, Nat.div_one]

/-- The part of a sink tail prime to the index prime divides the index core.
No published source was checked; novelty not verified. -/
theorem ordCompl_indexCoreTail_dvd_indexCore {N q u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hq2 : q ≠ 2) (hu : u.Prime)
    (hsink : ∀ r, r.Prime → r ≠ q → r ∣ indexCoreTail q u (N.factorization u) →
      ¬ q ∣ N.factorization r + 1) :
    ordCompl[q] (indexCoreTail q u (N.factorization u)) ∣ indexCore N q := by
  let T := indexCoreTail q u (N.factorization u)
  let A := ordCompl[q] T
  have hT0 : T ≠ 0 := (icsk_geom_sum_pos _ (pow_pos hq.pos _)).ne'
  have hA0 : A ≠ 0 := (Nat.ordCompl_pos q hT0).ne'
  have hAT : A ∣ T := Nat.ordCompl_dvd T q
  have hTd : T ∣ 2 * N := by
    have hc := OPNStarter.component_sigma_dvd h.perfect hu rfl
    rw [sigma_prime_pow_eq_mul_indexCoreTail (q := q) hu] at hc
    exact ((dvd_refl T).mul_left _).trans hc
  have hTodd : Odd T := icsk_tail_odd h hq hq2
  apply (Nat.factorization_le_iff_dvd hA0 (indexCore_ne_zero N q)).mp
  intro r
  by_cases hrq : r = q
  · subst r
    rw [Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_ordCompl hq hT0)]
    exact Nat.zero_le _
  by_cases hr : r.Prime
  · by_cases hd : r ∣ T
    · have hr2 : r ≠ 2 := by
        rintro rfl
        exact hTodd.not_two_dvd_nat hd
      have hn : ¬ r ∣ 2 := fun hd2 =>
        hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd2)
      have hval : A.factorization r ≤ (2 * N).factorization r :=
        (hr.pow_dvd_iff_le_factorization (mul_ne_zero two_ne_zero h.ne_zero)).mp
          (((hr.pow_dvd_iff_le_factorization hA0).mpr le_rfl).trans (hAT.trans hTd))
      rw [Nat.factorization_mul two_ne_zero h.ne_zero, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hn, zero_add] at hval
      rw [factorization_indexCore hrq, icsk_ordCompl_eq_self_of_not_dvd (hsink r hr hrq hd)]
      exact hval
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun hdA => hd (hdA.trans hAT))]
      exact Nat.zero_le _
  · have hz : A.factorization r = 0 := by
      by_contra hn
      have hmem : r ∈ A.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hn
      exact hr (Nat.prime_of_mem_primeFactors hmem)
    rw [hz]
    exact Nat.zero_le _

private lemma icsk_ne_of_mod_one {q u : ℕ} (hu1 : u % q = 1) : u ≠ q := by
  rintro rfl
  simp at hu1

private lemma icsk_one_le_factorization {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) (hd : q ∣ n) :
    1 ≤ n.factorization q :=
  (hq.pow_dvd_iff_le_factorization hn).mp (by simpa only [pow_one] using hd)

private lemma icsk_core_gap {N q u : ℕ} (hq : q.Prime) (huq : u ≠ q) :
    N.factorization u - (indexCore N q).factorization u =
      ordCompl[q] (N.factorization u + 1) * (q ^ (N.factorization u + 1).factorization q - 1) := by
  let e := N.factorization u
  let t := ordCompl[q] (e + 1)
  let m := q ^ (e + 1).factorization q
  have ht : 0 < t := Nat.ordCompl_pos q (Nat.succ_ne_zero e)
  have hm : 0 < m := pow_pos hq.pos _
  have he : e + 1 = t * m := by
    change e + 1 = ordCompl[q] (e + 1) * q ^ (e + 1).factorization q
    rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
  have hmul : t * (m - 1) + t = t * m := by
    calc
      _ = t * ((m - 1) + 1) := by rw [mul_add, mul_one]
      _ = _ := by rw [Nat.sub_add_cancel hm]
  rw [factorization_indexCore huq]
  change e - (t - 1) = t * (m - 1)
  omega

private lemma icsk_pow_pred_lt_geom_sum (x : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    x ^ (n - 1) < ∑ i ∈ Finset.range n, x ^ i := by
  cases n with
  | zero => omega
  | succ n =>
    change x ^ n < ∑ i ∈ Finset.range (n + 1), x ^ i
    rw [Finset.sum_range_succ]
    have hpos := icsk_geom_sum_pos x (show 0 < n by omega)
    omega

/-- For a sink row whose prime is one modulo the index prime and whose index exponent is
positive, the removed prime power is strictly less than the index prime power times the core.
No published source was checked; novelty not verified. -/
theorem prime_pow_sub_lt_special_pow_mul_indexCore {N q u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hq2 : q ≠ 2) (hu : u.Prime) (hu1 : u % q = 1)
    (hj : q ∣ N.factorization u + 1)
    (hsink : ∀ r, r.Prime → r ≠ q → r ∣ indexCoreTail q u (N.factorization u) →
      ¬ q ∣ N.factorization r + 1) :
    u ^ (N.factorization u - (indexCore N q).factorization u) <
      q ^ (N.factorization u + 1).factorization q * indexCore N q := by
  let e := N.factorization u
  let j := (e + 1).factorization q
  let t := ordCompl[q] (e + 1)
  let T := indexCoreTail q u e
  have hjpos : 1 ≤ j := icsk_one_le_factorization hq (Nat.succ_ne_zero e) hj
  have hqpow : q ≤ q ^ j := by
    simpa only [pow_one] using (pow_le_pow_right₀ hq.one_lt.le hjpos)
  have hm : 2 ≤ q ^ j := hq.two_le.trans hqpow
  have hu_mod : u ≡ 1 [MOD q] := by
    change u % q = 1 % q
    rw [hu1, Nat.mod_eq_of_lt hq.one_lt]
  have hx_mod : (u ^ t) % q = 1 := by
    have hh := hu_mod.pow t
    change (u ^ t) % q = (1 ^ t) % q at hh
    simpa only [one_pow, Nat.mod_eq_of_lt hq.one_lt] using hh
  have hv : T.factorization q = j := by
    have hh := factorization_geom_sum_prime_pow hq hq2 (u ^ t) j
    rw [ite_eq_left hx_mod] at hh
    exact hh
  have hsplit : T = q ^ j * ordCompl[q] T := by
    calc
      T = ordProj[q] T * ordCompl[q] T := by rw [Nat.ordProj_mul_ordCompl_eq_self]
      _ = _ := by rw [hv]
  have hd : ordCompl[q] T ∣ indexCore N q :=
    ordCompl_indexCoreTail_dvd_indexCore h hq hq2 hu hsink
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (indexCore_ne_zero N q)) hd
  rw [icsk_core_gap hq (icsk_ne_of_mod_one hu1)]
  change u ^ (t * (q ^ j - 1)) < q ^ j * indexCore N q
  rw [pow_mul]
  calc
    _ < T := icsk_pow_pred_lt_geom_sum (u ^ t) hm
    _ = _ := hsplit
    _ ≤ _ := Nat.mul_le_mul_left _ hle

private lemma icsk_two_mul_add_one_le_of_mod {q x : ℕ} (hq : q % 2 = 1) (hx : x % 2 = 1)
    (hx1 : 1 < x) (hm : x % q = 1) : 2 * q + 1 ≤ x := by
  have he := Nat.mod_add_div x q
  rw [hm] at he
  have hk : 2 ≤ x / q := by
    by_contra hlt
    have hsmall : x / q ≤ 1 := Nat.le_of_lt_succ (lt_of_not_ge hlt)
    rcases Nat.eq_zero_or_pos (x / q) with h0 | hpos
    · rw [h0, mul_zero] at he
      omega
    · have h1 : x / q = 1 := Nat.le_antisymm hsmall hpos
      rw [h1, mul_one] at he
      omega
  have := Nat.mul_le_mul_left q hk
  omega

private lemma icsk_add_le_pow_succ {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    q + k ≤ q ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ q (k + 1)]
    have hp : 0 < q ^ (k + 1) := pow_pos (by omega) _
    have hm := Nat.mul_le_mul_left (q ^ (k + 1)) hq
    omega

/-- For a sink row whose prime is one modulo the index prime and whose index exponent is
positive, the core exceeds the power with base twice the index prime and exponent the index
prime minus two.
No published source was checked; novelty not verified. -/
theorem two_mul_special_pow_lt_indexCore_of_sink {N q u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hq2 : q ≠ 2) (hu : u.Prime) (hu1 : u % q = 1)
    (hj : q ∣ N.factorization u + 1)
    (hsink : ∀ r, r.Prime → r ≠ q → r ∣ indexCoreTail q u (N.factorization u) →
      ¬ q ∣ N.factorization r + 1) :
    (2 * q) ^ (q - 2) < indexCore N q := by
  let e := N.factorization u
  let j := (e + 1).factorization q
  let t := ordCompl[q] (e + 1)
  have hjpos : 1 ≤ j := icsk_one_le_factorization hq (Nat.succ_ne_zero e) hj
  have ht : 1 ≤ t := Nat.ordCompl_pos q (Nat.succ_ne_zero e)
  have he : 2 ≤ e := by
    have hle := Nat.le_of_dvd (Nat.succ_pos e) hj
    have := hq.two_le
    omega
  have hud : u ∣ N := by
    by_contra hd
    exact (by omega : e ≠ 0) (Nat.factorization_eq_zero_of_not_dvd hd)
  have hbase : 2 * q + 1 ≤ u := icsk_two_mul_add_one_le_of_mod
    (icsk_prime_mod_two_eq_one hq hq2) (Nat.odd_iff.mp (h.odd.of_dvd_nat hud)) hu.one_lt hu1
  have hlen := icsk_add_le_pow_succ hq.two_le (j - 1)
  rw [Nat.sub_add_cancel hjpos] at hlen
  have hexp : q - 2 + j ≤ q ^ j - 1 := by
    have := hq.two_le
    omega
  have hqpow : q ≤ q ^ j := by
    simpa only [pow_one] using (pow_le_pow_right₀ hq.one_lt.le hjpos)
  have hk : 0 < q ^ j - 1 := by
    have := hq.two_le
    omega
  have hrow := prime_pow_sub_lt_special_pow_mul_indexCore h hq hq2 hu hu1 hj hsink
  rw [icsk_core_gap hq (icsk_ne_of_mod_one hu1)] at hrow
  have hmass : (2 * q) ^ (q - 2) * q ^ j < indexCore N q * q ^ j := calc
    _ ≤ (2 * q) ^ (q - 2) * (2 * q) ^ j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) j)
    _ = (2 * q) ^ (q - 2 + j) := (pow_add _ _ _).symm
    _ ≤ (2 * q) ^ (q ^ j - 1) :=
      pow_le_pow_right₀ (by have := hq.two_le; omega) hexp
    _ < (2 * q + 1) ^ (q ^ j - 1) := Nat.pow_lt_pow_left (by omega) hk.ne'
    _ ≤ u ^ (q ^ j - 1) := Nat.pow_le_pow_left hbase _
    _ ≤ u ^ (t * (q ^ j - 1)) := by
      apply pow_le_pow_right₀ hu.one_lt.le
      simpa only [one_mul] using Nat.mul_le_mul_right (q ^ j - 1) ht
    _ < q ^ j * indexCore N q := hrow
    _ = _ := Nat.mul_comm _ _
  by_contra hle
  exact (not_lt_of_ge (Nat.mul_le_mul_right (q ^ j) (le_of_not_gt hle))) hmass

end OddPerfect

#print axioms OddPerfect.ordCompl_indexCoreTail_dvd_indexCore
#print axioms OddPerfect.prime_pow_sub_lt_special_pow_mul_indexCore
#print axioms OddPerfect.two_mul_special_pow_lt_indexCore_of_sink
