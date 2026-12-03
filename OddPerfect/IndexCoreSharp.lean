import OddPerfect.IndexCoreMass
import OddPerfect.ValuationBounds

/-!
# The index core: Fermat special primes and the sharp exponent inequalities

Setting as in IndexCoreMass. If q minus 1 is a power of two then q does not divide σ(D),
hence q^a < m; this covers q = 5, 17, 257, 65537. If m ≤ q^a then q ≥ 13,
(q minus 2)(a minus c) < a, 13 a < 14 c, N^13 < (2D)^42, and q^a divides σ(D) when
a ≤ q minus 2. The inequality q^a < m is not proved for the other special primes.
Statements about a hypothetical odd perfect number; nothing is excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- If `q - 1` is a power of two, the special prime `q` does not divide the divisor sum of
the index core.
No published source was checked; novelty not verified. -/
theorem not_dvd_sigma_indexCore_of_pred_two_pow {N q a m k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k) :
    ¬ q ∣ σ 1 (indexCore N q) := by
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  rw [sigma_indexCore_rows]
  intro hd
  obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  have hpq := (Finset.mem_erase.mp hp).1
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hev : Even (N.factorization p) := by
    rw [hfac p hpq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact even_two_mul _
  have hodd : Odd (ordCompl[q] (N.factorization p + 1)) :=
    hev.add_one.of_dvd_nat (Nat.ordCompl_dvd _ q)
  have hnd := Nat.not_dvd_ordCompl hq (Nat.succ_ne_zero (N.factorization p))
  generalize ordCompl[q] (N.factorization p + 1) = t at hodd hnd hpd
  obtain ⟨r, hr⟩ := hodd
  have hp1 := mod_eq_one_of_dvd_sigma_of_even hpp hq hk ⟨r, by omega⟩ hpd
  have : Fact q.Prime := ⟨hq⟩
  have hpz : (p : ZMod q) = 1 := by rw [← ZMod.natCast_mod, hp1, Nat.cast_one]
  have hcast : ((σ 1 (p ^ (t - 1)) : ℕ) : ZMod q) = (t : ZMod q) := by
    rw [sigma_one_apply_prime_pow hpp, Nat.sub_add_cancel (by omega : 1 ≤ t)]
    simp [hpz]
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hpd] at hcast
  exact hnd ((ZMod.natCast_eq_zero_iff _ _).mp hcast.symm)

/-- If `q - 1` is a power of two, the special prime power `q ^ a` is less than `m`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_pred_two_pow {N q a m k : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k) : q ^ a < m :=
  special_pow_lt_of_not_dvd_sigma_indexCore h hq hN hqm
    (not_dvd_sigma_indexCore_of_pred_two_pow h hq hN hqm hk)

/-- With special prime 5, the special prime power `5 ^ a` is less than `m`.
No published source was checked; novelty not verified. -/
theorem five_pow_lt_of_special_five {N a m : ℕ} (h : OddPerfect N) (hN : N = 5 ^ a * m ^ 2)
    (hm : ¬ 5 ∣ m) : 5 ^ a < m :=
  special_pow_lt_of_pred_two_pow (k := 2) h (by norm_num) hN hm (by norm_num)

private lemma ics_special_mod_four {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  exact (special_mod_four h hq (hqa ▸ ha)).1

/-- If `m` is at most the special prime power, the special prime is at least 13.
No published source was checked; novelty not verified. -/
theorem thirteen_le_special_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) : 13 ≤ q := by
  have hq4 := ics_special_mod_four h hq hN hqm
  by_contra hlt
  have hq13 : q < 13 := by omega
  interval_cases q <;> first
    | omega
    | (norm_num at hq; done)
    | exact absurd hle (not_le_of_gt (five_pow_lt_of_special_five h hN hqm))

private lemma ics_sigma_indexCore_lt_twice {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : σ 1 (indexCore N q) < 2 * indexCore N q := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  let D := indexCore N q
  have hd : D ∣ m ^ 2 := indexCore_dvd_sq h hq hN hqm
  have hqD : ¬ q ∣ D := fun hd' => hqm (hq.dvd_of_dvd_pow (hd'.trans hd))
  have hqN : q ∣ N := hN ▸ (dvd_pow_self q ha.pos.ne').mul_right (m ^ 2)
  have hdN : D ∣ N := hN ▸ hd.mul_left (q ^ a)
  have hDne : D ≠ N := fun he => hqD (he.symm ▸ hqN)
  have hab := abundancy_lt_of_dvd_of_ne h.ne_zero hdN hDne
  rw [(perfect_iff_abundancy_eq_two h.pos).mp h.perfect, abundancy] at hab
  have hDpos := Nat.pos_of_ne_zero (indexCore_ne_zero N q)
  have hDrat : (0 : ℚ) < D := by exact_mod_cast hDpos
  change σ 1 D < 2 * D
  exact_mod_cast (div_lt_iff₀ hDrat).mp hab

private lemma ics_pow_val_lt_twice {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    q ^ (σ 1 (indexCore N q)).factorization q < 2 * indexCore N q := by
  have hCpos := sigma_pos 1 _ (indexCore_ne_zero N q)
  exact (Nat.le_of_dvd hCpos (Nat.ordProj_dvd _ q)).trans_lt
    (ics_sigma_indexCore_lt_twice h hq hN hqm)

private lemma ics_val_le {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : (σ 1 (indexCore N q)).factorization q ≤ a := by
  have he := special_exponent_eq_add_sum h hq hN hqm
  omega

/-- Key exponent bound: any `r` with `2 q ^ r` below the active mass gives `c + r < 2 a`. -/
private lemma ics_add_lt {N q a m r : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a)
    (hr : 2 * q ^ r ≤
      (2 * q + 1) ^ ((q - 1) * (a - (σ 1 (indexCore N q)).factorization q))) :
    (σ 1 (indexCore N q)).factorization q + r < 2 * a := by
  let D := indexCore N q
  let c := (σ 1 D).factorization q
  let k := (q - 1) * (a - c)
  change c + r < 2 * a
  have hqD : q ^ c < 2 * D := ics_pow_val_lt_twice h hq hN hqm
  have hsmall : 2 * q ^ (c + r) < 2 * m ^ 2 := calc
    _ = q ^ c * (2 * q ^ r) := by rw [pow_add]; ring
    _ ≤ q ^ c * (2 * q + 1) ^ k := Nat.mul_le_mul_left _ hr
    _ < (2 * D) * (2 * q + 1) ^ k := mul_lt_mul_of_pos_right hqD (pow_pos (by omega) _)
    _ = 2 * (D * (2 * q + 1) ^ k) := by ring
    _ ≤ 2 * m ^ 2 := Nat.mul_le_mul_left 2 (indexCore_mul_pow_le_sq h hq hN hqm)
  have hbound : m ^ 2 ≤ q ^ (2 * a) := by
    rw [mul_comm 2 a, pow_mul]
    exact Nat.pow_le_pow_left hle 2
  exact (Nat.pow_lt_pow_iff_right hq.one_lt).mp (by omega)

/-- If `m` is at most the special prime power, then `(q - 2) (a - c) < a`, where `c` is the
valuation at `q` of the divisor sum of the index core.
No published source was checked; novelty not verified. -/
theorem pred_pred_mul_sub_lt_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    (q - 2) * (a - (σ 1 (indexCore N q)).factorization q) < a := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hca := ics_val_le h hq hN hqm
  have hq4 := ics_special_mod_four h hq hN hqm
  have hq2 := hq.two_le
  generalize hc : (σ 1 (indexCore N q)).factorization q = c at hca
  rcases Nat.eq_zero_or_pos (a - c) with hb | hb
  · rw [hb, mul_zero]
    exact ha.pos
  have hk : 1 ≤ (q - 1) * (a - c) := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) hb.ne')
  have hbase : 2 * q ^ ((q - 1) * (a - c)) ≤ (2 * q + 1) ^ ((q - 1) * (a - c)) := calc
    _ ≤ 2 ^ ((q - 1) * (a - c)) * q ^ ((q - 1) * (a - c)) := Nat.mul_le_mul_right _ (by
      simpa only [pow_one] using (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hk))
    _ = (2 * q) ^ ((q - 1) * (a - c)) := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hlt := ics_add_lt h hq hN hqm hle (r := (q - 1) * (a - c)) (by rw [hc]; exact hbase)
  rw [hc] at hlt
  have hsplit : (q - 1) * (a - c) = (q - 2) * (a - c) + (a - c) := by
    rw [show q - 1 = q - 2 + 1 by omega]
    ring
  omega

private lemma ics_base_fifteen {q : ℕ} (hq : 13 ≤ q) : 2 * q ^ 15 < (2 * q + 1) ^ (q - 1) := by
  rcases Nat.lt_or_ge q 17 with hs | hb
  · interval_cases q <;> norm_num
  · have hX : 0 < q ^ 15 := pow_pos (by omega) _
    calc
      2 * q ^ 15 < 2 ^ 16 * (q ^ 15 * q) := by nlinarith
      _ = (2 * q) ^ 16 := by rw [mul_pow, ← pow_succ]
      _ ≤ (2 * q + 1) ^ 16 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by omega)

private lemma ics_pow_fifteen {q b : ℕ} (hq : 13 ≤ q) (hb : 1 ≤ b) :
    2 * q ^ (15 * b) < (2 * q + 1) ^ ((q - 1) * b) := by
  have h2 : 2 ≤ 2 ^ b := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hb)
  calc
    2 * q ^ (15 * b) ≤ 2 ^ b * q ^ (15 * b) := Nat.mul_le_mul_right _ h2
    _ = (2 * q ^ 15) ^ b := by rw [mul_pow, pow_mul]
    _ < ((2 * q + 1) ^ (q - 1)) ^ b := Nat.pow_lt_pow_left (ics_base_fifteen hq) (by omega)
    _ = _ := by rw [← pow_mul]

/-- If `m` is at most the special prime power, then `13 a < 14 c`, where `c` is the
valuation at `q` of the divisor sum of the index core.
No published source was checked; novelty not verified. -/
theorem thirteen_mul_lt_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    13 * a < 14 * (σ 1 (indexCore N q)).factorization q := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hca := ics_val_le h hq hN hqm
  have h13 := thirteen_le_special_of_le_special_pow h hq hN hqm hle
  have hlt := ics_add_lt h hq hN hqm hle (r := 15 * (a - (σ 1 (indexCore N q)).factorization q))
  generalize (σ 1 (indexCore N q)).factorization q = c at hca hlt
  have := ha.pos
  rcases Nat.eq_zero_or_pos (a - c) with hb | hb
  · omega
  · have := hlt (ics_pow_fifteen h13 hb).le
    omega

/-- If `m` is at most the special prime power, then `N ^ 13 < (2 D) ^ 42`, where `D` is the
index core.
No published source was checked; novelty not verified. -/
theorem pow_thirteen_lt_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    N ^ 13 < (2 * indexCore N q) ^ 42 := by
  have h1314 := thirteen_mul_lt_of_le_special_pow h hq hN hqm hle
  have hqD := (ics_pow_val_lt_twice h hq hN hqm).le
  generalize (σ 1 (indexCore N q)).factorization q = c at h1314 hqD
  have hN3 : N ≤ q ^ (3 * a) := by
    rw [hN, show 3 * a = a + 2 * a by ring, pow_add, mul_comm 2 a, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
  have hmid : q ^ (13 * a) < (2 * indexCore N q) ^ 14 := calc
    q ^ (13 * a) < q ^ (14 * c) := Nat.pow_lt_pow_right hq.one_lt h1314
    _ = (q ^ c) ^ 14 := by rw [mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hqD _
  calc
    N ^ 13 ≤ (q ^ (3 * a)) ^ 13 := Nat.pow_le_pow_left hN3 _
    _ = (q ^ (13 * a)) ^ 3 := by rw [← pow_mul, ← pow_mul]; ring_nf
    _ < ((2 * indexCore N q) ^ 14) ^ 3 := Nat.pow_lt_pow_left hmid (by norm_num)
    _ = _ := by rw [← pow_mul]

/-- If `m` is at most the special prime power and `a ≤ q - 2`, then `q ^ a` divides the
divisor sum of the index core.
No published source was checked; novelty not verified. -/
theorem special_pow_dvd_sigma_indexCore_of_le {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) (ha : a ≤ q - 2) :
    q ^ a ∣ σ 1 (indexCore N q) := by
  have hlt := pred_pred_mul_sub_lt_of_le_special_pow h hq hN hqm hle
  have hca : a ≤ (σ 1 (indexCore N q)).factorization q := by
    by_contra hc
    have : (q - 2) * 1 ≤ (q - 2) * (a - (σ 1 (indexCore N q)).factorization q) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  exact (pow_dvd_pow q hca).trans (Nat.ordProj_dvd _ q)

end OddPerfect

#print axioms OddPerfect.not_dvd_sigma_indexCore_of_pred_two_pow
#print axioms OddPerfect.special_pow_lt_of_pred_two_pow
#print axioms OddPerfect.five_pow_lt_of_special_five
#print axioms OddPerfect.thirteen_le_special_of_le_special_pow
#print axioms OddPerfect.pred_pred_mul_sub_lt_of_le_special_pow
#print axioms OddPerfect.thirteen_mul_lt_of_le_special_pow
#print axioms OddPerfect.pow_thirteen_lt_of_le_special_pow
#print axioms OddPerfect.special_pow_dvd_sigma_indexCore_of_le
