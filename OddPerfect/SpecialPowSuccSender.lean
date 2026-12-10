import OddPerfect.SpecialSuccSender
import OddPerfect.SpecialHalfSquarePureRows

/-!
# Prime factors 3 mod 4 of q^k + 1 do not send to the special prime

Let q be a prime with q ≡ 1 mod 4, k odd, and r a prime with r ≡ 3 mod 4 and r ∣ q^k + 1. Then
q does not divide σ(r^e) for even e: q is a non residue modulo r (as -1 is), so by quadratic
reciprocity r is a non residue modulo q, while q ∣ σ(r^e) would make r a square modulo q.
`SpecialSuccSender` is the case k = 1.

For an odd perfect number N = q^a m^2 with n = (a + 1)/2 (odd): every prime r ≡ 3 mod 4 of
q^n + 1 divides m, and its whole row σ(r^e) divides the Euler index J = σ(m^2)/q^a; the rows
of all these primes together divide J. If q ≡ 5 mod 8, then (q^n + 1)/2 ≡ 3 mod 4, and with
σ(q^a)/2 = b^2 u some prime r ≡ 3 mod 4 of q^n + 1 divides u.

These are necessary conditions; nothing is excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma spss_sigma_mul_add_one {q : ℕ} (hq : q.Prime) (a : ℕ) :
    (q - 1) * σ 1 (q ^ a) + 1 = q ^ (a + 1) := by
  have hs := sigma_prime_pow_mul_pred hq a
  rw [mul_comm (σ 1 (q ^ a)) (q - 1)] at hs
  have hp := pow_pos hq.pos (a + 1)
  omega

private lemma spss_sigma_split {q a n : ℕ} (hq : q.Prime) (h2n : a + 1 = 2 * n) :
    (q - 1) * σ 1 (q ^ (n - 1)) + 1 = q ^ n ∧
      σ 1 (q ^ a) = σ 1 (q ^ (n - 1)) * (q ^ n + 1) := by
  let A := σ 1 (q ^ (n - 1))
  change (q - 1) * A + 1 = q ^ n ∧ σ 1 (q ^ a) = A * (q ^ n + 1)
  have hA : (q - 1) * A + 1 = q ^ n := by
    have hs := spss_sigma_mul_add_one hq (n - 1)
    rw [show n - 1 + 1 = n by omega] at hs
    exact hs
  have hqpred : 0 < q - 1 := by
    have := hq.one_lt
    omega
  refine ⟨hA, Nat.eq_of_mul_eq_mul_left hqpred ?_⟩
  have hs := spss_sigma_mul_add_one hq a
  rw [h2n, mul_comm 2 n, pow_mul] at hs
  have hprod : (q - 1) * (A * (q ^ n + 1)) + (q ^ n + 1) = (q ^ n) ^ 2 + q ^ n := by
    calc
      _ = ((q - 1) * A + 1) * (q ^ n + 1) := by ring
      _ = _ := by rw [hA]; ring
  omega

private lemma spss_odd_half {a : ℕ} (ha : a % 4 = 1) : Odd ((a + 1) / 2) := by
  rw [Nat.odd_iff]
  omega

private lemma spss_prime_not_dvd_prod {q : ℕ} (hq : q.Prime) (s : Finset ℕ)
    (f : ℕ → ℕ) (hs : ∀ p ∈ s, ¬ q ∣ f p) : ¬ q ∣ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Nat.dvd_one] using hq.ne_one
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    intro hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with hd | hd
    · exact hs p (Finset.mem_insert_self p s) hd
    · exact ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)) hd

private lemma spss_sigma_prod_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {n : ℕ}
    (hn : n ≠ 0) : (∏ p ∈ s, σ 1 (p ^ n.factorization p)) ∣ σ 1 n := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    let k := ordCompl[p] n
    have hnk : p ^ n.factorization p * k = n := by
      change ordProj[p] n * ordCompl[p] n = n
      rw [Nat.ordProj_mul_ordCompl_eq_self]
    have hk : k ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hnk
      exact hn hnk.symm
    have he : ∀ r ∈ s, n.factorization r = k.factorization r := by
      intro r hr
      have hne : r ≠ p := by rintro rfl; exact hp hr
      have hf := congrArg (fun x : ℕ => x.factorization r) hnk
      rw [Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) hk, Finsupp.add_apply,
        hpp.factorization_pow, Finsupp.single_apply, ite_eq_right (Ne.symm hne), zero_add] at hf
      exact hf.symm
    have heq : (∏ r ∈ s, σ 1 (r ^ n.factorization r)) =
        ∏ r ∈ s, σ 1 (r ^ k.factorization r) :=
      Finset.prod_congr rfl fun r hr => by rw [he r hr]
    have hc : Nat.Coprime (p ^ n.factorization p) k :=
      (Nat.coprime_ordCompl hpp hn).pow_left _
    have hσ : σ 1 (p ^ n.factorization p) * σ 1 k = σ 1 n :=
      (isMultiplicative_sigma.map_mul_of_coprime hc).symm.trans
        (congrArg (fun x : ℕ => σ 1 x) hnk)
    have ht : (∏ r ∈ s, σ 1 (r ^ k.factorization r)) ∣ σ 1 k := by
      apply ih <;> first | exact hs' | exact hk
    rw [Finset.prod_insert hp, heq, ← hσ]
    exact mul_dvd_mul (dvd_refl _) ht

/-- Let `q` be a prime that is 1 modulo 4, `k` odd, and `r` an odd prime factor of
`q ^ k + 1`. If `q` divides the divisor sum of an even power of `r`, then `r` is 1 modulo 4.
No published source was checked; novelty not verified. -/
theorem mod_four_eq_one_of_dvd_pow_succ_of_dvd_sigma_even {q r e k : ℕ} (hq : q.Prime)
    (hr : r.Prime) (hq4 : q % 4 = 1) (hr2 : r ≠ 2) (hk : Odd k) (hrq : r ∣ q ^ k + 1)
    (he : Even e) (h : q ∣ σ 1 (r ^ e)) : r % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hqr : legendreSym r q = 1 := by
    rw [legendreSym.quadratic_reciprocity_one_mod_four hq4 hr2]
    exact legendreSym_eq_one_of_dvd_sigma_even hr he h
  have hpow : legendreSym r ((q : ℤ) ^ k) = 1 := by
    obtain ⟨j, hj⟩ := hk
    calc
      _ = legendreSym r ((q : ℤ) ^ (2 * j + 1)) := by rw [← hj]
      _ = legendreSym r q ^ (2 * j + 1) := map_pow (legendreSym.hom r) (q : ℤ) _
      _ = 1 := by rw [hqr, one_pow]
  have hz := (ZMod.natCast_eq_zero_iff (q ^ k + 1) r).mpr hrq
  push_cast at hz
  have hneg : (↑((q : ℤ) ^ k) : ZMod r) = ((-1 : ℤ) : ZMod r) := by
    rw [Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_one]
    exact eq_neg_of_add_eq_zero_left hz
  have hsym : legendreSym r ((q : ℤ) ^ k) = legendreSym r (-1) := by
    rw [legendreSym, legendreSym, hneg]
  have hodd : r % 2 = 1 := (hr.mod_two_eq_one_iff_ne_two).mpr hr2
  by_contra hr4
  have hr3 : r % 4 = 3 := by omega
  rw [hsym, legendreSym.at_neg_one hr2, ZMod.χ₄_nat_three_mod_four hr3] at hpow
  norm_num at hpow

/-- In an odd perfect number with special prime `q`, a prime `r` that is 3 modulo 4 and divides
`q ^ k + 1` for an odd `k` does not send to `q`.
No published source was checked; novelty not verified. -/
theorem not_dvd_sigma_of_dvd_special_pow_succ {N q r k : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hodd : Odd (N.factorization q)) (hr : r.Prime) (hr4 : r % 4 = 3) (hk : Odd k)
    (hrq : r ∣ q ^ k + 1) :
    ¬ q ∣ σ 1 (r ^ N.factorization r) := by
  intro hdvd
  have hq4 := (mod_four_special h hq hodd).1
  have hrne : r ≠ q := by rintro rfl; omega
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have he := even_factorization_of_ne h hq hodd hr hrne
  have hr1 := mod_four_eq_one_of_dvd_pow_succ_of_dvd_sigma_even hq hr hq4 hr2 hk hrq he hdvd
  omega

private lemma spss_rows_dvd_eulerIndex {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) {s : Finset ℕ}
    (hs : ∀ r ∈ s, r.Prime ∧ r % 4 = 3 ∧ r ∣ q ^ ((a + 1) / 2) + 1) :
    (∏ r ∈ s, σ 1 (r ^ N.factorization r)) ∣ eulerIndex q a m := by
  obtain ⟨hm, hqa, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ ha
  obtain ⟨hq4, ha4⟩ := mod_four_special h hq hodd
  have hn := spss_odd_half (show a % 4 = 1 from hqa ▸ ha4)
  have hrows : (∏ r ∈ s, σ 1 (r ^ N.factorization r)) ∣ σ 1 (m ^ 2) := by
    have heq : (∏ r ∈ s, σ 1 (r ^ N.factorization r)) =
        ∏ r ∈ s, σ 1 (r ^ (m ^ 2).factorization r) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hr4 := (hs r hr).2.1
      have hrq : r ≠ q := by rintro rfl; omega
      rw [hfac r hrq]
    rw [heq]
    exact spss_sigma_prod_dvd (fun r hr => (hs r hr).1) (pow_ne_zero 2 hm)
  rw [sigma_sq_eq_mul_eulerIndex h hq hN hqm] at hrows
  have hnot := spss_prime_not_dvd_prod hq s (fun r => σ 1 (r ^ N.factorization r)) (by
    intro r hr
    obtain ⟨hrp, hr4, hrq⟩ := hs r hr
    exact not_dvd_sigma_of_dvd_special_pow_succ h hq hodd hrp hr4 hn hrq)
  have hc := hq.coprime_iff_not_dvd.mpr hnot
  exact (hc.symm.pow_right a).dvd_of_dvd_mul_left hrows

/-- A prime `r` that is 3 modulo 4 and divides `q ^ ((a + 1) / 2) + 1` divides `m`, and its row
divides the Euler index.
No published source was checked; novelty not verified. -/
theorem sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ {N q a m r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hr4 : r % 4 = 3) (hrq : r ∣ q ^ ((a + 1) / 2) + 1) :
    r ∣ m ∧ σ 1 (r ^ N.factorization r) ∣ eulerIndex q a m := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h2n : a + 1 = 2 * ((a + 1) / 2) := by
    have := Nat.odd_iff.mp ha
    omega
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have hrσ : r ∣ σ 1 (q ^ a) := by
    rw [(spss_sigma_split hq h2n).2]
    exact hrq.mul_left _
  have hrm := prime_dvd_of_dvd_sigma_special h hq hN hqm hr hr2 hrσ
  have hrows := spss_rows_dvd_eulerIndex h hq hN hqm (s := {r}) (by
    intro p hp
    have he := Finset.mem_singleton.mp hp
    subst p
    exact ⟨hr, hr4, hrq⟩)
  rw [Finset.prod_singleton] at hrows
  exact ⟨hrm, hrows⟩

/-- The rows of the primes of `m` that are 3 modulo 4 and divide `q ^ ((a + 1) / 2) + 1`
multiply to a divisor of the Euler index.
No published source was checked; novelty not verified. -/
theorem prod_sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (∏ r ∈ m.primeFactors.filter (fun r => r % 4 = 3 ∧ r ∣ q ^ ((a + 1) / 2) + 1),
      σ 1 (r ^ N.factorization r)) ∣ eulerIndex q a m := by
  apply spss_rows_dvd_eulerIndex h hq hN hqm
  intro r hr
  obtain ⟨hrm, hr4, hrq⟩ := Finset.mem_filter.mp hr
  exact ⟨Nat.prime_of_mem_primeFactors hrm, hr4, hrq⟩

private lemma spss_exists_odd_factor {B : ℕ} (hB : B % 4 = 3) :
    ∃ r ∈ B.primeFactors, r % 4 = 3 ∧ Odd (B.factorization r) := by
  by_contra hnone
  have hB0 : B ≠ 0 := by omega
  have hprod : (∏ r ∈ B.primeFactors, r ^ B.factorization r) = B := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hB0
  have hcast (r : ℕ) (hr : r ∈ B.primeFactors) :
      (r : ZMod 4) ^ B.factorization r = 1 := by
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by
      intro he
      have hd := Nat.dvd_of_mem_primeFactors hr
      rw [he] at hd
      have hmod := Nat.mod_eq_zero_of_dvd hd
      omega
    have hro := (hrp.mod_two_eq_one_iff_ne_two).mpr hr2
    have hcases : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rcases hcases with hr1 | hr3
    · have h1 := (ZMod.natCast_eq_natCast_iff' r 1 4).mpr (by omega)
      rw [Nat.cast_one] at h1
      rw [h1, one_pow]
    · have h3 : (r : ZMod 4) = ((3 : ℕ) : ZMod 4) :=
        (ZMod.natCast_eq_natCast_iff' r 3 4).mpr (by omega)
      have hsq : (r : ZMod 4) ^ 2 = 1 :=
        (congrArg (fun x : ZMod 4 => x ^ 2) h3).trans (by decide)
      have hnot : ¬ Odd (B.factorization r) := fun hv => hnone ⟨r, hr, hr3, hv⟩
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hnot
      rw [show B.factorization r = 2 * j by omega, pow_mul, hsq, one_pow]
  have hBone : (B : ZMod 4) = 1 := by
    calc
      _ = (↑(∏ r ∈ B.primeFactors, r ^ B.factorization r) : ZMod 4) :=
        congrArg (fun x : ℕ => (x : ZMod 4)) hprod.symm
      _ = ∏ r ∈ B.primeFactors, (r : ZMod 4) ^ B.factorization r := by
        simp only [Nat.cast_prod, Nat.cast_pow]
      _ = ∏ _r ∈ B.primeFactors, (1 : ZMod 4) := Finset.prod_congr rfl hcast
      _ = 1 := by simp
  have hmod := (ZMod.natCast_eq_natCast_iff' B 1 4).mp
    (by simpa only [Nat.cast_one] using hBone)
  omega

private lemma spss_odd_pow_mod_eight {q n : ℕ} (hq : q % 8 = 5) (hn : Odd n) :
    q ^ n % 8 = 5 := by
  obtain ⟨j, hj⟩ := hn
  have hsq : q ^ 2 % 8 = 1 := by
    calc
      _ = 5 ^ 2 % 8 := by rw [Nat.pow_mod, hq]
      _ = 1 := by decide
  have hjpow : (q ^ 2) ^ j % 8 = 1 := by
    rw [Nat.pow_mod, hsq, one_pow]
    decide
  calc
    q ^ n % 8 = (1 * 5) % 8 := by
      rw [hj, pow_succ, pow_mul, Nat.mul_mod, hjpow, hq]
    _ = 5 := by decide

/-- If `q % 8 = 5` and `σ(q ^ a) / 2 = b ^ 2 * u`, some prime `r` with `r % 4 = 3` divides both
`q ^ ((a + 1) / 2) + 1` and `u`, and its row is not divisible by `q`.
No published source was checked; novelty not verified. -/
theorem exists_prime_three_mod_four_dvd_of_special_mod_eight {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (h8 : q % 8 = 5) :
    ∃ r, r.Prime ∧ r % 4 = 3 ∧ r ∣ q ^ ((a + 1) / 2) + 1 ∧ r ∣ u ∧
      ¬ q ∣ σ 1 (r ^ N.factorization r) := by
  let n := (a + 1) / 2
  let A := σ 1 (q ^ (n - 1))
  let B := (q ^ n + 1) / 2
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ ha
  have ha4 : a % 4 = 1 := hqa ▸ (mod_four_special h hq hodd).2
  have hn : Odd n := spss_odd_half ha4
  have h2n : a + 1 = 2 * n := by
    have := Nat.odd_iff.mp ha
    dsimp [n]
    omega
  obtain ⟨hA, hσ⟩ := spss_sigma_split hq h2n
  have h8n := spss_odd_pow_mod_eight h8 hn
  have hB2 : q ^ n + 1 = 2 * B := by
    dsimp [B]
    omega
  have hB4 : B % 4 = 3 := by omega
  have hσ2 : σ 1 (q ^ a) = 2 * (A * B) := by
    calc
      _ = A * (q ^ n + 1) := hσ
      _ = A * (2 * B) := congrArg (fun x : ℕ => A * x) hB2
      _ = _ := by ring
  have hAB : A * B = b ^ 2 * u := by omega
  obtain ⟨r, hrB, hr4, hrodd⟩ := spss_exists_odd_factor hB4
  have hr := Nat.prime_of_mem_primeFactors hrB
  have hrq : r ∣ q ^ n + 1 := by
    rw [hB2]
    exact (Nat.dvd_of_mem_primeFactors hrB).mul_left 2
  have hrA : ¬ r ∣ A := by
    intro hd
    have hd' : r ∣ q ^ n - 1 := by
      have he : q ^ n - 1 = (q - 1) * A := by
        change (q - 1) * A + 1 = q ^ n at hA
        omega
      rw [he]
      exact hd.mul_left _
    have htwo := Nat.dvd_sub hrq hd'
    have hp := pow_pos hq.pos n
    rw [show q ^ n + 1 - (q ^ n - 1) = 2 by omega] at htwo
    have he := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp htwo
    omega
  have hA0 : A ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'
  have hB0 : B ≠ 0 := by omega
  have hbu : b ^ 2 * u ≠ 0 := hAB ▸ mul_ne_zero hA0 hB0
  obtain ⟨hb0, hu0⟩ := mul_ne_zero_iff.mp hbu
  have hv := congrArg (fun x : ℕ => x.factorization r) hAB
  rw [Nat.factorization_mul hA0 hB0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hrA, zero_add,
    Nat.factorization_mul hb0 hu0, Finsupp.add_apply, Nat.factorization_pow] at hv
  change B.factorization r = 2 * b.factorization r + u.factorization r at hv
  have hru : r ∣ u := by
    apply Nat.dvd_of_factorization_pos
    have := Nat.odd_iff.mp hrodd
    omega
  exact ⟨r, hr, hr4, hrq, hru,
    not_dvd_sigma_of_dvd_special_pow_succ h hq hodd hr hr4 hn hrq⟩

end OddPerfect

#print axioms OddPerfect.mod_four_eq_one_of_dvd_pow_succ_of_dvd_sigma_even
#print axioms OddPerfect.not_dvd_sigma_of_dvd_special_pow_succ
#print axioms OddPerfect.sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ
#print axioms OddPerfect.prod_sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ
#print axioms OddPerfect.exists_prime_three_mod_four_dvd_of_special_mod_eight
