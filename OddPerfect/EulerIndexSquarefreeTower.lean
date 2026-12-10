import OddPerfect.EulerIndexCofactors
import OddPerfect.Zsigmondy
import OddPerfect.Phi3

/-!
# Squarefree Euler index, special prime 2 mod 3: common primes outside (a + 1)/2

Setting: N = q^a m^2 odd perfect, J = σ(m^2)/q^a the Euler index, σ(q^a)/2 = b^2 u with u
squarefree, n = (a + 1)/2. Assume J squarefree and q ≡ 2 mod 3.

Fix a prime p of n. Every divisor D of a + 1 = 2n with p ∣ D has a prime r_D ∣ σ(q^a) with
ord(q mod r_D) = D, so r_D ≡ 1 mod p. If r_D does not divide b, it is a prime of u with row
r_D^2 + r_D + 1 ≡ 3 mod p, which has a prime factor y_D of u that is not 1 mod p. This gives as
many distinct primes of b u as there are such divisors D. At most one of them lies outside b,
at most ω(n) − 1 of them divide n, and the ones in b outside u and outside n have a row that is
not a power of q. A count of the parts of the rows prime to q bounds the last kind. Result:

  #{D ∣ a + 1 : p ∣ D} + 1 ≤ #{r prime : r ∣ b, r ∣ u, r ∤ n} + ω(n) + t,

where t counts the common primes of b and u whose row is a power of q (t ≤ ω(n)).
Consequences: at least 5 common primes of b and u do not divide n, and b and u have at least
6 common primes. By `EulerIndexCofactors` each common prime r outside n has
r^3 ∣ q^(r-1) - 1.

The last theorem needs no hypothesis on J: an odd prime p of σ(q^a) whose row is a power of
q has v_p(n) = 2 v_p(b) + v_p(u) if q ≡ 1 mod p, and one less otherwise.

These are necessary conditions. A squarefree Euler index is not excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eist_sigma_ne_zero {p : ℕ} (hp : p.Prime) (a : ℕ) : σ 1 (p ^ a) ≠ 0 :=
  (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'

private lemma eist_half_identity {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    σ 1 (q ^ a) = 2 * (b ^ 2 * u) ∧ (b ^ 2 * u) * eulerIndex q a m = m ^ 2 := by
  have hprod := sigma_special_mul_eulerIndex h hq hN hqm
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [hprod, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have he : σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by omega
  rw [hT] at he
  refine ⟨he, ?_⟩
  rw [he, mul_assoc] at hprod
  exact Nat.eq_of_mul_eq_mul_left two_pos hprod

private lemma eist_half_succ {a : ℕ} (ha : Odd a) : a + 1 = 2 * ((a + 1) / 2) := by
  have := Nat.odd_iff.mp ha
  omega

private lemma eist_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 :=
  fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

private lemma eist_not_dvd_pred {p : ℕ} (hp : p.Prime) : ¬ p ∣ p - 1 := by
  intro hd
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hlt : p - 1 < p := Nat.sub_lt hp.pos Nat.zero_lt_one
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hd)

private lemma eist_padic_eq_factorization {p x : ℕ} (hp : p.Prime) :
    padicValNat p x = x.factorization p := by
  rw [Nat.factorization_def _ hp, Nat.padicValNat_def]

private lemma eist_padic_zero {p x : ℕ} (hd : ¬ p ∣ x) : padicValNat p x = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hd

private lemma eist_val_dvd_iff {p k x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    p ^ k ∣ x ↔ k ≤ padicValNat p x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_dvd_iff_le hx

private lemma eist_padic_mul {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValNat p (x * y) = padicValNat p x + padicValNat p y := by
  simp only [eist_padic_eq_factorization hp, Nat.factorization_mul hx hy, Finsupp.add_apply]

private lemma eist_padic_div {p x d : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hd : d ∣ x)
    (hpd : ¬ p ∣ d) : padicValNat p (x / d) = padicValNat p x := by
  have he := Nat.mul_div_cancel' hd
  have hd0 : d ≠ 0 := fun hz => hpd (hz.symm ▸ dvd_zero p)
  have hquot0 : x / d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hx he.symm
  calc
    padicValNat p (x / d) = padicValNat p (d * (x / d)) := by
      rw [eist_padic_mul hp hd0 hquot0, eist_padic_zero hpd, zero_add]
    _ = padicValNat p x := congrArg (padicValNat p) he

private lemma eist_pow_sub_one_dvd {x d n : ℕ} (hd : d ∣ n) : x ^ d - 1 ∣ x ^ n - 1 := by
  obtain ⟨k, hk⟩ := hd
  rw [hk, pow_mul]
  exact Nat.sub_one_dvd_pow_sub_one _ _

private lemma eist_dvd_sub_one_iff {p x : ℕ} (hx : 1 ≤ x) :
    p ∣ x - 1 ↔ (x : ZMod p) = 1 := by
  rw [← Nat.modEq_iff_dvd' hx, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]

private lemma eist_factorization_pos {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : n ≠ 0) :
    0 < n.factorization p := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
  exact Nat.pos_of_ne_zero hm

private lemma eist_sigma_succ_mul {p : ℕ} (hp : p.Prime) (j : ℕ) :
    σ 1 (p ^ (j + 1)) = 1 + p * σ 1 (p ^ j) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
    Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

private lemma eist_pow_pred_eq {p e q w : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hrow : σ 1 (p ^ e) = q ^ w) : q ^ w - 1 = p * σ 1 (p ^ (e - 1)) := by
  cases e with
  | zero => exact (he rfl).elim
  | succ j =>
    have hs := eist_sigma_succ_mul hp j
    rw [← hrow]
    change σ 1 (p ^ (j + 1)) - 1 = p * σ 1 (p ^ j)
    omega

private lemma eist_pow_pred_pos {p e q w : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hrow : σ 1 (p ^ e) = q ^ w) : 0 < q ^ w - 1 := by
  rw [eist_pow_pred_eq hp he hrow]
  exact Nat.mul_pos hp.pos (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))

private lemma eist_exists_other_prime_of_phi3 {p : ℕ} (hp : p.Prime) :
    ∃ s, s.Prime ∧ s % 3 = 1 ∧ s ∣ phi3 p := by
  have hgt : 3 < phi3 p := by
    have := hp.two_le
    have := pow_pos hp.pos 2
    unfold phi3
    omega
  have hother : ∃ s, s.Prime ∧ s ≠ 3 ∧ s ∣ phi3 p := by
    by_cases h3 : 3 ∣ phi3 p
    · obtain ⟨k, hk⟩ := h3
      obtain ⟨s, hs, hsk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
      refine ⟨s, hs, ?_, ?_⟩
      · rintro rfl
        apply not_nine_dvd_phi3 p
        rw [hk]
        exact (show 3 * 3 ∣ 3 * k from mul_dvd_mul (dvd_refl 3) hsk)
      · rw [hk]
        exact hsk.mul_left 3
    · obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (show phi3 p ≠ 1 by omega)
      exact ⟨s, hs, fun he => h3 (he ▸ hsd), hsd⟩
  obtain ⟨s, hs, hs3, hd⟩ := hother
  exact ⟨s, hs, prime_dvd_phi3_mod_three hs hs3 hd, hd⟩

private lemma eist_phi3_dvd_geom (p k : ℕ) :
    phi3 p ∣ ∑ i ∈ Finset.range (3 * k), p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep : p ^ (3 * k) + p ^ (3 * k + 1) + p ^ (3 * k + 1 + 1) =
        p ^ (3 * k) * phi3 p := by
      unfold phi3
      rw [pow_succ p (3 * k + 1), pow_succ p (3 * k)]
      ring
    rw [show (∑ i ∈ Finset.range (3 * k), p ^ i) + p ^ (3 * k) + p ^ (3 * k + 1) +
        p ^ (3 * k + 1 + 1) = (∑ i ∈ Finset.range (3 * k), p ^ i) +
          (p ^ (3 * k) + p ^ (3 * k + 1) + p ^ (3 * k + 1 + 1)) by ac_rfl, hstep]
    exact dvd_add ih (dvd_mul_left _ _)

/-- If 3 divides the divisor sum of an even power of a prime `p`, that divisor sum has a prime
factor that is 1 modulo 3.
No published source was checked; novelty not verified. -/
theorem exists_prime_one_mod_three_dvd_sigma_of_three_dvd {p e : ℕ} (hp : p.Prime)
    (he : Even e) (h3 : 3 ∣ σ 1 (p ^ e)) :
    ∃ y, y.Prime ∧ y % 3 = 1 ∧ y ∣ σ 1 (p ^ e) := by
  have hlen : 3 ∣ e + 1 := by
    rcases (prime_dvd_sigma_prime_pow hp Nat.prime_three h3).2 with ⟨_, hd⟩ | ⟨h1, hd, ho⟩
    · exact hd
    · have ho2 : orderOf (p : ZMod 3) ∣ 2 := ho
      have heq := ((Nat.dvd_prime Nat.prime_two).mp ho2).resolve_left (by omega)
      rw [heq] at hd
      obtain ⟨k, hk⟩ := hd
      obtain ⟨j, hj⟩ := he
      omega
  have hphi : phi3 p ∣ σ 1 (p ^ e) := by
    obtain ⟨k, hk⟩ := hlen
    rw [sigma_one_apply_prime_pow hp, hk]
    exact eist_phi3_dvd_geom p k
  obtain ⟨y, hy, hy3, hyd⟩ := eist_exists_other_prime_of_phi3 hp
  exact ⟨y, hy, hy3, hyd.trans hphi⟩

private lemma eist_card_divisors_from_products {n p : ℕ} (hn : Odd n) (hp : p.Prime) :
    2 * padicValNat p n * n.primeFactors.card ≤
      ((2 * n).divisors.filter (fun D => p ∣ D)).card := by
  classical
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
  let v := padicValNat p n
  let S := n.primeFactors
  let s (r : ℕ) := if r = p then 1 else r
  have hs0 (r : ℕ) (hr : r ∈ S) : s r ≠ 0 := by
    have hr0 := (Nat.prime_of_mem_primeFactors hr).ne_zero
    by_cases he : r = p
    · simp [s, he]
    · simpa [s, he] using hr0
  have hps (r : ℕ) (hr : r ∈ S) : ¬ p ∣ s r := by
    by_cases he : r = p
    · simpa [s, he] using hp.ne_one
    · intro hd
      have hd' : p ∣ r := by simpa [s, he] using hd
      exact he ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hr)).mp hd').symm
  have hsd (r : ℕ) (hr : r ∈ S) : s r ∣ ordCompl[p] n := by
    by_cases he : r = p
    · simp [s, he]
    · rw [show s r = r by simp [s, he]]
      apply Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_of_mem_primeFactors hr)
      intro hd
      exact he ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hr)).mp hd).symm
  have hsv {r t : ℕ} (hr : r ∈ S) (ht : t ∈ S) (heq : s r = s t) : r = t := by
    have hr1 := (Nat.prime_of_mem_primeFactors hr).ne_one
    have ht1 := (Nat.prime_of_mem_primeFactors ht).ne_one
    by_cases h1 : r = p <;> by_cases h2 : t = p
    · exact h1.trans h2.symm
    · have ht' : 1 = t := by simpa [s, h1, h2] using heq
      exact (ht1 ht'.symm).elim
    · have hr' : r = 1 := by simpa [s, h1, h2] using heq
      exact (hr1 hr').elim
    · simpa [s, h1, h2] using heq
  have hdecomp : p ^ v * ordCompl[p] n = n := by
    rw [show v = n.factorization p from eist_padic_eq_factorization hp]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  let g (i r : ℕ) := p ^ (i + 1) * s r
  have hgd {i r : ℕ} (hi : i < v) (hr : r ∈ S) : g i r ∣ n := by
    rw [← hdecomp]
    exact mul_dvd_mul (pow_dvd_pow _ (Nat.succ_le_of_lt hi)) (hsd r hr)
  have hgf (i r : ℕ) (hr : r ∈ S) : (g i r).factorization p = i + 1 := by
    dsimp [g]
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (hs0 r hr), Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (hps r hr), add_zero]
  let A := Finset.product (Finset.product (Finset.range 2) (Finset.range v)) S
  let f (x : (ℕ × ℕ) × ℕ) := (x.1.1 + 1) * g x.1.2 x.2
  have hcard : A.card = 2 * v * S.card := by
    change ((Finset.range 2 ×ˢ Finset.range v) ×ˢ S).card = 2 * v * S.card
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
  change 2 * v * S.card ≤ _
  rw [← hcard]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · rintro ⟨⟨k, i⟩, r⟩ hx
    have hx' := Finset.mem_product.mp hx
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hx'.1).2
    have hk := Finset.mem_range.mp (Finset.mem_product.mp hx'.1).1
    have hk2 : k + 1 ∣ 2 := by
      interval_cases k <;> decide
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨mul_dvd_mul hk2 (hgd hi hx'.2), mul_ne_zero two_ne_zero hn0⟩, ?_⟩
    exact ((dvd_pow_self p (Nat.succ_ne_zero i)).trans (dvd_mul_right _ _)).mul_left _
  · rintro ⟨⟨k, i⟩, r⟩ hx ⟨⟨l, j⟩, t⟩ hy he
    obtain ⟨hki, hr⟩ := Finset.mem_product.mp hx
    obtain ⟨hlj, ht⟩ := Finset.mem_product.mp hy
    obtain ⟨hk, hi⟩ := Finset.mem_product.mp hki
    obtain ⟨hl, hj⟩ := Finset.mem_product.mp hlj
    have ho : g i r % 2 = 1 := Nat.odd_iff.mp (hn.of_dvd_nat (hgd (Finset.mem_range.mp hi) hr))
    have ho' : g j t % 2 = 1 := Nat.odd_iff.mp (hn.of_dvd_nat (hgd (Finset.mem_range.mp hj) ht))
    have hk' : k < 2 := Finset.mem_range.mp hk
    have hl' : l < 2 := Finset.mem_range.mp hl
    change (k + 1) * g i r = (l + 1) * g j t at he
    have hkl : k = l := by
      interval_cases k <;> interval_cases l <;> omega
    subst l
    have hg := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) he
    have hij : i = j := by
      have hv := congrArg (fun d : ℕ => d.factorization p) hg
      change (g i r).factorization p = (g j t).factorization p at hv
      rw [hgf i r hr, hgf j t ht] at hv
      omega
    subst j
    change p ^ (i + 1) * s r = p ^ (i + 1) * s t at hg
    have hrt : r = t := hsv hr ht (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hg)
    exact congrArg (fun z : ℕ => ((k, i), z)) hrt

/-- For odd `n` and a prime `p`, the number `2 * n` has at least `2 * v_p(n) * ω(n)` divisors
that are multiples of `p`.
No published source was checked; novelty not verified. -/
theorem two_mul_padicValNat_mul_card_le_card_divisors_filter {n p : ℕ} (hn : Odd n)
    (hp : p.Prime) :
    2 * padicValNat p n * n.primeFactors.card ≤
      ((2 * n).divisors.filter (fun D => p ∣ D)).card := by
  by_cases hpn : p ∣ n
  · exact eist_card_divisors_from_products hn hp
  · simp [eist_padic_zero hpn]

private lemma eist_half_data {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    a + 1 = 2 * ((a + 1) / 2) ∧ Odd ((a + 1) / 2) := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  refine ⟨eist_half_succ ha, Nat.odd_iff.mpr ?_⟩
  have h4 := (mod_four_special h hq (hqa ▸ ha)).2
  rw [hqa] at h4
  omega

private lemma eist_half_ne_zero {a : ℕ} (hh : a + 1 = 2 * ((a + 1) / 2)) :
    (a + 1) / 2 ≠ 0 := by omega

private lemma eist_pure_dvd_half {N q a m b u r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hr : r.Prime) (hrb : r ∣ b) (hb0 : b ≠ 0)
    (hc : ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1) : r ∣ (a + 1) / 2 := by
  obtain ⟨w, hw⟩ := (ordCompl_eq_one_iff_exists_eq_pow hq (eist_sigma_ne_zero hr _)).mp hc
  have hd := pow_dvd_half_succ_of_sigma_eq_special_pow h hq hN hqm hT hr hrb hw
  have hv := eist_factorization_pos hr hrb hb0
  exact (dvd_pow_self r (by omega : 2 * b.factorization r - 1 ≠ 0)).trans hd

private lemma eist_gcd_ne_zero {b u : ℕ} (hb : b ≠ 0) : Nat.gcd b u ≠ 0 := by
  intro hz
  exact hb (Nat.eq_zero_of_zero_dvd (hz ▸ Nat.gcd_dvd_left b u))

private lemma eist_mem_common {b u r : ℕ} (hb : b ≠ 0) :
    r ∈ (Nat.gcd b u).primeFactors ↔ r.Prime ∧ r ∣ b ∧ r ∣ u := by
  constructor
  · intro hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    exact ⟨Nat.prime_of_mem_primeFactors hr, hd.trans (Nat.gcd_dvd_left b u),
      hd.trans (Nat.gcd_dvd_right b u)⟩
  · rintro ⟨hr, hrb, hru⟩
    exact Nat.mem_primeFactors.mpr ⟨hr, Nat.dvd_gcd hrb hru, eist_gcd_ne_zero hb⟩

/-- A common prime of `b` and `u` whose row is a power of `q` divides `(a + 1) / 2`; so there
are at most `ω((a + 1) / 2)` of them.
No published source was checked; novelty not verified. -/
theorem card_pure_common_le_card_primeFactors_half_succ {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    ((Nat.gcd b u).primeFactors.filter
        (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card ≤
      ((a + 1) / 2).primeFactors.card := by
  have hn0 := eist_half_ne_zero (eist_half_data h hq hN hqm).1
  have hs := (eist_half_identity h hq hN hqm hT).1
  have hb0 : b ≠ 0 := by
    intro hb
    have hz : b ^ 2 = 0 := (congrArg (fun x : ℕ => x ^ 2) hb).trans (by decide)
    rw [hz, zero_mul, mul_zero] at hs
    exact eist_sigma_ne_zero hq a hs
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hg, hc⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrp, hrb, -⟩ := (eist_mem_common hb0).mp hg
  exact Nat.mem_primeFactors.mpr ⟨hrp, eist_pure_dvd_half h hq hN hqm hT hrp hrb hb0 hc, hn0⟩

private lemma eist_dvd_ordCompl_of_prime {q r x : ℕ} (hr : r.Prime) (hrq : r ≠ q)
    (hq : q.Prime) (hd : r ∣ x) : r ∣ ordCompl[q] x := by
  have hs := Nat.ordProj_mul_ordCompl_eq_self x q
  rw [← hs] at hd
  exact (hr.dvd_mul.mp hd).resolve_left fun hd' =>
    hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd'))

private lemma eist_ordCompl_eq_self {q x : ℕ} (hqx : ¬ q ∣ x) :
    ordCompl[q] x = x := by
  rw [Nat.factorization_eq_zero_of_not_dvd hqx, pow_zero, Nat.div_one]

private lemma eist_owner_unique {r x y : ℕ} (hr : r.Prime) (hc : Nat.Coprime x y)
    (hx : r ∣ x) (hy : r ∣ y) : False := by
  apply hr.ne_one
  have he : Nat.gcd x y = 1 := hc
  exact Nat.dvd_one.mp (he ▸ Nat.dvd_gcd hx hy)

private lemma eist_even_row {N q a m r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hrm : r ∣ m) : Even (N.factorization r) := by
  have hrq : r ≠ q := fun he => hqm (he ▸ hrm)
  have he := (EqSupport.euler_frame h hq hN hqm).2.2.2 r hrq
  rw [Nat.factorization_pow] at he
  refine ⟨m.factorization r, ?_⟩
  change N.factorization r = 2 * m.factorization r at he
  omega

private lemma eist_card_erase_add {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    (s.erase x).card + 1 = s.card := by
  have hn : x ∉ s.erase x := by simp
  rw [← Finset.card_insert_of_notMem hn, Finset.insert_erase hx]

/-- Squarefree Euler index, `q % 3 = 2`: the primes of `b` outside `u` whose row is not a power
of `q`, plus one if `3 ∣ u`, are at most as many as the common primes of `b` and `u` whose row
is a power of `q`.
No published source was checked; novelty not verified. -/
theorem card_impure_add_le_card_pure_common_of_squarefree_eulerIndex_two_mod_three
    {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2) :
    (b.primeFactors.filter
        (fun r => ¬ r ∣ u ∧ ordCompl[q] (σ 1 (r ^ N.factorization r)) ≠ 1)).card +
        (if 3 ∣ u then 1 else 0) ≤
      ((Nat.gcd b u).primeFactors.filter
        (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card := by
  classical
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hJu := eulerIndex_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  /- Pick one nonthree prime from each nontrivial row cofactor. -/
  let c (r : ℕ) := ordCompl[q] (σ 1 (r ^ N.factorization r))
  let M := m.primeFactors.filter (fun r => c r ≠ 1)
  let U := u.primeFactors.filter (fun r => c r ≠ 1)
  let B := b.primeFactors.filter (fun r => ¬ r ∣ u ∧ c r ≠ 1)
  let G := (Nat.gcd b u).primeFactors.filter (fun r => c r = 1)
  change B.card + (if 3 ∣ u then 1 else 0) ≤ G.card
  have hM : M = U ∪ B := by
    ext r
    have hmpf : m.primeFactors = u.primeFactors ∪ b.primeFactors := by
      rw [hmul, Nat.primeFactors_mul hu0 hb0]
    simp only [M, U, B, hmpf, Finset.mem_filter, Finset.mem_union]
    by_cases hru : r ∣ u
    · constructor
      · rintro ⟨hr | hr, hc⟩
        · exact Or.inl ⟨hr, hc⟩
        · exact Or.inl ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, hru,
            hu0⟩, hc⟩
      · rintro (⟨hr, hc⟩ | ⟨_, hnot, _⟩)
        · exact ⟨Or.inl hr, hc⟩
        · exact (hnot hru).elim
    · constructor
      · rintro ⟨hr | hr, hc⟩
        · exact (hru (Nat.dvd_of_mem_primeFactors hr)).elim
        · exact Or.inr ⟨hr, hru, hc⟩
      · rintro (⟨hr, _⟩ | ⟨hr, _, hc⟩)
        · exact (hru (Nat.dvd_of_mem_primeFactors hr)).elim
        · exact ⟨Or.inr hr, hc⟩
  have hUB : Disjoint U B := by
    refine Finset.disjoint_left.mpr ?_
    intro r hrU hrB
    exact (Finset.mem_filter.mp hrB).2.1
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hrU).1)
  have hcardM : M.card = U.card + B.card := by
    rw [hM, Finset.card_union_of_disjoint hUB]
  have hG : u.primeFactors.filter (fun r => c r = 1) = G := by
    ext r
    simp only [G, Finset.mem_filter]
    constructor
    · rintro ⟨hr, hc⟩
      obtain ⟨hrp, hru, -⟩ := Nat.mem_primeFactors.mp hr
      have hrb : r ∣ b := by
        by_contra hn
        have hrow := (sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex
          h hq hN hqm hT hu hJ hrp hru hn).2
        change ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1 at hc
        rw [hrow, eist_ordCompl_eq_self
          (not_dvd_sq_add_add_one_of_mod_three_eq_two hq hq3)] at hc
        have := hrp.pos
        omega
      exact ⟨(eist_mem_common hb0).mpr ⟨hrp, hrb, hru⟩, hc⟩
    · rintro ⟨hr, hc⟩
      obtain ⟨hrp, -, hru⟩ := (eist_mem_common hb0).mp hr
      exact ⟨Nat.mem_primeFactors.mpr ⟨hrp, hru, hu0⟩, hc⟩
  have hcardU : G.card + U.card = u.primeFactors.card := by
    rw [← hG]
    exact Finset.card_filter_add_card_filter_not (fun r => c r = 1)
  have hcU (r : ℕ) (hr : r ∈ m.primeFactors) : c r ∣ u := by
    rw [← hJu]
    exact ordCompl_sigma_dvd_eulerIndex h hq hN hqm
      (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  have hex (r : ℕ) : ∃ y, r ∈ M → y.Prime ∧ y ≠ 3 ∧ y ∣ c r := by
    by_cases hr : r ∈ M
    · obtain ⟨hrm, hc⟩ := Finset.mem_filter.mp hr
      by_cases h3 : 3 ∣ c r
      · have hrs : 3 ∣ σ 1 (r ^ N.factorization r) := by
          rw [← Nat.ordProj_mul_ordCompl_eq_self (σ 1 (r ^ N.factorization r)) q]
          exact h3.mul_left _
        obtain ⟨y, hy, hy3, hyd⟩ := exists_prime_one_mod_three_dvd_sigma_of_three_dvd
          (Nat.prime_of_mem_primeFactors hrm)
          (eist_even_row h hq hN hqm (Nat.dvd_of_mem_primeFactors hrm)) hrs
        have hyq : y ≠ q := by omega
        exact ⟨y, fun _ => ⟨hy, by omega, eist_dvd_ordCompl_of_prime hy hyq hq hyd⟩⟩
      · obtain ⟨y, hy, hyd⟩ := Nat.exists_prime_and_dvd hc
        exact ⟨y, fun _ => ⟨hy, fun he => h3 (he ▸ hyd), hyd⟩⟩
    · exact ⟨0, fun h' => (hr h').elim⟩
  choose f hf using hex
  have hc_card : M.card ≤ (u.primeFactors.erase 3).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro r hr
      obtain ⟨hy, hy3, hyd⟩ := hf r hr
      exact Finset.mem_erase.mpr ⟨hy3, Nat.mem_primeFactors.mpr
        ⟨hy, hyd.trans (hcU r (Finset.mem_filter.mp hr).1), hu0⟩⟩
    · intro r hr s hs heq
      by_contra hne
      have hrm := (Finset.mem_filter.mp hr).1
      have hsm := (Finset.mem_filter.mp hs).1
      apply eist_owner_unique (hf r hr).1
        (coprime_ordCompl_sigma_of_squarefree_eulerIndex h hq hN hqm hJ
          (Nat.prime_of_mem_primeFactors hrm) (Nat.dvd_of_mem_primeFactors hrm)
          (Nat.prime_of_mem_primeFactors hsm) (Nat.dvd_of_mem_primeFactors hsm) hne)
        (hf r hr).2.2
      exact heq.symm ▸ (hf s hs).2.2
  split_ifs with hd
  · have herase := eist_card_erase_add (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hu0⟩)
    omega
  · have hsub : u.primeFactors.erase 3 ⊆ u.primeFactors :=
      fun _ hr => (Finset.mem_erase.mp hr).2
    have herase := Finset.card_le_card hsub
    omega

private lemma eist_cast_eq_one {p x : ℕ} (hp : p.Prime) :
    (x : ZMod p) = 1 ↔ x % p = 1 := by
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hp.one_lt] using
    (ZMod.natCast_eq_natCast_iff' x 1 p)

private lemma eist_phi3_cast {p r : ℕ} (hp : p.Prime) (hr : r % p = 1) :
    (phi3 r : ZMod p) = 3 := by
  unfold phi3
  push_cast
  rw [(eist_cast_eq_one hp).mpr hr]
  ring

private lemma eist_prime_dvd_phi3_not_one {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : r % p = 1) :
    ∃ y, y.Prime ∧ y % p ≠ 1 ∧ y ∣ phi3 r := by
  classical
  let x := phi3 r
  have hx0 : x ≠ 0 := by simp [x, phi3]
  by_contra hn
  have hall (y : ℕ) (hy : y ∈ x.primeFactors) : (y : ZMod p) = 1 := by
    apply (eist_cast_eq_one hp).mpr
    by_contra hm
    exact hn ⟨y, Nat.prime_of_mem_primeFactors hy, hm, Nat.dvd_of_mem_primeFactors hy⟩
  have hprod : (∏ y ∈ x.primeFactors, y ^ x.factorization y) = x := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hx0
  have hx : (x : ZMod p) = 1 := by
    rw [← hprod]
    push_cast
    apply Finset.prod_eq_one
    intro y hy
    rw [hall y hy, one_pow]
  have he : (3 : ZMod p) = 1 := (eist_phi3_cast hp hr).symm.trans hx
  have hm := (eist_cast_eq_one (x := 3) hp).mp he
  rcases eq_or_lt_of_le hp3 with h | h
  · subst p
    omega
  · rw [Nat.mod_eq_of_lt h] at hm
    omega

private lemma eist_eq_three_of_phi3_dvd {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : r % p = 1) (hd : p ∣ phi3 r) : p = 3 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [eist_phi3_cast hp hr] at h
  exact le_antisymm (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h)) hp3

private lemma eist_card_exception {S : Finset ℕ} {b u p : ℕ} {f r : ℕ → ℕ}
    (hf : ∀ D ∈ S, (¬ f D ∣ b ∨ f D = p) → f D % p ≠ 1)
    (hr : ∀ D ∈ S, r D % p = 1)
    (ho : ∀ D ∈ S, (¬ f D ∣ b ∨ f D = p) → 3 ∣ u)
    (huniq : ∀ D ∈ S, (¬ f D ∣ b ∨ f D = p) →
      ∀ E ∈ S, (¬ f E ∣ b ∨ f E = p) →
        (if f D = 3 then r D else f D) = (if f E = 3 then r E else f E)) :
    ((S.image f).filter (fun z => ¬ z ∣ b ∨ z = p)).card ≤
      (if 3 ∣ u then 1 else 0) := by
  classical
  let L := (S.image f).filter (fun z => ¬ z ∣ b ∨ z = p)
  change L.card ≤ (if 3 ∣ u then 1 else 0)
  by_cases hL : L.Nonempty
  · obtain ⟨z, hz⟩ := hL
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨D, hD, hDz⟩ := Finset.mem_image.mp hzI
    rw [← hDz] at hzS
    have hu3 := ho D hD hzS
    have hsub : L ⊆ {z} := by
      intro t ht
      obtain ⟨htI, htS⟩ := Finset.mem_filter.mp ht
      obtain ⟨E, hE, hEt⟩ := Finset.mem_image.mp htI
      rw [← hEt] at htS
      apply Finset.mem_singleton.mpr
      rw [← hDz, ← hEt]
      have he := huniq D hD hzS E hE htS
      by_cases hD3 : f D = 3 <;> by_cases hE3 : f E = 3
      · exact hE3.trans hD3.symm
      · have he' : r D = f E := by simpa [hD3, hE3] using he
        exact ((hf E hE htS) (he' ▸ hr D hD)).elim
      · have he' : f D = r E := by simpa [hD3, hE3] using he
        exact ((hf D hD hzS) (he'.symm ▸ hr E hE)).elim
      · simpa [hD3, hE3] using he.symm
    have := Finset.card_le_card hsub
    simpa [hu3] using this
  · have he : L = ∅ := by
      ext z
      constructor
      · intro hz
        exact (hL ⟨z, hz⟩).elim
      · simp
    rw [he, Finset.card_empty]
    exact Nat.zero_le _

private lemma eist_allocate_image {S : Finset ℕ} {b u n p : ℕ} {f c : ℕ → ℕ}
    (hb0 : b ≠ 0) (hn0 : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n)
    (hinj : Set.InjOn f (↑S : Set ℕ)) (hf : ∀ D ∈ S, (f D).Prime)
    (himp : ∀ z, z.Prime → z ∣ b → ¬ z ∣ n → c z ≠ 1)
    (hexc : ((S.image f).filter (fun z => ¬ z ∣ b ∨ z = p)).card ≤
      (if 3 ∣ u then 1 else 0))
    (hc : (b.primeFactors.filter (fun z => ¬ z ∣ u ∧ c z ≠ 1)).card +
      (if 3 ∣ u then 1 else 0) ≤
        ((Nat.gcd b u).primeFactors.filter (fun z => c z = 1)).card) :
    S.card + 1 ≤ ((Nat.gcd b u).primeFactors.filter (fun z => ¬ z ∣ n)).card +
      n.primeFactors.card + ((Nat.gcd b u).primeFactors.filter (fun z => c z = 1)).card := by
  classical
  let L := (S.image f).filter (fun z => ¬ z ∣ b ∨ z = p)
  let A := n.primeFactors.erase p
  let B := b.primeFactors.filter (fun z => ¬ z ∣ u ∧ c z ≠ 1)
  let G := (Nat.gcd b u).primeFactors.filter (fun z => ¬ z ∣ n)
  have hcover : S.image f ⊆ L ∪ (A ∪ (B ∪ G)) := by
    intro z hz
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
    have hzP := hf D hD
    by_cases hS : ¬ f D ∣ b ∨ f D = p
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hz, hS⟩))
    have hzb : f D ∣ b := by tauto
    have hzp : f D ≠ p := fun he => hS (Or.inr he)
    refine Finset.mem_union.mpr (Or.inr ?_)
    by_cases hzn : f D ∣ n
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr
        ⟨hzp, Nat.mem_primeFactors.mpr ⟨hzP, hzn, hn0⟩⟩))
    refine Finset.mem_union.mpr (Or.inr ?_)
    by_cases hzu : f D ∣ u
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨(eist_mem_common hb0).mpr ⟨hzP, hzb, hzu⟩, hzn⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hzP, hzb, hb0⟩, hzu, himp _ hzP hzb hzn⟩))
  have hle : S.card ≤ (L ∪ (A ∪ (B ∪ G))).card :=
    Finset.card_le_card_of_injOn f
      (fun D hD => hcover (Finset.mem_image.mpr ⟨D, hD, rfl⟩)) hinj
  have h₁ := Finset.card_union_le L (A ∪ (B ∪ G))
  have h₂ := Finset.card_union_le A (B ∪ G)
  have h₃ := Finset.card_union_le B G
  have h₄ : A.card + 1 = n.primeFactors.card :=
    eist_card_erase_add (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
  change L.card ≤ (if 3 ∣ u then 1 else 0) at hexc
  change B.card + (if 3 ∣ u then 1 else 0) ≤ _ at hc
  change S.card + 1 ≤ G.card + _ + _
  omega

/-- Squarefree Euler index, `q % 3 = 2`, and a prime `p` of `(a + 1) / 2`: the divisors of
`a + 1` that are multiples of `p` are counted by the common primes of `b` and `u` outside
`(a + 1) / 2`, the primes of `(a + 1) / 2` and the common primes whose row is a power of `q`.
No published source was checked; novelty not verified. -/
theorem card_divisors_filter_succ_le_of_squarefree_eulerIndex_two_mod_three
    {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2)
    (hp : p.Prime) (hpn : p ∣ (a + 1) / 2) :
    ((a + 1).divisors.filter (fun D => p ∣ D)).card + 1 ≤
      ((Nat.gcd b u).primeFactors.filter (fun r => ¬ r ∣ (a + 1) / 2)).card +
        ((a + 1) / 2).primeFactors.card +
        ((Nat.gcd b u).primeFactors.filter
        (fun r => ordCompl[q] (σ 1 (r ^ N.factorization r)) = 1)).card := by
  classical
  let n := (a + 1) / 2
  let S := (a + 1).divisors.filter (fun D => p ∣ D)
  let c (z : ℕ) := ordCompl[q] (σ 1 (z ^ N.factorization z))
  have hhalf := eist_half_data h hq hN hqm
  have hp2 : p ≠ 2 := fun he => hhalf.2.not_two_dvd_nat (he ▸ hpn)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq4 : q % 4 = 1 := by
    obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
    exact (mod_four_special h hq (hqa ▸ ha)).1
  have hqge : 3 ≤ q := by have := hq.two_le; omega
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨-, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hJu := eulerIndex_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hσ := (eist_half_identity h hq hN hqm hT).1
  have hmem {z : ℕ} (hz : z ∣ b ∨ z ∣ u) : z ∣ m := by
    rw [hmul]
    exact hz.elim (fun hd => hd.mul_left u) (fun hd => hd.mul_right b)
  have houtside {z : ℕ} (hz : z.Prime) (hzu : z ∣ u) (hzb : ¬ z ∣ b) :
      c z = phi3 z := by
    change ordCompl[q] (σ 1 (z ^ N.factorization z)) = z ^ 2 + z + 1
    rw [(sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex
      h hq hN hqm hT hu hJ hz hzu hzb).2, eist_ordCompl_eq_self
        (not_dvd_sq_add_add_one_of_mod_three_eq_two hq hq3)]
  have hcU {z : ℕ} (hz : z.Prime) (hzm : z ∣ m) : c z ∣ u := by
    rw [← hJu]
    exact ordCompl_sigma_dvd_eulerIndex h hq hN hqm hz hzm
  have howner {y z t : ℕ} (hy : y.Prime) (hz : z.Prime) (hzm : z ∣ m)
      (ht : t.Prime) (htm : t ∣ m) (hyz : y ∣ c z) (hyt : y ∣ c t) : z = t := by
    by_contra hne
    exact eist_owner_unique hy
      (coprime_ordCompl_sigma_of_squarefree_eulerIndex h hq hN hqm hJ hz hzm ht htm hne)
      hyz hyt
  have hex (D : ℕ) : ∃ r, D ∈ S →
      r.Prime ∧ orderOf (q : ZMod r) = D ∧ r % p = 1 ∧ (r ∣ b ∨ r ∣ u) := by
    by_cases hD : D ∈ S
    · obtain ⟨hDa, hpD⟩ := Finset.mem_filter.mp hD
      have hDa' := (Nat.mem_divisors.mp hDa).1
      have hD0 : 0 < D := Nat.pos_of_ne_zero fun he =>
        Nat.succ_ne_zero a (Nat.eq_zero_of_zero_dvd (he ▸ hDa'))
      have hD3 := hp3.trans (Nat.le_of_dvd hD0 hpD)
      obtain ⟨r, hr, hrs, hord, hrD⟩ :=
        exists_prime_dvd_sigma_orderOf_eq hq hqge hD3 hDa'
      have hrp : r % p = 1 := by
        have hmod := Nat.mod_mod_of_dvd r hpD
        rw [hrD] at hmod
        exact hmod.symm.trans (Nat.mod_eq_of_lt hp.one_lt)
      have hr2 : r ≠ 2 := by
        intro he
        rw [he, Nat.mod_eq_of_lt (by omega : 2 < p)] at hrp
        omega
      rw [hσ] at hrs
      have hrbu := (hr.dvd_mul.mp hrs).resolve_left (eist_not_dvd_two hr hr2)
      exact ⟨r, fun _ => ⟨hr, hord, hrp, (hr.dvd_mul.mp hrbu).imp hr.dvd_of_dvd_pow id⟩⟩
    · exact ⟨0, fun h' => (hD h').elim⟩
  choose r hr using hex
  have hyex (D : ℕ) : ∃ y, D ∈ S → ¬ r D ∣ b →
      y.Prime ∧ y % p ≠ 1 ∧ y ∣ phi3 (r D) := by
    by_cases hD : D ∈ S
    · obtain ⟨y, hy⟩ := eist_prime_dvd_phi3_not_one hp hp3 (hr D hD).2.2.1
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨0, fun h' => (hD h').elim⟩
  choose y hy using hyex
  /- The two kinds of values have different residues modulo p. -/
  let f (D : ℕ) := if r D ∣ b then r D else y D
  have hrc {D : ℕ} (hD : D ∈ S) (hnb : ¬ r D ∣ b) : y D ∣ c (r D) := by
    rw [houtside (hr D hD).1 ((hr D hD).2.2.2.resolve_left hnb) hnb]
    exact (hy D hD hnb).2.2
  have hypure {D : ℕ} (hD : D ∈ S) (hnb : ¬ r D ∣ b) : y D ∣ u :=
    (hrc hD hnb).trans (hcU (hr D hD).1 (hmem (hr D hD).2.2.2))
  have hf (D : ℕ) (hD : D ∈ S) : (f D).Prime := by
    by_cases hb : r D ∣ b
    · simpa [f, hb] using (hr D hD).1
    · simpa [f, hb] using (hy D hD hb).1
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro D hD E hE he
    change D ∈ S at hD
    change E ∈ S at hE
    have horder (he' : r D = r E) : D = E :=
      (hr D hD).2.1.symm.trans
        ((congrArg (fun t : ℕ => orderOf (q : ZMod t)) he').trans (hr E hE).2.1)
    by_cases hbD : r D ∣ b <;> by_cases hbE : r E ∣ b
    · exact horder (by simpa [f, hbD, hbE] using he)
    · have he' : r D = y E := by simpa [f, hbD, hbE] using he
      exact ((hy E hE hbE).2.1 (he' ▸ (hr D hD).2.2.1)).elim
    · have he' : y D = r E := by simpa [f, hbD, hbE] using he
      exact ((hy D hD hbD).2.1 (he'.symm ▸ (hr E hE).2.2.1)).elim
    · have he' : y D = y E := by simpa [f, hbD, hbE] using he
      exact horder (howner (hy D hD hbD).1 (hr D hD).1 (hmem (hr D hD).2.2.2)
        (hr E hE).1 (hmem (hr E hE).2.2.2) (hrc hD hbD) (he'.symm ▸ hrc hE hbE))
  have hspecial {D : ℕ} (hD : D ∈ S) (hS : ¬ f D ∣ b ∨ f D = p) : ¬ r D ∣ b := by
    intro hb
    have he : f D = r D := by simp [f, hb]
    rw [he] at hS
    have hval := (hr D hD).2.2.1
    have hrp := hS.resolve_left (fun hn => hn hb)
    rw [hrp, Nat.mod_self] at hval
    omega
  /- Each exceptional value identifies a row cofactor divisible by three. -/
  let o (D : ℕ) := if f D = 3 then r D else f D
  have hspecial_owner (D : ℕ) (hD : D ∈ S) (hS : ¬ f D ∣ b ∨ f D = p) :
      (o D).Prime ∧ o D ∣ m ∧ 3 ∣ c (o D) := by
    have hb := hspecial hD hS
    have he : f D = y D := by simp [f, hb]
    by_cases h3 : f D = 3
    · have h3c : 3 ∣ c (r D) := (he.symm.trans h3) ▸ hrc hD hb
      simpa [o, h3] using
        (show (r D).Prime ∧ r D ∣ m ∧ 3 ∣ c (r D) from
          ⟨(hr D hD).1, hmem (hr D hD).2.2.2, h3c⟩)
    · have hfb : ¬ f D ∣ b := by
        refine hS.resolve_right ?_
        intro hp'
        have hpd : p ∣ phi3 (r D) := (he.symm.trans hp') ▸ (hy D hD hb).2.2
        exact h3 (hp'.trans (eist_eq_three_of_phi3_dvd hp hp3 (hr D hD).2.2.1 hpd))
      have hfu : f D ∣ u := he.symm ▸ hypure hD hb
      have hd : f D ∣ phi3 (r D) := he.symm ▸ (hy D hD hb).2.2
      have hf3 := prime_dvd_phi3_mod_three (hf D hD) h3 hd
      have h3c : 3 ∣ c (f D) := by
        rw [houtside (hf D hD) hfu hfb]
        exact (three_dvd_phi3_iff _).mpr hf3
      simpa [o, h3] using
        (show (f D).Prime ∧ f D ∣ m ∧ 3 ∣ c (f D) from
          ⟨hf D hD, hmem (Or.inr hfu), h3c⟩)
  have hexc : ((S.image f).filter (fun z => ¬ z ∣ b ∨ z = p)).card ≤
      (if 3 ∣ u then 1 else 0) := by
    refine eist_card_exception (r := r) ?_ (fun D hD => (hr D hD).2.2.1) ?_ ?_
    · intro D hD hS
      have hb := hspecial hD hS
      simpa [f, hb] using (hy D hD hb).2.1
    · intro D hD hS
      obtain ⟨hoP, hom, h3o⟩ := hspecial_owner D hD hS
      exact h3o.trans (hcU hoP hom)
    · intro D hD hS E hE hT'
      obtain ⟨hoP, hom, h3o⟩ := hspecial_owner D hD hS
      obtain ⟨hoP', hom', h3o'⟩ := hspecial_owner E hE hT'
      exact howner Nat.prime_three hoP hom hoP' hom' h3o h3o'
  refine eist_allocate_image (c := c) hb0 (eist_half_ne_zero hhalf.1) hp hpn hinj hf
    ?_ hexc (card_impure_add_le_card_pure_common_of_squarefree_eulerIndex_two_mod_three
      h hq hN hqm hT hu hJ hq3)
  intro z hz hzb hzn hcz
  exact hzn (eist_pure_dvd_half h hq hN hqm hT hz hzb hb0 hcz)

/-- Squarefree Euler index, `q % 3 = 2`, and a prime `p` of `(a + 1) / 2`: at least
`2 * ω(n) * (v_p(n) - 1) + 1` common primes of `b` and `u` do not divide `n = (a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem two_mul_padicValNat_mul_card_succ_le_of_squarefree_eulerIndex_two_mod_three
    {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2)
    (hp : p.Prime) (hpn : p ∣ (a + 1) / 2) :
    2 * padicValNat p ((a + 1) / 2) * ((a + 1) / 2).primeFactors.card + 1 ≤
      ((Nat.gcd b u).primeFactors.filter (fun r => ¬ r ∣ (a + 1) / 2)).card +
        2 * ((a + 1) / 2).primeFactors.card := by
  obtain ⟨ha, hn⟩ := eist_half_data h hq hN hqm
  have hdiv := two_mul_padicValNat_mul_card_le_card_divisors_filter hn hp
  have htower := card_divisors_filter_succ_le_of_squarefree_eulerIndex_two_mod_three
    h hq hN hqm hT hu hJ hq3 hp hpn
  have hpure := card_pure_common_le_card_primeFactors_half_succ h hq hN hqm hT
  rw [← ha] at hdiv
  omega

private lemma eist_exponent_ge_four {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hp : p.Prime) (hpb : p ∣ b) (hpu : p ∣ u) :
    4 ≤ N.factorization p := by
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hpm : p ∣ m := hmul.symm ▸ hpu.mul_right b
  have hpq : p ≠ q := fun he => hqm (he ▸ hpm)
  have hfac := factorization_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hp hpq
  have hbv := eist_factorization_pos hp hpb hb0
  have huv := eist_factorization_pos hp hpu hu0
  omega

private lemma eist_tower_bound {v k C : ℕ} (hv : 1 ≤ v)
    (h : 2 * v * k + 1 ≤ C + 2 * k) : 2 * (v - 1) * k + 1 ≤ C := by
  have he : 2 * v * k = 2 * (v - 1) * k + 2 * k := by
    calc
      2 * v * k = 2 * (v - 1 + 1) * k := by rw [Nat.sub_add_cancel hv]
      _ = _ := by ring
  omega

/-- Squarefree Euler index, `q % 3 = 2`: a common prime `p` of `b` and `u` whose row is a
power of `q`, with exponent `e` in `N`, forces at least `2 * e - 5` common primes outside
`(a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem two_mul_factorization_le_card_common_of_squarefree_eulerIndex_two_mod_three
    {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2)
    (hp : p.Prime) (hpb : p ∣ b) (hpu : p ∣ u)
    (hrow : ordCompl[q] (σ 1 (p ^ N.factorization p)) = 1) :
    2 * N.factorization p ≤
      ((Nat.gcd b u).primeFactors.filter (fun r => ¬ r ∣ (a + 1) / 2)).card + 5 := by
  obtain ⟨w, hw⟩ := (ordCompl_eq_one_iff_exists_eq_pow hq (eist_sigma_ne_zero hp _)).mp hrow
  have he := eist_exponent_ge_four h hq hN hqm hT hu hJ hp hpb hpu
  have hval := padicValNat_half_succ_of_pure_common_of_squarefree_eulerIndex
    h hq hN hqm hT hu hJ hp hpb hpu hw
  let n := (a + 1) / 2
  have hn0 := eist_half_ne_zero (eist_half_data h hq hN hqm).1
  change padicValNat p n = _ at hval
  have hv : N.factorization p - 2 ≤ padicValNat p n := by
    split_ifs at hval <;> omega
  have hv2 : 2 ≤ padicValNat p n := by omega
  have hpn : p ∣ n := by
    simpa only [pow_one] using (eist_val_dvd_iff hp hn0).mpr
      (show 1 ≤ padicValNat p n by omega)
  have hk : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr
    ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩
  have ht := two_mul_padicValNat_mul_card_succ_le_of_squarefree_eulerIndex_two_mod_three
    h hq hN hqm hT hu hJ hq3 hp hpn
  have hbound := eist_tower_bound (by omega : 1 ≤ padicValNat p n) ht
  change 2 * (padicValNat p n - 1) * n.primeFactors.card + 1 ≤ _ at hbound
  have hmul := Nat.mul_le_mul_left (2 * (padicValNat p n - 1)) hk
  rw [mul_one] at hmul
  omega

private lemma eist_order_dvd_exponent_of_row {p q e w : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hrow : σ 1 (p ^ e) = q ^ w) : orderOf (q : ZMod p) ∣ w := by
  have hwpos := eist_pow_pred_pos hp he hrow
  have hwp : p ∣ q ^ w - 1 := by
    rw [eist_pow_pred_eq hp he hrow]
    exact dvd_mul_right _ _
  apply orderOf_dvd_of_pow_eq_one
  rw [← Nat.cast_pow]
  exact (eist_dvd_sub_one_iff (by omega : 1 ≤ q ^ w)).mp hwp

private lemma eist_second_prime_of_odd_order {q a p w : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hpd : p ∣ σ 1 (q ^ a)) (hmod : q % p ≠ 1)
    (hw : Odd w) (hordw : orderOf (q : ZMod p) ∣ w)
    (hh : a + 1 = 2 * ((a + 1) / 2)) (hpn : p ∣ (a + 1) / 2) :
    2 ≤ ((a + 1) / 2).primeFactors.card := by
  obtain ⟨hord, hda, hdp⟩ :=
    (prime_dvd_sigma_prime_pow hq hp hpd).2.resolve_left (fun h' => hmod h'.1)
  obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (show orderOf (q : ZMod p) ≠ 1 by omega)
  have hs2 : s ≠ 2 := fun he => hw.not_two_dvd_nat (he ▸ hsd.trans hordw)
  have hsp : s ≠ p := by
    intro he
    rw [he] at hsd
    exact eist_not_dvd_pred hp (hsd.trans hdp)
  have hsa : s ∣ a + 1 := hsd.trans hda
  rw [hh] at hsa
  have hsn := (hs.dvd_mul.mp hsa).resolve_left (eist_not_dvd_two hs hs2)
  have hn0 := eist_half_ne_zero hh
  have hsub : insert s ({p} : Finset ℕ) ⊆ ((a + 1) / 2).primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hs, hsn, hn0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun hs' => hsp (Finset.mem_singleton.mp hs')),
    Finset.card_singleton] at hle
  exact hle

/-- Squarefree Euler index, `q % 3 = 2`: at least five common primes of `b` and `u` do not
divide `(a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem five_le_card_common_not_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three
    {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2) :
    5 ≤ ((Nat.gcd b u).primeFactors.filter (fun r => ¬ r ∣ (a + 1) / 2)).card := by
  obtain ⟨p, hp, hpb, hpu, -, he6, -, -, hpow, w, hw, hrow⟩ :=
    pure_common_prime_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hT hu hJ hq3
  let n := (a + 1) / 2
  have he4 : 4 ≤ N.factorization p := by omega
  have hh := (eist_half_data h hq hN hqm).1
  have hn0 := eist_half_ne_zero hh
  have hpn : p ∣ n :=
    (dvd_pow_self p (by omega : N.factorization p - 2 ≠ 0)).trans hpow
  have hv2 : 2 ≤ padicValNat p n :=
    le_trans (Nat.sub_le_sub_right he4 2) ((eist_val_dvd_iff hp hn0).mp hpow)
  have hk : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr
    ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩
  have ht := two_mul_padicValNat_mul_card_succ_le_of_squarefree_eulerIndex_two_mod_three
    h hq hN hqm hT hu hJ hq3 hp hpn
  have hbound := eist_tower_bound (by omega : 1 ≤ padicValNat p n) ht
  change 2 * (padicValNat p n - 1) * n.primeFactors.card + 1 ≤ _ at hbound
  by_cases hk2 : 2 ≤ n.primeFactors.card
  · have hge : 2 * 1 * 2 ≤ 2 * (padicValNat p n - 1) * n.primeFactors.card :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hk2
    omega
  · have hmod : q % p = 1 := by
      by_contra hm
      have hpd : p ∣ σ 1 (q ^ a) := by
        rw [(eist_half_identity h hq hN hqm hT).1]
        exact (hpu.mul_left (b ^ 2)).mul_left 2
      have hordw := eist_order_dvd_exponent_of_row hp (by omega) hrow
      exact hk2 (eist_second_prime_of_odd_order hq hp hpd hm hw hordw hh hpn)
    have hv := padicValNat_half_succ_of_pure_common_of_squarefree_eulerIndex
      h hq hN hqm hT hu hJ hp hpb hpu hrow
    have hv' : padicValNat p n = N.factorization p - 1 := by simpa [n, hmod] using hv
    have hge : 2 * 2 * 1 ≤ 2 * (padicValNat p n - 1) * n.primeFactors.card :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hk
    omega

/-- Squarefree Euler index, `q % 3 = 2`: `b` and `u` have at least six common primes.
No published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three
    {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2) :
    6 ≤ (Nat.gcd b u).primeFactors.card := by
  obtain ⟨p, hp, hpb, hpu, -, he6, -, -, hpow, -⟩ :=
    pure_common_prime_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hT hu hJ hq3
  have hpn := (dvd_pow_self p (by omega : N.factorization p - 2 ≠ 0)).trans hpow
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hb0 := (mul_ne_zero_iff.mp (hmul ▸ hm)).2
  let G := (Nat.gcd b u).primeFactors
  have hpG : p ∈ G := (eist_mem_common hb0).mpr ⟨hp, hpb, hpu⟩
  have hsub : G.filter (fun r => ¬ r ∣ (a + 1) / 2) ⊆ G.erase p := by
    intro r hr
    obtain ⟨hrG, hrn⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_erase.mpr ⟨fun he => hrn (he.symm ▸ hpn), hrG⟩
  have h₁ := five_le_card_common_not_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three
    h hq hN hqm hT hu hJ hq3
  have h₂ := Finset.card_le_card hsub
  have h₃ := eist_card_erase_add hpG
  change 5 ≤ (G.filter (fun r => ¬ r ∣ (a + 1) / 2)).card at h₁
  change 6 ≤ G.card
  omega

/-- No hypothesis on the Euler index: an odd prime `p` of `σ(q ^ a)` whose row is a power of
`q` has `v_p((a + 1) / 2) = 2 * v_p(b) + v_p(u)` if `q % p = 1`, and one less otherwise.
No published source was checked; novelty not verified. -/
theorem padicValNat_half_succ_add_of_sigma_eq_special_pow {N q a m b u p w : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : p ∣ σ 1 (q ^ a)) (hrow : σ 1 (p ^ N.factorization p) = q ^ w) :
    padicValNat p ((a + 1) / 2) + (if q % p = 1 then 0 else 1) =
      2 * padicValNat p b + padicValNat p u := by
  obtain ⟨hm, -, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hpm : p ∣ m := by
    have hd := hpd.mul_right (eulerIndex q a m)
    rw [sigma_special_mul_eulerIndex h hq hN hqm] at hd
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left (eist_not_dvd_two hp hp2))
  have hpq : p ≠ q := fun he => hqm (he ▸ hpm)
  have he0 : N.factorization p ≠ 0 := by
    rw [hfac p hpq, Nat.factorization_pow]
    have hv := eist_factorization_pos hp hpm hm
    change 2 * m.factorization p ≠ 0
    omega
  have hval := padicValNat_sigma_special_eq_two_mul_add h hq hN hqm hT hp hp2
  have hhalf : padicValNat p ((a + 1) / 2) = padicValNat p (a + 1) :=
    eist_padic_div hp (Nat.succ_ne_zero a)
      (by rw [eist_half_succ ha]; exact dvd_mul_right _ _) (eist_not_dvd_two hp hp2)
  rw [hhalf]
  split_ifs with hmod
  · have hpred : p ∣ q - 1 :=
      (eist_dvd_sub_one_iff hq.one_lt.le).mpr ((eist_cast_eq_one hp).mpr hmod)
    rw [padicValNat_sigma_prime_pow_of_dvd_pred hq hp hp2 hpred] at hval
    exact (Nat.add_zero _).trans hval
  · obtain ⟨hord, hda, hdp⟩ :=
      (prime_dvd_sigma_prime_pow hq hp hpd).2.resolve_left (fun he => hmod he.1)
    let d := orderOf (q : ZMod p)
    have hdpos : 1 < d := hord
    have hqd : 1 < q ^ d := Nat.one_lt_pow (show d ≠ 0 by omega) hq.one_lt
    have hqd0 : q ^ d - 1 ≠ 0 := by omega
    have hpqd : p ∣ q ^ d - 1 := (eist_dvd_sub_one_iff hqd.le).mpr (by
      rw [Nat.cast_pow]
      exact pow_orderOf_eq_one _)
    have hwpos := eist_pow_pred_pos hp he0 hrow
    have hdw : d ∣ w := eist_order_dvd_exponent_of_row hp he0 hrow
    have hvw := padicValNat_pow_pred_eq_one_of_sigma_eq hp he0 hrow
    have hv₁ : 1 ≤ padicValNat p (q ^ d - 1) :=
      (eist_val_dvd_iff hp hqd0).mp (by simpa only [pow_one] using hpqd)
    have hv₂ : padicValNat p (q ^ d - 1) ≤ 1 := by
      have hd := (eist_val_dvd_iff hp hqd0).mpr (le_refl (padicValNat p (q ^ d - 1)))
      have hv := (eist_val_dvd_iff hp hwpos.ne').mp (hd.trans (eist_pow_sub_one_dvd hdw))
      rwa [hvw] at hv
    have hvd : padicValNat p (q ^ d - 1) = 1 := le_antisymm hv₂ hv₁
    have hnd : ¬ p ∣ d := fun hd => eist_not_dvd_pred hp (hd.trans hdp)
    have hs := padicValNat_sigma_prime_pow_of_orderOf_dvd hq hp hp2 hpq.symm hord hda
    change padicValNat p (σ 1 (q ^ a)) =
      padicValNat p (q ^ d - 1) + padicValNat p ((a + 1) / d) at hs
    rw [hvd, eist_padic_div hp (Nat.succ_ne_zero a) hda hnd] at hs
    exact (Nat.add_comm _ _).trans (hs.symm.trans hval)

end OddPerfect

#print axioms OddPerfect.exists_prime_one_mod_three_dvd_sigma_of_three_dvd
#print axioms OddPerfect.two_mul_padicValNat_mul_card_le_card_divisors_filter
#print axioms OddPerfect.card_pure_common_le_card_primeFactors_half_succ
#print axioms OddPerfect.card_impure_add_le_card_pure_common_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.card_divisors_filter_succ_le_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.two_mul_padicValNat_mul_card_succ_le_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.two_mul_factorization_le_card_common_of_squarefree_eulerIndex_two_mod_three
#print axioms
  OddPerfect.five_le_card_common_not_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.six_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.padicValNat_half_succ_add_of_sigma_eq_special_pow
