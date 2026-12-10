import OddPerfect.Valuation
import OddPerfect.EulerIndexSquarefree

/-!
# The weight of a row is below the order of the special prime

Let r be an odd prime and t, e with 2 ≤ t ≤ e + 1 and e + 2 ≤ 2t. No divisor Q > 1 of σ(r^e)
has r^t ∣ Q^2 - 1. (If Q ≡ ±1 mod r^t, the cofactor c = σ(r^e)/Q satisfies
(r - 1) c ≡ ∓1 mod r^t, so c ≥ (r^t - 1)/(r - 1), while Q ≥ r^t - 1; the product exceeds
σ(r^e).)

For an odd perfect N = q^a m^2 with special prime q, let r be a prime of m that does not
divide (a + 1)/2 and has v_r(m) < v_r(σ(q^a)), and let d be the order of q modulo r. If
q^j ∣ σ(r^(e_r)) with j ≥ 1, then d ∤ 2j. Hence the exponent w of q in the row of r satisfies
w < d, and 2w < d when d is even. With σ(q^a)/2 = b^2 u and a squarefree Euler index this
applies to every prime of b outside (a + 1)/2.

No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem rwo_sigma_ne_zero {p : ℕ} (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) ≠ 0 :=
  (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'

private theorem rwo_not_dvd_two {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : ¬ r ∣ 2 :=
  fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)

private theorem rwo_power_upper {r e t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    (het : e + 2 ≤ 2 * t) : r ^ (e + 1) ≤ (r ^ t - 1) * (r ^ t - 1) := by
  let R := r ^ t
  let P := r ^ (t - 1)
  have hrpos : 0 < r := by omega
  have hPpos : 0 < P := pow_pos hrpos _
  have hRP : R = r * P := by
    change r ^ t = r * r ^ (t - 1)
    calc
      r ^ t = r ^ (1 + (t - 1)) := congrArg (fun i : ℕ => r ^ i) (by omega)
      _ = r * r ^ (t - 1) := by rw [pow_add, pow_one]
  have hP : P + 2 ≤ R := by
    have h := Nat.mul_le_mul_right P hr
    omega
  have hupper : r ^ (e + 1) ≤ R * P := by
    change r ^ (e + 1) ≤ r ^ t * r ^ (t - 1)
    rw [← pow_add]
    exact Nat.pow_le_pow_right hrpos (by omega)
  refine hupper.trans ?_
  change R * P ≤ (R - 1) * (R - 1)
  have hR : (R - 1) + 1 = R := Nat.sub_add_cancel (by omega)
  have hleft : R * P = (R - 1) * P + P := by
    calc
      R * P = ((R - 1) + 1) * P := congrArg (fun n : ℕ => n * P) hR.symm
      _ = (R - 1) * P + P := by rw [add_mul, one_mul]
  have hright : (R - 1) * (P + 1) ≤ (R - 1) * (R - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [mul_add, mul_one] at hright
  omega

/-- For an odd prime `r` and `2 ≤ t ≤ e + 1`, `e + 2 ≤ 2 * t`: no divisor `Q > 1` of
`σ(r ^ e)` has `r ^ t ∣ Q ^ 2 - 1`.
No published source was checked; novelty not verified. -/
theorem not_pow_dvd_sq_sub_one_of_dvd_sigma_prime_pow {r e t Q : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (ht : 2 ≤ t) (hte : t ≤ e + 1) (het : e + 2 ≤ 2 * t)
    (hQ : Q ∣ σ 1 (r ^ e)) (hQ1 : 1 < Q) :
    ¬ r ^ t ∣ Q ^ 2 - 1 := by
  intro hd
  obtain ⟨c, hc⟩ := hQ
  let R := r ^ t
  let A := (r - 1) * c
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hc0 : c ≠ 0 := by
    intro hz
    exact rwo_sigma_ne_zero hr e (by simpa only [hz, mul_zero] using hc)
  have hA : 2 ≤ A := by
    change 2 ≤ (r - 1) * c
    calc
      2 ≤ r - 1 := by omega
      _ = (r - 1) * 1 := (mul_one _).symm
      _ ≤ (r - 1) * c := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hc0)
  have hgeom : A * Q + 1 = r ^ (e + 1) := by
    have h := sigma_prime_pow_mul_pred hr e
    rw [hc] at h
    have heq : A * Q = Q * c * (r - 1) := by
      dsimp only [A]
      ring
    rw [heq, h, Nat.sub_add_cancel (Nat.one_le_pow _ _ hr.pos)]
  have htotal : R ∣ A * Q + 1 := hgeom.symm ▸ pow_dvd_pow r hte
  have hQle : 1 ≤ Q := by omega
  have hsplit : Q ^ 2 - 1 = (Q - 1) * (Q + 1) := by
    zify [hQle, Nat.one_le_pow 2 Q (by omega : 0 < Q)]
    ring
  rw [hsplit] at hd
  have hcases : R ∣ Q - 1 ∨ R ∣ Q + 1 := by
    by_cases hm : r ∣ Q - 1
    · have hn : ¬ r ∣ Q + 1 := by
        intro hp
        have htwo := Nat.dvd_sub hp hm
        have heq : Q + 1 - (Q - 1) = 2 := by omega
        exact rwo_not_dvd_two hr hr2 (heq ▸ htwo)
      exact Or.inl (((hr.coprime_iff_not_dvd.mpr hn).pow_left t).dvd_of_dvd_mul_right hd)
    · exact Or.inr (((hr.coprime_iff_not_dvd.mpr hm).pow_left t).dvd_of_dvd_mul_left hd)
  have hbounds : R - 1 ≤ Q ∧ R - 1 ≤ A := by
    rcases hcases with hm | hp
    · have hQbound := Nat.le_of_dvd (by omega : 0 < Q - 1) hm
      have heq : A * Q + 1 = A * (Q - 1) + (A + 1) := by
        calc
          A * Q + 1 = A * ((Q - 1) + 1) + 1 := by rw [Nat.sub_add_cancel hQle]
          _ = A * (Q - 1) + (A + 1) := by ring
      have ha := Nat.dvd_sub htotal (hm.mul_left A)
      have he : A * Q + 1 - A * (Q - 1) = A + 1 := by omega
      have hAbound := Nat.le_of_dvd (Nat.succ_pos A) (he ▸ ha)
      exact ⟨by omega, by omega⟩
    · have hQbound := Nat.le_of_dvd (Nat.succ_pos Q) hp
      have heq : A * (Q + 1) = A * Q + A := by rw [mul_add, mul_one]
      have ha := Nat.dvd_sub (hp.mul_left A) htotal
      have he : A * (Q + 1) - (A * Q + 1) = A - 1 := by omega
      have hAbound := Nat.le_of_dvd (by omega : 0 < A - 1) (he ▸ ha)
      exact ⟨by omega, by omega⟩
  have hl := Nat.mul_le_mul hbounds.2 hbounds.1
  have hu : r ^ (e + 1) ≤ (R - 1) * (R - 1) := rwo_power_upper hr3 ht het
  omega

private theorem rwo_factorization_pos {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : n ≠ 0) :
    0 < n.factorization p := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
  exact Nat.pos_of_ne_zero hm

private theorem rwo_padic_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.factorization_def _ hp, Nat.padicValNat_def]

private theorem rwo_pow_dvd_iff {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ n.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← rwo_padic_eq_factorization hp, Nat.padicValNat_def]
  exact multiplicity_dvd_iff_le hn

private theorem rwo_ne_two_of_dvd_m {N q a m r : ℕ} (h : OddPerfect N)
    (hN : N = q ^ a * m ^ 2) (hrm : r ∣ m) : r ≠ 2 := by
  have hrN : r ∣ N := hN ▸ (hrm.trans (dvd_pow_self m two_ne_zero)).mul_left _
  intro hr2
  exact h.not_two_dvd (hr2 ▸ hrN)

/-- Odd perfect `N = q ^ a * m ^ 2`, `r` a prime of `m` outside `(a + 1) / 2` with
`v_r(m) < v_r(σ(q ^ a))`: if `q ^ j` divides the row of `r` and `j ≥ 1`, the order of `q`
modulo `r` does not divide `2 * j`.
No published source was checked; novelty not verified. -/
theorem not_orderOf_dvd_two_mul_of_pow_dvd_sigma {N q a m r j : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hrm : r ∣ m) (hrn : ¬ r ∣ (a + 1) / 2)
    (hlt : m.factorization r < (σ 1 (q ^ a)).factorization r)
    (hj : 0 < j) (hjd : q ^ j ∣ σ 1 (r ^ N.factorization r)) :
    ¬ orderOf (q : ZMod r) ∣ 2 * j := by
  obtain ⟨hm, -, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hrq : r ≠ q := fun he => hqm (he ▸ hrm)
  have hr2 := rwo_ne_two_of_dvd_m h hN hrm
  let t := (σ 1 (q ^ a)).factorization r
  let e := N.factorization r
  change m.factorization r < t at hlt
  have he : e = 2 * m.factorization r := by
    have hf := hfac r hrq
    rw [Nat.factorization_pow] at hf
    exact hf
  have hmval := rwo_factorization_pos hr hrm hm
  have ht : 2 ≤ t := by omega
  have hpow : r ^ t ∣ σ 1 (q ^ a) :=
    (rwo_pow_dvd_iff hr (rwo_sigma_ne_zero hq a)).mpr le_rfl
  have hte : t ≤ e := by
    have hd := hpow.trans (sigma_special_dvd h hq hN hqm)
    have hc := (hr.coprime_iff_not_dvd.mpr (rwo_not_dvd_two hr hr2)).pow_left t
    exact ((rwo_pow_dvd_iff hr (pow_ne_zero 2 hm)).mp
      (hc.dvd_of_dvd_mul_left hd)).trans_eq (hfac r hrq).symm
  have hra : ¬ r ∣ a + 1 := by
    have ha' := Nat.odd_iff.mp ha
    have hhalf : a + 1 = 2 * ((a + 1) / 2) := by omega
    rw [hhalf]
    intro hd
    exact hrn ((hr.dvd_mul.mp hd).resolve_left (rwo_not_dvd_two hr hr2))
  have hrs := (dvd_pow_self r (by omega : t ≠ 0)).trans hpow
  rcases (prime_dvd_sigma_prime_pow hq hr hrs).2 with ⟨-, hd⟩ | ⟨hord, hda, -⟩
  · exact (hra hd).elim
  have hquot : padicValNat r ((a + 1) / orderOf (q : ZMod r)) = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd fun hd => hra (hd.trans (Nat.div_dvd_of_dvd hda))
  have hv := padicValNat_sigma_prime_pow_of_orderOf_dvd hq hr hr2 hrq.symm hord hda
  simp only [hquot, add_zero, rwo_padic_eq_factorization hr] at hv
  have hqd : q ^ orderOf (q : ZMod r) - 1 ≠ 0 := by
    have hp := Nat.one_lt_pow (show orderOf (q : ZMod r) ≠ 0 by omega) hq.one_lt
    omega
  have hdiv : r ^ t ∣ q ^ orderOf (q : ZMod r) - 1 :=
    (rwo_pow_dvd_iff hr hqd).mpr hv.le
  intro hd
  have hnext : q ^ orderOf (q : ZMod r) - 1 ∣ q ^ (2 * j) - 1 := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  have hQ := hdiv.trans hnext
  rw [mul_comm 2 j, pow_mul] at hQ
  exact not_pow_dvd_sq_sub_one_of_dvd_sigma_prime_pow hr hr2 ht (by omega) (by omega)
    hjd (Nat.one_lt_pow hj.ne' hq.one_lt) hQ

private theorem rwo_order_pos {q m r : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hrm : r ∣ m) : 0 < orderOf (q : ZMod r) := by
  have : Fact r.Prime := ⟨hr⟩
  have hne : (q : ZMod r) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff q r).mp hz
    have hrq := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
    exact hqm (hrq ▸ hrm)
  exact Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one hne)
    (Nat.sub_pos_of_lt hr.one_lt)

/-- In the same setting the exponent of `q` in the row of `r` is less than the order of `q`
modulo `r`.
No published source was checked; novelty not verified. -/
theorem factorization_sigma_lt_orderOf {N q a m r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hrm : r ∣ m) (hrn : ¬ r ∣ (a + 1) / 2)
    (hlt : m.factorization r < (σ 1 (q ^ a)).factorization r) :
    (σ 1 (r ^ N.factorization r)).factorization q < orderOf (q : ZMod r) := by
  by_contra! hd
  have hj := rwo_order_pos hq hqm hr hrm
  have hjd := (rwo_pow_dvd_iff hq (rwo_sigma_ne_zero hr (N.factorization r))).mpr hd
  exact not_orderOf_dvd_two_mul_of_pow_dvd_sigma h hq hN hqm hr hrm hrn hlt hj hjd
    (dvd_mul_left _ _)

/-- In the same setting, if the order of `q` modulo `r` is even, twice the exponent of `q` in
the row of `r` is less than the order.
No published source was checked; novelty not verified. -/
theorem two_mul_factorization_sigma_lt_orderOf {N q a m r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hrm : r ∣ m) (hrn : ¬ r ∣ (a + 1) / 2)
    (hlt : m.factorization r < (σ 1 (q ^ a)).factorization r)
    (hev : Even (orderOf (q : ZMod r))) :
    2 * (σ 1 (r ^ N.factorization r)).factorization q < orderOf (q : ZMod r) := by
  obtain ⟨k, hk⟩ := hev
  have hpos := rwo_order_pos hq hqm hr hrm
  have hj : 0 < k := by omega
  by_contra! hd
  have hle : k ≤ (σ 1 (r ^ N.factorization r)).factorization q := by omega
  have hjd := (rwo_pow_dvd_iff hq (rwo_sigma_ne_zero hr (N.factorization r))).mpr hle
  exact not_orderOf_dvd_two_mul_of_pow_dvd_sigma h hq hN hqm hr hrm hrn hlt hj hjd
    ⟨1, by omega⟩

private theorem rwo_even_half {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  omega

private theorem rwo_squarefree_ledger {N q a m b u r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m)) (hr : r.Prime) (hrb : r ∣ b) :
    r ∣ m ∧ m.factorization r < (σ 1 (q ^ a)).factorization r := by
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hbu : u * b ≠ 0 := by rwa [← hmul]
  obtain ⟨hu0, hb0⟩ := mul_ne_zero_iff.mp hbu
  have hrm : r ∣ m := by
    rw [hmul]
    exact hrb.mul_left u
  have hr2 := rwo_ne_two_of_dvd_m h hN hrm
  have hbval := rwo_factorization_pos hr hrb hb0
  have hmval : m.factorization r = u.factorization r + b.factorization r := by
    rw [hmul, Nat.factorization_mul hu0 hb0, Finsupp.add_apply]
  have hs : σ 1 (q ^ a) = 2 * (b ^ 2 * u) := (rwo_even_half h hq hN hqm).trans (by rw [hT])
  have hb2 := pow_ne_zero 2 hb0
  have hsval : (σ 1 (q ^ a)).factorization r = 2 * b.factorization r + u.factorization r := by
    calc
      _ = (b ^ 2 * u).factorization r := by
        rw [hs, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (mul_ne_zero hb2 hu0),
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (rwo_not_dvd_two hr hr2),
          zero_add]
      _ = (b ^ 2).factorization r + u.factorization r := by
        rw [Nat.factorization_mul hb2 hu0, Finsupp.add_apply]
      _ = _ := by rw [pow_two, Nat.factorization_mul hb0 hb0, Finsupp.add_apply, two_mul]
  exact ⟨hrm, by omega⟩

/-- Squarefree Euler index, `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree: for every prime
`r` of `b` outside `(a + 1) / 2` the exponent of `q` in the row of `r` is less than the order
of `q` modulo `r`.
No published source was checked; novelty not verified. -/
theorem factorization_sigma_lt_orderOf_of_squarefree_eulerIndex {N q a m b u r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hr : r.Prime) (hrb : r ∣ b) (hrn : ¬ r ∣ (a + 1) / 2) :
    (σ 1 (r ^ N.factorization r)).factorization q < orderOf (q : ZMod r) := by
  obtain ⟨hrm, hlt⟩ := rwo_squarefree_ledger h hq hN hqm hT hu hJ hr hrb
  exact factorization_sigma_lt_orderOf h hq hN hqm hr hrm hrn hlt

/-- Squarefree Euler index: for a prime `r` of `b` outside `(a + 1) / 2` such that the order
of `q` modulo `r` is even, twice the exponent of `q` in the row of `r` is less than the order.
No published source was checked; novelty not verified. -/
theorem two_mul_factorization_sigma_lt_orderOf_of_squarefree_eulerIndex
    {N q a m b u r : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hr : r.Prime) (hrb : r ∣ b) (hrn : ¬ r ∣ (a + 1) / 2)
    (hev : Even (orderOf (q : ZMod r))) :
    2 * (σ 1 (r ^ N.factorization r)).factorization q < orderOf (q : ZMod r) := by
  obtain ⟨hrm, hlt⟩ := rwo_squarefree_ledger h hq hN hqm hT hu hJ hr hrb
  exact two_mul_factorization_sigma_lt_orderOf h hq hN hqm hr hrm hrn hlt hev

end OddPerfect

#print axioms OddPerfect.not_pow_dvd_sq_sub_one_of_dvd_sigma_prime_pow
#print axioms OddPerfect.not_orderOf_dvd_two_mul_of_pow_dvd_sigma
#print axioms OddPerfect.factorization_sigma_lt_orderOf
#print axioms OddPerfect.two_mul_factorization_sigma_lt_orderOf
#print axioms OddPerfect.factorization_sigma_lt_orderOf_of_squarefree_eulerIndex
#print axioms OddPerfect.two_mul_factorization_sigma_lt_orderOf_of_squarefree_eulerIndex
