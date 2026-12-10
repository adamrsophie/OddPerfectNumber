import OddPerfect.EulerIndexSquarefreeProtected
import OddPerfect.PureRowsTwoModThree

/-!
# The special prime 13 has no squarefree Euler index

Let N = 13^a m^2 be odd perfect. Then the Euler index σ(m^2)/13^a is not squarefree.
With the landed bound q ≥ 41 for q = 2 mod 3 this gives: a squarefree Euler index needs a
special prime q ≥ 37.

Proof by the count of protected primes (`EulerIndexSquarefreeProtected`). Write
σ(13^a)/2 = b^2 u with u squarefree, n = (a + 1)/2. The only row that is a power of 13 is
σ(3^2) = 13, so no common prime of b and u has such a row and the number of protected primes
is at most 2 s, where s = 1 if 3 divides u and not b, and s = 0 otherwise.
If 7 does not divide b, then σ(7^2) = 3 * 19 gives 19 ∣ u, 9 ∣ n, 3 ∣ b, s = 0, and 19 is
protected. So 7 ∣ b, 7 ∣ n, and 13^6 - 13^5 + 13^4 - 13^3 + 13^2 - 13 + 1 = 7 * 29 * 22079
divides σ(13^a); 29 and 22079 are protected, so s = 1, 3 ∣ n, 61 ∣ σ(13^a), and 61 is a third
protected prime: contradiction.

No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eist_short_row_dvd {x e t : ℕ} (hx : x.Prime) (ht : 1 ≤ t)
    (htlen : t ∣ e + 1) : σ 1 (x ^ (t - 1)) ∣ σ 1 (x ^ e) := by
  apply ForcingClosed.sigma_prime_pow_dvd_of_dvd hx
  rwa [Nat.sub_add_cancel ht]

private lemma eist_length_lt_sigma {x : ℕ} (hx : x.Prime) {t : ℕ} (ht : 2 ≤ t) :
    t < σ 1 (x ^ (t - 1)) := by
  have hsum (n : ℕ) : n ≤ ∑ i ∈ Finset.range n, x ^ i := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := pow_pos hx.pos n
      omega
  have hlast := Nat.one_lt_pow (show t - 1 ≠ 0 by omega) hx.one_lt
  rw [sigma_one_apply_prime_pow hx, Finset.sum_range_succ]
  have := hsum (t - 1)
  omega

private lemma eist_pow_le_sum {x j t : ℕ} (hj : j < t) :
    x ^ j ≤ ∑ i ∈ Finset.range t, x ^ i :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)

private lemma eist_mul_sigma_cast {M x : ℕ} (hx : x.Prime) (e : ℕ) :
    ((x : ZMod M) - 1) * (↑(σ 1 (x ^ e)) : ZMod M) = (x : ZMod M) ^ (e + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hx, Nat.cast_sum]
  simp only [Nat.cast_pow]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ _ (e + 1), mul_add, ih, pow_succ _ (e + 1)]
    ring

private lemma eist_pow_eq_one_of_dvd_sigma {M x e : ℕ} (hx : x.Prime)
    (hd : M ∣ σ 1 (x ^ e)) : (x : ZMod M) ^ (e + 1) = 1 := by
  have hs := eist_mul_sigma_cast (M := M) hx e
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero] at hs
  exact sub_eq_zero.mp hs.symm

private lemma eist_pow_eq_one_of_order_dvd {M k : ℕ} {z : ZMod M} (hd : orderOf z ∣ k) :
    z ^ k = 1 := by
  obtain ⟨j, rfl⟩ := hd
  rw [pow_mul, pow_orderOf_eq_one, one_pow]

private lemma eist_odd_length {e : ℕ} (he : Even e) : ¬ 2 ∣ e + 1 := by
  obtain ⟨j, hj⟩ := he
  omega

private lemma eist_dvd_twelve_cases {d : ℕ} (hd : d ∣ 12) : d ∣ 3 ∨ 2 ∣ d := by
  by_cases h2 : 2 ∣ d
  · exact Or.inr h2
  · have hc := Nat.coprime_two_right.mpr (show Odd d from Nat.odd_iff.mpr (by omega))
    exact Or.inl ((hc.pow_right 2).dvd_of_dvd_mul_left hd)

private lemma eist_prime_dvd_thirteen_pow {p w : ℕ} (hp : p.Prime) (hp13 : p ≠ 13) :
    ¬ p ∣ 13 ^ w :=
  fun hd => hp13 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hd))

private lemma eist_two_or_three_dvd_of_odd {x e : ℕ} (hx : x.Prime) (he : Odd e) :
    2 ∣ σ 1 (x ^ e) ∨ 3 ∣ σ 1 (x ^ e) := by
  have hlen : 2 ∣ e + 1 := by have := Nat.odd_iff.mp he; omega
  have hshort := eist_short_row_dvd (t := 2) hx (by decide) hlen
  have hsum : σ 1 (x ^ (2 - 1)) = 1 + x := by
    rw [sigma_one_apply_prime_pow hx]
    change (∑ i ∈ Finset.range 2, x ^ i) = 1 + x
    simp [Finset.sum_range_succ]
  rw [hsum] at hshort
  by_cases hx2 : x = 2
  · subst x
    exact Or.inr hshort
  · have hodd := Nat.odd_iff.mp (hx.odd_of_ne_two hx2)
    exact Or.inl ((show 2 ∣ 1 + x by omega).trans hshort)

/-- The only row of a prime with positive exponent that is a power of `13` is
`σ(3 ^ 2) = 13`.
No published source was checked; novelty not verified. -/
theorem eq_three_of_sigma_prime_pow_eq_thirteen_pow {x e w : ℕ} (hx : x.Prime)
    (he0 : e ≠ 0) (hrow : σ 1 (x ^ e) = 13 ^ w) :
    x = 3 ∧ e = 2 := by
  by_cases hodd : Odd e
  · have hd := eist_two_or_three_dvd_of_odd hx hodd
    rw [hrow] at hd
    rcases hd with h2 | h3
    · exact (eist_prime_dvd_thirteen_pow Nat.prime_two (by decide) h2).elim
    · exact (eist_prime_dvd_thirteen_pow Nat.prime_three (by decide) h3).elim
  have he := Nat.not_odd_iff_even.mp hodd
  have h13 : Nat.Prime 13 := by norm_num
  have hw : w ≠ 0 := by
    intro hw0
    have hlt := lt_sigma_prime_pow hx he0
    rw [hrow, hw0, pow_zero] at hlt
    exact (not_lt_of_ge hx.one_lt.le) hlt
  have hx2 : x ≠ 2 := by
    intro hx2
    subst x
    have hdiv : 13 ∣ σ 1 (2 ^ e) := hrow.symm ▸ dvd_pow_self 13 hw
    have hp := eist_pow_eq_one_of_dvd_sigma Nat.prime_two hdiv
    have hd := orderOf_dvd_of_pow_eq_one hp
    have h12 := orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 13) ^ 12 = 1)
    rcases eist_dvd_twelve_cases h12 with h3 | h2
    · exact (by decide : (2 : ZMod 13) ^ 3 ≠ 1) (eist_pow_eq_one_of_order_dvd h3)
    · exact eist_odd_length he (h2.trans hd)
  have he2 : 2 ≤ e := by obtain ⟨j, hj⟩ := he; omega
  have hlen := prime_succ_of_sigma_prime_pow_eq_prime_pow hx hx2 he he0 h13 hrow
  have hmod := receiver_mod_index_of_pure hx hx2 he2 h13 hrow
  have hmodEq : 1 ≡ 13 [MOD e + 1] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < e + 1 by omega), hmod]
  have hd : e + 1 ∣ 2 * (2 * 3) := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 13)).mp hmodEq
  have hnot2 : ¬ e + 1 ∣ 2 := by
    intro hd2
    have := ((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left hlen.ne_one
    omega
  have h3 := (hlen.dvd_mul.mp ((hlen.dvd_mul.mp hd).resolve_left hnot2)).resolve_left hnot2
  have hlen3 := (Nat.prime_dvd_prime_iff_eq hlen Nat.prime_three).mp h3
  have heq : e = 2 := by omega
  subst e
  have hphi : phi3 x = 13 ^ w := (sigma_prime_sq hx).symm.trans hrow
  rw [phi3_eq_prime_pow_exponent h13 hx (by omega) hphi, pow_one] at hphi
  have hphi3 : phi3 3 = 13 := by norm_num [phi3]
  exact ⟨phi3_strictMono.injective (hphi.trans hphi3.symm), rfl⟩

private lemma eist_short_row_dvd_sixty_one {x e w t : ℕ} (hx : x.Prime)
    (ht : t.Prime) (ht13 : t ≠ 13) (hmod : 13 % t ≠ 1) (hte : t ∣ e + 1)
    (hrow : σ 1 (x ^ e) = 13 ^ w * 61) : σ 1 (x ^ (t - 1)) ∣ 61 := by
  have hq : Nat.Prime 13 := by norm_num
  have hs := eist_short_row_dvd hx ht.one_lt.le hte
  rw [hrow] at hs
  have hnd : ¬ 13 ∣ σ 1 (x ^ (t - 1)) := by
    intro hd
    rcases prime_dvd_sigma_prime_pow_of_prime_length hx hq ht hd with heq | hmod'
    · exact ht13 heq.symm
    · exact hmod hmod'
  have hc := (hq.coprime_iff_not_dvd.mpr hnd).symm
  exact (hc.pow_right w).dvd_of_dvd_mul_left hs

private lemma eist_five_row_ne_sixty_one {x : ℕ} (hx : x.Prime) :
    σ 1 (x ^ 4) ≠ 61 := by
  by_cases h2 : x = 2
  · subst x
    rw [sigma_one_apply_prime_pow hx]
    norm_num [Finset.sum_range_succ]
  · have h3 : 3 ≤ x := by have := hx.two_le; omega
    have hs : x ^ 4 ≤ σ 1 (x ^ 4) := by
      rw [sigma_one_apply_prime_pow hx]
      exact eist_pow_le_sum (by decide)
    have hb : 81 ≤ σ 1 (x ^ 4) := (Nat.pow_le_pow_left h3 4).trans hs
    omega

private lemma eist_dvd_sixty_cases {d : ℕ} (hd : d ∣ 60) (hgt : 1 < d) :
    2 ∣ d ∨ 5 ∣ d ∨ d = 3 := by
  by_cases h2 : 2 ∣ d
  · exact Or.inl h2
  · have hc := Nat.coprime_two_right.mpr (show Odd d from Nat.odd_iff.mpr (by omega))
    have h15 : d ∣ 15 := (hc.pow_right 2).dvd_of_dvd_mul_left hd
    have hle := Nat.le_of_dvd (by decide : 0 < 15) h15
    interval_cases d
    all_goals first | decide | (exfalso; revert h15; decide)

private lemma eist_eq_pow_of_dvd_thirteen_pow {r w : ℕ} (hr : r ≠ 0) (hd : r ∣ 13 ^ w) :
    ∃ j, r = 13 ^ j := by
  have hs : 13 ^ r.factorization 13 * ordCompl[13] r = r :=
    Nat.ordProj_mul_ordCompl_eq_self r 13
  have hco : Nat.Coprime (ordCompl[13] r) (13 ^ w) :=
    (Nat.coprime_ordCompl (by norm_num : Nat.Prime 13) hr).symm.pow_right w
  have hdiv : ordCompl[13] r ∣ 13 ^ w * 1 := by
    rw [mul_one]
    exact (hs ▸ dvd_mul_left (ordCompl[13] r) (13 ^ r.factorization 13)).trans hd
  rw [Nat.dvd_one.mp (hco.dvd_of_dvd_mul_left hdiv), mul_one] at hs
  exact ⟨_, hs.symm⟩

private lemma eist_phi3_ne_thirteen_pow_mul_sixty_one (x j : ℕ) :
    phi3 x ≠ 13 ^ j * 61 := by
  have hres (k : ℕ) : (13 : ZMod 7) ^ k * 61 = 2 ∨ (13 : ZMod 7) ^ k * 61 = 5 := by
    induction k with
    | zero => exact Or.inr (by decide)
    | succ k ih =>
      rw [pow_succ, mul_right_comm ((13 : ZMod 7) ^ k) 13 61]
      rcases ih with h2 | h5
      · rw [h2]
        exact Or.inr (by decide)
      · rw [h5]
        exact Or.inl (by decide)
  have hnot (k : ℕ) (hk : k < 7) :
      ¬ ((k : ZMod 7) ^ 2 + k + 1 = 2 ∨ (k : ZMod 7) ^ 2 + k + 1 = 5) := by
    interval_cases k <;> decide
  have hnone := hnot (x % 7) (Nat.mod_lt _ (by decide))
  rw [ZMod.natCast_mod] at hnone
  intro heq
  have hc := congrArg (fun y : ℕ => (y : ZMod 7)) heq
  unfold phi3 at hc
  push_cast at hc
  apply hnone
  rw [hc]
  exact hres j

private lemma eist_sixty_one_dvd_phi3 {x : ℕ} (ho : orderOf (x : ZMod 61) = 3) :
    61 ∣ phi3 x := by
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  have hd : orderOf (x : ZMod 61) ∣ 3 := ho.symm ▸ dvd_refl (3 : ℕ)
  have hpow := eist_pow_eq_one_of_order_dvd (z := (x : ZMod 61)) hd
  have hne : (x : ZMod 61) ≠ 1 := by
    intro hx
    have h1 := orderOf_eq_one_iff.mpr hx
    omega
  have hmul : ((x : ZMod 61) - 1) * ((x : ZMod 61) ^ 2 + x + 1) = 0 := by
    linear_combination hpow
  have hzero := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  unfold phi3
  push_cast
  exact hzero

private lemma eist_row_contra_length_sixty_one {x e w : ℕ} (hx : x.Prime)
    (hlen : 61 ∣ e + 1) (hrow : σ 1 (x ^ e) = 13 ^ w * 61) : False := by
  have h61 : Nat.Prime 61 := by norm_num
  have hshort := eist_short_row_dvd_sixty_one (t := 61) hx h61 (by decide) (by decide) hlen hrow
  exact (not_lt_of_ge (Nat.le_of_dvd h61.pos hshort))
    (eist_length_lt_sigma (t := 61) hx h61.two_le)

private lemma eist_row_contra_length_five {x e w : ℕ} (hx : x.Prime)
    (hlen : 5 ∣ e + 1) (hrow : σ 1 (x ^ e) = 13 ^ w * 61) : False := by
  have h5p : Nat.Prime 5 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  have hs := eist_short_row_dvd_sixty_one (t := 5) hx h5p (by decide) (by decide) hlen hrow
  rcases (Nat.dvd_prime h61).mp hs with h1 | h61'
  · have hlt := eist_length_lt_sigma (t := 5) hx h5p.two_le
    rw [h1] at hlt
    exact (by decide : ¬ (5 : ℕ) < 1) hlt
  · exact eist_five_row_ne_sixty_one hx h61'

private lemma eist_row_contra_order_three {x e w : ℕ} (hx : x.Prime)
    (hlen : 3 ∣ e + 1) (horder : orderOf (x : ZMod 61) = 3)
    (hrow : σ 1 (x ^ e) = 13 ^ w * 61) : False := by
  have hs : phi3 x ∣ 13 ^ w * 61 := by
    rw [← hrow, ← sigma_prime_sq hx]
    exact eist_short_row_dvd (t := 3) hx Nat.prime_three.one_lt.le hlen
  obtain ⟨r, hr⟩ := eist_sixty_one_dvd_phi3 horder
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    unfold phi3 at hr
    omega
  have hrdiv : r ∣ 13 ^ w := by
    rw [hr, mul_comm (13 ^ w) 61] at hs
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 61)).mp hs
  obtain ⟨j, hj⟩ := eist_eq_pow_of_dvd_thirteen_pow hr0 hrdiv
  exact eist_phi3_ne_thirteen_pow_mul_sixty_one x j (by rw [hr, hj, mul_comm])

/-- No row of a prime is `61` times a power of `13`.
No published source was checked; novelty not verified. -/
theorem sigma_prime_pow_ne_thirteen_pow_mul_sixty_one {x e w : ℕ} (hx : x.Prime) :
    σ 1 (x ^ e) ≠ 13 ^ w * 61 := by
  intro hrow
  by_cases hodd : Odd e
  · have hd := eist_two_or_three_dvd_of_odd hx hodd
    rw [hrow] at hd
    rcases hd with h2 | h3
    · exact eist_prime_dvd_thirteen_pow Nat.prime_two (by decide)
        ((Nat.prime_two.dvd_mul.mp h2).resolve_right (by decide))
    · exact eist_prime_dvd_thirteen_pow Nat.prime_three (by decide)
        ((Nat.prime_three.dvd_mul.mp h3).resolve_right (by decide))
  have he := Nat.not_odd_iff_even.mp hodd
  have h61 : Nat.Prime 61 := by norm_num
  have hd : 61 ∣ σ 1 (x ^ e) := hrow.symm ▸ dvd_mul_left 61 (13 ^ w)
  rcases (prime_dvd_sigma_prime_pow hx h61 hd).2 with ⟨_, hlen⟩ | ⟨ho, hde, hdL⟩
  · exact eist_row_contra_length_sixty_one hx hlen hrow
  · rcases eist_dvd_sixty_cases hdL ho with h2 | h5 | h3
    · exact eist_odd_length he (h2.trans hde)
    · exact eist_row_contra_length_five hx (h5.trans hde) hrow
    · have hlen : 3 ∣ e + 1 := h3 ▸ hde
      exact eist_row_contra_order_three hx hlen h3 hrow

private lemma eist_dvd_eighteen_cases {d : ℕ} (hd : d ∣ 18) : d ∣ 6 ∨ 9 ∣ d := by
  have hle := Nat.le_of_dvd (by decide : 0 < 18) hd
  interval_cases d
  all_goals first | decide | (exfalso; revert hd; decide)

private lemma eist_nine_dvd_length {a : ℕ} (ha : 19 ∣ σ 1 (13 ^ a)) : 9 ∣ a + 1 := by
  have hp := eist_pow_eq_one_of_dvd_sigma (by norm_num : Nat.Prime 13) ha
  have hd := orderOf_dvd_of_pow_eq_one hp
  have h18 := orderOf_dvd_of_pow_eq_one (by decide : (13 : ZMod 19) ^ 18 = 1)
  rcases eist_dvd_eighteen_cases h18 with h6 | h9
  · exact ((by decide : (13 : ZMod 19) ^ 6 ≠ 1) (eist_pow_eq_one_of_order_dvd h6)).elim
  · exact h9.trans hd

private lemma eist_dvd_fourteen_cases {d : ℕ} (hd : d ∣ 14) :
    d ∣ 2 ∨ d ∣ 7 ∨ 14 ∣ d := by
  have hle := Nat.le_of_dvd (by decide : 0 < 14) hd
  interval_cases d
  all_goals first | decide | (exfalso; revert hd; decide)

private lemma eist_fourteen_dvd_length {a : ℕ} (ha : 49 ∣ σ 1 (13 ^ a)) : 14 ∣ a + 1 := by
  have hp := eist_pow_eq_one_of_dvd_sigma (by norm_num : Nat.Prime 13) ha
  have hd := orderOf_dvd_of_pow_eq_one hp
  have h14 := orderOf_dvd_of_pow_eq_one (by decide : (13 : ZMod 49) ^ 14 = 1)
  rcases eist_dvd_fourteen_cases h14 with h2 | h7 | h14'
  · exact ((by decide : (13 : ZMod 49) ^ 2 ≠ 1) (eist_pow_eq_one_of_order_dvd h2)).elim
  · exact ((by decide : (13 : ZMod 49) ^ 7 ≠ 1) (eist_pow_eq_one_of_order_dvd h7)).elim
  · exact h14'.trans hd

private lemma eist_sigma_cast_of_one {M x : ℕ} (hx : x.Prime) (hx1 : (x : ZMod M) = 1)
    (a : ℕ) : (↑(σ 1 (x ^ a)) : ZMod M) = ↑(a + 1) := by
  rw [sigma_one_apply_prime_pow hx, Nat.cast_sum]
  simp only [Nat.cast_pow, hx1, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

private lemma eist_even_half {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  omega

private lemma eist_sq_mul_squarefree (n : ℕ) :
    ∃ b u : ℕ, n = b ^ 2 * u ∧ Squarefree u := by
  obtain ⟨b, u, h₁, h₂⟩ := exists_sq_mul_squarefree n
  exact ⟨b, u, by solve_by_elim only [Eq.symm, h₁, h₂], by assumption⟩

private lemma eist_three_dvd_of_nine_dvd {b u : ℕ} (hu : Squarefree u)
    (hd : 9 ∣ 2 * (b ^ 2 * u)) : 3 ∣ b := by
  by_contra hb
  have hcop := Nat.prime_three.coprime_iff_not_dvd.mpr hb
  have h9 := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left hd
  have hu9 : (3 : ℕ) * 3 ∣ u := ((hcop.pow_left 2).pow_right 2).dvd_of_dvd_mul_left h9
  exact Nat.prime_three.ne_one (Nat.dvd_one.mp (hu 3 hu9).dvd)

private lemma eist_cofactor_dvd_of_ne {p y : ℕ} (hp : p.Prime) (hp13 : p ≠ 13)
    (hy : p ∣ y) : p ∣ ordCompl[13] y := by
  have hs : 13 ^ y.factorization 13 * ordCompl[13] y = y :=
    Nat.ordProj_mul_ordCompl_eq_self y 13
  rw [← hs] at hy
  exact (hp.dvd_mul.mp hy).resolve_left (eist_prime_dvd_thirteen_pow hp hp13)

private lemma eist_factor_dvd {S : Finset ℕ} (f : ℕ → ℕ) {x : ℕ} (hx : x ∈ S) :
    f x ∣ ∏ r ∈ S, f r := by
  have hsub := Finset.singleton_subset_iff.mpr hx
  have hd : (∏ r ∈ ({x} : Finset ℕ), f r) ∣ ∏ r ∈ S, f r := by
    rw [← Finset.prod_sdiff hsub]
    exact dvd_mul_left _ _
  simpa only [Finset.prod_singleton] using hd

private lemma eist_seven_sum_ne {x : ℕ} (hx : 2 ≤ x) :
    (∑ i ∈ Finset.range 7, x ^ i) ≠ 29 ∧ (∑ i ∈ Finset.range 7, x ^ i) ≠ 22079 := by
  by_cases h7 : 7 ≤ x
  · have hb : 117649 ≤ ∑ i ∈ Finset.range 7, x ^ i :=
      (Nat.pow_le_pow_left h7 6).trans (eist_pow_le_sum (by decide : 6 < 7))
    omega
  · have hlt : x < 7 := by omega
    interval_cases x <;> norm_num [Finset.sum_range_succ]

private lemma eist_not_dvd_two_of_prime {t : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) :
    ¬ t ∣ 2 :=
  fun hd => ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp hd)

private lemma eist_row_ne_twenty_nine {x e w : ℕ} (hx : x.Prime) (he : Even e) :
    σ 1 (x ^ e) ≠ 13 ^ w * 29 := by
  apply sigma_prime_pow_ne_prime_pow_mul_of_repunit_test hx he
    (by norm_num) (by norm_num) (by decide) (by decide)
  intro t ht ht2 hd
  change t ∣ 2 * (2 * 7) at hd
  have hn := eist_not_dvd_two_of_prime ht ht2
  have h7 := (ht.dvd_mul.mp ((ht.dvd_mul.mp hd).resolve_left hn)).resolve_left hn
  have ht7 := (Nat.prime_dvd_prime_iff_eq ht (by norm_num : Nat.Prime 7)).mp h7
  subst t
  exact ⟨by norm_num, (eist_seven_sum_ne hx.two_le).1⟩

private lemma eist_row_ne_twenty_two_thousand_seventy_nine {x e w : ℕ}
    (hx : x.Prime) (he : Even e) (hL : Nat.Prime 22079) :
    σ 1 (x ^ e) ≠ 13 ^ w * 22079 := by
  apply sigma_prime_pow_ne_prime_pow_mul_of_repunit_test hx he
    (by norm_num) hL (by decide) (by decide)
  intro t ht ht2 hd
  change t ∣ 2 * (7 * (19 * 83)) at hd
  have hrest := (ht.dvd_mul.mp hd).resolve_left (eist_not_dvd_two_of_prime ht ht2)
  rcases ht.dvd_mul.mp hrest with h7 | hrest
  · have ht7 := (Nat.prime_dvd_prime_iff_eq ht (by norm_num : Nat.Prime 7)).mp h7
    subst t
    exact ⟨by norm_num, (eist_seven_sum_ne hx.two_le).2⟩
  · rcases ht.dvd_mul.mp hrest with h19 | h83
    · have ht19 := (Nat.prime_dvd_prime_iff_eq ht (by norm_num : Nat.Prime 19)).mp h19
      subst t
      refine ⟨by norm_num, ?_⟩
      have hb : 262144 ≤ ∑ i ∈ Finset.range 19, x ^ i :=
        (Nat.pow_le_pow_left hx.two_le 18).trans (eist_pow_le_sum (by decide : 18 < 19))
      omega
    · have ht83 := (Nat.prime_dvd_prime_iff_eq ht (by norm_num : Nat.Prime 83)).mp h83
      subst t
      refine ⟨by norm_num, ?_⟩
      have hb : 262144 ≤ ∑ i ∈ Finset.range 83, x ^ i :=
        (Nat.pow_le_pow_left hx.two_le 18).trans (eist_pow_le_sum (by decide : 18 < 83))
      omega

private lemma eist_prime_22079 : Nat.Prime 22079 := by norm_num

private lemma eist_large_divisors : 29 * 22079 ∣ σ 1 (13 ^ 13) := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
  norm_num [Finset.sum_range_succ]

private lemma eist_row_data {N a m x : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hqm : ¬ 13 ∣ m) (hx : x.Prime) (hxm : x ∣ m) :
    Even (N.factorization x) ∧ N.factorization x ≠ 0 := by
  have h13 : Nat.Prime 13 := by norm_num
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h h13 hN hqm
  have hx13 : x ≠ 13 := fun hEq => hqm (hEq ▸ hxm)
  have he : N.factorization x = 2 * m.factorization x := by
    have hf := hfac x hx13
    rw [Nat.factorization_pow] at hf
    exact hf
  have hpos := hx.factorization_pos_of_dvd hm hxm
  exact ⟨⟨m.factorization x, by omega⟩, by omega⟩

private lemma eist_pure_row {N a m x : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hqm : ¬ 13 ∣ m) (hx : x.Prime) (hxm : x ∣ m)
    (hc : ordCompl[13] (σ 1 (x ^ N.factorization x)) = 1) :
    x = 3 ∧ N.factorization x = 2 := by
  have h13 : Nat.Prime 13 := by norm_num
  have hrow0 : σ 1 (x ^ N.factorization x) ≠ 0 :=
    (sigma_pos 1 _ (pow_ne_zero _ hx.ne_zero)).ne'
  obtain ⟨w, hw⟩ := (ordCompl_eq_one_iff_exists_eq_pow h13 hrow0).mp hc
  have he0 := (eist_row_data h hN hqm hx hxm).2
  exact eq_three_of_sigma_prime_pow_eq_thirteen_pow hx he0 hw

private lemma eist_impure_row {N a m x : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hqm : ¬ 13 ∣ m) (hx : x.Prime) (hxm : x ∣ m)
    (hx3 : x ≠ 3) : ordCompl[13] (σ 1 (x ^ N.factorization x)) ≠ 1 :=
  fun hc => hx3 (eist_pure_row h hN hqm hx hxm hc).1

private lemma eist_no_pure_common {N a m b u : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hqm : ¬ 13 ∣ m)
    (hT : σ 1 (13 ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex 13 a m)) :
    ((Nat.gcd b u).primeFactors.filter
      (fun x => ordCompl[13] (σ 1 (x ^ N.factorization x)) = 1)).card = 0 := by
  have h13 : Nat.Prime 13 := by norm_num
  have hm := (EqSupport.euler_frame h h13 hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h h13 hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  by_contra hpos
  obtain ⟨x, hxP⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
  obtain ⟨hxG, hxc⟩ := Finset.mem_filter.mp hxP
  have hx := Nat.prime_of_mem_primeFactors hxG
  have hxd := Nat.dvd_of_mem_primeFactors hxG
  have hxb := hxd.trans (Nat.gcd_dvd_left b u)
  have hxu := hxd.trans (Nat.gcd_dvd_right b u)
  have hxm : x ∣ m := hmul.symm ▸ hxu.mul_right b
  have hx13 : x ≠ 13 := fun hEq => hqm (hEq ▸ hxm)
  have h2 := (eist_pure_row h hN hqm hx hxm hxc).2
  have he := factorization_eq_of_squarefree_eulerIndex h h13 hN hqm hT hu hJ hx hx13
  have hbpos := hx.factorization_pos_of_dvd hb0 hxb
  have hupos := hx.factorization_pos_of_dvd hu0 hxu
  omega

private lemma eist_protected_budget {N a m b u : ℕ} {W : Finset ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hqm : ¬ 13 ∣ m)
    (hT : σ 1 (13 ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex 13 a m))
    (hW : ∀ L ∈ W, L.Prime ∧ L ∣ m ∧ ordCompl[13] (σ 1 (L ^ N.factorization L)) ≠ 1 ∧
      ∀ x, x.Prime → x ∣ m → ∀ w, σ 1 (x ^ N.factorization x) ≠ 13 ^ w * L) :
    W.card ≤ 2 ∧ (0 < W.card → 3 ∣ u ∧ ¬ 3 ∣ b) := by
  have h13 : Nat.Prime 13 := by norm_num
  have hmul := eq_mul_of_squarefree_eulerIndex h h13 hN hqm hT hu hJ
  let R := u.primeFactors.filter
    (fun x => ¬ x ∣ b ∧ ordCompl[13] (σ 1 (x ^ N.factorization x)) = 1)
  have hcount := card_protected_le_two_mul_card_pure_of_squarefree_eulerIndex
    (W := W) h h13 hN hqm hT hu hJ hW
  rw [eist_no_pure_common h hN hqm hT hu hJ, zero_add] at hcount
  change W.card ≤ 2 * R.card at hcount
  have hRle : R.card ≤ 1 :=
    card_pure_bare_le_one_of_squarefree_eulerIndex h h13 hN hqm hT hu hJ
  refine ⟨by omega, fun hpos => ?_⟩
  obtain ⟨x, hxR⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  obtain ⟨hxU, hxb, hxc⟩ := Finset.mem_filter.mp hxR
  have hx := Nat.prime_of_mem_primeFactors hxU
  have hxu := Nat.dvd_of_mem_primeFactors hxU
  have hxm : x ∣ m := hmul.symm ▸ hxu.mul_right b
  have hx3 := (eist_pure_row h hN hqm hx hxm hxc).1
  rw [hx3] at hxu hxb
  exact ⟨hxu, hxb⟩

private lemma eist_dvd_b_or_u {a b u L : ℕ} (hL : L.Prime) (hL2 : L ≠ 2)
    (hσ : σ 1 (13 ^ a) = 2 * (b ^ 2 * u)) (hd : L ∣ σ 1 (13 ^ a)) :
    L ∣ b ∨ L ∣ u := by
  rw [hσ] at hd
  have hTdiv := (hL.dvd_mul.mp hd).resolve_left (eist_not_dvd_two_of_prime hL hL2)
  rcases hL.dvd_mul.mp hTdiv with hb | hu
  · exact Or.inl (hL.dvd_of_dvd_pow hb)
  · exact Or.inr hu

private lemma eist_prime_dvd_m {a b u m L : ℕ} (hL : L.Prime) (hL2 : L ≠ 2)
    (hσ : σ 1 (13 ^ a) = 2 * (b ^ 2 * u)) (hmul : m = u * b)
    (hd : L ∣ σ 1 (13 ^ a)) : L ∣ m := by
  rw [hmul]
  exact (eist_dvd_b_or_u hL hL2 hσ hd).elim (fun hb => hb.mul_left u) (fun hu => hu.mul_right b)

private lemma eist_seven_dvd_sigma {a : ℕ} (ha : Odd a) : 7 ∣ σ 1 (13 ^ a) := by
  have h13 : Nat.Prime 13 := by norm_num
  have hlen : 2 ∣ a + 1 := by have := Nat.odd_iff.mp ha; omega
  have hshort := eist_short_row_dvd (t := 2) h13 (by decide) hlen
  have hv : 7 ∣ σ 1 (13 ^ (2 - 1)) := by
    rw [sigma_one_apply_prime_pow h13]
    norm_num [Finset.sum_range_succ]
  exact hv.trans hshort

private lemma eist_nine_dvd_sigma {a : ℕ} (h19 : 19 ∣ σ 1 (13 ^ a)) :
    9 ∣ σ 1 (13 ^ a) := by
  have h13 : Nat.Prime 13 := by norm_num
  have hshort := eist_short_row_dvd (t := 9) h13 (by decide) (eist_nine_dvd_length h19)
  have hv : 9 ∣ σ 1 (13 ^ (9 - 1)) := by
    rw [sigma_one_apply_prime_pow h13]
    norm_num [Finset.sum_range_succ]
  exact hv.trans hshort

private lemma eist_nineteen_row_obstruction {N a m x : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hqm : ¬ 13 ∣ m) (hJ : Squarefree (eulerIndex 13 a m))
    (h7m : 7 ∣ m) (hr7 : σ 1 (7 ^ N.factorization 7) = 57)
    (hx : x.Prime) (hxm : x ∣ m) (w : ℕ) :
    σ 1 (x ^ N.factorization x) ≠ 13 ^ w * 19 := by
  have h13 : Nat.Prime 13 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  intro hrx
  have h19x : 19 ∣ ordCompl[13] (σ 1 (x ^ N.factorization x)) := by
    apply eist_cofactor_dvd_of_ne h19 (by decide)
    rw [hrx]
    exact dvd_mul_left 19 (13 ^ w)
  have h19c : 19 ∣ ordCompl[13] (σ 1 (7 ^ N.factorization 7)) := by
    apply eist_cofactor_dvd_of_ne h19 (by decide)
    rw [hr7]
    norm_num
  have hx7 : x = 7 := by
    by_contra hne
    have hcop : Nat.gcd (ordCompl[13] (σ 1 (x ^ N.factorization x)))
        (ordCompl[13] (σ 1 (7 ^ N.factorization 7))) = 1 :=
      coprime_ordCompl_sigma_of_squarefree_eulerIndex h h13 hN hqm hJ hx hxm h7 h7m hne
    exact (by norm_num : ¬ (19 : ℕ) ∣ 1) (hcop ▸ Nat.dvd_gcd h19x h19c)
  subst x
  have h3prod : 3 ∣ 13 ^ w * 19 := by
    rw [← hrx, hr7]
    norm_num
  have h3 := (Nat.prime_three.dvd_mul.mp h3prod).resolve_left
    (eist_prime_dvd_thirteen_pow Nat.prime_three (by decide))
  exact (by norm_num : ¬ (3 : ℕ) ∣ 19) h3

private lemma eist_seven_dvd_b {N a m b u : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hqm : ¬ 13 ∣ m)
    (hT : σ 1 (13 ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex 13 a m)) (hσ : σ 1 (13 ^ a) = 2 * (b ^ 2 * u)) : 7 ∣ b := by
  have h13 : Nat.Prime 13 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  obtain ⟨hm, -, ha, -⟩ := EqSupport.euler_frame h h13 hN hqm
  have hmul := eq_mul_of_squarefree_eulerIndex h h13 hN hqm hT hu hJ
  by_contra h7b
  have h7u := (eist_dvd_b_or_u h7 (by decide) hσ (eist_seven_dvd_sigma ha)).resolve_left h7b
  have h7m : 7 ∣ m := hmul.symm ▸ h7u.mul_right b
  have hr7 : σ 1 (7 ^ N.factorization 7) = 57 := by
    calc
      _ = 7 ^ 2 + 7 + 1 :=
        (sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex h h13 hN hqm hT hu hJ h7 h7u h7b).2
      _ = 57 := by norm_num
  let c (x : ℕ) := ordCompl[13] (σ 1 (x ^ N.factorization x))
  have hprod : (∏ x ∈ m.primeFactors, c x) = u :=
    (prod_ordCompl_sigma_eq_eulerIndex h h13 hN hqm).trans
      (eulerIndex_eq_of_squarefree_eulerIndex h h13 hN hqm hT hu hJ)
  have h19c : 19 ∣ c 7 := by
    change 19 ∣ ordCompl[13] (σ 1 (7 ^ N.factorization 7))
    apply eist_cofactor_dvd_of_ne h19 (by decide)
    rw [hr7]
    norm_num
  have hc7u : c 7 ∣ u :=
    hprod ▸ eist_factor_dvd c (Nat.mem_primeFactors.mpr ⟨h7, h7m, hm⟩)
  have h19u := h19c.trans hc7u
  have h19m : 19 ∣ m := hmul.symm ▸ h19u.mul_right b
  have h19sig : 19 ∣ σ 1 (13 ^ a) := by
    rw [hσ]
    exact (h19u.mul_left (b ^ 2)).mul_left 2
  have h9 := eist_nine_dvd_sigma h19sig
  rw [hσ] at h9
  have h3b := eist_three_dvd_of_nine_dvd hu h9
  have hc := eist_protected_budget (W := {19}) h hN hqm hT hu hJ (by
    intro L hL
    rw [Finset.mem_singleton.mp hL]
    exact ⟨h19, h19m, eist_impure_row h hN hqm h19 h19m (by decide),
      fun x hx hxm w => eist_nineteen_row_obstruction h hN hqm hJ h7m hr7 hx hxm w⟩)
  exact (hc.2 (by decide)).2 h3b

private lemma eist_large_dvd_sigma {a b u : ℕ} (h7b : 7 ∣ b)
    (hσ : σ 1 (13 ^ a) = 2 * (b ^ 2 * u)) : 29 * 22079 ∣ σ 1 (13 ^ a) := by
  have h13 : Nat.Prime 13 := by norm_num
  have h49 : 49 ∣ σ 1 (13 ^ a) := by
    rw [hσ]
    have hd : 49 ∣ b ^ 2 := pow_dvd_pow_of_dvd h7b 2
    exact (hd.mul_right u).mul_left 2
  have hshort := eist_short_row_dvd (t := 14) h13 (by decide) (eist_fourteen_dvd_length h49)
  exact eist_large_divisors.trans hshort

private lemma eist_sixty_one_dvd_sigma {a : ℕ} (h3 : 3 ∣ σ 1 (13 ^ a)) :
    61 ∣ σ 1 (13 ^ a) := by
  have h13 : Nat.Prime 13 := by norm_num
  have h3len : 3 ∣ a + 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h3
    rw [eist_sigma_cast_of_one h13 (by decide : (13 : ZMod 3) = 1) a] at hz
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hshort := eist_short_row_dvd (t := 3) h13 (by decide) h3len
  have hd : 61 ∣ σ 1 (13 ^ 2) := by
    rw [sigma_prime_sq h13]
    norm_num [phi3]
  exact hd.trans hshort

/-- An odd perfect number with special prime `13` does not have a squarefree Euler index.
No published source was checked; novelty not verified. -/
theorem not_squarefree_eulerIndex_of_special_eq_thirteen {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hqm : ¬ 13 ∣ m) :
    ¬ Squarefree (eulerIndex 13 a m) := by
  intro hJ
  have h13 : Nat.Prime 13 := by norm_num
  obtain ⟨b, u, hT, hu⟩ := eist_sq_mul_squarefree (σ 1 (13 ^ a) / 2)
  have hmul := eq_mul_of_squarefree_eulerIndex h h13 hN hqm hT hu hJ
  have hσ : σ 1 (13 ^ a) = 2 * (b ^ 2 * u) := by
    rw [eist_even_half h h13 hN hqm, hT]
  have h7b := eist_seven_dvd_b h hN hqm hT hu hJ hσ
  have hdlarge := eist_large_dvd_sigma h7b hσ
  have h29 : Nat.Prime 29 := by norm_num
  have h22079 := eist_prime_22079
  have h29m := eist_prime_dvd_m h29 (by decide) hσ hmul ((dvd_mul_right 29 22079).trans hdlarge)
  have h22079m :=
    eist_prime_dvd_m h22079 (by decide) hσ hmul ((dvd_mul_left 22079 29).trans hdlarge)
  let isProtected (L : ℕ) : Prop :=
    L.Prime ∧ L ∣ m ∧ ordCompl[13] (σ 1 (L ^ N.factorization L)) ≠ 1 ∧
      ∀ x, x.Prime → x ∣ m → ∀ w, σ 1 (x ^ N.factorization x) ≠ 13 ^ w * L
  have hp29 : isProtected 29 := by
    refine ⟨h29, h29m, eist_impure_row h hN hqm h29 h29m (by decide), ?_⟩
    intro x hx hxm w
    exact eist_row_ne_twenty_nine (w := w) hx (eist_row_data h hN hqm hx hxm).1
  have hp22079 : isProtected 22079 := by
    refine ⟨h22079, h22079m, eist_impure_row h hN hqm h22079 h22079m (by decide), ?_⟩
    intro x hx hxm w
    exact eist_row_ne_twenty_two_thousand_seventy_nine (w := w)
      hx (eist_row_data h hN hqm hx hxm).1 h22079
  have hc2 := eist_protected_budget (W := {29, 22079}) h hN hqm hT hu hJ (by
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · exact hp29
    · exact hp22079)
  have hcard2 : 0 < ({29, 22079} : Finset ℕ).card := by decide
  have h3u := (hc2.2 hcard2).1
  have h3sig : 3 ∣ σ 1 (13 ^ a) := by
    rw [hσ]
    exact (h3u.mul_left (b ^ 2)).mul_left 2
  have h61 : Nat.Prime 61 := by norm_num
  have h61m := eist_prime_dvd_m h61 (by decide) hσ hmul (eist_sixty_one_dvd_sigma h3sig)
  have hp61 : isProtected 61 := by
    refine ⟨h61, h61m, eist_impure_row h hN hqm h61 h61m (by decide), ?_⟩
    exact fun _ hx _ w => sigma_prime_pow_ne_thirteen_pow_mul_sixty_one (w := w) hx
  have hc3 := eist_protected_budget (W := {29, 22079, 61}) h hN hqm hT hu hJ (by
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl
    · exact hp29
    · exact hp22079
    · exact hp61)
  have hcard3 : ({29, 22079, 61} : Finset ℕ).card = 3 := by decide
  exact (by decide : ¬ (3 : ℕ) ≤ 2) (hcard3 ▸ hc3.1)

/-- A squarefree Euler index needs a special prime `q ≥ 37`.
No published source was checked; novelty not verified. -/
theorem thirty_seven_le_special_of_squarefree_eulerIndex {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) :
    37 ≤ q := by
  by_contra hlt
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hq2 := hq.two_le
  have hc : q = 5 ∨ q = 9 ∨ q = 13 ∨ q = 17 ∨ q = 21 ∨ q = 25 ∨ q = 29 ∨ q = 33 := by
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := forty_one_le_special_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hJ (by decide)
    omega
  · exact (by norm_num : ¬ Nat.Prime 9) hq
  · exact not_squarefree_eulerIndex_of_special_eq_thirteen h hN hqm hJ
  · have := forty_one_le_special_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hJ (by decide)
    omega
  · exact (by norm_num : ¬ Nat.Prime 21) hq
  · exact (by norm_num : ¬ Nat.Prime 25) hq
  · have := forty_one_le_special_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hJ (by decide)
    omega
  · exact (by norm_num : ¬ Nat.Prime 33) hq

end OddPerfect

#print axioms OddPerfect.eq_three_of_sigma_prime_pow_eq_thirteen_pow
#print axioms OddPerfect.sigma_prime_pow_ne_thirteen_pow_mul_sixty_one
#print axioms OddPerfect.not_squarefree_eulerIndex_of_special_eq_thirteen
#print axioms OddPerfect.thirty_seven_le_special_of_squarefree_eulerIndex
