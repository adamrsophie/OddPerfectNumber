import OddPerfect.SpecialHalfSquareLoneReceivers
import OddPerfect.SpecialHalfSquareFermatRows
import OddPerfect.SpecialHalfSquareExcess
import OddPerfect.CoreExponentWindow

/-!
# Half the special divisor sum: the cofactor h prime to 3

Setting: N = q^a m^2 odd perfect with special prime q, σ(q^a)/2 = b^2 u with u squarefree,
h = m/(u b), n = (a + 1)/2. If 3 ∤ h and m ≤ q^a, then q^a < 3538944 b^28
(`SpecialHalfSquareLoneReceivers`). If moreover b ∣ a + 1, then b ≤ n, b is neither 1 nor a
prime ≤ 13 (`SpecialHalfSquareExcess`), q ≥ 13 and a ≥ 5; this leaves n ≤ 19, and a finite
check leaves b = 9, a = 17, q ∈ {17, 53, 89}, where two primes r ≡ 1 mod 3 of u outside b h
contradict the bound of one such prime when 3 ∤ h. So on the branch 3 ∤ h forces b ∤ a + 1,
and then a prime p of b has p^(2 v_p(b) - 1) ∤ (a + 1)/2, hence p^2 ∣ q^(p-1) - 1
(`SpecialHalfSquareFermatRows`).
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma stc_sigma_mul_add_one {q : ℕ} (hq : q.Prime) (a : ℕ) :
    (q - 1) * σ 1 (q ^ a) + 1 = q ^ (a + 1) := by
  have hpred : q - 1 + 1 = q := by have := hq.one_lt; omega
  induction a with
  | zero =>
    rw [sigma_one_apply_prime_pow hq]
    simp [hpred]
  | succ a ih =>
    have hs : σ 1 (q ^ (a + 1)) = σ 1 (q ^ a) + q ^ (a + 1) := by
      rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ _ (a + 1),
        ← sigma_one_apply_prime_pow hq]
    calc
      (q - 1) * σ 1 (q ^ (a + 1)) + 1
          = (q - 1) * q ^ (a + 1) + ((q - 1) * σ 1 (q ^ a) + 1) := by
              rw [hs, mul_add]
              ac_rfl
      _ = ((q - 1) + 1) * q ^ (a + 1) := by rw [ih, add_mul, one_mul]
      _ = q ^ (a + 1 + 1) := by rw [hpred, pow_succ q (a + 1), mul_comm]

private lemma stc_sigma_eq {q a : ℕ} (hq : q.Prime) :
    σ 1 (q ^ a) = (q ^ (a + 1) - 1) / (q - 1) := by
  have hmul : q ^ (a + 1) - 1 = σ 1 (q ^ a) * (q - 1) := by
    rw [← stc_sigma_mul_add_one hq a, Nat.add_sub_cancel, mul_comm]
  have hpos : 0 < q - 1 := by have := hq.one_lt; omega
  exact (Nat.div_eq_of_eq_mul_left hpos hmul).symm

private lemma stc_growth (n : ℕ) (hn : 21 ≤ n) :
    3538944 * n ^ 28 < (13 : ℕ) ^ (2 * n - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 21 + j := ⟨n - 21, by omega⟩
  clear hn
  induction j with
  | zero => decide
  | succ j ih =>
    let t := 21 + j
    change 3538944 * (t + 1) ^ 28 < (13 : ℕ) ^ (2 * (t + 1) - 1)
    change 3538944 * t ^ 28 < (13 : ℕ) ^ (2 * t - 1) at ih
    have hs : (21 : ℕ) ^ 28 * (t + 1) ^ 28 ≤ 21 ^ 28 * (169 * t ^ 28) := calc
      _ = (21 * (t + 1)) ^ 28 := by rw [mul_pow]
      _ ≤ (22 * t) ^ 28 := Nat.pow_le_pow_left (by dsimp only [t]; omega) 28
      _ = 22 ^ 28 * t ^ 28 := mul_pow _ _ _
      _ ≤ (169 * 21 ^ 28) * t ^ 28 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [mul_assoc, mul_left_comm 169]
    have hstep : (t + 1) ^ 28 ≤ 169 * t ^ 28 := by
      by_contra hh
      exact (not_lt_of_ge hs) (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hh) (by decide))
    calc
      3538944 * (t + 1) ^ 28 ≤ 3538944 * (169 * t ^ 28) := Nat.mul_le_mul_left _ hstep
      _ = 169 * (3538944 * t ^ 28) := mul_left_comm 3538944 169 _
      _ < 169 * 13 ^ (2 * t - 1) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 13 ^ (2 * t - 1) * 13 ^ 2 := mul_comm (169 : ℕ) _
      _ = _ := by
        rw [← pow_add, show (2 * t - 1) + 2 = 2 * (t + 1) - 1 by dsimp only [t]; omega]

private lemma stc_small_pairs {n b : ℕ} (hn19 : n ≤ 19)
    (hnodd : n % 2 = 1) (hbodd : Odd b) (hble : b ≤ n) (hbn : b ∣ n)
    (hsmall : ¬ (b = 1 ∨ (b.Prime ∧ b ≤ 13))) :
    (n = 9 ∧ b = 9) ∨ (n = 15 ∧ b = 15) ∨ (n = 17 ∧ b = 17) ∨ (n = 19 ∧ b = 19) := by
  have hb2 := Nat.odd_iff.mp hbodd
  have hb19 := hble.trans hn19
  have hbs : b = 9 ∨ b = 15 ∨ b = 17 ∨ b = 19 := by
    interval_cases b <;> first
      | omega
      | exact (hsmall (by decide)).elim
  rw [Nat.dvd_iff_mod_eq_zero] at hbn
  rcases hbs with rfl | rfl | rfl | rfl <;> omega

private lemma stc_q_lt {q a b c : ℕ} (hbound : q ^ a < 3538944 * b ^ 28)
    (hcut : 3538944 * b ^ 28 ≤ c ^ a) : q < c := by
  by_contra hc
  exact (not_lt_of_ge (hcut.trans (Nat.pow_le_pow_left (le_of_not_gt hc) a))) hbound

private lemma stc_candidates {q a b : ℕ} (hq : q.Prime) (hq13 : 13 ≤ q) (hq4 : q % 4 = 1)
    (hab : (a = 17 ∧ b = 9) ∨ (a = 29 ∧ b = 15) ∨
      (a = 33 ∧ b = 17) ∨ (a = 37 ∧ b = 19))
    (hbound : q ^ a < 3538944 * b ^ 28) (hd : b ^ 2 ∣ σ 1 (q ^ a) / 2) :
    a = 17 ∧ b = 9 ∧ (q = 17 ∨ q = 53 ∨ q = 89) := by
  rw [stc_sigma_eq hq, Nat.dvd_iff_mod_eq_zero] at hd
  obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 1 := ⟨q / 4, by omega⟩
  have hk3 : 3 ≤ k := by omega
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hq91 : q < 91 := stc_q_lt hbound (by decide)
    have hk22 : k ≤ 22 := by omega
    rw [hk] at hd ⊢
    interval_cases k <;> first | decide | norm_num at hd
  · have hq23 : q < 23 := stc_q_lt hbound (by decide)
    have hk5 : k ≤ 5 := by omega
    rw [hk] at hd
    interval_cases k <;> norm_num at hd
  · have hq18 : q < 18 := stc_q_lt hbound (by decide)
    have hk4 : k ≤ 4 := by omega
    rw [hk] at hd
    interval_cases k <;> norm_num at hd
  · have hq15 : q < 15 := stc_q_lt hbound (by decide)
    have hk3' : k ≤ 3 := by omega
    rw [hk] at hd
    interval_cases k
    norm_num at hd

private lemma stc_no_receivers {u k r s : ℕ} (hu0 : u ≠ 0) (hk : 0 < k) (hk18 : k < 18)
    (hc : (u.primeFactors.filter (fun t => t % 3 = 1 ∧ ¬ t ∣ 9 * k)).card ≤ 1)
    (hr : r.Prime ∧ r % 3 = 1 ∧ 18 ≤ r ∧ ¬ r ∣ 81)
    (hs : s.Prime ∧ s % 3 = 1 ∧ 18 ≤ s ∧ ¬ s ∣ 81)
    (hrs : r ≠ s) (hrt : r ∣ 81 * u) (hst : s ∣ 81 * u) : False := by
  let F := u.primeFactors.filter (fun t => t % 3 = 1 ∧ ¬ t ∣ 9 * k)
  have hmem (t : ℕ) (ht : t.Prime ∧ t % 3 = 1 ∧ 18 ≤ t ∧ ¬ t ∣ 81)
      (htT : t ∣ 81 * u) : t ∈ F := by
    obtain ⟨htp, ht3, ht18, ht81⟩ := ht
    have htu := ((Nat.Prime.dvd_mul htp).mp htT).resolve_left ht81
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨htp, htu, hu0⟩, ht3, ?_⟩
    intro hd
    rcases (Nat.Prime.dvd_mul htp).mp hd with hd9 | hdk
    · have := Nat.le_of_dvd (by decide : 0 < (9 : ℕ)) hd9
      omega
    · have := Nat.le_of_dvd hk hdk
      omega
  have hsub : ({r, s} : Finset ℕ) ⊆ F := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ht | ht
    · exact ht.symm ▸ hmem r hr hrt
    · exact ht.symm ▸ hmem s hs hst
  have hrs' : r ∉ ({s} : Finset ℕ) := fun hrmem => hrs (Finset.mem_singleton.mp hrmem)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hrs', Finset.card_singleton] at hcard
  change F.card ≤ 1 at hc
  omega

/-- If `3 ∤ m / (u * b)` and `b ∣ a + 1`, then `q ^ a < m`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_not_three_dvd_cofactor_of_dvd_succ {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (h3 : ¬ 3 ∣ m / (u * b))
    (hb : b ∣ a + 1) :
    q ^ a < m := by
  by_contra hlt
  have hle : m ≤ q ^ a := le_of_not_gt hlt
  obtain ⟨hm, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have h4 := special_mod_four h hq (hqa ▸ ha)
  rw [hqa] at h4
  obtain ⟨hq4, ha4⟩ := h4
  have hq13 := thirteen_le_special_of_le_special_pow h hq hN hqm hle
  have ha5 := five_le_special_exponent_of_le_special_pow h hq hN hqm hle
  have hsmall : ¬ (b = 1 ∨ (b.Prime ∧ b ≤ 13)) :=
    fun hs => hlt (special_pow_lt_of_half_sigma_eq_of_small h hq hN hqm hT hu hs)
  have hbound := special_pow_lt_of_not_three_dvd_cofactor_of_le_special_pow h hq hN hqm hT hu h3 hle
  have hdiv := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hmo : Odd m := h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)
  have hbodd : Odd b := hmo.of_dvd_nat ((dvd_mul_left b u).trans hdiv)
  let n := (a + 1) / 2
  have h2n : a + 1 = 2 * n := by dsimp only [n]; omega
  have hnodd : n % 2 = 1 := by dsimp only [n]; omega
  have hn3 : 3 ≤ n := by omega
  have hbn : b ∣ n := (Nat.coprime_two_right.mpr hbodd).dvd_of_dvd_mul_left (h2n ▸ hb)
  have hble := Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < (3 : ℕ)) hn3) hbn
  have hn19 : n ≤ 19 := by
    by_contra hnot
    have hn21 : 21 ≤ n := by omega
    have hae : a = 2 * n - 1 := by omega
    have hp : (13 : ℕ) ^ (2 * n - 1) ≤ q ^ a := by
      rw [← hae]
      exact Nat.pow_le_pow_left hq13 a
    have hbnd : q ^ a < 3538944 * n ^ 28 :=
      hbound.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hble 28))
    exact (not_lt_of_ge hp) (hbnd.trans (stc_growth n hn21))
  have hab : (a = 17 ∧ b = 9) ∨ (a = 29 ∧ b = 15) ∨
      (a = 33 ∧ b = 17) ∨ (a = 37 ∧ b = 19) := by
    rcases stc_small_pairs hn19 hnodd hbodd hble hbn hsmall with
      ⟨hn, hb'⟩ | ⟨hn, hb'⟩ | ⟨hn, hb'⟩ | ⟨hn, hb'⟩ <;> omega
  have hd : b ^ 2 ∣ σ 1 (q ^ a) / 2 := hT.symm ▸ dvd_mul_right (b ^ 2) u
  obtain ⟨rfl, rfl, hqs⟩ := stc_candidates hq hq13 hq4 hab hbound hd
  have hk18 : m / (u * 9) < 18 := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  have hc := (card_receivers_le_eulerIndex h hq hN hqm hT hu).trans
    (eulerIndex_factorization_three_le_one_of_not_three_dvd h hq hN hqm hT hu h3)
  have hmul : m = u * 9 * (m / (u * 9)) := (Nat.mul_div_cancel' hdiv).symm
  have hprod0 : u * 9 * (m / (u * 9)) ≠ 0 := hmul ▸ hm
  obtain ⟨hu90, hk0⟩ := mul_ne_zero_iff.mp hprod0
  have hu0 := (mul_ne_zero_iff.mp hu90).1
  have hk := Nat.pos_of_ne_zero hk0
  have hhalf : (q ^ (17 + 1) - 1) / (q - 1) / 2 = 81 * u := by
    rw [stc_sigma_eq hq, show (9 : ℕ) ^ 2 = 81 by norm_num] at hT
    exact hT
  rcases hqs with rfl | rfl | rfl
  · refine stc_no_receivers (r := 19) (s := 307) hu0 hk hk18 hc
      (by decide) ⟨by norm_num, by decide, by decide, by decide⟩ (by decide) ?_ ?_ <;>
      (rw [Nat.dvd_iff_mod_eq_zero, ← hhalf]; norm_num)
  · refine stc_no_receivers (r := 19) (s := 37) hu0 hk hk18 hc
      (by decide) (by decide) (by decide) ?_ ?_ <;>
      (rw [Nat.dvd_iff_mod_eq_zero, ← hhalf]; norm_num)
  · refine stc_no_receivers (r := 19) (s := 73) hu0 hk hk18 hc
      (by decide) (by decide) (by decide) ?_ ?_ <;>
      (rw [Nat.dvd_iff_mod_eq_zero, ← hhalf]; norm_num)

/-- If `3 ∤ m / (u * b)` and `m ≤ q ^ a`, then some prime `p ∣ b` has
`p ^ (2 * v_p(b) - 1) ∤ (a + 1) / 2` and is a Wieferich prime to base `q`.
No published source was checked; novelty not verified. -/
theorem exists_wieferich_of_not_three_dvd_cofactor_of_le_special_pow {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (h3 : ¬ 3 ∣ m / (u * b))
    (hle : m ≤ q ^ a) :
    ∃ p, p.Prime ∧ p ∣ b ∧ ¬ p ^ (2 * b.factorization p - 1) ∣ (a + 1) / 2 ∧
      p ^ 2 ∣ q ^ (p - 1) - 1 := by
  by_contra hnone
  obtain ⟨hm, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have ha2 := Nat.odd_iff.mp ha
  have hn : (a + 1) / 2 ≠ 0 := by omega
  have hdiv := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hdiv
    exact hm (Nat.eq_zero_of_zero_dvd hdiv)
  have hbn : b ∣ (a + 1) / 2 := by
    apply (Nat.factorization_le_iff_dvd hb0 hn).mp
    intro p
    by_cases hp : p ∈ b.primeFactors
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have hpb := Nat.dvd_of_mem_primeFactors hp
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
      have hpos := Nat.pos_of_ne_zero hp
      have hd : p ^ (2 * b.factorization p - 1) ∣ (a + 1) / 2 := by
        by_contra hnd
        have hw := (sq_dvd_of_not_pow_dvd_half_succ
          (w := 0) (c := σ 1 (p ^ N.factorization p))
          h hq hN hqm hT hpp hpb (by simp) hnd).1
        exact hnone ⟨p, hpp, hpb, hnd, hw⟩
      have hv := (Nat.Prime.pow_dvd_iff_le_factorization hpp hn).mp hd
      change b.factorization p ≤ ((a + 1) / 2).factorization p
      omega
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
      rw [hp]
      exact Nat.zero_le _
  have hba : b ∣ a + 1 := hbn.trans ⟨2, by omega⟩
  exact (not_lt_of_ge hle) (special_pow_lt_of_not_three_dvd_cofactor_of_dvd_succ
    h hq hN hqm hT hu h3 hba)

end OddPerfect

#print axioms OddPerfect.special_pow_lt_of_not_three_dvd_cofactor_of_dvd_succ
#print axioms OddPerfect.exists_wieferich_of_not_three_dvd_cofactor_of_le_special_pow
