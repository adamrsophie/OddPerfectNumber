import OddPerfect.IndexCoreLayerSet
import OddPerfect.SpecialThirteenDeep
import OddPerfect.LowerBoundTwo

/-!
# The index core: the bound `N^11 < (2 D)^34` when `m ≤ q^a`

Setting: `N = q^a m^2` odd perfect with special prime `q`, `D` the index core and
`c = v_q(σ(D))`. If `m ≤ q^a` then `34 (a − c) < a`, hence `33 a < 34 c` and
`N^11 < (2 D)^34`. The module `IndexCoreSharp` has `13 a < 14 c` and `N^13 < (2 D)^42` under
the same hypothesis; the inequalities here imply those.

Cases. The hypothesis forces `q ≥ 13` and `q ≠ 17`, so `q` is 13, 29 or at least 37. For
`q ≥ 37` the inequality `(q − 2)(a − c) < a` of `IndexCoreSharp` is enough. For `q = 29` and
`a − c = 1` the bound `10^150 < N` of `LowerBoundTwo` gives `a ≥ 35`; for `a − c ≥ 2` the
ranked product of `PeelLayers` is enough. For `q = 13` the row with `13^2049` of
`SpecialThirteenDeep` gives `c ≥ 2049`, which settles `a − c ≤ 62`; for `a − c ≥ 63` the
layers are distinct numbers that are 1 modulo 26 and a prime raised to an odd exponent.
Exactly 63 such numbers are at most 6163 (27 is one of them); for every other number
`26 i + 1` up to 6163 a table gives a square root or two coprime divisors above 1, and the
kernel evaluates the table.

Branch results: the hypothesis `m ≤ q^a` is an assumption, and the inequality `q^a < m` is
not proved for a general special prime. Statements about a hypothetical odd perfect number;
nothing is excluded. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- The 63 numbers up to 6163 that are 1 modulo 26 and a prime raised to an odd exponent. -/
private def ilr_cand : List ℕ :=
  [27, 53, 79, 131, 157, 313, 443, 521, 547, 599, 677, 859, 911, 937, 1093, 1171, 1223, 1249,
  1301, 1327, 1483, 1613, 1847, 1873, 1951, 2003, 2029, 2081, 2237, 2341, 2393, 2549, 2731, 2861,
  2887, 2939, 3121, 3251, 3329, 3407, 3433, 3511, 3719, 3797, 3823, 4057, 4421, 4447, 4603, 4733,
  4759, 4889, 4967, 4993, 5227, 5279, 5591, 5669, 5851, 5903, 5981, 6007, 6163]

/-- For every other number `n = 26 i + 1` up to 6163 an entry `(n, r, s)`: either `s = 0` and
`n = r^2`, or `r` and `s` are coprime divisors of `n` above 1. -/
private def ilr_excl : List (ℕ × ℕ × ℕ) :=
  [(105, 3, 5), (183, 3, 61), (209, 11, 19), (235, 5, 47), (261, 3, 29), (287, 7, 41),
  (339, 3, 113), (365, 5, 73), (391, 17, 23), (417, 3, 139), (469, 7, 67), (495, 3, 5),
  (573, 3, 191), (625, 25, 0), (651, 3, 7), (703, 19, 37), (729, 27, 0), (755, 5, 151),
  (781, 11, 71), (807, 3, 269), (833, 7, 17), (885, 3, 5), (963, 3, 107), (989, 23, 43),
  (1015, 5, 7), (1041, 3, 347), (1067, 11, 97), (1119, 3, 373), (1145, 5, 229), (1197, 3, 7),
  (1275, 3, 5), (1353, 3, 11), (1379, 7, 197), (1405, 5, 281), (1431, 3, 53), (1457, 31, 47),
  (1509, 3, 503), (1535, 5, 307), (1561, 7, 223), (1587, 3, 23), (1639, 11, 149), (1665, 3, 5),
  (1691, 19, 89), (1717, 17, 101), (1743, 3, 7), (1769, 29, 61), (1795, 5, 359), (1821, 3, 607),
  (1899, 3, 211), (1925, 5, 7), (1977, 3, 659), (2055, 3, 5), (2107, 7, 43), (2133, 3, 79),
  (2159, 17, 127), (2185, 5, 19), (2211, 3, 11), (2263, 31, 73), (2289, 3, 7), (2315, 5, 463),
  (2367, 3, 263), (2419, 41, 59), (2445, 3, 5), (2471, 7, 353), (2497, 11, 227), (2523, 3, 29),
  (2575, 5, 103), (2601, 51, 0), (2627, 37, 71), (2653, 7, 379), (2679, 3, 19), (2705, 5, 541),
  (2757, 3, 919), (2783, 11, 23), (2809, 53, 0), (2835, 3, 5), (2913, 3, 971), (2965, 5, 593),
  (2991, 3, 997), (3017, 7, 431), (3043, 17, 179), (3069, 3, 11), (3095, 5, 619),
  (3147, 3, 1049), (3173, 19, 167), (3199, 7, 457), (3225, 3, 5), (3277, 29, 113),
  (3303, 3, 367), (3355, 5, 11), (3381, 3, 7), (3459, 3, 1153), (3485, 5, 17), (3537, 3, 131),
  (3563, 7, 509), (3589, 37, 97), (3615, 3, 5), (3641, 11, 331), (3667, 19, 193),
  (3693, 3, 1231), (3745, 5, 7), (3771, 3, 419), (3849, 3, 1283), (3875, 5, 31), (3901, 47, 83),
  (3927, 3, 7), (3953, 59, 67), (3979, 23, 173), (4005, 3, 5), (4031, 29, 139), (4083, 3, 1361),
  (4109, 7, 587), (4135, 5, 827), (4161, 3, 19), (4187, 53, 79), (4213, 11, 383), (4239, 3, 157),
  (4265, 5, 853), (4291, 7, 613), (4317, 3, 1439), (4343, 43, 101), (4369, 17, 257),
  (4395, 3, 5), (4473, 3, 7), (4499, 11, 409), (4525, 5, 181), (4551, 3, 37), (4577, 23, 199),
  (4629, 3, 1543), (4655, 5, 7), (4681, 31, 151), (4707, 3, 523), (4785, 3, 5), (4811, 17, 283),
  (4837, 7, 691), (4863, 3, 1621), (4915, 5, 983), (4941, 3, 61), (5019, 3, 7), (5045, 5, 1009),
  (5071, 11, 461), (5097, 3, 1699), (5123, 47, 109), (5149, 19, 271), (5175, 3, 5),
  (5201, 7, 743), (5253, 3, 17), (5305, 5, 1061), (5331, 3, 1777), (5357, 11, 487),
  (5383, 7, 769), (5409, 3, 601), (5435, 5, 1087), (5461, 43, 127), (5487, 3, 31),
  (5513, 37, 149), (5539, 29, 191), (5565, 3, 5), (5617, 41, 137), (5643, 3, 11), (5695, 5, 17),
  (5721, 3, 1907), (5747, 7, 821), (5773, 23, 251), (5799, 3, 1933), (5825, 5, 233),
  (5877, 3, 653), (5929, 77, 0), (5955, 3, 5), (6033, 3, 2011), (6059, 73, 83), (6085, 5, 1217),
  (6111, 3, 7), (6137, 17, 19)]

private lemma ilr_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  calc
    (∑ i ∈ Finset.range (2 + 1), p ^ i) = 1 + p + p ^ 2 := by
      norm_num [Finset.sum_range_succ]
    _ = p ^ 2 + p + 1 := by ac_rfl

/-- A power of a prime other than three that divides an exact square row's divisor sum
has exponent at most the valuation of the index core's divisor sum at that prime.
No published source was checked; novelty not verified. -/
theorem le_factorization_sigma_indexCore_of_square_row {N q p V : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hq3 : q ≠ 3) (hp : p.Prime) (he : N.factorization p = 2)
    (hd : q ^ V ∣ p ^ 2 + p + 1) : V ≤ (σ 1 (indexCore N q)).factorization q := by
  by_cases hV : V = 0
  · rw [hV]
    exact Nat.zero_le _
  have hqd := (dvd_pow_self q hV).trans hd
  have hpq : p ≠ q := by
    intro hpq
    subst p
    have hsum : q ∣ q ^ 2 + q := ⟨q + 1, by ring⟩
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hsum).mp hqd))
  have hpN : p ∣ N := (hp.dvd_iff_one_le_factorization h.ne_zero).mpr (by rw [he]; decide)
  have hmem : p ∈ N.primeFactors.erase q :=
    Finset.mem_erase.mpr ⟨hpq, Nat.mem_primeFactors.mpr ⟨hp, hpN, h.ne_zero⟩⟩
  have hqnd : ¬ q ∣ 3 := fun hdiv =>
    hq3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp hdiv)
  have ht : ordCompl[q] (3 : ℕ) = 3 := by
    rw [Nat.factorization_eq_zero_of_not_dvd hqnd, pow_zero, Nat.div_one]
  have hrow : σ 1 (p ^ (ordCompl[q] (N.factorization p + 1) - 1)) = p ^ 2 + p + 1 := by
    rw [he]
    change σ 1 (p ^ (ordCompl[q] (3 : ℕ) - 1)) = _
    rw [ht]
    exact ilr_sigma_sq hp
  have hdiv : σ 1 (p ^ (ordCompl[q] (N.factorization p + 1) - 1)) ∣
      σ 1 (indexCore N q) := by
    rw [sigma_indexCore_rows]
    exact Finset.dvd_prod_of_mem _ hmem
  rw [hrow] at hdiv
  exact (hq.pow_dvd_iff_le_factorization (sigma_pos 1 _ (indexCore_ne_zero N q)).ne').mp
    (hd.trans hdiv)

private lemma ilr_special_factorization {N q a m : ℕ} (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : N.factorization q = a := by
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
    Finsupp.smul_apply, hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqm]
  simp

private lemma ilr_val_le {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : (σ 1 (indexCore N q)).factorization q ≤ a := by
  have he := special_exponent_eq_add_sum h hq hN hqm
  omega

private lemma ilr_le_special_cube {N q a m : ℕ}
    (hN : N = q ^ a * m ^ 2) (hle : m ≤ q ^ a) : N ≤ q ^ (3 * a) := by
  rw [hN, show 3 * a = a + 2 * a by ring, pow_add, mul_comm 2 a, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)

private lemma ilr_rank_power {q A B P k d n : ℕ} (hq : 0 < q)
    (hA : 2 * q ^ (35 * d) < A ^ k) (hB : q ^ 35 ≤ B ^ k) (hP : A * B ^ n ≤ P) :
    2 * q ^ (35 * (d + n)) < P ^ k := by
  calc
    _ = (2 * q ^ (35 * d)) * (q ^ 35) ^ n := by
      rw [Nat.mul_add, pow_add, pow_mul q 35 n, mul_assoc]
    _ < A ^ k * (q ^ 35) ^ n := mul_lt_mul_of_pos_right hA (pow_pos (pow_pos hq _) _)
    _ ≤ A ^ k * (B ^ k) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _)
    _ = (A * B ^ n) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k n]
    _ ≤ _ := Nat.pow_le_pow_left hP _

private lemma ilr_sub_lt_of_rank_power {q a c P : ℕ} (hq : 1 < q) (hca : c ≤ a)
    (hlower : 2 * q ^ (35 * (a - c)) ≤ P) (hupper : q ^ c * P < 2 * q ^ (2 * a)) :
    34 * (a - c) < a := by
  have hm := (Nat.mul_le_mul_left (q ^ c) hlower).trans_lt hupper
  have he : q ^ c * (2 * q ^ (35 * (a - c))) = 2 * q ^ (c + 35 * (a - c)) := by
    rw [pow_add]
    ac_rfl
  rw [he] at hm
  have hexp := (Nat.pow_lt_pow_iff_right hq).mp
    (show q ^ (c + 35 * (a - c)) < q ^ (2 * a) by omega)
  omega

private lemma ilr_twenty_nine_small : (29 : ℕ) ^ 102 < 10 ^ 150 := by decide +kernel

private lemma ilr_twenty_nine_head : 2 * (29 : ℕ) ^ 70 < (59 * 117) ^ 28 := by
  decide +kernel

private lemma ilr_twenty_nine_tail : (29 : ℕ) ^ 35 < 117 ^ 28 := by decide +kernel

private lemma ilr_prod_twenty_nine (n : ℕ) :
    59 * 117 * 117 ^ n ≤ ∏ i ∈ Finset.Icc 1 (n + 2), (58 * i + 1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have hsplit : Finset.Icc (1 : ℕ) (n + 1 + 2) =
        insert (n + 1 + 2) (Finset.Icc 1 (n + 2)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 + 2 ∉ Finset.Icc 1 (n + 2) := by
      simp only [Finset.mem_Icc]
      omega
    change 59 * 117 * 117 ^ (n + 1) ≤ ∏ i ∈ Finset.Icc 1 (n + 1 + 2), (58 * i + 1)
    rw [hsplit, Finset.prod_insert hnot, pow_succ, ← mul_assoc]
    calc
      _ ≤ (∏ i ∈ Finset.Icc 1 (n + 2), (58 * i + 1)) * (58 * (n + 1 + 2) + 1) :=
        Nat.mul_le_mul ih (by omega)
      _ = _ := Nat.mul_comm _ _

private lemma ilr_rank_twenty_nine {b : ℕ} (hb : 2 ≤ b) :
    2 * (29 : ℕ) ^ (35 * b) < (∏ i ∈ Finset.Icc 1 b, (58 * i + 1)) ^ 28 := by
  have hr := ilr_rank_power (d := 2) (by decide : 0 < (29 : ℕ)) ilr_twenty_nine_head
    ilr_twenty_nine_tail.le (ilr_prod_twenty_nine (b - 2))
  rw [show 2 + (b - 2) = b by omega, show b - 2 + 2 = b by omega] at hr
  exact hr

private lemma ilr_cover : ∀ i < 237, (26 * (i + 1) + 1) ∈ ilr_cand ∨
    ∃ e ∈ ilr_excl, e.1 = 26 * (i + 1) + 1 ∧
      ((e.2.2 = 0 ∧ e.2.1 * e.2.1 = e.1) ∨
        (1 < e.2.1 ∧ 1 < e.2.2 ∧ Nat.gcd e.2.1 e.2.2 = 1 ∧ e.2.1 ∣ e.1 ∧
          e.2.2 ∣ e.1)) := by
  decide +kernel

private lemma ilr_prime_dvd_of_dvd_pow {p k r : ℕ} (hp : p.Prime)
    (hr : 1 < r) (hd : r ∣ p ^ k) : p ∣ r := by
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hj : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hr
    exact (Nat.lt_irrefl 1) hr
  exact dvd_pow_self p hj

private lemma ilr_layer_mem_or_ge {x : ℕ}
    (hx : x % 26 = 1 ∧ ∃ p k, p.Prime ∧ Odd k ∧ x = p ^ k) :
    x ∈ ilr_cand.toFinset ∨ 6163 ≤ x := by
  rcases le_or_gt 6163 x with hxlarge | hxsmall
  · exact Or.inr hxlarge
  left
  obtain ⟨hm, p, k, hp, hk, hpow⟩ := hx
  have hx1 : 1 < x := by rw [hpow]; exact Nat.one_lt_pow hk.pos.ne' hp.one_lt
  have hdiv := Nat.mod_add_div x 26
  have hx27 : 27 ≤ x := by omega
  let i := (x - 27) / 26
  have hi : i < 237 := by dsimp only [i]; omega
  have he : x = 26 * (i + 1) + 1 := by dsimp only [i]; omega
  rcases ilr_cover i hi with hc | ⟨e, -, hnum, hsquare | hcop⟩
  · rw [he]
    exact List.mem_toFinset.mpr hc
  · have hr : e.2.1 * e.2.1 = p ^ k := hsquare.2.trans (hnum.trans (he.symm.trans hpow))
    have hr0 : e.2.1 ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hr
      exact (pow_ne_zero k hp.ne_zero) hr.symm
    have hf := congrArg (fun n : ℕ => n.factorization p) hr
    change (e.2.1 * e.2.1).factorization p = (p ^ k).factorization p at hf
    rw [Nat.factorization_mul hr0 hr0, Finsupp.add_apply, hp.factorization_pow,
      Finsupp.single_eq_same] at hf
    obtain ⟨j, hj⟩ := hk
    omega
  · obtain ⟨hr, hs, hg, hdr, hds⟩ := hcop
    rw [hnum, ← he, hpow] at hdr hds
    have hd := Nat.dvd_gcd (ilr_prime_dvd_of_dvd_pow hp hr hdr)
      (ilr_prime_dvd_of_dvd_pow hp hs hds)
    rw [hg] at hd
    exact (hp.one_lt.ne' (Nat.dvd_one.mp hd)).elim

private lemma ilr_cand_nodup : ilr_cand.Nodup := by decide +kernel

private lemma ilr_cand_length : ilr_cand.length = 63 := by decide +kernel

private lemma ilr_cand_bounds : ∀ x ∈ ilr_cand, 0 < x ∧ x ≤ 6163 := by decide +kernel

private lemma ilr_thirteen_head : 2 * (13 : ℕ) ^ (35 * 63) < ilr_cand.prod ^ 12 := by
  decide +kernel

private lemma ilr_thirteen_tail : (13 : ℕ) ^ 35 < 6163 ^ 12 := by decide +kernel

private lemma ilr_rank_thirteen {L : Finset ℕ}
    (hL : ∀ x ∈ L, x % 26 = 1 ∧ ∃ p k, p.Prime ∧ Odd k ∧ x = p ^ k)
    (hb : 63 ≤ L.card) : 2 * (13 : ℕ) ^ (35 * L.card) < (∏ x ∈ L, x) ^ 12 := by
  have hC : ∀ x ∈ ilr_cand.toFinset, 0 < x ∧ x ≤ 6163 := fun x hx =>
    ilr_cand_bounds x (List.mem_toFinset.mp hx)
  have hcard : ilr_cand.toFinset.card = 63 := by
    rw [List.toFinset_card_of_nodup ilr_cand_nodup, ilr_cand_length]
  have hprod : (∏ x ∈ ilr_cand.toFinset, x) = ilr_cand.prod := by
    simpa using List.prod_toFinset (f := id) ilr_cand_nodup
  have hP := prod_mul_pow_card_sub_le_prod (L := L) hC
    (fun x hx => ilr_layer_mem_or_ge (hL x hx))
    (show ilr_cand.toFinset.card ≤ L.card by rw [hcard]; exact hb)
  rw [hcard, hprod] at hP
  have hr := ilr_rank_power (d := 63) (by decide : 0 < (13 : ℕ)) ilr_thirteen_head
    ilr_thirteen_tail.le hP
  rw [show 63 + (L.card - 63) = L.card by omega] at hr
  exact hr

/-- If the square root of the ordinary part is at most the special prime power, then
34 times the special exponent minus the core divisor sum valuation is less than the
special exponent, with subtraction performed before multiplication.
No published source was checked; novelty not verified. -/
theorem thirty_four_mul_sub_lt_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    34 * (a - (σ 1 (indexCore N q)).factorization q) < a := by
  have ha := SquareRowTable.odd_special_exponent h hq hN hqm
  by_cases hb0 : a - (σ 1 (indexCore N q)).factorization q = 0
  · rw [hb0, mul_zero]
    exact ha.pos
  have hq13 := thirteen_le_special_of_le_special_pow h hq hN hqm hle
  have hqa := ilr_special_factorization hq hN hqm
  have hq4 := (special_mod_four h hq (hqa ▸ ha)).1
  have hq17 : q ≠ 17 := by
    rintro rfl
    exact (not_lt_of_ge hle) (special_pow_lt_of_pred_two_pow (k := 4) h hq hN hqm (by decide))
  have hcases : q = 13 ∨ q = 29 ∨ 37 ≤ q := by
    by_cases hq37 : 37 ≤ q
    · exact Or.inr (Or.inr hq37)
    have hq36 : q ≤ 36 := by omega
    interval_cases q <;> first | omega | (norm_num at hq; done)
  have hca := ilr_val_le h hq hN hqm
  rcases hcases with rfl | rfl | hq37
  · let c := (σ 1 (indexCore N 13)).factorization 13
    change c ≤ a at hca
    change 34 * (a - c) < a
    by_cases hb : 63 ≤ a - c
    · obtain ⟨L, hcard, hmem, hmass⟩ :=
        exists_layer_finset_lt_of_le_special_pow h hq hN hqm hle
      change L.card = a - c at hcard
      change 13 ^ c * (∏ x ∈ L, x) ^ 12 < 2 * 13 ^ (2 * a) at hmass
      have hlower := ilr_rank_thirteen hmem (by rw [hcard]; exact hb)
      rw [hcard] at hlower
      exact ilr_sub_lt_of_rank_power hq.one_lt hca hlower.le hmass
    · obtain ⟨p, hp, he, hd⟩ := exists_row_thirteen_pow_2049_dvd_of_le_special_pow h hN hqm hle
      have hc : 2049 ≤ c := le_factorization_sigma_indexCore_of_square_row h hq (by decide)
        (Nat.prime_of_mem_primeFactors hp) he hd
      omega
  · let c := (σ 1 (indexCore N 29)).factorization 29
    change c ≤ a at hca
    change 34 * (a - c) < a
    by_cases hb : 2 ≤ a - c
    · have hmass := special_pow_mul_prod_layers_pow_lt_of_le_special_pow h hq hN hqm hle
      change 29 ^ c * (∏ i ∈ Finset.Icc 1 (a - c), (58 * i + 1)) ^ 28 <
        2 * 29 ^ (2 * a) at hmass
      exact ilr_sub_lt_of_rank_power hq.one_lt hca (ilr_rank_twenty_nine hb).le hmass
    · have hN3 := ilr_le_special_cube hN hle
      have hbig := LowerBoundTwo.lower_bound h
      have ha35 : 34 < a := by
        by_contra hn
        have hsmall : N ≤ 29 ^ 102 :=
          hN3.trans (pow_le_pow_right₀ (by decide) (by omega))
        exact (not_lt_of_ge hsmall) (lt_trans ilr_twenty_nine_small hbig)
      omega
  · have hlt := pred_pred_mul_sub_lt_of_le_special_pow h hq hN hqm hle
    exact (Nat.mul_le_mul_right _ (show 34 ≤ q - 2 by omega)).trans_lt hlt

/-- If the square root of the ordinary part is at most the special prime power, then
33 times the special exponent is less than 34 times the valuation of the core divisor sum
at the special prime.
No published source was checked; novelty not verified. -/
theorem thirty_three_mul_lt_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    33 * a < 34 * (σ 1 (indexCore N q)).factorization q := by
  have hlt := thirty_four_mul_sub_lt_of_le_special_pow h hq hN hqm hle
  have hca := ilr_val_le h hq hN hqm
  omega

/-- If the square root of the ordinary part is at most the special prime power, then
the eleventh power of the odd perfect number is less than the thirty fourth power of twice
its index core.
No published source was checked; novelty not verified. -/
theorem pow_eleven_lt_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    N ^ 11 < (2 * indexCore N q) ^ 34 := by
  let D := indexCore N q
  let c := (σ 1 D).factorization q
  change N ^ 11 < (2 * D) ^ 34
  have hlt : 33 * a < 34 * c := thirty_three_mul_lt_of_le_special_pow h hq hN hqm hle
  have hDpos := sigma_pos 1 _ (indexCore_ne_zero N q)
  have hqD : q ^ c ≤ σ 1 D := Nat.le_of_dvd hDpos (Nat.ordProj_dvd (σ 1 D) q)
  calc
    N ^ 11 ≤ (q ^ (3 * a)) ^ 11 := Nat.pow_le_pow_left (ilr_le_special_cube hN hle) _
    _ = q ^ (33 * a) := by rw [← pow_mul, show 3 * a * 11 = 33 * a by ring]
    _ < q ^ (34 * c) := Nat.pow_lt_pow_right hq.one_lt hlt
    _ = (q ^ c) ^ 34 := by rw [← pow_mul, mul_comm 34 c]
    _ ≤ (σ 1 D) ^ 34 := Nat.pow_le_pow_left hqD _
    _ < (2 * D) ^ 34 :=
      Nat.pow_lt_pow_left (sigma_indexCore_lt_two_mul h hq hN hqm) (by decide)

end OddPerfect

#print axioms OddPerfect.le_factorization_sigma_indexCore_of_square_row
#print axioms OddPerfect.thirty_four_mul_sub_lt_of_le_special_pow
#print axioms OddPerfect.thirty_three_mul_lt_of_le_special_pow
#print axioms OddPerfect.pow_eleven_lt_of_le_special_pow
