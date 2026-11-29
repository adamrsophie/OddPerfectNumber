import OddPerfect.AbundancyAllowed

/-!
# Three complete lists of allowed primes

For an index prime `l` write `okAllowed l p` for `p ≠ 3 ∧ p ≠ 7 ∧ (p % 4 = 3 ∨ p % (4 l) = 1)`.
A Boolean checker `allowedB l X H` tests that the list `H` is strictly increasing with every
element in `[2, X]`, that every number `n ≤ X` outside `H` with `okAllowed l n` has a divisor
`d` with `2 ≤ d < n` (so `H` holds every such prime `p ≤ X`), and that
`100 ∏_H h < 2 · 99 ∏_H (h - 1)`. Its soundness lemma `allowedB_sound` gives the list
hypotheses of `false_of_allowed_list`.

For `l = 179, 223, 263` the lists `allowedList179`, `allowedList223`, `allowedList263` of the
first `287`, `331`, `371` primes with `okAllowed l` (ending at `4091`, `4903`, `5519`) pass the
checker by kernel computation. Hence `three_dvd_or_seven_dvd_of_mod_four_179` and its two
siblings: an odd perfect number `N = q ^ a m ^ 2` with `q > 100`, every ordinary prime `3 mod 4`
or `1 mod 4 l`, and at most `287`, `331`, `371` ordinary primes is divisible by `3` or `7`.

Also three closed inequalities `100 s1 s2 X ^ c < 2 · 99 (s1 - 1)(s2 - 1)(X - 1) ^ c`, for use
with `false_of_two_small`.

These are statements about any odd perfect number with the stated hypotheses; nothing is
excluded by them alone. The special exponent and the number of prime factors stay unbounded in
general.

Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect

/-- The allowed residue condition for an ordinary prime and the index prime `l`. -/
def okAllowed (l p : ℕ) : Prop := p ≠ 3 ∧ p ≠ 7 ∧ (p % 4 = 3 ∨ p % (4 * l) = 1)

/-- Boolean form of `okAllowed`. -/
def okAllowedB (l p : ℕ) : Bool := p != 3 && p != 7 && (p % 4 == 3 || p % (4 * l) == 1)

/-- `n` has a divisor `d` with `2 ≤ d < n`. -/
def hasDivB (n : ℕ) : Bool := (List.range' 2 (n - 2)).any fun d => n % d == 0

/-- Every `n` with `a < n < b` and `okAllowedB l n` has a divisor in `[2, n)`. -/
def gapOK (l a b : ℕ) : Bool :=
  (List.range' (a + 1) (b - a - 1)).all fun n => !okAllowedB l n || hasDivB n

/-- The list is strictly increasing above `a`, bounded by `X`, and the gaps (including the one
up to `X`) hold no allowed number without a proper divisor. -/
def chainOK (l X : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a ≤ X) && gapOK l a (X + 1)
  | a, b :: t => decide (a < b) && gapOK l a b && chainOK l X b t

/-- The full checker for the list hypotheses of `false_of_allowed_list`. -/
def allowedB (l X : ℕ) (H : List ℕ) : Bool :=
  chainOK l X 1 H && decide (100 * H.prod < 2 * 99 * (H.map fun x => x - 1).prod)

theorem okAllowedB_of_okAllowed {l p : ℕ} (h : okAllowed l p) : okAllowedB l p = true := by
  obtain ⟨h3, h7, h4⟩ := h
  simp only [okAllowedB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨⟨h3, h7⟩, h4⟩

theorem not_prime_of_hasDivB {n : ℕ} (h : hasDivB n = true) : ¬ n.Prime := by
  simp only [hasDivB, List.any_eq_true, List.mem_range'_1, beq_iff_eq] at h
  obtain ⟨d, ⟨hd1, hd2⟩, hd⟩ := h
  intro hp
  have h2 := hp.two_le
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd) with h' | h' <;> omega

private theorem hasDivB_of_gapOK {l a b p : ℕ} (h : gapOK l a b = true) (hap : a < p)
    (hpb : p < b) (hok : okAllowedB l p = true) : hasDivB p = true := by
  simp only [gapOK, List.all_eq_true, List.mem_range'_1] at h
  have := h p ⟨by omega, by omega⟩
  rw [hok] at this
  simpa using this

private theorem le_of_chainOK {l X a : ℕ} {L : List ℕ} (h : chainOK l X a L = true) : a ≤ X := by
  induction L generalizing a with
  | nil =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | cons b t ih =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (h.1.1.trans_le (ih (a := b) h.2)).le

private theorem bounds_of_chainOK {l X a : ℕ} {L : List ℕ} (h : chainOK l X a L = true) :
    (∀ x ∈ L, a < x ∧ x ≤ X) ∧ L.Nodup := by
  induction L generalizing a with
  | nil => simp
  | cons b t ih =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih' := ih (a := b) h.2
    have hbX := le_of_chainOK h.2
    refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨fun hb => lt_irrefl _ (ih'.1 b hb).1, ih'.2⟩⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.1.1, hbX⟩
    · exact ⟨h.1.1.trans (ih'.1 x hx).1, (ih'.1 x hx).2⟩

private theorem mem_of_chainOK {l X a : ℕ} {L : List ℕ} (h : chainOK l X a L = true) :
    ∀ p, a < p → p ≤ X → okAllowedB l p = true → hasDivB p = false → p ∈ L := by
  induction L generalizing a with
  | nil =>
    intro p hap hpX hok hd
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have := hasDivB_of_gapOK h.2 hap (by omega) hok
    rw [hd] at this
    exact absurd this (by decide)
  | cons b t ih =>
    intro p hap hpX hok hd
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases lt_trichotomy p b with hlt | heq | hgt
    · have := hasDivB_of_gapOK h.1.2 hap hlt hok
      rw [hd] at this
      exact absurd this (by decide)
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (ih (a := b) h.2 p hgt hpX hok hd))

/-- **Soundness of the checker.** -/
theorem allowedB_sound {l X : ℕ} {H : List ℕ} (hB : allowedB l X H = true) :
    (H.Nodup ∧ ∀ x ∈ H, 2 ≤ x ∧ x ≤ X) ∧
      (∀ p, p.Prime → p ≤ X → okAllowed l p → p ∈ H) ∧
      100 * H.prod < 2 * 99 * (H.map fun x => x - 1).prod := by
  simp only [allowedB, Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨hc, hprod⟩ := hB
  have hb := bounds_of_chainOK hc
  refine ⟨⟨hb.2, fun x hx => ⟨by have := (hb.1 x hx).1; omega, (hb.1 x hx).2⟩⟩, ?_, hprod⟩
  intro p hp hpX hok
  have hd : hasDivB p = false := by
    cases hd : hasDivB p with
    | false => rfl
    | true => exact absurd hp (not_prime_of_hasDivB hd)
  exact mem_of_chainOK hc p hp.one_lt hpX (okAllowedB_of_okAllowed hok) hd

/-- The first 287 primes `p` with `okAllowed 179 p`, in increasing order
(they end at `4091`). -/
def allowedList179 : List ℕ :=
  [11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191,
   199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431,
   439, 443, 463, 467, 479, 487, 491, 499, 503, 523, 547, 563, 571, 587, 599, 607, 619, 631, 643,
   647, 659, 683, 691, 719, 727, 739, 743, 751, 787, 811, 823, 827, 839, 859, 863, 883, 887, 907,
   911, 919, 947, 967, 971, 983, 991, 1019, 1031, 1039, 1051, 1063, 1087, 1091, 1103, 1123, 1151,
   1163, 1171, 1187, 1223, 1231, 1259, 1279, 1283, 1291, 1303, 1307, 1319, 1327, 1367, 1399, 1423,
   1427, 1433, 1439, 1447, 1451, 1459, 1471, 1483, 1487, 1499, 1511, 1523, 1531, 1543, 1559, 1567,
   1571, 1579, 1583, 1607, 1619, 1627, 1663, 1667, 1699, 1723, 1747, 1759, 1783, 1787, 1811, 1823,
   1831, 1847, 1867, 1871, 1879, 1907, 1931, 1951, 1979, 1987, 1999, 2003, 2011, 2027, 2039, 2063,
   2083, 2087, 2099, 2111, 2131, 2143, 2179, 2203, 2207, 2239, 2243, 2251, 2267, 2287, 2311, 2339,
   2347, 2351, 2371, 2383, 2399, 2411, 2423, 2447, 2459, 2467, 2503, 2531, 2539, 2543, 2551, 2579,
   2591, 2647, 2659, 2663, 2671, 2683, 2687, 2699, 2707, 2711, 2719, 2731, 2767, 2791, 2803, 2819,
   2843, 2851, 2879, 2887, 2903, 2927, 2939, 2963, 2971, 2999, 3011, 3019, 3023, 3067, 3079, 3083,
   3119, 3163, 3167, 3187, 3191, 3203, 3251, 3259, 3271, 3299, 3307, 3319, 3323, 3331, 3343, 3347,
   3359, 3371, 3391, 3407, 3463, 3467, 3491, 3499, 3511, 3527, 3539, 3547, 3559, 3571, 3581, 3583,
   3607, 3623, 3631, 3643, 3659, 3671, 3691, 3719, 3727, 3739, 3767, 3779, 3803, 3823, 3847, 3851,
   3863, 3907, 3911, 3919, 3923, 3931, 3943, 3947, 3967, 4003, 4007, 4019, 4027, 4051, 4079, 4091]

/-- The first 331 primes `p` with `okAllowed 223 p`, in increasing order
(they end at `4903`). -/
def allowedList223 : List ℕ :=
  [11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191,
   199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431,
   439, 443, 463, 467, 479, 487, 491, 499, 503, 523, 547, 563, 571, 587, 599, 607, 619, 631, 643,
   647, 659, 683, 691, 719, 727, 739, 743, 751, 787, 811, 823, 827, 839, 859, 863, 883, 887, 907,
   911, 919, 947, 967, 971, 983, 991, 1019, 1031, 1039, 1051, 1063, 1087, 1091, 1103, 1123, 1151,
   1163, 1171, 1187, 1223, 1231, 1259, 1279, 1283, 1291, 1303, 1307, 1319, 1327, 1367, 1399, 1423,
   1427, 1439, 1447, 1451, 1459, 1471, 1483, 1487, 1499, 1511, 1523, 1531, 1543, 1559, 1567, 1571,
   1579, 1583, 1607, 1619, 1627, 1663, 1667, 1699, 1723, 1747, 1759, 1783, 1787, 1811, 1823, 1831,
   1847, 1867, 1871, 1879, 1907, 1931, 1951, 1979, 1987, 1999, 2003, 2011, 2027, 2039, 2063, 2083,
   2087, 2099, 2111, 2131, 2143, 2179, 2203, 2207, 2239, 2243, 2251, 2267, 2287, 2311, 2339, 2347,
   2351, 2371, 2383, 2399, 2411, 2423, 2447, 2459, 2467, 2503, 2531, 2539, 2543, 2551, 2579, 2591,
   2647, 2659, 2663, 2671, 2677, 2683, 2687, 2699, 2707, 2711, 2719, 2731, 2767, 2791, 2803, 2819,
   2843, 2851, 2879, 2887, 2903, 2927, 2939, 2963, 2971, 2999, 3011, 3019, 3023, 3067, 3079, 3083,
   3119, 3163, 3167, 3187, 3191, 3203, 3251, 3259, 3271, 3299, 3307, 3319, 3323, 3331, 3343, 3347,
   3359, 3371, 3391, 3407, 3463, 3467, 3491, 3499, 3511, 3527, 3539, 3547, 3559, 3571, 3583, 3607,
   3623, 3631, 3643, 3659, 3671, 3691, 3719, 3727, 3739, 3767, 3779, 3803, 3823, 3847, 3851, 3863,
   3907, 3911, 3919, 3923, 3931, 3943, 3947, 3967, 4003, 4007, 4019, 4027, 4051, 4079, 4091, 4099,
   4111, 4127, 4139, 4159, 4211, 4219, 4231, 4243, 4259, 4271, 4283, 4327, 4339, 4363, 4391, 4423,
   4447, 4451, 4463, 4483, 4507, 4519, 4523, 4547, 4567, 4583, 4591, 4603, 4639, 4643, 4651, 4663,
   4679, 4691, 4703, 4723, 4751, 4759, 4783, 4787, 4799, 4831, 4871, 4903]

/-- The first 371 primes `p` with `okAllowed 263 p`, in increasing order
(they end at `5519`). -/
def allowedList263 : List ℕ :=
  [11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191,
   199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431,
   439, 443, 463, 467, 479, 487, 491, 499, 503, 523, 547, 563, 571, 587, 599, 607, 619, 631, 643,
   647, 659, 683, 691, 719, 727, 739, 743, 751, 787, 811, 823, 827, 839, 859, 863, 883, 887, 907,
   911, 919, 947, 967, 971, 983, 991, 1019, 1031, 1039, 1051, 1063, 1087, 1091, 1103, 1123, 1151,
   1163, 1171, 1187, 1223, 1231, 1259, 1279, 1283, 1291, 1303, 1307, 1319, 1327, 1367, 1399, 1423,
   1427, 1439, 1447, 1451, 1459, 1471, 1483, 1487, 1499, 1511, 1523, 1531, 1543, 1559, 1567, 1571,
   1579, 1583, 1607, 1619, 1627, 1663, 1667, 1699, 1723, 1747, 1759, 1783, 1787, 1811, 1823, 1831,
   1847, 1867, 1871, 1879, 1907, 1931, 1951, 1979, 1987, 1999, 2003, 2011, 2027, 2039, 2063, 2083,
   2087, 2099, 2111, 2131, 2143, 2179, 2203, 2207, 2239, 2243, 2251, 2267, 2287, 2311, 2339, 2347,
   2351, 2371, 2383, 2399, 2411, 2423, 2447, 2459, 2467, 2503, 2531, 2539, 2543, 2551, 2579, 2591,
   2647, 2659, 2663, 2671, 2683, 2687, 2699, 2707, 2711, 2719, 2731, 2767, 2791, 2803, 2819, 2843,
   2851, 2879, 2887, 2903, 2927, 2939, 2963, 2971, 2999, 3011, 3019, 3023, 3067, 3079, 3083, 3119,
   3163, 3167, 3187, 3191, 3203, 3251, 3259, 3271, 3299, 3307, 3319, 3323, 3331, 3343, 3347, 3359,
   3371, 3391, 3407, 3463, 3467, 3491, 3499, 3511, 3527, 3539, 3547, 3559, 3571, 3583, 3607, 3623,
   3631, 3643, 3659, 3671, 3691, 3719, 3727, 3739, 3767, 3779, 3803, 3823, 3847, 3851, 3863, 3907,
   3911, 3919, 3923, 3931, 3943, 3947, 3967, 4003, 4007, 4019, 4027, 4051, 4079, 4091, 4099, 4111,
   4127, 4139, 4159, 4211, 4219, 4231, 4243, 4259, 4271, 4283, 4327, 4339, 4363, 4391, 4423, 4447,
   4451, 4463, 4483, 4507, 4519, 4523, 4547, 4567, 4583, 4591, 4603, 4639, 4643, 4651, 4663, 4679,
   4691, 4703, 4723, 4751, 4759, 4783, 4787, 4799, 4831, 4871, 4903, 4919, 4931, 4943, 4951, 4967,
   4987, 4999, 5003, 5011, 5023, 5039, 5051, 5059, 5087, 5099, 5107, 5119, 5147, 5167, 5171, 5179,
   5227, 5231, 5261, 5279, 5303, 5323, 5347, 5351, 5387, 5399, 5407, 5419, 5431, 5443, 5471, 5479,
   5483, 5503, 5507, 5519]

theorem allowedB_179 : allowedB 179 4091 allowedList179 = true := by decide +kernel

theorem allowedB_223 : allowedB 223 4903 allowedList223 = true := by decide +kernel

theorem allowedB_263 : allowedB 263 5519 allowedList263 = true := by decide +kernel

theorem length_allowedList179 : allowedList179.length = 287 := by decide +kernel

theorem length_allowedList223 : allowedList223.length = 331 := by decide +kernel

theorem length_allowedList263 : allowedList263.length = 371 := by decide +kernel

/-- The general step: under the residue condition for `l` and a complete checked list, an odd
perfect number is divisible by `3` or `7`. -/
private theorem three_dvd_or_seven_dvd_of_allowedB {N q a m l X : ℕ} {H : List ℕ}
    (hB : allowedB l X H = true) (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hq100 : 100 < q)
    (hmod : ∀ p ∈ N.primeFactors, p ≠ q → p % 4 = 3 ∨ p % (4 * l) = 1)
    (hcard : N.primeFactors.card - 1 ≤ H.length) : 3 ∣ N ∨ 7 ∣ N := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hH, hcomp, hprod⟩ := allowedB_sound hB
  refine false_of_allowed_list (ok := okAllowed l) (X := X) (H := H) h hq hN hqm hq100 ?_ hH
    hcomp hcard hprod
  intro p hp hpq
  refine ⟨?_, ?_, hmod p hp hpq⟩
  · rintro rfl
    exact hne.1 (Nat.dvd_of_mem_primeFactors hp)
  · rintro rfl
    exact hne.2 (Nat.dvd_of_mem_primeFactors hp)

/-- An odd perfect number `N = q ^ a m ^ 2` with special prime `q > 100`, every prime factor
other than `q` either `3 mod 4` or `1 mod 716`, and at most `287` prime factors other than `q`,
is divisible by `3` or `7`. This is a statement about any odd perfect number with these
hypotheses; nothing is excluded by it alone. Restricted result; no published source was checked;
novelty not verified. -/
theorem three_dvd_or_seven_dvd_of_mod_four_179 {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hq100 : 100 < q)
    (hmod : ∀ p ∈ N.primeFactors, p ≠ q → p % 4 = 3 ∨ p % (4 * 179) = 1)
    (hcard : N.primeFactors.card - 1 ≤ 287) : 3 ∣ N ∨ 7 ∣ N :=
  three_dvd_or_seven_dvd_of_allowedB allowedB_179 h hq hN hqm hq100 hmod
    (by rw [length_allowedList179]; exact hcard)

/-- An odd perfect number `N = q ^ a m ^ 2` with special prime `q > 100`, every prime factor
other than `q` either `3 mod 4` or `1 mod 892`, and at most `331` prime factors other than `q`,
is divisible by `3` or `7`. This is a statement about any odd perfect number with these
hypotheses; nothing is excluded by it alone. Restricted result; no published source was checked;
novelty not verified. -/
theorem three_dvd_or_seven_dvd_of_mod_four_223 {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hq100 : 100 < q)
    (hmod : ∀ p ∈ N.primeFactors, p ≠ q → p % 4 = 3 ∨ p % (4 * 223) = 1)
    (hcard : N.primeFactors.card - 1 ≤ 331) : 3 ∣ N ∨ 7 ∣ N :=
  three_dvd_or_seven_dvd_of_allowedB allowedB_223 h hq hN hqm hq100 hmod
    (by rw [length_allowedList223]; exact hcard)

/-- An odd perfect number `N = q ^ a m ^ 2` with special prime `q > 100`, every prime factor
other than `q` either `3 mod 4` or `1 mod 1052`, and at most `371` prime factors other than `q`,
is divisible by `3` or `7`. This is a statement about any odd perfect number with these
hypotheses; nothing is excluded by it alone. Restricted result; no published source was checked;
novelty not verified. -/
theorem three_dvd_or_seven_dvd_of_mod_four_263 {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hq100 : 100 < q)
    (hmod : ∀ p ∈ N.primeFactors, p ≠ q → p % 4 = 3 ∨ p % (4 * 263) = 1)
    (hcard : N.primeFactors.card - 1 ≤ 371) : 3 ∣ N ∨ 7 ∣ N :=
  three_dvd_or_seven_dvd_of_allowedB allowedB_263 h hq hN hqm hq100 hmod
    (by rw [length_allowedList263]; exact hcard)

/-- The closed inequality of `false_of_two_small` for `(s1, s2, X, c) = (3, 223, 2000, 329)`. -/
theorem two_small_bound_3_223 :
    100 * 3 * 223 * 2000 ^ 329 < 2 * 99 * (3 - 1) * (223 - 1) * (2000 - 1) ^ 329 := by
  decide +kernel

/-- The closed inequality of `false_of_two_small` for `(s1, s2, X, c) = (7, 223, 2000, 329)`. -/
theorem two_small_bound_7_223 :
    100 * 7 * 223 * 2000 ^ 329 < 2 * 99 * (7 - 1) * (223 - 1) * (2000 - 1) ^ 329 := by
  decide +kernel

/-- The closed inequality of `false_of_two_small` for `(s1, s2, X, c) = (7, 263, 2000, 369)`. -/
theorem two_small_bound_7_263 :
    100 * 7 * 263 * 2000 ^ 369 < 2 * 99 * (7 - 1) * (263 - 1) * (2000 - 1) ^ 369 := by
  decide +kernel

#print axioms OddPerfect.okAllowedB_of_okAllowed
#print axioms OddPerfect.not_prime_of_hasDivB
#print axioms OddPerfect.allowedB_sound
#print axioms OddPerfect.allowedB_179
#print axioms OddPerfect.allowedB_223
#print axioms OddPerfect.allowedB_263
#print axioms OddPerfect.length_allowedList179
#print axioms OddPerfect.length_allowedList223
#print axioms OddPerfect.length_allowedList263
#print axioms OddPerfect.three_dvd_or_seven_dvd_of_mod_four_179
#print axioms OddPerfect.three_dvd_or_seven_dvd_of_mod_four_223
#print axioms OddPerfect.three_dvd_or_seven_dvd_of_mod_four_263
#print axioms OddPerfect.two_small_bound_3_223
#print axioms OddPerfect.two_small_bound_7_223
#print axioms OddPerfect.two_small_bound_7_263

end OddPerfect
