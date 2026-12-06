import OddPerfect.RowCostNine
import OddPerfect.SpecialPrime
import OddPerfect.CommonIndexRowEngine

/-!
# The special prime 13: a row carrying 13^80 when m ≤ 13^a

Setting: N = 13^a m^2 odd perfect with special prime 13. If m ≤ 13^a, then some prime p with
p^2 exactly dividing N has 13^80 dividing p^2 + p + 1; hence a ≥ 81. So 13^a < m whenever
a ≤ 80.

Method. A row p^e with p^e < 13^(2v), v the exponent of 13 in σ(p^e), has e + 1 equal to the
order of p modulo 13 (`SpecialShortRow`), so e = 2 and p < 13^v is one of the two roots of
x^2 + x + 1 modulo 13^v. For v ≤ 79 a certificate table removes every root except 3 and three
numbers at the levels 20, 31 and 44 (they are not shown to be composite here). The rows of
these four gain at most the factors 19, 2, 3, 3 in the squared product, 342 in all. The prime
7 divides N and its row sends no 13: it costs 7^e ≥ 2401 if e ≥ 4, and if e = 2 then 19
divides N and the rows of 7 and 19 cost at least 49 · 361. The product step is stated for a
general special prime (`prod_mul_special_pow_le_prod_mul_sq`).

Statements about a hypothetical odd perfect number; the special prime 13 is not excluded and
13^a < m is not proved for a ≥ 81. No published source was checked; novelty not verified.

The row is the content. The bound on a alone is weak: in this branch N ≤ 13^(3a), so a size
bound 10^268 ≤ N would give a ≥ 81 without a row argument (`LowerBoundTwo` has 10^150 < N,
which gives a ≥ 45). The root lemma and the reduction to square rows hold for every special
prime q with q minus 1 equal to three times a power of two (`SpecialSquareRow`).
`SpecialThirteenDeep` extends the table to the levels 1 to 2048 and the row to 13^2049.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma str_prime : Nat.Prime 13 := by decide

private lemma str_linear_not_dvd {r : ℕ} (hr : 13 ∣ r ^ 2 + r + 1) :
    ¬ 13 ∣ 2 * r + 1 := by
  intro hd
  have hsum : 13 ∣ (2 * r + 1) ^ 2 + 3 := by
    rw [show (2 * r + 1) ^ 2 + 3 = (r ^ 2 + r + 1) * 4 by ring]
    exact dvd_mul_of_dvd_left hr 4
  have hsq : 13 ∣ (2 * r + 1) ^ 2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left hd _
  exact (by decide : ¬ 13 ∣ 3) ((Nat.dvd_add_right hsq).mp hsum)

private lemma str_root_ordered {v x r : ℕ} (hv : v ≠ 0) (hrx : r ≤ x)
    (hr : 13 ^ v ∣ r ^ 2 + r + 1) (hx : 13 ^ v ∣ x ^ 2 + x + 1)
    (hrv : r < 13 ^ v) (hxv : x < 13 ^ v) :
    x = r ∨ x + r + 1 = 13 ^ v := by
  let d := x - r
  have hdx : r + d = x := by dsimp [d]; omega
  have hdiv : 13 ^ v ∣ (r ^ 2 + r + 1) + d * (x + r + 1) := by
    have he : (r ^ 2 + r + 1) + d * (x + r + 1) = x ^ 2 + x + 1 := by
      rw [← hdx]
      ring
    rwa [he]
  have hmul := (Nat.dvd_add_right hr).mp hdiv
  by_cases hd : 13 ∣ d
  · have hs : ¬ 13 ∣ x + r + 1 := by
      intro hs
      have hds : 13 ∣ d + (2 * r + 1) := by
        rwa [show d + (2 * r + 1) = x + r + 1 by omega]
      exact str_linear_not_dvd ((dvd_pow_self 13 hv).trans hr)
        ((Nat.dvd_add_right hd).mp hds)
    have hc := ((str_prime.coprime_iff_not_dvd).mpr hs).pow_left v
    have hdd := hc.dvd_of_dvd_mul_left (by rwa [mul_comm] : 13 ^ v ∣ (x + r + 1) * d)
    left
    by_contra hne
    have hdpos : 0 < d := by omega
    have hle := Nat.le_of_dvd hdpos hdd
    omega
  · have hc := ((str_prime.coprime_iff_not_dvd).mpr hd).pow_left v
    obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left hmul
    have hk0 : k ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hk
      omega
    have hk2 : ¬ 2 ≤ k := by
      intro hkge
      have hle := Nat.mul_le_mul_left (13 ^ v) hkge
      rw [Nat.mul_two, ← hk] at hle
      omega
    have hk1 : k = 1 := by omega
    right
    simpa only [hk1, mul_one] using hk

/-- Two roots below a power of thirteen are equal or sum to one less than that power.
No published source was checked; novelty not verified. -/
theorem eq_or_add_add_one_eq_of_pow_thirteen_dvd {v x r : ℕ} (hr : 13 ^ v ∣ r ^ 2 + r + 1)
    (hx : 13 ^ v ∣ x ^ 2 + x + 1) (hrv : r < 13 ^ v) (hxv : x < 13 ^ v) :
    x = r ∨ x + r + 1 = 13 ^ v := by
  by_cases hv : v = 0
  · rw [hv, pow_zero] at hrv hxv
    exact Or.inl (by omega)
  · by_cases hrx : r ≤ x
    · exact str_root_ordered hv hrx hr hx hrv hxv
    · rcases str_root_ordered hv (by omega : x ≤ r) hx hr hxv hrv with he | he
      · exact Or.inl he.symm
      · exact Or.inr (by omega)

private def str_survivor (p v : ℕ) : Prop :=
  (p = 3 ∧ v = 1) ∨ (p = 14600137274456049185171 ∧ v = 20) ∨
    (p = 22384066606615859143319242320402727 ∧ v = 31) ∨
    (p = 6779605828531585362945329435261372873457736192243 ∧ v = 44)

private lemma str_level {v p r : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = v) (hlt : p < 13 ^ v)
    (hr : 13 ^ v ∣ r ^ 2 + r + 1) (hrv : r < 13 ^ v)
    (hleft : r.Prime → (r ^ 2 + r + 1).factorization 13 = v → str_survivor r v)
    (hright : (13 ^ v - 1 - r).Prime →
      ((13 ^ v - 1 - r) ^ 2 + (13 ^ v - 1 - r) + 1).factorization 13 = v →
      str_survivor (13 ^ v - 1 - r) v) :
    str_survivor p v := by
  have hdiv : 13 ^ v ∣ p ^ 2 + p + 1 :=
    (str_prime.pow_dvd_iff_le_factorization (by omega : p ^ 2 + p + 1 ≠ 0)).mpr hv.ge
  rcases eq_or_add_add_one_eq_of_pow_thirteen_dvd hr hdiv hrv hlt with he | he
  · subst p
    exact hleft hp hv
  · have hpr : p = 13 ^ v - 1 - r := by omega
    rw [hpr] at hp hv ⊢
    exact hright hp hv

private lemma str_factor {x f : ℕ} (hp : x.Prime) (h1 : 1 < f)
    (h2 : f < x) (hd : f ∣ x) : False := by
  rcases hp.eq_one_or_self_of_dvd f hd with he | he <;> omega

private lemma str_higher {x v : ℕ} (hv : (x ^ 2 + x + 1).factorization 13 = v)
    (hd : 13 ^ (v + 1) ∣ x ^ 2 + x + 1) : False := by
  have hle :=
    (str_prime.pow_dvd_iff_le_factorization (by omega : x ^ 2 + x + 1 ≠ 0)).mp hd
  omega

private lemma str_fermat {x fuel : ℕ} (hp : x.Prime) (h2 : x ≠ 2)
    (hf : x - 1 < 16 ^ fuel) : RowEngine.powModW x fuel 2 (x - 1) 1 = 1 := by
  have : Fact x.Prime := ⟨hp⟩
  have hzero : ((2 : ℕ) : ZMod x) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hz : ((2 : ℕ) : ZMod x) ^ (x - 1) = 1 := by
    exact ZMod.pow_card_sub_one_eq_one hzero
  have hmod : Nat.ModEq x (2 ^ (x - 1)) 1 :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa only [Nat.cast_pow, Nat.cast_one] using hz)
  rw [RowEngine.powModW_eq x fuel 2 (x - 1) 1 hf, one_mul]
  change 2 ^ (x - 1) % x = 1 % x at hmod
  rwa [Nat.mod_eq_of_lt hp.one_lt] at hmod

private lemma str_witness {x fuel : ℕ} (hp : x.Prime) (h2 : x ≠ 2)
    (hf : x - 1 < 16 ^ fuel) (hw : RowEngine.powModW x fuel 2 (x - 1) 1 ≠ 1) : False :=
  hw (str_fermat hp h2 hf)

/- Each level checks the smaller tabulated root and certifies the excluded candidates. -/

private lemma str_level_1 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 1) (hlt : p < 13 ^ 1) :
    str_survivor p 1 := by
  refine str_level (r :=
    3)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro _ _
    exact Or.inl ⟨rfl, rfl⟩
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_2 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 2) (hlt : p < 13 ^ 2) :
    str_survivor p 2 := by
  refine str_level (r :=
    22)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_3 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 3) (hlt : p < 13 ^ 3) :
    str_survivor p 3 := by
  refine str_level (r :=
    1036)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_4 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 4) (hlt : p < 13 ^ 4) :
    str_survivor p 4 := by
  refine str_level (r :=
    7627)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 29) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 11) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_5 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 5) (hlt : p < 13 ^ 5) :
    str_survivor p 5 := by
  refine str_level (r :=
    150432)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_6 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 6) (hlt : p < 13 ^ 6) :
    str_survivor p 6 := by
  refine str_level (r :=
    963446)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_7 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 7) (hlt : p < 13 ^ 7) :
    str_survivor p 7 := by
  refine str_level (r :=
    20270682)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_8 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 8) (hlt : p < 13 ^ 8) :
    str_survivor p 8 := by
  refine str_level (r :=
    271264750)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_9 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 9) (hlt : p < 13 ^ 9) :
    str_survivor p 9 := by
  refine str_level (r :=
    3807388854)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_10 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 10) (hlt : p < 13 ^ 10) :
    str_survivor p 10 := by
  refine str_level (r :=
    46225386346)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_11 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 11) (hlt : p < 13 ^ 11) :
    str_survivor p 11 := by
  refine str_level (r :=
    229491597351)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_12 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 12) (hlt : p < 13 ^ 12) :
    str_survivor p 12 := by
  refine str_level (r :=
    9190293567536)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_13 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 13) (hlt : p < 13 ^ 13) :
    str_survivor p 13 := by
  refine str_level (r :=
    55786463812498)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_14 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 14) (hlt : p < 13 ^ 14) :
    str_survivor p 14 := by
  refine str_level (r :=
    852838855964260)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_15 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 15) (hlt : p < 13 ^ 15) :
    str_survivor p 15 := by
  refine str_level (r :=
    24477097170159994)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_16 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 16) (hlt : p < 13 ^ 16) :
    str_survivor p 16 := by
  refine str_level (r :=
    231452367900293790)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_17 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 17) (hlt : p < 13 ^ 17) :
    str_survivor p 17 := by
  refine str_level (r :=
    1764797459649245732)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_18 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 18) (hlt : p < 13 ^ 18) :
    str_survivor p 18 := by
  refine str_level (r :=
    19065629298411921598)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_19 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 19) (hlt : p < 13 ^ 19) :
    str_survivor p 19 := by
  refine str_level (r :=
    19065629298411921598)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_20 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 20) (hlt : p < 13 ^ 20) :
    str_survivor p 20 := by
  refine str_level (r :=
    4404826500424750253629)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_witness (fuel := 18) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro _ _
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)

private lemma str_level_21 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 21) (hlt : p < 13 ^ 21) :
    str_survivor p 21 := by
  refine str_level (r :=
    71615028599098447501574)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim

private lemma str_level_22 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 22) (hlt : p < 13 ^ 22) :
    str_survivor p 22 := by
  refine str_level (r :=
    175449500474351945202838)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_23 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 23) (hlt : p < 13 ^ 23) :
    str_survivor p 23 := by
  refine str_level (r :=
    3387288378429207050360207)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_witness (fuel := 21) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 175723) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_24 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 24) (hlt : p < 13 ^ 24) :
    str_survivor p 24 := by
  refine str_level (r :=
    128649004618668556151497598)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_25 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 25) (hlt : p < 13 ^ 25) :
    str_survivor p 25 := by
  refine str_level (r :=
    2042554076878813494934883845)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 5) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 11) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_26 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 26) (hlt : p < 13 ^ 26) :
    str_survivor p 26 := by
  refine str_level (r :=
    33239495997455269835218814619)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_27 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 27) (hlt : p < 13 ^ 27) :
    str_survivor p 27 := by
  refine str_level (r :=
    216706156383992503152018046637)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 443) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_witness (fuel := 25) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_28 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 28) (hlt : p < 13 ^ 28) :
    str_survivor p 28 := by
  refine str_level (r :=
    2168360428640991529966371969596)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim

private lemma str_level_29 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 29) (hlt : p < 13 ^ 29) :
    str_survivor p 29 := by
  refine str_level (r :=
    13334572374021404685303163135924)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_30 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 30) (hlt : p < 13 ^ 30) :
    str_survivor p 30 := by
  refine str_level (r :=
    1195894186233645500105720575094713)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 17) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 5) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_31 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 31) (hlt : p < 13 ^ 31) :
    str_survivor p 31 := by
  refine str_level (r :=
    11675876760833425341627926306426909)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 54311) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro _ _
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

private lemma str_level_32 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 32) (hlt : p < 13 ^ 32) :
    str_survivor p 32 := by
  refine str_level (r :=
    113855706863181278796469432186915820)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_33 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 33) (hlt : p < 13 ^ 33) :
    str_survivor p 33 := by
  refine str_level (r :=
    2542819875797862911029409720705795865)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_34 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 34) (hlt : p < 13 ^ 34) :
    str_survivor p 34 := by
  refine str_level (r :=
    26237832269696782478750947768965247399)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3461) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim

private lemma str_level_35 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 35) (hlt : p < 13 ^ 35) :
    str_survivor p 35 := by
  refine str_level (r :=
    48591863308589295534677981704179465089)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 431) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 7) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_36 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 36) (hlt : p < 13 ^ 36) :
    str_survivor p 36 := by
  refine str_level (r :=
    5885308118414903380582134480609467039231)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 79) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 281) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_37 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 37) (hlt : p < 13 ^ 37) :
    str_survivor p 37 := by
  refine str_level (r :=
    44699566092506485356495821843236358603332)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_38 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 38) (hlt : p < 13 ^ 38) :
    str_survivor p 38 := by
  refine str_level (r :=
    866703772019979052334012612105731025294997)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_39 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 39) (hlt : p < 13 ^ 39) :
    str_survivor p 39 := by
  refine str_level (r :=
    11552758449077122423041730885518161692286642)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_40 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 40) (hlt : p < 13 ^ 40) :
    str_survivor p 40 := by
  refine str_level (r :=
    94903984930122840714561933418135120894821473)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 127) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 31) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_41 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 41) (hlt : p < 13 ^ 41) :
    str_survivor p 41 := by
  refine str_level (r :=
    627473311238940051145279821864545192193813728)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim

private lemma str_level_42 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 42) (hlt : p < 13 ^ 42) :
    str_survivor p 42 := by
  refine str_level (r :=
    4067979113859968745943691587472876842882315084)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_43 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 43) (hlt : p < 13 ^ 43) :
    str_survivor p 43 := by
  refine str_level (r :=
    362177310043854917426996078340846041893055732329)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 7) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 29) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_44 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 44) (hlt : p < 13 ^ 44) :
    str_survivor p 44 := by
  refine str_level (r :=
    3536303149410717264259140751052943337604518809917)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_witness (fuel := 41) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro _ _
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

private lemma str_level_45 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 45) (hlt : p < 13 ^ 45) :
    str_survivor p 45 := by
  refine str_level (r :=
    24168121105295322518668081123681575759729028814239)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 23) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 7) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_46 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 46) (hlt : p < 13 ^ 46) :
    str_survivor p 46 := by
  refine str_level (r :=
    512259145747704414095964368564662867215508231298132)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_47 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 47) (hlt : p < 13 ^ 47) :
    str_survivor p 47 := by
  refine str_level (r :=
    2255647763019953558093519830051782306885029326663341)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_48 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 48) (hlt : p < 13 ^ 48) :
    str_survivor p 48 := by
  refine str_level (r :=
    24919699787559192430061740829384335022588803566411058)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_49 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 49) (hlt : p < 13 ^ 49) :
    str_survivor p 49 := by
  refine str_level (r :=
    1153611005488481228912285751135908406194007456900470225)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 5) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 967) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_50 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 50) (hlt : p < 13 ^ 50) :
    str_survivor p 50 := by
  refine str_level (r :=
    6506838578805781509812972946638494411713868236134258120)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_51 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 51) (hlt : p < 13 ^ 51) :
    str_survivor p 51 := by
  refine str_level (r :=
    142871928314932341895329571659962360537489707778042944626)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_52 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 52) (hlt : p < 13 ^ 52) :
    str_survivor p 52 := by
  refine str_level (r :=
    1799052041303663262371523508225848753802156780406260691084)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_53 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 53) (hlt : p < 13 ^ 53) :
    str_survivor p 53 := by
  refine str_level (r :=
    31860963432085327211587263209794877228085049014788335661239)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_witness (fuel := 49) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 97) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_54 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 54) (hlt : p < 13 ^ 54) :
    str_survivor p 54 := by
  refine str_level (r :=
    296324187433457329909510907290907201095315207488358978773919)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 36809) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 709) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_55 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 55) (hlt : p < 13 ^ 55) :
    str_survivor p 55 := by
  refine str_level (r :=
    3140595494934827024959028384963658546564784097182302370545297)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_56 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 56) (hlt : p < 13 ^ 56) :
    str_survivor p 56 := by
  refine str_level (r :=
    114067176487488245131890210014200961019874070795246094649629039)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim

private lemma str_level_57 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 57) (hlt : p < 13 ^ 57) :
    str_survivor p 57 := by
  refine str_level (r :=
    126273748996377494099794016849146527672296050383892121955052401)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_58 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 58) (hlt : p < 13 ^ 58) :
    str_survivor p 58 := by
  refine str_level (r :=
    126273748996377494099794016849146527672296050383892121955052401)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_59 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 59) (hlt : p < 13 ^ 59) :
    str_survivor p 59 := by
  refine str_level (r :=
    121726575471323552296364109002868030239257955387439183696618438185)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 5) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_witness (fuel := 55) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_60 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 60) (hlt : p < 13 ^ 60) :
    str_survivor p 60 := by
  refine str_level (r :=
    1990389477680888564071676876672229700387533069534827463825322065322)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_61 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 61) (hlt : p < 13 ^ 61) :
    str_survivor p 61 := by
  refine str_level (r :=
    1990389477680888564071676876672229700387533069534827463825322065322)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_62 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 62) (hlt : p < 13 ^ 62) :
    str_survivor p 62 := by
  refine str_level (r :=
    176483417013681035269027786412873528537576308536396704251778650481103)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_63 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 63) (hlt : p < 13 ^ 63) :
    str_survivor p 63 := by
  refine str_level (r :=
    176483417013681035269027786412873528537576308536396704251778650481103)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_64 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 64) (hlt : p < 13 ^ 64) :
    str_survivor p 64 := by
  refine str_level (r :=
    15257520065533763599165932434379490099645520924237611134220314330654100)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_65 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 65) (hlt : p < 13 ^ 65) :
    str_survivor p 65 := by
  refine str_level (r :=
    407364472927055910260485453281511520948452080932469186313402242015152022)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim

private lemma str_level_66 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 66) (hlt : p < 13 ^ 66) :
    str_survivor p 66 := by
  refine str_level (r :=
    2141330720672838043038091432224846679568790559121036052351280287934084470)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_67 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 67) (hlt : p < 13 ^ 67) :
    str_survivor p 67 := by
  refine str_level (r :=
    101540443271068702221682589966972816499741253521207740360273898955954307697)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_68 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 68) (hlt : p < 13 ^ 68) :
    str_survivor p 68 := by
  refine str_level (r :=
    2482836483039223766423074371936474398824742783493046571645714186412571496204)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_69 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 69) (hlt : p < 13 ^ 69) :
    str_survivor p 69 := by
  refine str_level (r :=
    30480253184734058843407941459223819231506653184480801618377251777904934371809)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 37223) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 37) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_70 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 70) (hlt : p < 13 ^ 70) :
    str_survivor p 70 := by
  refine str_level (r :=
    103273536609140630043568595886170915796479620227048964739879249515785077848382)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_71 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 71) (hlt : p < 13 ^ 71) :
    str_survivor p 71 := by
  refine str_level (r :=
    4834836959195567758054011133637732192519722477993979567637509102477994403825627)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_witness (fuel := 66) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 29) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_72 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 72) (hlt : p < 13 ^ 72) :
    str_survivor p 72 := by
  refine str_level (r :=
    56675487534427984906081741857132564404882434672976118270031678986030726833878557)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_73 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 73) (hlt : p < 13 ^ 73) :
    str_survivor p 73 := by
  refine str_level (r :=
    423105043515835725874177131470875749054854391104590644863787988104337298820214085)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 5) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 157) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_74 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 74) (hlt : p < 13 ^ 74) :
    str_survivor p 74 := by
  refine str_level (r :=
    10818349882938216126113119386911055874015818949618537179429880775062311187992221350)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim

private lemma str_level_75 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 75) (hlt : p < 13 ^ 75) :
    str_survivor p 75 := by
  refine str_level (r :=
    16209286699559972914508130477233412450882688902517723810441960471028420923854997538)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_76 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 76) (hlt : p < 13 ^ 76) :
    str_survivor p 76 := by
  refine str_level (r :=
    1773005664561942260554889371646623853569285699291374688152111641466926008193924225323)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 7529) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro _ hx
    exact (str_higher hx (by decide +kernel)).elim

private lemma str_level_77 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 77) (hlt : p < 13 ^ 77) :
    str_survivor p 77 := by
  refine str_level (r :=
    2794664917880251687310101855393791293338562127719653419136229529122407718708255766917)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_witness (fuel := 71) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 5) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_78 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 78) (hlt : p < 13 ^ 78) :
    str_survivor p 78 := by
  refine str_level (r :=
    240313535204874336976289645661495378932546649132293114998129970399767761517621615363449)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 3) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

private lemma str_level_79 {p : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = 79) (hlt : p < 13 ^ 79) :
    str_survivor p 79 := by
  refine str_level (r :=
    1303559121660587217402077389078164940722305916397434385265329345259427038175315222014008)
    hp hv hlt (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim
  · intro hx _
    exact (str_factor (f := 2) hx (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).elim

/-- A prime below thirteen to its exact row valuation, up to level seventy-nine,
must be one of four listed values with the corresponding valuation.
No published source was checked; novelty not verified. -/
theorem eq_of_prime_of_lt_pow_thirteen {p v : ℕ} (hp : p.Prime)
    (hv : (p ^ 2 + p + 1).factorization 13 = v) (hlt : p < 13 ^ v) (hv79 : v ≤ 79) :
    (p = 3 ∧ v = 1) ∨ (p = 14600137274456049185171 ∧ v = 20) ∨
      (p = 22384066606615859143319242320402727 ∧ v = 31) ∨
      (p = 6779605828531585362945329435261372873457736192243 ∧ v = 44) := by
  have hv1 : 1 ≤ v := by
    by_contra hn
    have hv0 : v = 0 := by omega
    rw [hv0, pow_zero] at hlt
    exact (not_lt_of_ge hp.one_lt.le) hlt
  change str_survivor p v
  interval_cases v
  · exact str_level_1 hp hv hlt
  · exact str_level_2 hp hv hlt
  · exact str_level_3 hp hv hlt
  · exact str_level_4 hp hv hlt
  · exact str_level_5 hp hv hlt
  · exact str_level_6 hp hv hlt
  · exact str_level_7 hp hv hlt
  · exact str_level_8 hp hv hlt
  · exact str_level_9 hp hv hlt
  · exact str_level_10 hp hv hlt
  · exact str_level_11 hp hv hlt
  · exact str_level_12 hp hv hlt
  · exact str_level_13 hp hv hlt
  · exact str_level_14 hp hv hlt
  · exact str_level_15 hp hv hlt
  · exact str_level_16 hp hv hlt
  · exact str_level_17 hp hv hlt
  · exact str_level_18 hp hv hlt
  · exact str_level_19 hp hv hlt
  · exact str_level_20 hp hv hlt
  · exact str_level_21 hp hv hlt
  · exact str_level_22 hp hv hlt
  · exact str_level_23 hp hv hlt
  · exact str_level_24 hp hv hlt
  · exact str_level_25 hp hv hlt
  · exact str_level_26 hp hv hlt
  · exact str_level_27 hp hv hlt
  · exact str_level_28 hp hv hlt
  · exact str_level_29 hp hv hlt
  · exact str_level_30 hp hv hlt
  · exact str_level_31 hp hv hlt
  · exact str_level_32 hp hv hlt
  · exact str_level_33 hp hv hlt
  · exact str_level_34 hp hv hlt
  · exact str_level_35 hp hv hlt
  · exact str_level_36 hp hv hlt
  · exact str_level_37 hp hv hlt
  · exact str_level_38 hp hv hlt
  · exact str_level_39 hp hv hlt
  · exact str_level_40 hp hv hlt
  · exact str_level_41 hp hv hlt
  · exact str_level_42 hp hv hlt
  · exact str_level_43 hp hv hlt
  · exact str_level_44 hp hv hlt
  · exact str_level_45 hp hv hlt
  · exact str_level_46 hp hv hlt
  · exact str_level_47 hp hv hlt
  · exact str_level_48 hp hv hlt
  · exact str_level_49 hp hv hlt
  · exact str_level_50 hp hv hlt
  · exact str_level_51 hp hv hlt
  · exact str_level_52 hp hv hlt
  · exact str_level_53 hp hv hlt
  · exact str_level_54 hp hv hlt
  · exact str_level_55 hp hv hlt
  · exact str_level_56 hp hv hlt
  · exact str_level_57 hp hv hlt
  · exact str_level_58 hp hv hlt
  · exact str_level_59 hp hv hlt
  · exact str_level_60 hp hv hlt
  · exact str_level_61 hp hv hlt
  · exact str_level_62 hp hv hlt
  · exact str_level_63 hp hv hlt
  · exact str_level_64 hp hv hlt
  · exact str_level_65 hp hv hlt
  · exact str_level_66 hp hv hlt
  · exact str_level_67 hp hv hlt
  · exact str_level_68 hp hv hlt
  · exact str_level_69 hp hv hlt
  · exact str_level_70 hp hv hlt
  · exact str_level_71 hp hv hlt
  · exact str_level_72 hp hv hlt
  · exact str_level_73 hp hv hlt
  · exact str_level_74 hp hv hlt
  · exact str_level_75 hp hv hlt
  · exact str_level_76 hp hv hlt
  · exact str_level_77 hp hv hlt
  · exact str_level_78 hp hv hlt
  · exact str_level_79 hp hv hlt

private lemma str_ordinary {N q a m p : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p ∈ N.primeFactors) (hpq : p ≠ q) :
    p.Prime ∧ p ≠ 2 ∧ Even (N.factorization p) ∧ 0 < N.factorization p := by
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hpp := Nat.prime_of_mem_primeFactors hp
  refine ⟨hpp, fun h2 => h.not_two_dvd (h2 ▸ Nat.dvd_of_mem_primeFactors hp), ?_, ?_⟩
  · rw [hfac p hpq, Nat.factorization_pow]
    exact ⟨m.factorization p, by simp [two_mul]⟩
  · rw [← Nat.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

private lemma str_special_ne_two {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : q ≠ 2 := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  rintro rfl
  apply h.not_two_dvd
  rw [hN]
  exact Dvd.dvd.mul_right (dvd_pow_self 2 (by obtain ⟨k, hk⟩ := ha; omega)) _

/-- A product of weighted ordinary row bounds gives a bound on the squared special prime
power by the squared ordinary part with the corresponding product weights.
No published source was checked; novelty not verified. -/
theorem prod_mul_special_pow_le_prod_mul_sq {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (u w : ℕ → ℕ)
    (hrow : ∀ p ∈ N.primeFactors.erase q,
      u p * q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q) ≤
        w p * p ^ N.factorization p) :
    (∏ p ∈ N.primeFactors.erase q, u p) * q ^ (2 * a) ≤
      (∏ p ∈ N.primeFactors.erase q, w p) * m ^ 2 := by
  obtain ⟨-, hqa, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hsum : ∑ p ∈ N.primeFactors.erase q, (σ 1 (p ^ N.factorization p)).factorization q =
      a := by
    rw [← hqa, factorization_eq_sum_erase h.2 hq (str_special_ne_two h hq hN hqm)]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Nat.factorization_def _ hq, ← Nat.padicValNat_def]
  have hprod := Finset.prod_le_prod hrow
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finset.mul_sum, hsum, ← sq_eq_ordinary_prod h hq hN hqm] at hprod
  exact hprod

private lemma str_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  calc
    (∑ i ∈ Finset.range (2 + 1), p ^ i) = 1 + p + p ^ 2 := by
      norm_num [Finset.sum_range_succ]
    _ = p ^ 2 + p + 1 := by ac_rfl

private lemma str_dvd_three {d n : ℕ} (h12 : d ∣ 12) (hdn : d ∣ n) (hn : Odd n) :
    d ∣ 3 := by
  have hd : Odd d := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ =>
    hn.not_two_dvd_nat ((show 2 ∣ d from ⟨k, by omega⟩).trans hdn)
  have hc : Nat.Coprime (2 ^ 2) d := (Nat.coprime_two_left.mpr hd).pow_left 2
  exact hc.symm.dvd_of_dvd_mul_left (show d ∣ 2 ^ 2 * 3 from h12)

private lemma str_order_dvd (p : ℕ) (hp : (p : ZMod 13) ≠ 0) :
    orderOf (p : ZMod 13) ∣ 12 := by
  have : Fact (Nat.Prime 13) := ⟨str_prime⟩
  exact ZMod.orderOf_dvd_card_sub_one hp

private lemma str_valuation_zero {p e : ℕ} (hp : p.Prime) (hp0 : (p : ZMod 13) ≠ 0)
    (hp3 : (p : ZMod 13) ^ 3 ≠ 1) (he : Even e) :
    (σ 1 (p ^ e)).factorization 13 = 0 := by
  rw [Nat.factorization_def _ str_prime, ← Nat.padicValNat_def]
  apply padicValNat_sigma_prime_pow_of_not_orderOf_dvd hp str_prime
  intro hd
  obtain ⟨k, hk⟩ := str_dvd_three (str_order_dvd p hp0) hd he.add_one
  apply hp3
  rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]

private def str_spike (c k p : ℕ) : ℕ := if p = c then k else 1

private lemma str_prod_spike (O : Finset ℕ) (c k : ℕ) :
    (∏ p ∈ O, str_spike c k p) = if c ∈ O then k else 1 := by
  simp only [str_spike, Finset.prod_ite_eq']

private lemma str_prod_spike_le (O : Finset ℕ) (c k : ℕ) (hk : 1 ≤ k) :
    (∏ p ∈ O, str_spike c k p) ≤ k := by
  rw [str_prod_spike]
  split <;> omega

private def str_weight (p : ℕ) : ℕ :=
  str_spike 3 19 p * str_spike 14600137274456049185171 2 p *
    str_spike 22384066606615859143319242320402727 3 p *
    str_spike 6779605828531585362945329435261372873457736192243 3 p

private lemma str_weight_pos (p : ℕ) : 1 ≤ str_weight p := by
  unfold str_weight str_spike
  split_ifs <;> decide

private lemma str_prod_weight_le (O : Finset ℕ) : (∏ p ∈ O, str_weight p) ≤ 342 := by
  simp only [str_weight, Finset.prod_mul_distrib]
  change _ ≤ 19 * 2 * 3 * 3
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (str_prod_spike_le O 3 19 (by decide))
    (str_prod_spike_le O 14600137274456049185171 2 (by decide)))
    (str_prod_spike_le O 22384066606615859143319242320402727 3 (by decide)))
    (str_prod_spike_le O 6779605828531585362945329435261372873457736192243 3 (by decide))

private lemma str_weighted_square {p v : ℕ} (h : str_survivor p v) :
    13 ^ (2 * v) ≤ str_weight p * p ^ 2 := by
  unfold str_survivor at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

/-- If the special prime is thirteen and the square root of the ordinary part is at most
the special prime power, some prime has exact exponent two and sends at least eighty
factors of thirteen in its divisor sum.
No published source was checked; novelty not verified. -/
theorem exists_row_pow_thirteen_dvd_of_le_special_pow {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hm : ¬ 13 ∣ m) (hle : m ≤ 13 ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 13 ^ 80 ∣ p ^ 2 + p + 1 := by
  by_contra hex
  have hnone {p : ℕ} (hp : p ∈ N.primeFactors) (he : N.factorization p = 2) :
      ¬ 13 ^ 80 ∣ p ^ 2 + p + 1 := fun hd => hex ⟨p, hp, he, hd⟩
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h str_prime hN hm
  have hwrow (p : ℕ) (hp : p ∈ N.primeFactors.erase 13) :
      13 ^ (2 * (σ 1 (p ^ N.factorization p)).factorization 13) ≤
        str_weight p * p ^ N.factorization p := by
    by_cases hlose : p ^ N.factorization p <
        13 ^ (2 * (σ 1 (p ^ N.factorization p)).factorization 13)
    · obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
      obtain ⟨hpp, hp2, hev, hpos⟩ := str_ordinary h str_prime hN hm hpN hpq
      have ho : orderOf (p : ZMod 13) = N.factorization p + 1 := by
        by_contra hne
        exact (not_lt_of_ge hlose.le)
          (pow_two_mul_factorization_sigma_prime_pow_lt hpp str_prime hp2 (by decide) hpq
            hev hpos hne)
      have hp0 : (p : ZMod 13) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => hpq ((Nat.prime_dvd_prime_iff_eq str_prime hpp).mp hd).symm
      have hidx : N.factorization p + 1 ∣ 12 := ho ▸ str_order_dvd p hp0
      have hdiv := str_dvd_three hidx (dvd_refl _) hev.add_one
      have hidxle := Nat.le_of_dvd (by decide : 0 < 3) hdiv
      have he : N.factorization p = 2 := by obtain ⟨k, hk⟩ := hev; omega
      rw [he, str_sigma_sq hpp, pow_mul'] at hlose
      have hlt := (Nat.pow_lt_pow_iff_left two_ne_zero).mp hlose
      have hv79 : (p ^ 2 + p + 1).factorization 13 ≤ 79 := by
        by_contra hh
        exact hnone hpN he
          ((str_prime.pow_dvd_iff_le_factorization (by omega : p ^ 2 + p + 1 ≠ 0)).mpr
            (by omega))
      rw [he, str_sigma_sq hpp]
      exact str_weighted_square (eq_of_prime_of_lt_pow_thirteen hpp rfl hlt hv79)
    · exact (le_of_not_gt hlose).trans (by
        simpa only [one_mul] using Nat.mul_le_mul_right (p ^ N.factorization p)
          (str_weight_pos p))
  have hp7 : Nat.Prime 7 := by decide
  have h7N : 7 ∣ N := half_succ_dvd h str_prime (hqa ▸ ha)
  have h7mem : 7 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp7, h7N, h.ne_zero⟩
  have h7O : 7 ∈ N.primeFactors.erase 13 := Finset.mem_erase.mpr ⟨by decide, h7mem⟩
  obtain ⟨-, -, he7, hpos7⟩ := str_ordinary h str_prime hN hm h7mem (by decide)
  have hv7 := str_valuation_zero hp7 (by decide) (by decide) he7
  have h19O (he : N.factorization 7 = 2) : 19 ∈ N.primeFactors.erase 13 := by
    have hd := EqSupport.sigma_component_dvd' h.ne_zero hp7
    rw [he, str_sigma_sq hp7, h.sigma_eq] at hd
    have hd19 : 19 ∣ 2 * N := (show 19 ∣ 7 ^ 2 + 7 + 1 by decide).trans hd
    have h19N := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 19 2) hd19
    exact Finset.mem_erase.mpr
      ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h19N, h.ne_zero⟩⟩
  let k := if N.factorization 7 = 2 then 49 else 2401
  let l := if N.factorization 7 = 2 then 49 else 1
  let u (p : ℕ) := str_spike 7 k p * str_spike 19 l p
  have h7cost : k ≤ 7 ^ N.factorization 7 := by
    by_cases he : N.factorization 7 = 2
    · norm_num [k, he]
    · have h4 : 4 ≤ N.factorization 7 := by obtain ⟨i, hi⟩ := he7; omega
      simpa only [k, ite_eq_right he] using Nat.pow_le_pow_right (by decide : 0 < 7) h4
  have hrow (p : ℕ) (hp : p ∈ N.primeFactors.erase 13) :
      u p * 13 ^ (2 * (σ 1 (p ^ N.factorization p)).factorization 13) ≤
        str_weight p * p ^ N.factorization p := by
    by_cases hp7eq : p = 7
    · subst p
      have hu : u 7 = k := by simp [u, str_spike]
      rw [hu, hv7, show str_weight 7 = 1 by decide, mul_zero, pow_zero, mul_one, one_mul]
      exact h7cost
    · by_cases hp19eq : p = 19
      · subst p
        by_cases he : N.factorization 7 = 2
        · obtain ⟨hp19, -, he19, hpos19⟩ := str_ordinary h str_prime hN hm
              (Finset.mem_erase.mp hp).2 (by decide)
          have hv19 := str_valuation_zero hp19 (by decide) (by decide) he19
          have h2 : 2 ≤ N.factorization 19 := by obtain ⟨i, hi⟩ := he19; omega
          have hu : u 19 = 49 := by simp [u, str_spike, l, he]
          rw [hu, hv19, show str_weight 19 = 1 by decide, mul_zero, pow_zero, mul_one, one_mul]
          exact (show 49 ≤ 19 ^ 2 by decide).trans
            (Nat.pow_le_pow_right (by decide : 0 < 19) h2)
        · have hu : u 19 = 1 := by simp [u, str_spike, l, he]
          rw [hu, one_mul]
          exact hwrow 19 hp
      · have hu : u p = 1 := by simp [u, str_spike, hp7eq, hp19eq]
        rw [hu, one_mul]
        exact hwrow p hp
  have hu : 2401 ≤ ∏ p ∈ N.primeFactors.erase 13, u p := by
    simp only [u, Finset.prod_mul_distrib, str_prod_spike, ite_eq_left h7O]
    by_cases he : N.factorization 7 = 2
    · rw [ite_eq_left (h19O he)]
      simpa only [k, l, ite_eq_left he] using (show 2401 ≤ 49 * 49 by decide)
    · simpa only [k, l, ite_eq_right he, ite_self, mul_one] using (show 2401 ≤ 2401 by decide)
  have hbound := prod_mul_special_pow_le_prod_mul_sq h str_prime hN hm u str_weight hrow
  have hs : m ^ 2 ≤ 13 ^ (2 * a) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left hle 2
  have hbad : 2401 * 13 ^ (2 * a) ≤ 342 * 13 ^ (2 * a) :=
    (Nat.mul_le_mul_right _ hu).trans (hbound.trans (Nat.mul_le_mul (str_prod_weight_le _) hs))
  have hpos : 0 < 13 ^ (2 * a) := pow_pos (by decide) _
  exact (not_lt_of_ge hbad) (Nat.mul_lt_mul_of_pos_right (by decide : 342 < 2401) hpos)

/-- If the square root of the ordinary part is at most the special power of thirteen,
the special exponent is at least eighty-one.
No published source was checked; novelty not verified. -/
theorem eightyone_le_special_exponent_thirteen_of_le_special_pow {N a m : ℕ}
    (h : OddPerfect N) (hN : N = 13 ^ a * m ^ 2) (hm : ¬ 13 ∣ m) (hle : m ≤ 13 ^ a) :
    81 ≤ a := by
  obtain ⟨p, hp, he, hd⟩ := exists_row_pow_thirteen_dvd_of_le_special_pow h hN hm hle
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h str_prime hN hm
  have hcomp := EqSupport.sigma_component_dvd' h.ne_zero (Nat.prime_of_mem_primeFactors hp)
  rw [he, str_sigma_sq (Nat.prime_of_mem_primeFactors hp), h.sigma_eq] at hcomp
  have hcop : Nat.Coprime (13 ^ 80) 2 := (show Nat.Coprime 13 2 by decide).pow_left 80
  have hdiv : 13 ^ 80 ∣ N := hcop.dvd_of_dvd_mul_left (hd.trans hcomp)
  have h80 := (str_prime.pow_dvd_iff_le_factorization h.ne_zero).mp hdiv
  have h4 := (special_mod_four h str_prime (hqa ▸ ha)).2
  omega

/-- If the special exponent of thirteen is at most eighty, the special prime power is
strictly below the square root of the ordinary part.
No published source was checked; novelty not verified. -/
theorem special_pow_thirteen_lt_of_special_exponent_le {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 13 ^ a * m ^ 2) (hm : ¬ 13 ∣ m) (ha : a ≤ 80) : 13 ^ a < m := by
  by_contra hle
  have := eightyone_le_special_exponent_thirteen_of_le_special_pow h hN hm (le_of_not_gt hle)
  omega

end OddPerfect

#print axioms OddPerfect.eq_or_add_add_one_eq_of_pow_thirteen_dvd
#print axioms OddPerfect.eq_of_prime_of_lt_pow_thirteen
#print axioms OddPerfect.prod_mul_special_pow_le_prod_mul_sq
#print axioms OddPerfect.exists_row_pow_thirteen_dvd_of_le_special_pow
#print axioms OddPerfect.eightyone_le_special_exponent_thirteen_of_le_special_pow
#print axioms OddPerfect.special_pow_thirteen_lt_of_special_exponent_le
