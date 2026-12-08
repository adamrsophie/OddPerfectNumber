import OddPerfect.VietaPairs
import OddPerfect.SpecialHalfSquarePart

/-!
# Half the special divisor sum at special exponent 5

Setting: N = q^5 m^2 odd perfect with special prime q, σ(q^5)/2 = T = b^2 u with u squarefree,
h = m/(u b). Here σ(q^5) = (q + 1)(q^2 + q + 1)(q^2 - q + 1). A prime p with q ∣ p^2 + p + 1
and p ∣ σ(q^5) does not divide q + 1, and with the plus factor it satisfies
p^2 + q^2 + p + q + 1 = 5 p q (Vieta pairs), with the minus factor
p^2 + q^2 + p - q + 1 = 3 p q (a mixed Vieta descent proved here). Each such p is a root of one
of two quadratics, so there are at most three of them, and q^2 never divides p^2 + p + 1 (that
would force q ∣ 31 or q ∣ 7). So the rows of the exponent 2 primes of u outside b h carry at
most three of the five factors q of σ(m^2); the other two divide σ(m'^2), where m' = m/U1 and
U1 is the product of those primes, and m' ≤ (b h)^2. Hence q^2 < 2 (b h)^4 for every N with
special exponent 5, and q^2 < 32 b^8 on the branch m ≤ q^5. Also: if p^2 ∣ σ(q^5), then
q ∤ p^2 + p + 1.
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shf_minus_add {y : ℕ} (hy : 1 ≤ y) :
    (y ^ 2 - y + 1) + y = y ^ 2 + 1 := by
  have hle : y ≤ y ^ 2 := by
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right y hy
  omega

private lemma shf_mixed_coefficient (l n : ℕ) :
    ∀ (x y : ℤ), 1 ≤ x → 1 ≤ y → x.toNat + y.toNat = n →
      x ^ 2 + y ^ 2 + x + 1 = l * x * y + y → l = 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hx hy hs he
    by_cases hx1 : x = 1
    · subst x
      have hd : y ∣ (3 : ℤ) := ⟨(l : ℤ) + 1 - y, by linear_combination he⟩
      have hd' : y.toNat ∣ (3 : ℕ) := by
        have hc := Int.toNat_of_nonneg (show 0 ≤ y by omega)
        have hd'' : (y.toNat : ℤ) ∣ ((3 : ℕ) : ℤ) := by rw [hc]; exact hd
        exact_mod_cast hd''
      have hpos : 1 ≤ y.toNat := by omega
      have hle := Nat.le_of_dvd (by decide : 0 < 3) hd'
      have hnot : y.toNat ≠ 2 := by
        intro he
        rw [he] at hd'
        exact (by decide : ¬ (2 : ℕ) ∣ 3) hd'
      have hcases' : y = 1 ∨ y = 3 := by omega
      rcases hcases' with rfl | rfl <;> norm_num at he <;> omega
    by_cases hy1 : y = 1
    · subst y
      have hd : x ∣ (1 : ℤ) := ⟨(l : ℤ) - x - 1, by linear_combination he⟩
      have hd' : x.toNat ∣ (1 : ℕ) := by
        have hc := Int.toNat_of_nonneg (show 0 ≤ x by omega)
        have hd'' : (x.toNat : ℤ) ∣ ((1 : ℕ) : ℤ) := by rw [hc]; exact hd
        exact_mod_cast hd''
      have := Nat.dvd_one.mp hd'
      omega
    by_cases hxy : x = y
    · subst y
      have hd : x ∣ (1 : ℤ) := ⟨(l : ℤ) * x - 2 * x, by linear_combination he⟩
      have hd' : x.toNat ∣ (1 : ℕ) := by
        have hc := Int.toNat_of_nonneg (show 0 ≤ x by omega)
        have hd'' : (x.toNat : ℤ) ∣ ((1 : ℕ) : ℤ) := by rw [hc]; exact hd
        exact_mod_cast hd''
      have := Nat.dvd_one.mp hd'
      omega
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · let z : ℤ := (l : ℤ) * x + 1 - y
      have hzprod : y * z = x ^ 2 + x + 1 := by
        dsimp [z]
        linear_combination -he
      have hz : 1 ≤ z := by
        by_contra hn
        have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ y by omega)
          (show z ≤ 0 by omega)
        nlinarith only [hh, hzprod, hx, sq_nonneg x]
      have hzy : z < y := by
        by_contra hn
        have hh := mul_le_mul (show x + 1 ≤ y by omega) (show x + 1 ≤ z by omega)
          (show 0 ≤ x + 1 by omega) (show 0 ≤ y by omega)
        nlinarith only [hh, hzprod, hx]
      have hzEq : x ^ 2 + z ^ 2 + x + 1 = l * x * z + z := by
        dsimp [z]
        linear_combination he
      exact ih (x.toNat + z.toNat) (by omega) x z hx hz rfl hzEq
    · let z : ℤ := (l : ℤ) * y - 1 - x
      have hzprod : x * z = y ^ 2 - y + 1 := by
        dsimp [z]
        linear_combination -he
      have hz : 1 ≤ z := by
        by_contra hn
        have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by omega)
          (show z ≤ 0 by omega)
        have hy' := mul_nonneg (show 0 ≤ y by omega) (show 0 ≤ y - 1 by omega)
        nlinarith only [hh, hzprod, hy']
      have hzx : z < x := by
        by_contra hn
        have hh := mul_le_mul hgt.le (show y ≤ z by omega) (show 0 ≤ y by omega)
          (show 0 ≤ x by omega)
        nlinarith only [hh, hzprod, show 2 ≤ y by omega]
      have hzEq : z ^ 2 + y ^ 2 + z + 1 = l * z * y + y := by
        dsimp [z]
        linear_combination he
      exact ih (z.toNat + y.toNat) (by omega) z y hz hy rfl hzEq

private lemma shf_mixed {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h1 : x ∣ y ^ 2 - y + 1)
    (h2 : y ∣ phi3 x) : x ^ 2 + y ^ 2 + x + 1 = 3 * x * y + y := by
  have hm := shf_minus_add hy
  have hcop : Nat.Coprime x y := by
    change x.gcd y = 1
    apply Nat.dvd_one.mp
    have hd := (Nat.gcd_dvd_left x y).trans h1
    have hy' := Nat.gcd_dvd_right x y
    have hy2 := hy'.trans (dvd_pow_self y two_ne_zero)
    have hh := dvd_add hd hy'
    rw [hm, add_comm] at hh
    exact (Nat.dvd_add_left hy2).mp hh
  let G := (y ^ 2 - y + 1) + x * (x + 1)
  have hxG : x ∣ G := dvd_add h1 (dvd_mul_right x _)
  have hGy : G + y = phi3 x + y ^ 2 := by
    unfold G phi3
    nlinarith only [hm]
  have hyG : y ∣ G := by
    apply (Nat.dvd_add_left (dvd_refl y)).mp
    rw [hGy]
    exact dvd_add h2 (dvd_pow_self y two_ne_zero)
  obtain ⟨l, hl⟩ := hcop.mul_dvd_of_dvd_of_dvd hxG hyG
  have he : x ^ 2 + y ^ 2 + x + 1 = l * x * y + y := by
    unfold phi3 at hGy
    nlinarith only [hGy, hl]
  have he' : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + x + 1 = (l : ℤ) * x * y + y := by
    exact_mod_cast he
  have hl3 := shf_mixed_coefficient l (x + y) (x : ℤ) (y : ℤ)
    (by exact_mod_cast hx) (by exact_mod_cast hy) (by simp) he'
  simpa only [hl3] using he

private lemma shf_sigma_five {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 5) = (q + 1) * phi3 q * (q ^ 2 - q + 1) := by
  have hq1 := hq.one_lt.le
  have hle : q ≤ q ^ 2 := by
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right q hq1
  rw [sigma_one_apply_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold phi3
  zify [hle]
  ring

private lemma shf_euler_phi3 {q x : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hd : q ∣ phi3 x) : q % 3 = 1 ∧ 13 ≤ q := by
  have h3 := prime_dvd_phi3_mod_three hq (by omega) hd
  have hq2 := hq.two_le
  refine ⟨h3, ?_⟩
  by_contra hn
  interval_cases q <;> omega

private lemma shf_not_dvd_self_phi3 {q : ℕ} (hq : q.Prime) : ¬ q ∣ phi3 q :=
  fun hd => hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (phi3_coprime_self q).symm hd)

private lemma shf_not_dvd_succ {q p : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hqp : q ∣ phi3 p) : ¬ p ∣ q + 1 := by
  rintro ⟨d, hd⟩
  have hq13 := (shf_euler_phi3 hq hq4 hqp).2
  have hqnp : ¬ q ∣ p := by
    intro h
    have hs : q ∣ q + 1 := by rw [hd]; exact dvd_mul_of_dvd_left h d
    have h1 := (Nat.dvd_add_left (dvd_refl q)).mp
      (show q ∣ 1 + q by simpa only [add_comm] using hs)
    exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
  have he : p ^ 2 * phi3 d = phi3 p + q * (q + 2 + p) := by
    calc
      p ^ 2 * phi3 d = (p * d) ^ 2 + p * (p * d) + p ^ 2 := by unfold phi3; ring
      _ = _ := by rw [← hd]; unfold phi3; ring
  have hqd : q ∣ phi3 d := by
    have hmul : q ∣ p ^ 2 * phi3 d := he.symm ▸ dvd_add hqp (dvd_mul_right q _)
    exact (hq.dvd_mul.mp hmul).resolve_left (fun h => hqnp (hq.dvd_of_dvd_pow h))
  have hsmall : ∀ t : ℕ,
      1 ≤ t → t ^ 2 ≤ q + 1 → t ∣ q + 1 → q ∣ phi3 t → False := by
    intro t ht ht2 htd hqt
    have hbound : t + 2 < q := by
      by_cases hcase : t = 1
      · omega
      have hh := Nat.mul_le_mul_right t (show 2 ≤ t by omega)
      rw [← pow_two] at hh
      omega
    have hlt : phi3 t < 2 * q := by unfold phi3; omega
    obtain ⟨k, hk⟩ := hqt
    have hk1 : k = 1 := by
      by_contra hne
      have hk0 : k ≠ 0 := by
        intro hz
        unfold phi3 at hk
        simp only [hz, mul_zero] at hk
        omega
      have := Nat.mul_le_mul_left q (show 2 ≤ k by omega)
      omega
    rw [hk1, mul_one] at hk
    have heq : 2 + t * (t + 1) = q + 1 := by
      unfold phi3 at hk
      nlinarith only [hk]
    have htdiv : t ∣ 2 :=
      (Nat.dvd_add_left (dvd_mul_right t (t + 1))).mp (heq.symm ▸ htd)
    have htmax := Nat.le_of_dvd (by decide : 0 < 2) htdiv
    interval_cases t <;> norm_num [phi3] at hk <;> omega
  have hp : 1 ≤ p := by
    by_contra hn
    have hz : p = 0 := by omega
    rw [hz, zero_mul] at hd
    omega
  have hd' : 1 ≤ d := by
    by_contra hn
    have hz : d = 0 := by omega
    rw [hz, mul_zero] at hd
    omega
  rcases le_total p d with hpd | hdp
  · refine hsmall p hp ?_ ⟨d, hd⟩ hqp
    rw [pow_two, hd]
    exact Nat.mul_le_mul_left p hpd
  · refine hsmall d hd' ?_ ⟨p, by simpa only [mul_comm] using hd⟩ hqd
    rw [pow_two, hd]
    exact Nat.mul_le_mul_right d hdp

private lemma shf_factor_cases {q p : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hp : p.Prime) (hT : p ∣ σ 1 (q ^ 5)) (hd : q ∣ phi3 p) :
    (p ∣ phi3 q ∧ ¬ p ∣ q ^ 2 - q + 1) ∨ (p ∣ q ^ 2 - q + 1 ∧ ¬ p ∣ phi3 q) := by
  have hq13 := (shf_euler_phi3 hq hq4 hd).2
  have hn2 : ¬ p ∣ 2 := by
    intro hh
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh
    subst p
    have h7 : q ∣ 7 := by simpa [phi3] using hd
    have := Nat.le_of_dvd (by decide : 0 < 7) h7
    omega
  have hnq : ¬ p ∣ q := by
    intro hh
    have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp hh
    subst p
    exact shf_not_dvd_self_phi3 hq hd
  have hm := shf_minus_add hq.one_lt.le
  have he : phi3 q = 2 * q + (q ^ 2 - q + 1) := by unfold phi3; omega
  have hdisj : p ∣ phi3 q → p ∣ q ^ 2 - q + 1 → False := by
    intro hplus hminus
    rw [he] at hplus
    exact (hp.dvd_mul.mp ((Nat.dvd_add_left hminus).mp hplus)).elim hn2 hnq
  rw [shf_sigma_five hq] at hT
  rcases hp.dvd_mul.mp hT with hleft | hminus
  · have hplus := (hp.dvd_mul.mp hleft).resolve_left (shf_not_dvd_succ hq hq4 hd)
    exact Or.inl ⟨hplus, hdisj hplus⟩
  · exact Or.inr ⟨hminus, fun hplus => hdisj hplus hminus⟩

private lemma shf_minus_squares {q p : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hp : p.Prime) (hm : p ∣ q ^ 2 - q + 1) (hd : q ∣ phi3 p) :
    (¬ q ^ 2 ∣ phi3 p) ∧ (¬ p ^ 2 ∣ q ^ 2 - q + 1) := by
  have hi := shf_mixed hp.one_lt.le hq.one_lt.le hm hd
  have hq13 := (shf_euler_phi3 hq hq4 hd).2
  constructor
  · rintro ⟨k, hk⟩
    have hmul : q * (3 * p + 1) = q * (q * (k + 1)) := by
      unfold phi3 at hk
      nlinarith only [hi, hk]
    have he := Nat.eq_of_mul_eq_mul_left hq.pos hmul
    have hl : q ∣ 3 * p + 1 := ⟨_, he⟩
    have heq : 7 + (3 * p + 1) * (3 * p + 1 + 1) = 9 * phi3 p := by
      unfold phi3
      ring
    have hdiv : q ∣ 7 + (3 * p + 1) * (3 * p + 1 + 1) :=
      heq.symm ▸ dvd_mul_of_dvd_right hd 9
    have := Nat.le_of_dvd (by decide : 0 < 7)
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left hl _)).mp hdiv)
    omega
  · rintro ⟨k, hk⟩
    let M := q ^ 2 - q + 1
    change M = p ^ 2 * k at hk
    have hMq : M + q = q ^ 2 + 1 := shf_minus_add hq.one_lt.le
    have hmul : p * (3 * q) = p * (p * (k + 1) + 1) := by
      nlinarith only [hi, hMq, hk]
    have he := Nat.eq_of_mul_eq_mul_left hp.pos hmul
    let a := p * (k + 1)
    change 3 * q = a + 1 at he
    have ha : p ∣ a := dvd_mul_right p _
    have hqM : p ∣ M := hm
    have heq : 7 + a ^ 2 = 9 * M + a := by
      have hh := congrArg (fun x : ℕ => x ^ 2) he
      nlinarith only [hMq, he, hh]
    have hdiv : p ∣ 7 + a ^ 2 := heq.symm ▸ dvd_add (dvd_mul_of_dvd_right hqM 9) ha
    have ha2 := ha.trans (dvd_pow_self a two_ne_zero)
    have h7 : p ∣ 7 := (Nat.dvd_add_left ha2).mp hdiv
    have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).mp h7
    subst p
    have h57 : q ∣ 3 * 19 := by simpa [phi3] using hd
    rcases hq.dvd_mul.mp h57 with h3 | h19
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
    · have h19' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp h19
      omega

private lemma shf_no_row_square {q p : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hp : p.Prime) (hT : p ∣ σ 1 (q ^ 5)) (hd : q ∣ phi3 p) : ¬ q ^ 2 ∣ phi3 p := by
  rcases shf_factor_cases hq hq4 hp hT hd with ⟨hplus, _⟩ | ⟨hminus, _⟩
  · intro h
    exact not_sq_dvd_phi3_pair hq hp h hplus
  · exact (shf_minus_squares hq hq4 hp hminus hd).1

private lemma shf_padic_eq_factorization {q n : ℕ} (hq : q.Prime) :
    padicValNat q n = n.factorization q := by
  rw [Nat.factorization_def _ hq, Nat.padicValNat_def]

private lemma shf_pow_dvd_iff {q n k : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    q ^ k ∣ n ↔ k ≤ padicValNat q n := by
  constructor
  · intro hd
    have hf := ((Nat.factorization_le_iff_dvd (pow_ne_zero k hq.ne_zero) hn).mpr hd) q
    rw [Nat.Prime.factorization_pow hq, Finsupp.single_eq_same,
      ← shf_padic_eq_factorization hq] at hf
    exact hf
  · intro hk
    apply (pow_dvd_pow q hk).trans
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd _ _

private lemma shf_val_mul {q a b : ℕ} (hq : q.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat q (a * b) = padicValNat q a + padicValNat q b := by
  simp only [shf_padic_eq_factorization hq, Nat.factorization_mul ha hb, Finsupp.add_apply]

private lemma shf_root_sum {s c x y : ℕ} (hne : x ≠ y)
    (hx : x ^ 2 + c = s * x) (hy : y ^ 2 + c = s * y) : x + y = s := by
  zify at hx hy
  have he : ((x : ℤ) - y) * (x + y - s) = 0 := by linear_combination hx - hy
  rcases mul_eq_zero.mp he with h | h
  · exact False.elim (hne (by exact_mod_cast sub_eq_zero.mp h))
  · have hh := sub_eq_zero.mp h
    exact_mod_cast hh

private lemma shf_card_le_one {S : Finset ℕ}
    (hn : ¬ ∃ x ∈ S, ∃ y ∈ S, x ≠ y) : S.card ≤ 1 := by
  by_cases hs : S.Nonempty
  · obtain ⟨x, hx⟩ := hs
    have hsub : S ⊆ {x} := by
      intro y hy
      have he : y = x := by
        by_contra hne
        exact hn ⟨y, hy, x, hx, hne⟩
      simpa using he
    simpa using Finset.card_le_card hsub
  · have hnS : ∀ x, x ∉ S := fun x hx => hs ⟨x, hx⟩
    have he : S = ∅ := by ext x; simp [hnS]
    simp [he]

private lemma shf_card_roots {S : Finset ℕ} {s c : ℕ}
    (hS : ∀ x ∈ S, x ^ 2 + c = s * x) : S.card ≤ 2 := by
  by_cases he : ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  · obtain ⟨x, hx, y, hy, hne⟩ := he
    have hsub : S ⊆ ({x, y} : Finset ℕ) := by
      intro z hz
      by_cases hzx : x = z
      · simp [← hzx]
      · have hxy := shf_root_sum hne (hS x hx) (hS y hy)
        have hxz := shf_root_sum hzx (hS x hx) (hS z hz)
        have hzy : z = y := by omega
        simp [hzy]
    have hc : ({x, y} : Finset ℕ).card = 2 := by simp [hne]
    simpa only [hc] using Finset.card_le_card hsub
  · exact (shf_card_le_one he).trans (by decide)

private lemma shf_no_minus_thirteen {p : ℕ} (h : p ^ 2 + 157 = 38 * p) : False := by
  have hp : p ≤ 38 := by
    by_contra hn
    have hh := Nat.mul_le_mul_right p (show 38 ≤ p by omega)
    nlinarith only [h, hh]
  interval_cases p <;> norm_num at h

private lemma shf_sum_val {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ σ 1 (q ^ 5)) :
    ∑ p ∈ S, padicValNat q (phi3 p) ≤ 3 := by
  let E := S.filter (fun p => q ∣ phi3 p)
  let P := E.filter (fun p => p ∣ phi3 q)
  let M := E.filter (fun p => p ∣ q ^ 2 - q + 1)
  have hrows : ∀ p ∈ S, padicValNat q (phi3 p) = if q ∣ phi3 p then 1 else 0 := by
    intro p hp
    have hn : phi3 p ≠ 0 := by unfold phi3; omega
    have h1 : q ∣ phi3 p ↔ 1 ≤ padicValNat q (phi3 p) := by
      simpa only [pow_one] using (shf_pow_dvd_iff (k := 1) hq hn)
    by_cases hd : q ∣ phi3 p
    · have hnot := shf_no_row_square hq hq4 (hS p hp).1 (hS p hp).2 hd
      have hle : ¬ 2 ≤ padicValNat q (phi3 p) :=
        fun hh => hnot ((shf_pow_dvd_iff hq hn).mpr hh)
      have hpos := h1.mp hd
      simp [hd]
      omega
    · have hnot : ¬ 1 ≤ padicValNat q (phi3 p) := fun hh => hd (h1.mpr hh)
      simp [hd]
      omega
  have hsum : (∑ p ∈ S, padicValNat q (phi3 p)) = E.card := by
    calc
      _ = ∑ p ∈ S, if q ∣ phi3 p then 1 else 0 :=
        Finset.sum_congr rfl hrows
      _ = ∑ _p ∈ E, 1 := by unfold E; rw [Finset.sum_filter]
      _ = E.card := by simp
  have hsub : E ⊆ P ∪ M := by
    intro p hp
    have ⟨hps, hpd⟩ := Finset.mem_filter.mp hp
    rcases shf_factor_cases hq hq4 (hS p hps).1 (hS p hps).2 hpd with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, h.1⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, h.1⟩))
  have hpdata : ∀ p ∈ P, p.Prime ∧ p ∣ phi3 q ∧ q ∣ phi3 p := by
    intro p hp
    have ⟨he, hpq⟩ := Finset.mem_filter.mp hp
    have ⟨hs, hqp⟩ := Finset.mem_filter.mp he
    exact ⟨(hS p hs).1, hpq, hqp⟩
  have hproot : ∀ p ∈ P, p ^ 2 + phi3 q = (5 * q - 1) * p := by
    intro p hp
    have hi := invariant_of_dvd_phi3 (hpdata p hp).2.1 (hpdata p hp).2.2
    have hqle : 1 ≤ 5 * q := by have := hq.two_le; omega
    unfold phi3
    zify [hqle] at hi ⊢
    linear_combination hi
  have hmroot : ∀ p ∈ M, p ^ 2 + (q ^ 2 - q + 1) = (3 * q - 1) * p := by
    intro p hp
    have ⟨he, hpq⟩ := Finset.mem_filter.mp hp
    have ⟨hs, hqp⟩ := Finset.mem_filter.mp he
    have hi := shf_mixed (hS p hs).1.one_lt.le hq.one_lt.le hpq hqp
    have hqle : 1 ≤ 3 * q := by have := hq.two_le; omega
    have hq2 : q ≤ q ^ 2 := by
      simpa only [pow_two, one_mul] using Nat.mul_le_mul_right q hq.one_lt.le
    zify [hqle, hq2] at hi ⊢
    linear_combination hi
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le P M)
  rw [hsum]
  by_cases hd : ∃ x ∈ P, ∃ y ∈ P, x ≠ y
  · obtain ⟨x, hx, y, hy, hne⟩ := hd
    obtain ⟨hpx, hxp, hqx⟩ := hpdata x hx
    obtain ⟨hpy, hyp, hqy⟩ := hpdata y hy
    have he := (chained_prime_pairs hpx hq hpy hne hxp hqx hyp hqy).1
    have hnotM : ∀ p, p ∉ M := by
      intro p hp
      have hroot := hmroot p hp
      rw [he] at hroot
      have hc1 : (13 : ℕ) ^ 2 - 13 + 1 = 157 := by decide
      have hc2 : 3 * (13 : ℕ) - 1 = 38 := by decide
      rw [hc1, hc2] at hroot
      exact shf_no_minus_thirteen hroot
    have hM : M = ∅ := by ext p; simp [hnotM]
    have hP := shf_card_roots hproot
    rw [hM, Finset.card_empty, add_zero] at hc
    omega
  · have hP := shf_card_le_one hd
    have hM := shf_card_roots hmroot
    omega

private lemma shf_q4 {N q m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ 5 * m ^ 2) (hqm : ¬ q ∣ m) : q % 4 = 1 := by
  have hqd : q ∣ N := by
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by decide : (5 : ℕ) ≠ 0)) (m ^ 2)
  have hmd : m ^ 2 ∣ N := by
    rw [hN]
    exact dvd_mul_of_dvd_right (dvd_refl (m ^ 2)) (q ^ 5)
  have hqo := Nat.odd_iff.mp (h.odd.of_dvd_nat hqd)
  have hmo := Nat.odd_iff.mp (h.odd.of_dvd_nat hmd)
  by_contra hn
  have hd : 4 ∣ q + 1 := by omega
  have hs : 4 ∣ σ 1 (q ^ 5) := by
    rw [shf_sigma_five hq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  have hprod := sigma_special_mul_eulerIndex h hq hN hqm
  have hm : 4 ∣ 2 * m ^ 2 := hprod ▸ dvd_mul_of_dvd_left hs _
  omega

private lemma shf_dvd_prod {q : ℕ} (hq : q.Prime) (S : Finset ℕ) :
    q ∣ (∏ p ∈ S, p) ↔ ∃ p ∈ S, q ∣ p := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    constructor
    · intro hd
      exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))
    · rintro ⟨p, hp, _⟩
      simp at hp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, hq.dvd_mul, ih]
    constructor
    · rintro (hd | ⟨r, hr, hd⟩)
      · exact ⟨p, Finset.mem_insert_self _ _, hd⟩
      · exact ⟨r, Finset.mem_insert_of_mem hr, hd⟩
    · rintro ⟨r, hr, hd⟩
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact Or.inl hd
      · exact Or.inr ⟨r, hr, hd⟩

private lemma shf_prod_coprime {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S, Nat.Coprime p n) : Nat.Coprime (∏ p ∈ S, p) n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    exact (hS p (Finset.mem_insert_self _ _)).mul_left
      (ih fun r hr => hS r (Finset.mem_insert_of_mem hr))

private lemma shf_coprime_prod_of_not_mem {p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hS : ∀ r ∈ S, r.Prime) (hn : p ∉ S) :
    Nat.Coprime p (∏ r ∈ S, r) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨r, hr, hdr⟩ := (shf_dvd_prod hp S).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (hS r hr)).mp hdr
  exact hn (he.symm ▸ hr)

private lemma shf_prod_primes_dvd {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    have h := hS p (Finset.mem_insert_self _ _)
    have ht : ∀ r ∈ S, r.Prime ∧ r ∣ n := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hc := shf_coprime_prod_of_not_mem h.1 (fun r hr => (ht r hr).1) hp
    exact hc.mul_dvd_of_dvd_of_dvd h.2 (ih ht)

private lemma shf_sigma_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    σ 1 ((∏ p ∈ S, p) ^ 2) = ∏ p ∈ S, phi3 p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have h := hS p (Finset.mem_insert_self _ _)
    have ht : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hc := shf_coprime_prod_of_not_mem h ht hp
    rw [Finset.prod_insert hp, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 2),
      sigma_prime_sq h, ih ht, Finset.prod_insert hp]

private lemma shf_prod_sq_le (S : Finset ℕ) :
    (∏ p ∈ S, p) ^ 2 ≤ ∏ p ∈ S, phi3 p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, mul_pow]
    exact Nat.mul_le_mul (sq_lt_phi3 p).le ih

private lemma shf_val_prod {q : ℕ} (hq : q.Prime) (S : Finset ℕ) :
    padicValNat q (∏ p ∈ S, phi3 p) = ∑ p ∈ S, padicValNat q (phi3 p) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (fun hd => hq.ne_one (Nat.dvd_one.mp hd))
  | @insert p S hp ih =>
    have hpos : ∀ r : ℕ, 0 < phi3 r := fun r => (Nat.zero_le _).trans_lt (sq_lt_phi3 r)
    have ht : 0 < ∏ r ∈ S, phi3 r := Finset.prod_pos fun r _ => hpos r
    rw [Finset.prod_insert hp, Finset.sum_insert hp, shf_val_mul hq (hpos p).ne' ht.ne', ih]

private lemma shf_total_val {N q m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ 5 * m ^ 2) (hqm : ¬ q ∣ m) : padicValNat q (σ 1 (m ^ 2)) = 5 := by
  have hm : m ≠ 0 := fun hz => hqm (hz.symm ▸ dvd_zero q)
  have hpos := (sigma_pos 1 _ (pow_ne_zero 2 hm)).ne'
  have hs := sigma_sq_eq_mul_eulerIndex h hq hN hqm
  have hindex : ¬ q ∣ eulerIndex q 5 m :=
    fun hd => hqm (hq.dvd_of_dvd_pow (hd.trans (eulerIndex_dvd_sq h hq hN hqm)))
  have h5 : 5 ≤ padicValNat q (σ 1 (m ^ 2)) := (shf_pow_dvd_iff hq hpos).mp ⟨_, hs⟩
  have h6 : ¬ 6 ≤ padicValNat q (σ 1 (m ^ 2)) := by
    intro hl
    obtain ⟨d, hd⟩ := (shf_pow_dvd_iff hq hpos).mpr hl
    rw [hs, show q ^ 6 = q ^ 5 * q by ring, mul_assoc] at hd
    exact hindex ⟨d, Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 5) hd⟩
  omega

private lemma shf_split {u X : ℕ} (hu : Squarefree u) :
    let A := u.primeFactors.filter (fun p => ¬ p ∣ X)
    let U := ∏ p ∈ A, p
    ∃ V : ℕ, U * V = u ∧ V ∣ X ∧ Nat.Coprime U (V * X) := by
  intro A U
  let B := u.primeFactors \ A
  let V := ∏ p ∈ B, p
  have hA : A ⊆ u.primeFactors := fun _ hp => (Finset.mem_filter.mp hp).1
  have hB : ∀ p ∈ B, p.Prime := fun _ hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have hprod : ∏ p ∈ u.primeFactors, p = u := Nat.prod_primeFactors_of_squarefree hu
  have he : U * V = u := by
    change (∏ p ∈ A, p) * (∏ p ∈ u.primeFactors \ A, p) = u
    rw [mul_comm, Finset.prod_sdiff hA]
    exact hprod
  have hd : V ∣ X := by
    apply shf_prod_primes_dvd
    intro p hp
    obtain ⟨hpU, hpA⟩ := Finset.mem_sdiff.mp hp
    refine ⟨hB p hp, ?_⟩
    by_contra hpd
    exact hpA (Finset.mem_filter.mpr ⟨hpU, hpd⟩)
  refine ⟨V, he, hd, shf_prod_coprime ?_⟩
  intro p hp
  obtain ⟨hpu, hpn⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hpu
  have hpB : p ∉ B := fun hh => (Finset.mem_sdiff.mp hh).2 hp
  have hpV := shf_coprime_prod_of_not_mem hprime hB hpB
  apply hprime.coprime_iff_not_dvd.mpr
  intro hh
  exact (hprime.dvd_mul.mp hh).elim (hprime.coprime_iff_not_dvd.mp hpV) hpn

/-- Mixed Vieta pair: if `x ∣ y ^ 2 - y + 1` and `y ∣ x ^ 2 + x + 1` with `x, y ≥ 1`, then
`x ^ 2 + y ^ 2 + x - y + 1 = 3 x y`, written without subtraction.
No published source was checked; novelty not verified. -/
theorem mixed_pair_invariant {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h1 : x ∣ y ^ 2 - y + 1)
    (h2 : y ∣ x ^ 2 + x + 1) : x ^ 2 + y ^ 2 + x + 1 = 3 * x * y + y :=
  shf_mixed hx hy h1 h2

/-- If `p ^ 2` divides `σ(q ^ 5)` for an Euler prime `q`, then `q` does not divide
`p ^ 2 + p + 1`.
No published source was checked; novelty not verified. -/
theorem not_dvd_phi3_of_sq_dvd_sigma_five {q p : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hp : p.Prime) (hpT : p ^ 2 ∣ σ 1 (q ^ 5)) : ¬ q ∣ p ^ 2 + p + 1 := by
  intro hd
  change q ∣ phi3 p at hd
  have hT := (dvd_pow_self p two_ne_zero).trans hpT
  have hcop := (hp.coprime_iff_not_dvd.mpr (shf_not_dvd_succ hq hq4 hd)).pow_left 2
  rw [shf_sigma_five hq, mul_assoc] at hpT
  have hmul := hcop.dvd_of_dvd_mul_left hpT
  rcases shf_factor_cases hq hq4 hp hT hd with ⟨_, hminus⟩ | ⟨hm, hplus⟩
  · have hc := (hp.coprime_iff_not_dvd.mpr hminus).pow_left 2
    rw [mul_comm] at hmul
    exact not_sq_dvd_phi3_pair hp hq (hc.dvd_of_dvd_mul_left hmul) hd
  · have hc := (hp.coprime_iff_not_dvd.mpr hplus).pow_left 2
    exact (shf_minus_squares hq hq4 hp hm hd).2 (hc.dvd_of_dvd_mul_left hmul)

/-- For an Euler prime `q` and distinct primes `p` dividing `σ(q ^ 5)`, the rows
`p ^ 2 + p + 1` carry at most three factors `q` in total.
No published source was checked; novelty not verified. -/
theorem sum_padicValNat_phi3_le_three {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ σ 1 (q ^ 5)) :
    ∑ p ∈ S, padicValNat q (p ^ 2 + p + 1) ≤ 3 :=
  shf_sum_val hq hq4 hS

/-- Special exponent 5: `q ^ 2 < 2 * (b * h) ^ 4` with `h = m / (u * b)`, for every odd
perfect `N`.
No published source was checked; novelty not verified. -/
theorem special_sq_lt_of_special_five {N q m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ 5 * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ 5) / 2 = b ^ 2 * u)
    (hu : Squarefree u) :
    q ^ 2 < 2 * (b * (m / (u * b))) ^ 4 := by
  let X := b * (m / (u * b))
  change q ^ 2 < 2 * X ^ 4
  have hm : m ≠ 0 := fun hz => hqm (hz.symm ▸ dvd_zero q)
  have hq4 := shf_q4 h hq hN hqm
  have hbulk := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hmx : m = u * X := by
    dsimp [X]
    rw [← mul_assoc]
    exact (Nat.mul_div_cancel' hbulk).symm
  have hσ : σ 1 (q ^ 5) = 2 * (b ^ 2 * u) := by
    have hd : 2 ∣ σ 1 (q ^ 5) := by
      rw [shf_sigma_five hq]
      have h2 : 2 ∣ q + 1 := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
    rw [← hT]
    exact (Nat.mul_div_cancel' hd).symm
  let A := u.primeFactors.filter (fun p => ¬ p ∣ X)
  let U := ∏ p ∈ A, p
  obtain ⟨V, hUV, hVX, hcop⟩ := shf_split (X := X) hu
  change U * V = u at hUV
  change Nat.Coprime U (V * X) at hcop
  let R := V * X
  have hUR : m = U * R := by
    unfold R
    rw [← mul_assoc, hUV, hmx]
  have hU0 : U ≠ 0 := fun hz => hm (by simpa only [hz, zero_mul] using hUR)
  have hR0 : R ≠ 0 := fun hz => hm (by simpa only [hz, mul_zero] using hUR)
  have hX0 : X ≠ 0 := fun hz => hR0 (by simp only [R, hz, mul_zero])
  have hRd : R ∣ X ^ 2 := by
    obtain ⟨d, hd⟩ := hVX
    refine ⟨d, ?_⟩
    calc
      X ^ 2 = X * X := pow_two _
      _ = X * (V * d) := congrArg (fun z => X * z) hd
      _ = R * d := by unfold R; ring
  have hAS : ∀ p ∈ A, p.Prime ∧ p ∣ σ 1 (q ^ 5) := by
    intro p hp
    have hpu := (Finset.mem_filter.mp hp).1
    refine ⟨Nat.prime_of_mem_primeFactors hpu, ?_⟩
    rw [hσ]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpu) _) _
  have hUs : σ 1 (U ^ 2) = ∏ p ∈ A, phi3 p := shf_sigma_prod fun p hp => (hAS p hp).1
  have hUVσ : σ 1 (m ^ 2) = σ 1 (U ^ 2) * σ 1 (R ^ 2) := by
    rw [hUR, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)
  have hσU0 := (sigma_pos 1 _ (pow_ne_zero 2 hU0)).ne'
  have hσR0 := (sigma_pos 1 _ (pow_ne_zero 2 hR0)).ne'
  have hval := shf_val_mul hq hσU0 hσR0
  rw [← hUVσ, shf_total_val h hq hN hqm] at hval
  have hvalU : padicValNat q (σ 1 (U ^ 2)) ≤ 3 := by
    rw [hUs, shf_val_prod hq]
    exact shf_sum_val hq hq4 hAS
  have hqR : q ^ 2 ∣ σ 1 (R ^ 2) := (shf_pow_dvd_iff hq hσR0).mpr (by omega)
  have hdef := sigma_sq_lt h hq hN hqm
  rw [hUVσ, hUR, mul_pow U R 2] at hdef
  have hboundU : U ^ 2 ≤ σ 1 (U ^ 2) := by
    rw [hUs]
    exact shf_prod_sq_le A
  have hdefR : σ 1 (R ^ 2) < 2 * R ^ 2 := by
    have hle := Nat.mul_le_mul_right (σ 1 (R ^ 2)) hboundU
    have hlt : U ^ 2 * σ 1 (R ^ 2) < U ^ 2 * (2 * R ^ 2) := by
      calc
        U ^ 2 * σ 1 (R ^ 2) ≤ σ 1 (U ^ 2) * σ 1 (R ^ 2) := hle
        _ < 2 * (U ^ 2 * R ^ 2) := hdef
        _ = U ^ 2 * (2 * R ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hlt
  calc
    q ^ 2 ≤ σ 1 (R ^ 2) := Nat.le_of_dvd (Nat.pos_of_ne_zero hσR0) hqR
    _ < 2 * R ^ 2 := hdefR
    _ ≤ 2 * X ^ 4 := by
      have hRX := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hX0) 2) hRd
      have hle := Nat.pow_le_pow_left hRX 2
      rw [← pow_mul] at hle
      exact Nat.mul_le_mul_left 2 hle

/-- Special exponent 5: `q ^ 5 < 6 * (b * h) ^ 10`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_special_five {N q m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ 5 * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ 5) / 2 = b ^ 2 * u)
    (hu : Squarefree u) :
    q ^ 5 < 6 * (b * (m / (u * b))) ^ 10 := by
  let X := b * (m / (u * b))
  have hsq : q ^ 2 < 2 * X ^ 4 := special_sq_lt_of_special_five h hq hN hqm hT hu
  have hh : (q ^ 2) ^ 5 < (2 * X ^ 4) ^ 5 := Nat.pow_lt_pow_left hsq (by decide)
  simp only [mul_pow, ← pow_mul] at hh
  change q ^ 10 < 32 * X ^ 20 at hh
  change q ^ 5 < 6 * X ^ 10
  by_contra hn
  have hle := Nat.pow_le_pow_left (le_of_not_gt hn) 2
  simp only [mul_pow, ← pow_mul] at hle
  change 36 * X ^ 20 ≤ q ^ 10 at hle
  omega

/-- Special exponent 5 on the branch `m ≤ q ^ 5`: `q ^ 2 < 32 * b ^ 8`.
No published source was checked; novelty not verified. -/
theorem special_sq_lt_of_special_five_of_le_special_pow {N q m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ 5 * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ 5) / 2 = b ^ 2 * u) (hu : Squarefree u) (hle : m ≤ q ^ 5) :
    q ^ 2 < 32 * b ^ 8 := by
  have hk := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  have hh := Nat.pow_le_pow_left (Nat.mul_le_mul_left b hk.le) 4
  calc
    q ^ 2 < 2 * (b * (m / (u * b))) ^ 4 := special_sq_lt_of_special_five h hq hN hqm hT hu
    _ ≤ 2 * (b * (2 * b)) ^ 4 := Nat.mul_le_mul_left 2 hh
    _ = 32 * b ^ 8 := by ring

end OddPerfect

#print axioms OddPerfect.mixed_pair_invariant
#print axioms OddPerfect.not_dvd_phi3_of_sq_dvd_sigma_five
#print axioms OddPerfect.sum_padicValNat_phi3_le_three
#print axioms OddPerfect.special_sq_lt_of_special_five
#print axioms OddPerfect.special_pow_lt_of_special_five
#print axioms OddPerfect.special_sq_lt_of_special_five_of_le_special_pow
