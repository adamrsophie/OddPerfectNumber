import OddPerfect.SpecialHalfSquareSenderWeight
import OddPerfect.ReturnReach

/-!
# Half the special divisor sum: the sender rows

Let q be a prime with q % 4 = 1, a odd and n = (a + 1)/2. Call a prime p a sender when
p ∣ σ(q^a) and q ∣ p^2 + p + 1. Then p ∣ q^(2n) - 1, so p c = q^n - 1 or p c = q^n + 1; if
q^n ∣ p^2 + p + 1, the first case forces c = p + 1 and p^2 + p + 1 = q^n, and the second is
impossible. So each sender carries at most n factors q, and exactly n only when
p^2 + p + 1 = q^n. Distinct senders do not divide q + 1, so their product divides
σ(q^a)/(q + 1) < q^(a-1) q^2/(q^2 - 1); at most two senders lie below q, and two such have
product 1 mod q. Hence there are at most a - 1 senders, and a total weight of at least a needs
a sender p with q^2 ∣ p^2 + p + 1 and p < q^(v_q(p^2 + p + 1)). With
`SpecialHalfSquareSenderWeight` this gives q < 2 (b h)^4 for every odd perfect N in which no
prime of u outside b h is such a small heavy sender.
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma sdr_row_pos (p : ℕ) : 0 < p ^ 2 + p + 1 := by omega

private lemma sdr_padic_eq_factorization {q n : ℕ} (hq : q.Prime) :
    padicValNat q n = n.factorization q := by
  rw [Nat.factorization_def _ hq, Nat.padicValNat_def]

private lemma sdr_pow_dvd_iff {q n k : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    q ^ k ∣ n ↔ k ≤ padicValNat q n := by
  constructor
  · intro hd
    have hf := ((Nat.factorization_le_iff_dvd (pow_ne_zero k hq.ne_zero) hn).mpr hd) q
    rw [Nat.Prime.factorization_pow hq, Finsupp.single_eq_same,
      ← sdr_padic_eq_factorization hq] at hf
    exact hf
  · intro hk
    apply (pow_dvd_pow q hk).trans
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd _ _

private lemma sdr_q_ge {q p : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hd : q ∣ p ^ 2 + p + 1) : 13 ≤ q := by
  have h3 := prime_dvd_phi3_mod_three hq (by omega) (show q ∣ phi3 p from hd)
  have hq2 := hq.two_le
  by_contra hn
  interval_cases q <;> omega

private lemma sdr_ne {q p : ℕ} (hq : q.Prime) (hd : q ∣ p ^ 2 + p + 1) : p ≠ q := by
  intro he
  subst p
  exact hq.ne_one (Nat.Coprime.eq_one_of_dvd (phi3_coprime_self q).symm hd)

private lemma sdr_geom (x n : ℕ) (hx : 1 ≤ x) :
    (x - 1) * (∑ i ∈ Finset.range n, x ^ i) + 1 = x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hm := congrArg (fun y : ℕ => x ^ n * y) (Nat.sub_add_cancel hx)
    nlinarith only [ih, hm]

private lemma sdr_sigma_geom {q : ℕ} (hq : q.Prime) (a : ℕ) :
    (q - 1) * σ 1 (q ^ a) + 1 = q ^ (a + 1) := by
  rw [sigma_one_apply_prime_pow hq]
  exact sdr_geom q (a + 1) hq.one_lt.le

private lemma sdr_sq_sub_one (x : ℕ) (hx : 1 ≤ x) :
    (x - 1) * (x + 1) = x ^ 2 - 1 := by
  have h := congrArg (fun y : ℕ => y * (x + 1)) (Nat.sub_add_cancel hx)
  have hx2 : 1 ≤ x ^ 2 := Nat.succ_le_of_lt (pow_pos (by omega) 2)
  have h2 := Nat.sub_add_cancel hx2
  nlinarith only [h, h2]

private lemma sdr_sigma_factor {q a : ℕ} (hq : q.Prime) (ha : a % 2 = 1) :
    ∃ F : ℕ, σ 1 (q ^ a) = (q + 1) * F ∧ (q ^ 2 - 1) * F + 1 = q ^ (a + 1) := by
  let n := (a + 1) / 2
  let F := ∑ i ∈ Finset.range n, (q ^ 2) ^ i
  have hn : 2 * n = a + 1 := by dsimp [n]; omega
  have hF := sdr_geom (q ^ 2) n (Nat.succ_le_of_lt (pow_pos hq.pos 2))
  rw [← pow_mul q 2 n, hn] at hF
  change (q ^ 2 - 1) * F + 1 = q ^ (a + 1) at hF
  have hsig := sdr_sigma_geom hq a
  refine ⟨F, Nat.eq_of_mul_eq_mul_left (show 0 < q - 1 by have := hq.one_lt; omega) ?_, hF⟩
  rw [← mul_assoc, sdr_sq_sub_one q hq.one_lt.le]
  omega

private lemma sdr_mul_bounds {p c k : ℕ} (hp : k ≤ p) (hc : k ≤ c) :
    k * (p + c) ≤ p * c + k * k := by
  zify at hp hc ⊢
  have hp' : 0 ≤ (p : ℤ) - k := by omega
  have hc' : 0 ≤ (c : ℤ) - k := by omega
  nlinarith only [mul_nonneg hp' hc']

private lemma sdr_plus_impossible {Q p : ℕ} (hQ : 13 ≤ Q) (hp : 1 ≤ p)
    (hcop : Nat.Coprime Q p) (hd : Q ∣ p ^ 2 + p + 1) (hplus : p ∣ Q + 1) : False := by
  obtain ⟨c, hc⟩ := hplus
  have hc1 : 1 ≤ c := by
    by_contra hn
    have hz : c = 0 := by omega
    rw [hz, mul_zero] at hc
    omega
  have he : p * (c + p + 1) = Q + (p ^ 2 + p + 1) := by nlinarith only [hc]
  have hm : Q ∣ p * (c + p + 1) := he.symm ▸ dvd_add (dvd_refl Q) hd
  have hs : Q ∣ c + p + 1 := hcop.dvd_of_dvd_mul_left hm
  have hb := sdr_mul_bounds hp hc1
  have hlt : c + p + 1 < 2 * Q := by omega
  obtain ⟨k, hk⟩ := hs
  have hk1 : k = 1 := by
    by_contra hn
    by_cases hz : k = 0
    · rw [hz, mul_zero] at hk
      omega
    · have hm' := Nat.mul_le_mul_left Q (show 2 ≤ k by omega)
      omega
  rw [hk1, mul_one] at hk
  have hp2 : 2 ≤ p := by
    by_contra hn
    have hp1 : p = 1 := by omega
    rw [hp1, one_mul] at hc
    omega
  have hc2 : 2 ≤ c := by
    by_contra hn
    have hc' : c = 1 := by omega
    rw [hc', mul_one] at hc
    omega
  have hb' := sdr_mul_bounds hp2 hc2
  omega

private lemma sdr_minus_eq {Q p : ℕ} (hQ : 13 ≤ Q) (hp : 1 ≤ p)
    (hcop : Nat.Coprime Q p) (hd : Q ∣ p ^ 2 + p + 1) (hminus : p ∣ Q - 1) :
    p ^ 2 + p + 1 = Q := by
  obtain ⟨c, hc⟩ := hminus
  have hc1 : 1 ≤ c := by
    by_contra hn
    have hz : c = 0 := by omega
    rw [hz, mul_zero] at hc
    omega
  have hpc : p * c + 1 = Q := by omega
  have hcle : c ≤ Q := by
    have h := Nat.mul_le_mul_right c hp
    omega
  have hple : p + 1 ≤ Q := by
    have h := Nat.mul_le_mul_left p hc1
    omega
  have hrow : p * (p + 1) + 1 = p ^ 2 + p + 1 := by ring
  have key (x y : ℕ) (hx : 1 ≤ x) (hy : y ≤ Q)
      (hdx : Q ∣ p * x + 1) (hdy : Q ∣ p * y + 1) : y ≤ x := by
    by_contra hn
    have hsub : p * (y - x) + p * x = p * y := by
      rw [← mul_add, Nat.sub_add_cancel (show x ≤ y by omega)]
    have he : p * (y - x) = (p * y + 1) - (p * x + 1) := by
      omega
    have hm : Q ∣ p * (y - x) := he.symm ▸ Nat.dvd_sub hdy hdx
    have hle := Nat.le_of_dvd (show 0 < y - x by omega) (hcop.dvd_of_dvd_mul_left hm)
    omega
  have hd₁ : Q ∣ p * c + 1 := hpc.symm ▸ dvd_refl Q
  have hd₂ : Q ∣ p * (p + 1) + 1 := hrow.symm ▸ hd
  have he := Nat.le_antisymm (key (p + 1) c (by omega) hcle hd₂ hd₁)
    (key c (p + 1) hc1 hple hd₁ hd₂)
  rw [← hrow, ← he, hpc]

private lemma sdr_row_eq_power {q a p : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (ha : a % 2 = 1) (hp : p.Prime) (hpT : p ∣ σ 1 (q ^ a))
    (hd : q ^ ((a + 1) / 2) ∣ p ^ 2 + p + 1) : p ^ 2 + p + 1 = q ^ ((a + 1) / 2) := by
  let n := (a + 1) / 2
  let Q := q ^ n
  change Q ∣ p ^ 2 + p + 1 at hd
  change p ^ 2 + p + 1 = Q
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hn2 : 2 * n = a + 1 := by dsimp [n]; omega
  have hqd : q ∣ Q := dvd_pow_self q (by omega : n ≠ 0)
  have hrow := hqd.trans hd
  have hq13 := sdr_q_ge hq hq4 hrow
  have hQ : 13 ≤ Q := hq13.trans (Nat.le_of_dvd (pow_pos hq.pos n) hqd)
  have hc : Nat.Coprime q p := hq.coprime_iff_not_dvd.mpr fun hd' =>
    sdr_ne hq hrow ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd').symm
  have hsig := sdr_sigma_geom hq a
  have hfactor : (q - 1) * σ 1 (q ^ a) = (Q - 1) * (Q + 1) := by
    rw [sdr_sq_sub_one Q (by omega)]
    have he : Q ^ 2 = q ^ (a + 1) := by
      dsimp [Q]
      rw [← pow_mul, show n * 2 = a + 1 by omega]
    omega
  have hpD : p ∣ (Q - 1) * (Q + 1) := hfactor ▸ dvd_mul_of_dvd_right hpT (q - 1)
  rcases hp.dvd_mul.mp hpD with hm | hp'
  · exact sdr_minus_eq hQ hp.one_lt.le (hc.pow_left n) hd hm
  · exact False.elim (sdr_plus_impossible hQ hp.one_lt.le (hc.pow_left n) hd hp')

private lemma sdr_prod_primes_dvd {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    have h := hS p (Finset.mem_insert_self _ _)
    have ht : ∀ r ∈ S, r.Prime ∧ r ∣ n := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hc : Nat.Coprime p (∏ r ∈ S, r) := h.1.coprime_iff_not_dvd.mpr fun hd => by
      obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff h.1.prime _).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq h.1 (ht r hr).1).mp hdr
      exact hp (he.symm ▸ hr)
    exact hc.mul_dvd_of_dvd_of_dvd h.2 (ih ht)

private lemma sdr_small_pair {q p r : ℕ} (hq : q.Prime) (hp : p.Prime) (hr : r.Prime)
    (hdp : q ∣ phi3 p) (hdr : q ∣ phi3 r) (hpq : p < q) (hrq : r < q) (hne : p ≠ r) :
    q + 1 ≤ p * r := by
  have hs : p + r + 1 = q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact phi3_roots_sum hq hdp hdr h hrq
    · have := phi3_roots_sum hq hdr hdp h hpq
      omega
  have hm := congrArg (fun x : ℕ => p * x) hs
  have hpr : 4 ≤ p * r := Nat.mul_le_mul hp.two_le hr.two_le
  have hsub := Nat.sub_add_cancel (show 1 ≤ p * r by omega)
  have he : (p * r - 1) + phi3 p = p * q := by
    unfold phi3
    nlinarith only [hm, hsub]
  have hd : q ∣ p * r - 1 := (Nat.dvd_add_left hdp).mp (he.symm ▸ dvd_mul_left q p)
  have := Nat.le_of_dvd (show 0 < p * r - 1 by omega) hd
  omega

private lemma sdr_small_product {q : ℕ} (hq : q.Prime) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p < q ∧ q ∣ phi3 p) :
    q ^ (S.card + 1) ≤ (q ^ 2 - 1) * ∏ p ∈ S, p := by
  have hq2 : 2 * q ≤ q ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right q hq.two_le
  have hsub := Nat.sub_add_cancel (show 1 ≤ q ^ 2 by have := hq.two_le; omega)
  by_cases hs : S.Nonempty
  · obtain ⟨p, hp⟩ := hs
    by_cases ho : ∃ r ∈ S, r ≠ p
    · obtain ⟨r, hr, hrp⟩ := ho
      have he : S = {p, r} := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ht
          by_cases htp : t = p
          · exact Or.inl htp
          · by_cases htr : t = r
            · exact Or.inr htr
            · exact False.elim (not_three_roots hq (hS p hp).2.2 (hS r hr).2.2
                (hS t ht).2.2 (hS p hp).2.1 (hS r hr).2.1 (hS t ht).2.1
                hrp.symm (Ne.symm htp) (Ne.symm htr))
        · rintro (rfl | rfl)
          · exact hp
          · exact hr
      have hcard : ({p, r} : Finset ℕ).card = 2 := by simp [Ne.symm hrp]
      have hnot : p ∉ ({r} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hrp.symm
      have hprod : (∏ t ∈ ({p, r} : Finset ℕ), t) = p * r := by
        rw [Finset.prod_insert hnot, Finset.prod_singleton]
      have hpair := sdr_small_pair hq (hS p hp).1 (hS r hr).1 (hS p hp).2.2
        (hS r hr).2.2 (hS p hp).2.1 (hS r hr).2.1 hrp.symm
      have hm : (q ^ 2 - 1) * (q + 1) + (q + 1) = q ^ 3 + q ^ 2 := by
        calc
          _ = (q ^ 2 - 1 + 1) * (q + 1) := by ring
          _ = _ := by rw [hsub]; ring
      rw [he, hcard, hprod]
      have hbound : q ^ 3 ≤ (q ^ 2 - 1) * (q + 1) := by
        have := hq.two_le
        omega
      exact hbound.trans (Nat.mul_le_mul_left _ hpair)
    · have he : S = {p} := by
        ext t
        rw [Finset.mem_singleton]
        constructor
        · intro ht
          by_contra hn
          exact ho ⟨t, ht, hn⟩
        · rintro rfl
          exact hp
      rw [he, Finset.card_singleton, Finset.prod_singleton]
      exact (show q ^ 2 ≤ (q ^ 2 - 1) * 2 by
        have hq' := hq.two_le
        omega).trans (Nat.mul_le_mul_left _ (hS p hp).1.two_le)
  · have hn : ∀ t, t ∉ S := fun t ht => hs ⟨t, ht⟩
    have he : S = ∅ := by ext t; simp [hn]
    rw [he, Finset.card_empty, Finset.prod_empty, zero_add, pow_one, mul_one]
    have := hq.two_le
    omega

private lemma sdr_pow_sum_le_prod {q : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}
    (h : ∀ p ∈ S, q ^ w p ≤ p) : q ^ (∑ p ∈ S, w p) ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp, pow_add]
    exact Nat.mul_le_mul (h p (Finset.mem_insert_self _ _))
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

private lemma sdr_weight_lt {q a : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (ha : a % 2 = 1)
    {S : Finset ℕ} {w : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ σ 1 (q ^ a) ∧ q ∣ p ^ 2 + p + 1)
    (hw₁ : ∀ p ∈ S, p < q → w p = 1) (hw₂ : ∀ p ∈ S, ¬ p < q → q ^ w p ≤ p) :
    (∑ p ∈ S, w p) < a := by
  obtain ⟨F, hσ, hF⟩ := sdr_sigma_factor hq ha
  have hFpos : 0 < F := by
    by_contra hn
    have hz : F = 0 := by omega
    have hpos := sigma_pos 1 _ (pow_ne_zero a hq.ne_zero)
    rw [hσ, hz, mul_zero] at hpos
    omega
  have hdiv : (∏ p ∈ S, p) ∣ F := by
    apply sdr_prod_primes_dvd
    intro p hp
    obtain ⟨hp', hpσ, hrow⟩ := hS p hp
    have hc : Nat.Coprime q p := hq.coprime_iff_not_dvd.mpr fun hd =>
      sdr_ne hq hrow ((Nat.prime_dvd_prime_iff_eq hq hp').mp hd).symm
    have hn : ¬ p ∣ q + 1 :=
      sdr_plus_impossible (sdr_q_ge hq hq4 hrow) hp'.one_lt.le hc hrow
    rw [hσ] at hpσ
    exact ⟨hp', (hp'.coprime_iff_not_dvd.mpr hn).dvd_of_dvd_mul_left hpσ⟩
  let A := S.filter (fun p => p < q)
  let B := S.filter (fun p => ¬ p < q)
  have hprod : (∏ p ∈ A, p) * (∏ p ∈ B, p) = ∏ p ∈ S, p := by
    dsimp only [A, B]
    apply Finset.prod_filter_mul_prod_filter_not
  have hsum : (∑ p ∈ A, w p) + (∑ p ∈ B, w p) = ∑ p ∈ S, w p := by
    dsimp only [A, B]
    apply Finset.sum_filter_add_sum_filter_not
  have hA : (∑ p ∈ A, w p) = A.card := by
    calc
      _ = ∑ p ∈ A, (1 : ℕ) := Finset.sum_congr rfl fun p hp =>
        hw₁ p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
      _ = _ := by simp
  have hsmall : q ^ ((∑ p ∈ A, w p) + 1) ≤ (q ^ 2 - 1) * ∏ p ∈ A, p := by
    rw [hA]
    apply sdr_small_product hq
    intro p hp
    obtain ⟨hpS, hpq⟩ := Finset.mem_filter.mp hp
    exact ⟨(hS p hpS).1, hpq, (hS p hpS).2.2⟩
  have hlarge : q ^ (∑ p ∈ B, w p) ≤ ∏ p ∈ B, p :=
    sdr_pow_sum_le_prod fun p hp => hw₂ p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  by_contra hn
  have hle : a + 1 ≤ (∑ p ∈ S, w p) + 1 := by omega
  have hpow : q ^ ((∑ p ∈ S, w p) + 1) =
      q ^ ((∑ p ∈ A, w p) + 1) * q ^ (∑ p ∈ B, w p) := by
    rw [← pow_add, ← hsum, add_right_comm]
  have hbound : q ^ (a + 1) ≤ (q ^ 2 - 1) * F := calc
    _ ≤ q ^ ((∑ p ∈ S, w p) + 1) := Nat.le_of_dvd (pow_pos hq.pos _) (pow_dvd_pow q hle)
    _ = _ := hpow
    _ ≤ ((q ^ 2 - 1) * ∏ p ∈ A, p) * (∏ p ∈ B, p) := Nat.mul_le_mul hsmall hlarge
    _ = (q ^ 2 - 1) * ∏ p ∈ S, p := by rw [mul_assoc, hprod]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd hFpos hdiv)
  omega

private lemma sdr_sigma_eq {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    σ 1 (q ^ a) = 2 * (b ^ 2 * u) := by
  have hprod := sigma_special_mul_eulerIndex h hq hN hqm
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [hprod, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have he : σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by omega
  rw [he, hT]

/-- A sender `p` of `σ(q ^ a)` carries at most `(a + 1) / 2` factors `q` in its row
`p ^ 2 + p + 1`.
No published source was checked; novelty not verified. -/
theorem padicValNat_phi3_le_half_succ {q a p : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (ha : a % 2 = 1) (hp : p.Prime) (hpT : p ∣ σ 1 (q ^ a)) :
    padicValNat q (p ^ 2 + p + 1) ≤ (a + 1) / 2 := by
  let n := (a + 1) / 2
  change padicValNat q (p ^ 2 + p + 1) ≤ n
  by_contra hn
  have hd : q ^ n ∣ p ^ 2 + p + 1 :=
    (sdr_pow_dvd_iff hq (sdr_row_pos p).ne').mpr (by omega)
  have hd' : q ^ (n + 1) ∣ p ^ 2 + p + 1 :=
    (sdr_pow_dvd_iff hq (sdr_row_pos p).ne').mpr (by omega)
  have he := sdr_row_eq_power hq hq4 ha hp hpT hd
  change p ^ 2 + p + 1 = q ^ n at he
  rw [he] at hd'
  have hle := Nat.le_of_dvd (pow_pos hq.pos n) hd'
  exact (not_le_of_gt ((Nat.pow_lt_pow_iff_right hq.one_lt).mpr (Nat.lt_succ_self n))) hle

/-- A sender carrying exactly `(a + 1) / 2` factors `q` satisfies
`p ^ 2 + p + 1 = q ^ ((a + 1) / 2)`.
No published source was checked; novelty not verified. -/
theorem phi3_eq_of_padicValNat_eq_half_succ {q a p : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (ha : a % 2 = 1) (hp : p.Prime) (hpT : p ∣ σ 1 (q ^ a))
    (heq : padicValNat q (p ^ 2 + p + 1) = (a + 1) / 2) :
    p ^ 2 + p + 1 = q ^ ((a + 1) / 2) := by
  exact sdr_row_eq_power hq hq4 ha hp hpT
    ((sdr_pow_dvd_iff hq (sdr_row_pos p).ne').mpr heq.symm.le)

/-- There are at most `a - 1` senders of `σ(q ^ a)`.
No published source was checked; novelty not verified. -/
theorem card_senders_le {q a : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (ha : a % 2 = 1)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ∣ σ 1 (q ^ a) ∧ q ∣ p ^ 2 + p + 1) :
    S.card ≤ a - 1 := by
  have hlt : S.card < a := by
    simpa using sdr_weight_lt hq hq4 ha (w := fun _ => 1) hS (fun _ _ _ => rfl)
      (fun _ _ hp => by simpa only [pow_one] using le_of_not_gt hp)
  omega

/-- If distinct primes dividing `σ(q ^ a)` have rows `p ^ 2 + p + 1` carrying at least `a`
factors `q` in total, one of them has `q ^ 2 ∣ p ^ 2 + p + 1` and `p < q ^ v_q(p ^ 2 + p + 1)`.
No published source was checked; novelty not verified. -/
theorem exists_small_heavy_sender {q a : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (ha : a % 2 = 1)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ∣ σ 1 (q ^ a))
    (hW : a ≤ ∑ p ∈ S, padicValNat q (p ^ 2 + p + 1)) :
    ∃ p ∈ S, q ^ 2 ∣ p ^ 2 + p + 1 ∧ p < q ^ padicValNat q (p ^ 2 + p + 1) := by
  by_contra hn
  let w (p : ℕ) := padicValNat q (p ^ 2 + p + 1)
  let A := S.filter (fun p => q ∣ p ^ 2 + p + 1)
  change a ≤ ∑ p ∈ S, w p at hW
  have hsum : (∑ p ∈ A, w p) = ∑ p ∈ S, w p := by
    dsimp only [A]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : q ∣ p ^ 2 + p + 1
    · simp [hp]
    · have hz : w p = 0 := by
        dsimp only [w]
        rw [sdr_padic_eq_factorization hq, Nat.factorization_eq_zero_of_not_dvd hp]
      calc
        (if q ∣ p ^ 2 + p + 1 then w p else 0) = 0 := by simp [hp]
        _ = w p := hz.symm
  have hA : ∀ p ∈ A, p.Prime ∧ p ∣ σ 1 (q ^ a) ∧ q ∣ p ^ 2 + p + 1 := by
    intro p hp
    obtain ⟨hpS, hrow⟩ := Finset.mem_filter.mp hp
    exact ⟨(hS p hpS).1, (hS p hpS).2, hrow⟩
  have hw₁ : ∀ p ∈ A, p < q → w p = 1 := by
    intro p hp hpq
    have hle : 1 ≤ w p := (sdr_pow_dvd_iff hq (sdr_row_pos p).ne').mp
      (by simpa only [pow_one] using (hA p hp).2.2)
    have hlt : p ^ 2 + p + 1 < q ^ 2 :=
      (phi3_lt_succ_sq (hA p hp).1.one_lt.le).trans_le
        (Nat.pow_le_pow_left (show p + 1 ≤ q by omega) 2)
    by_contra hne
    have hd : q ^ 2 ∣ p ^ 2 + p + 1 :=
      (sdr_pow_dvd_iff hq (sdr_row_pos p).ne').mpr (show 2 ≤ w p by omega)
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (sdr_row_pos p) hd)
  have hw₂ : ∀ p ∈ A, ¬ p < q → q ^ w p ≤ p := by
    intro p hp hpq
    by_cases hw : 2 ≤ w p
    · have hd : q ^ 2 ∣ p ^ 2 + p + 1 := (sdr_pow_dvd_iff hq (sdr_row_pos p).ne').mpr hw
      exact le_of_not_gt fun hlt => hn ⟨p, (Finset.mem_filter.mp hp).1, hd, hlt⟩
    · have hd : q ^ w p ∣ q := by
        simpa only [pow_one] using pow_dvd_pow q (show w p ≤ 1 by omega)
      exact (Nat.le_of_dvd hq.pos hd).trans (le_of_not_gt hpq)
  have hlt := sdr_weight_lt hq hq4 ha hA hw₁ hw₂
  rw [hsum] at hlt
  omega

/-- If no prime of `u` outside `b * h` is a small heavy sender, then `q < 2 * (b * h) ^ 4`.
No published source was checked; novelty not verified. -/
theorem special_lt_of_no_small_heavy_sender {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u)
    (hlight : ∀ p ∈ u.primeFactors, ¬ p ∣ b * (m / (u * b)) → q ^ 2 ∣ p ^ 2 + p + 1 →
      q ^ padicValNat q (p ^ 2 + p + 1) ≤ p) :
    q < 2 * (b * (m / (u * b))) ^ 4 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  let A := u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b)))
  have hA : ∀ p ∈ A, p.Prime ∧ p ∣ σ 1 (q ^ a) := by
    intro p hp
    have hpu := (Finset.mem_filter.mp hp).1
    have hd : p ∣ u := Nat.dvd_of_mem_primeFactors hpu
    refine ⟨Nat.prime_of_mem_primeFactors hpu, ?_⟩
    rw [sdr_sigma_eq h hq hN hqm hT]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd (b ^ 2)) 2
  have hW : (∑ p ∈ A, padicValNat q (p ^ 2 + p + 1)) + 1 ≤ a := by
    by_contra hn
    have hge : a ≤ ∑ p ∈ A, padicValNat q (p ^ 2 + p + 1) := by omega
    obtain ⟨p, hp, hd, hlt⟩ := exists_small_heavy_sender hq hq4 (Nat.odd_iff.mp ha) hA hge
    obtain ⟨hpu, hpn⟩ := Finset.mem_filter.mp hp
    exact (not_lt_of_ge (hlight p hpu hpn hd)) hlt
  simpa only [pow_one] using special_pow_lt_of_sender_weight_add_le h hq hN hqm hT hu hW

/-- The same on the branch `m ≤ q ^ a`: `q < 32 * b ^ 8`.
No published source was checked; novelty not verified. -/
theorem special_lt_of_no_small_heavy_sender_of_le_special_pow {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u)
    (hlight : ∀ p ∈ u.primeFactors, ¬ p ∣ b * (m / (u * b)) → q ^ 2 ∣ p ^ 2 + p + 1 →
      q ^ padicValNat q (p ^ 2 + p + 1) ≤ p)
    (hle : m ≤ q ^ a) :
    q < 32 * b ^ 8 := by
  have hquot := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  calc
    q < 2 * (b * (m / (u * b))) ^ 4 :=
      special_lt_of_no_small_heavy_sender h hq hN hqm hT hu hlight
    _ ≤ 2 * (b * (2 * b)) ^ 4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left b hquot.le) 4)
    _ = 32 * b ^ 8 := by ring

end OddPerfect

#print axioms OddPerfect.padicValNat_phi3_le_half_succ
#print axioms OddPerfect.phi3_eq_of_padicValNat_eq_half_succ
#print axioms OddPerfect.card_senders_le
#print axioms OddPerfect.exists_small_heavy_sender
#print axioms OddPerfect.special_lt_of_no_small_heavy_sender
#print axioms OddPerfect.special_lt_of_no_small_heavy_sender_of_le_special_pow
