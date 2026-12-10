import OddPerfect.EulerIndexSquarefree
import OddPerfect.SpecialSuccSender

/-!
# Prime factors of the special prime plus one that do not send to the special prime

Let p and q be odd primes with p^j dividing q + 1, j ≥ 1, and let e be even with e ≤ j + 1.
Then q does not divide σ(p^e): a quotient c = σ(p^e)/q would satisfy c < p and c ≡ -1 mod p,
so c = p - 1, which is even, while σ(p^e) is odd.
Setting for odd perfect numbers: N = q^a m^2 with special prime q, σ(q^a)/2 = b^2 u with u
squarefree, h = m/(u b). For an odd prime p of q + 1 that does not divide (a + 1)/2, the
exponent of p in σ(q^a) equals its exponent j in q + 1. If moreover p does not divide h, the
exponent e of p in N is at most j + 1, so q does not divide the row σ(p^e) of p. For a
squarefree Euler index h = 1, so this holds for every prime of q + 1 outside (a + 1)/2.
`SpecialSuccSender` proves the same conclusion for primes p ≡ 3 mod 4 without conditions.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma sssi_sigma_mul_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  have he := sigma_prime_pow_mul_pred hp e
  rw [mul_comm (σ 1 (p ^ e)) (p - 1)] at he
  have := pow_pos hp.pos (e + 1)
  omega

private lemma sssi_odd_sigma {p e : ℕ} (hp : p.Prime) (he : Even e) :
    Odd (σ 1 (p ^ e)) := by
  by_contra hn
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have hd : 2 ∣ σ 1 (p ^ e) := ⟨k, by omega⟩
  rcases (prime_dvd_sigma_prime_pow hp Nat.prime_two hd).2 with ⟨-, h₂⟩ | ⟨h₁, -, h₂⟩
  · obtain ⟨l, hl⟩ := he
    omega
  · have := Nat.le_of_dvd one_pos h₂
    omega

private lemma sssi_cast_add_one_eq_zero {p q : ℕ} (hpq : p ∣ q + 1) :
    (q : ZMod p) + 1 = 0 := by
  have hz := (ZMod.natCast_eq_zero_iff (q + 1) p).mpr hpq
  push_cast at hz
  exact hz

private lemma sssi_ne_of_dvd_succ {p q : ℕ} (hp : p.Prime) (hpq : p ∣ q + 1) : p ≠ q := by
  intro heq
  have hd : p ∣ p + 1 := heq.symm ▸ hpq
  have h₁ := Nat.dvd_sub hd (dvd_refl p)
  rw [show p + 1 - p = 1 by omega] at h₁
  exact hp.ne_one (Nat.dvd_one.mp h₁)

private lemma sssi_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 :=
  fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

private lemma sssi_even_half {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  omega

private lemma sssi_sq_mul_squarefree (n : ℕ) :
    ∃ b u : ℕ, n = b ^ 2 * u ∧ Squarefree u := by
  obtain ⟨b, u, h₁, h₂⟩ := exists_sq_mul_squarefree n
  exact ⟨b, u, by solve_by_elim only [Eq.symm, h₁, h₂], by assumption⟩

private lemma sssi_padic_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.factorization_def _ hp, Nat.padicValNat_def]

/-- Let `p`, `q` be odd primes with `p ^ j ∣ q + 1`, `1 ≤ j`, and `e` even with `e ≤ j + 1`.
Then `q` does not divide `σ(p ^ e)`.
No published source was checked; novelty not verified. -/
theorem not_dvd_sigma_prime_pow_of_pow_dvd_succ {p q j e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hj : 1 ≤ j) (hpj : p ^ j ∣ q + 1) (he : Even e)
    (hej : e ≤ j + 1) : ¬ q ∣ σ 1 (p ^ e) := by
  rintro ⟨c, hc⟩
  have hpo := hp.odd_of_ne_two hp2
  have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hx : p ≤ p ^ j := by
    have hle := Nat.pow_le_pow_right hp.pos hj
    rwa [pow_one] at hle
  have hqbig : 2 * p ^ j ≤ q + 1 := by
    obtain ⟨k, hk⟩ := hpj
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      omega
    have hk1 : k ≠ 1 := by
      intro h₁
      rw [h₁, mul_one] at hk
      have hodd := Nat.odd_iff.mp (hpo.pow : Odd (p ^ j))
      omega
    rw [hk, mul_comm 2 (p ^ j)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hprod : p ^ j * p ≤ (p - 1) * q := by
    have hqx : p ^ j ≤ q := by omega
    have hq3 : 3 * p ^ j ≤ 2 * q := by omega
    calc
      p ^ j * p = (p - 3) * p ^ j + 3 * p ^ j := by
        rw [← add_mul, show p - 3 + 3 = p by omega, mul_comm (p ^ j) p]
      _ ≤ (p - 3) * q + 2 * q := Nat.add_le_add (Nat.mul_le_mul_left _ hqx) hq3
      _ = (p - 1) * q := by rw [← add_mul, show p - 3 + 2 = p - 1 by omega]
  have hclt : c < p := by
    by_contra! hpc
    have hlo : p ^ (j + 2) ≤ (p - 1) * (q * c) := by
      calc
        p ^ (j + 2) = (p ^ j * p) * p := by
          change p ^ ((j + 1) + 1) = _
          rw [pow_succ p (j + 1), pow_succ p j]
        _ ≤ ((p - 1) * q) * c := Nat.mul_le_mul hprod hpc
        _ = (p - 1) * (q * c) := Nat.mul_assoc _ _ _
    have hhi := Nat.pow_le_pow_right hp.pos (show e + 1 ≤ j + 2 by omega)
    have hs := sssi_sigma_mul_add_one hp e
    rw [hc] at hs
    omega
  have hpq : p ∣ q + 1 := (dvd_pow_self p (by omega : j ≠ 0)).trans hpj
  have hqneg : (q : ZMod p) = -1 := eq_neg_of_add_eq_zero_left (sssi_cast_add_one_eq_zero hpq)
  have hcprod := sigma_prime_pow_cast_self hp e
  rw [hc, Nat.cast_mul, hqneg, neg_one_mul] at hcprod
  have hcd : p ∣ c + 1 := (ZMod.natCast_eq_zero_iff (c + 1) p).mp (by
    rw [Nat.cast_add, Nat.cast_one, ← hcprod]
    simp)
  have hcle := Nat.le_of_dvd (Nat.succ_pos c) hcd
  have hcodd : Odd c := (Nat.odd_mul.mp (hc ▸ sssi_odd_sigma hp he)).2
  have hcm := Nat.odd_iff.mp hcodd
  have hpm := Nat.odd_iff.mp hpo
  omega

/-- For a prime `q`, an odd `a` and an odd prime `p` of `q + 1` that does not divide
`(a + 1) / 2`, the exponent of `p` in `σ(q ^ a)` equals its exponent in `q + 1`.
No published source was checked; novelty not verified. -/
theorem padicValNat_sigma_prime_pow_of_dvd_succ {p q a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (ha : Odd a) (hpq : p ∣ q + 1) (hpn : ¬ p ∣ (a + 1) / 2) :
    padicValNat p (σ 1 (q ^ a)) = padicValNat p (q + 1) := by
  have hcast := sssi_cast_add_one_eq_zero hpq
  have hqneg : (q : ZMod p) = -1 := eq_neg_of_add_eq_zero_left hcast
  have hqne : (q : ZMod p) ≠ 1 := by
    intro hone
    apply sssi_not_dvd_two hp hp2
    apply (ZMod.natCast_eq_zero_iff (1 + 1) p).mp
    rw [Nat.cast_add, Nat.cast_one]
    rwa [hone] at hcast
  have hord : orderOf (q : ZMod p) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by rw [hqneg]; norm_num) hqne
  have hlt : 1 < orderOf (q : ZMod p) := by rw [hord]; decide
  have hdiv : orderOf (q : ZMod p) ∣ a + 1 := by
    rw [hord]
    exact ⟨(a + 1) / 2, by have := Nat.odd_iff.mp ha; omega⟩
  have hsplit : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [hq.one_lt.le, Nat.one_le_pow 2 q hq.pos]
    ring
  have hpred : ¬ p ∣ q - 1 := by
    intro hd
    have hsub := Nat.dvd_sub hpq hd
    rw [show q + 1 - (q - 1) = 2 by have := hq.one_lt; omega] at hsub
    exact sssi_not_dvd_two hp hp2 hsub
  have hpred0 : q - 1 ≠ 0 := by have := hq.one_lt; omega
  rw [padicValNat_sigma_prime_pow_of_orderOf_dvd hq hp hp2
    (sssi_ne_of_dvd_succ hp hpq).symm hlt hdiv, hord, hsplit]
  simp only [sssi_padic_eq_factorization hp,
    Nat.factorization_mul (Nat.succ_ne_zero q) hpred0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpred, Nat.factorization_eq_zero_of_not_dvd hpn,
    add_zero]

/-- Let `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree. A prime `p` of `q + 1` that divides
neither `(a + 1) / 2` nor `m / (u * b)` does not send to `q`.
No published source was checked; novelty not verified. -/
theorem not_dvd_sigma_of_dvd_special_succ_of_not_dvd_half_succ {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hp : p.Prime)
    (hpq : p ∣ q + 1) (hpn : ¬ p ∣ (a + 1) / 2) (hph : ¬ p ∣ m / (u * b)) :
    ¬ q ∣ σ 1 (p ^ N.factorization p) := by
  by_cases hp2 : p = 2
  · have hpN : ¬ p ∣ N := hp2.symm ▸ h.not_two_dvd
    rw [Nat.factorization_eq_zero_of_not_dvd hpN, pow_zero, isMultiplicative_sigma.map_one]
    exact fun hd => hq.ne_one (Nat.dvd_one.mp hd)
  obtain ⟨hm, hqa, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 := (mod_four_special h hq (hqa ▸ ha)).1
  have hq2 : q ≠ 2 := by omega
  have hNval : N.factorization p = 2 * m.factorization p := by
    have hv := hfac p (sssi_ne_of_dvd_succ hp hpq)
    rw [Nat.factorization_pow] at hv
    exact hv
  let k := m / (u * b)
  have hmul : u * b * k = m :=
    Nat.mul_div_cancel' (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hbuk : u * b * k ≠ 0 := hmul.symm ▸ hm
  obtain ⟨hub, hk⟩ := mul_ne_zero_iff.mp hbuk
  obtain ⟨hu0, hb0⟩ := mul_ne_zero_iff.mp hub
  have hkv : k.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hph
  have hmval : m.factorization p = u.factorization p + b.factorization p := by
    calc
      m.factorization p = (u * b * k).factorization p :=
        congrArg (fun n : ℕ => n.factorization p) hmul.symm
      _ = _ := by
        rw [Nat.factorization_mul hub hk, Finsupp.add_apply, hkv, add_zero,
          Nat.factorization_mul hu0 hb0, Finsupp.add_apply]
  have hs : σ 1 (q ^ a) = 2 * (b ^ 2 * u) := by
    rw [sssi_even_half h hq hN hqm, hT]
  have hv : padicValNat p (σ 1 (q ^ a)) = 2 * b.factorization p + u.factorization p := by
    rw [sssi_padic_eq_factorization hp, hs,
      Nat.factorization_mul two_ne_zero (mul_ne_zero (pow_ne_zero 2 hb0) hu0),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (sssi_not_dvd_two hp hp2),
      zero_add, Nat.factorization_mul (pow_ne_zero 2 hb0) hu0, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    norm_num
  rw [padicValNat_sigma_prime_pow_of_dvd_succ hp hp2 hq ha hpq hpn] at hv
  have : Fact p.Prime := ⟨hp⟩
  have hj : 1 ≤ padicValNat p (q + 1) := by
    rw [Nat.padicValNat_def]
    apply (multiplicity_dvd_iff_le (Nat.succ_ne_zero q)).mp
    rwa [pow_one]
  have hpj : p ^ padicValNat p (q + 1) ∣ q + 1 := by
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd _ _
  have he : Even (N.factorization p) := ⟨m.factorization p, by omega⟩
  have hej : N.factorization p ≤ padicValNat p (q + 1) + 1 := by
    have hup := hu.natFactorization_le_one p
    rw [hNval, hmval]
    omega
  exact not_dvd_sigma_prime_pow_of_pow_dvd_succ hp hp2 hq hq2 hj hpj he hej

/-- If the Euler index is squarefree, a prime `p` of `q + 1` that does not divide `(a + 1) / 2`
does not send to `q`.
No published source was checked; novelty not verified. -/
theorem not_dvd_sigma_of_dvd_special_succ_of_squarefree_eulerIndex {N q a m p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) (hp : p.Prime)
    (hpq : p ∣ q + 1) (hpn : ¬ p ∣ (a + 1) / 2) :
    ¬ q ∣ σ 1 (p ^ N.factorization p) := by
  obtain ⟨b, u, hT, hu⟩ := sssi_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  have hm := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hm0 := (EqSupport.euler_frame h hq hN hqm).1
  have hub : u * b ≠ 0 := hm ▸ hm0
  have hph : ¬ p ∣ m / (u * b) := by
    rw [hm, Nat.div_self (Nat.pos_of_ne_zero hub)]
    exact fun hd => hp.ne_one (Nat.dvd_one.mp hd)
  exact not_dvd_sigma_of_dvd_special_succ_of_not_dvd_half_succ h hq hN hqm hT hu hp hpq hpn hph

end OddPerfect

#print axioms OddPerfect.not_dvd_sigma_prime_pow_of_pow_dvd_succ
#print axioms OddPerfect.padicValNat_sigma_prime_pow_of_dvd_succ
#print axioms OddPerfect.not_dvd_sigma_of_dvd_special_succ_of_not_dvd_half_succ
#print axioms OddPerfect.not_dvd_sigma_of_dvd_special_succ_of_squarefree_eulerIndex
