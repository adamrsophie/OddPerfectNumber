import OddPerfect.EulerIndexSquarefreeTower
import OddPerfect.LedgerPrimeTwo

/-!
# Squarefree Euler index: rows of primes 1 mod p need exits in u

Setting: N = q^a m^2 odd perfect with special prime q, J = σ(m^2)/q^a the Euler index,
σ(q^a)/2 = b^2 u with u squarefree, n = (a + 1)/2. Let p be a prime with q ≡ 1 mod p. A prime
r ≡ 1 mod p has σ(r^e) ≡ e + 1 mod p. If J is squarefree and p does not divide the exponent e
of r in N, the part of the row of r prime to q is not 1 mod p, so it has a prime factor y that
is not 1 mod p; y is a prime of u, and different r give different y. So the number of primes
r ≡ 1 mod p of m with p ∤ e_r is at most the number of primes of u that are not 1 mod p.

If p divides n, each divisor D of a + 1 with p ∣ D has a primitive prime r_D ≡ 1 mod p of
σ(q^a), which divides m. So the number M of these divisors is at most the number of primes of
u that are not 1 mod p plus the number of primes r ≡ 1 mod p of m with p ∣ e_r (then
e_r ≥ 2p). If n = p^v, a prime of u that is not 1 mod p is p or divides q + 1, and
2v ≤ ω(q + 1) + #{r ∣ m : r ≡ 1 mod p, p ∣ e_r}.

No hypothesis on q modulo 3. These are necessary conditions. A squarefree Euler index is not
excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eisx_sigma_special_eq {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) :
    σ 1 (q ^ a) = 2 * (b ^ 2 * u) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have he : σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by omega
  exact he.trans (congrArg (fun z : ℕ => 2 * z) hT)

private lemma eisx_half_data {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    a + 1 = 2 * ((a + 1) / 2) ∧ Odd ((a + 1) / 2) ∧ q % 4 = 1 := by
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  obtain ⟨hq4, ha4⟩ := mod_four_special h hq (hqa ▸ ha)
  rw [hqa] at ha4
  exact ⟨by omega, Nat.odd_iff.mpr (by omega), hq4⟩

private lemma eisx_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 :=
  fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

private lemma eisx_cast_eq_one {p x : ℕ} (hp : p.Prime) :
    (x : ZMod p) = 1 ↔ x % p = 1 := by
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hp.one_lt] using
    (ZMod.natCast_eq_natCast_iff' x 1 p)

private lemma eisx_exists_prime_not_one {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hm : x % p ≠ 1) : ∃ y, y.Prime ∧ y % p ≠ 1 ∧ y ∣ x := by
  classical
  by_contra hn
  have hall (y : ℕ) (hy : y ∈ x.primeFactors) : (y : ZMod p) = 1 := by
    apply (eisx_cast_eq_one hp).mpr
    by_contra hy1
    exact hn ⟨y, Nat.prime_of_mem_primeFactors hy, hy1, Nat.dvd_of_mem_primeFactors hy⟩
  have hprod : (∏ y ∈ x.primeFactors, y ^ x.factorization y) = x := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hx
  apply hm
  apply (eisx_cast_eq_one hp).mp
  rw [← hprod]
  push_cast
  apply Finset.prod_eq_one
  intro y hy
  rw [hall y hy, one_pow]

private lemma eisx_ordCompl_modEq {q p x : ℕ} (hq : q ≡ 1 [MOD p]) :
    ordCompl[q] x ≡ x [MOD p] := by
  have hc : ordCompl[q] x ≡ ordCompl[q] x [MOD p] := rfl
  calc
    ordCompl[q] x ≡ q ^ x.factorization q * ordCompl[q] x [MOD p] := by
      simpa only [one_pow, one_mul] using ((hq.pow (x.factorization q)).mul hc).symm
    _ ≡ x [MOD p] := congrArg (fun z : ℕ => z % p) (Nat.ordProj_mul_ordCompl_eq_self x q)

/-- Squarefree Euler index and a prime `p` with `q % p = 1`: the primes `r` of `m` with
`r % p = 1` whose exponent in `N` is not divisible by `p` are at most as many as the primes
of `u` that are not 1 modulo `p`.
No published source was checked; novelty not verified. -/
theorem card_low_one_mod_le_card_not_one_mod_of_squarefree_eulerIndex {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hp : p.Prime) (hqp : q % p = 1) :
    (m.primeFactors.filter (fun r => r % p = 1 ∧ ¬ p ∣ N.factorization r)).card ≤
      (u.primeFactors.filter (fun y => y % p ≠ 1)).card := by
  classical
  let L := m.primeFactors.filter (fun r => r % p = 1 ∧ ¬ p ∣ N.factorization r)
  let c (r : ℕ) := ordCompl[q] (σ 1 (r ^ N.factorization r))
  have hJu := eulerIndex_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have huo : Odd u := hJu ▸ odd_eulerIndex h hq hN hqm
  have hu0 : u ≠ 0 := by have := Nat.odd_iff.mp huo; omega
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
  have hqp' : q ≡ 1 [MOD p] := hqp.trans h1.symm
  have hcu {r : ℕ} (hr : r ∈ m.primeFactors) : c r ∣ u :=
    hJu ▸ ordCompl_sigma_dvd_eulerIndex h hq hN hqm
      (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  have hex (r : ℕ) : ∃ y, r ∈ L → y.Prime ∧ y % p ≠ 1 ∧ y ∣ c r := by
    by_cases hr : r ∈ L
    · obtain ⟨hrm, hrp, hlow⟩ := Finset.mem_filter.mp hr
      have hr' := Nat.prime_of_mem_primeFactors hrm
      have hrow := sigma_prime_pow_modEq_succ hr' (show r ≡ 1 [MOD p] from
        hrp.trans h1.symm) (N.factorization r)
      have hmod : c r ≡ N.factorization r + 1 [MOD p] :=
        (eisx_ordCompl_modEq hqp').trans hrow
      have hcne : c r % p ≠ 1 := by
        intro hc
        have hc' : c r ≡ 1 [MOD p] := hc.trans h1.symm
        have hd : p ∣ N.factorization r + 1 - 1 :=
          (Nat.modEq_iff_dvd' (Nat.succ_pos (N.factorization r))).mp
            (hc'.symm.trans hmod)
        exact hlow (by simpa only [Nat.add_sub_cancel] using hd)
      have hc0 : c r ≠ 0 := fun hz => hu0 (Nat.eq_zero_of_zero_dvd (hz ▸ hcu hrm))
      obtain ⟨y, hy⟩ := eisx_exists_prime_not_one hp hc0 hcne
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hr' => (hr hr').elim⟩
  choose f hf using hex
  change L.card ≤ _
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro r hr
    obtain ⟨hy, hymod, hyd⟩ := hf r hr
    have hrm := (Finset.mem_filter.mp hr).1
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hy, hyd.trans (hcu hrm), hu0⟩, hymod⟩
  · intro r hr s hs he
    by_contra hne
    have hrm := (Finset.mem_filter.mp hr).1
    have hsm := (Finset.mem_filter.mp hs).1
    have hcop : Nat.Coprime (c r) (c s) :=
      coprime_ordCompl_sigma_of_squarefree_eulerIndex h hq hN hqm hJ
        (Nat.prime_of_mem_primeFactors hrm) (Nat.dvd_of_mem_primeFactors hrm)
        (Nat.prime_of_mem_primeFactors hsm) (Nat.dvd_of_mem_primeFactors hsm) hne
    have hsg : f r ∣ c s := he.symm ▸ (hf s hs).2.2
    have hg : Nat.gcd (c r) (c s) = 1 := hcop
    exact (hf r hr).1.ne_one (Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd (hf r hr).2.2 hsg))

/-- A prime `r` of `m` whose exponent in `N` is divisible by an odd prime `p` has exponent at
least `2 * p`.
No published source was checked; novelty not verified. -/
theorem two_mul_le_factorization_of_dvd_factorization {N q a m r p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hr : r.Prime) (hrm : r ∣ m) (hp : p.Prime) (hp2 : p ≠ 2) (hpe : p ∣ N.factorization r) :
    2 * p ≤ N.factorization r := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have he := hfac r (fun heq => hqm (heq ▸ hrm))
  rw [Nat.factorization_pow] at he
  change N.factorization r = 2 * m.factorization r at he
  rw [he] at hpe ⊢
  have hd := (hp.dvd_mul.mp hpe).resolve_left (eisx_not_dvd_two hp hp2)
  have hpos : 0 < m.factorization r := by
    have hr' := Nat.mem_primeFactors.mpr ⟨hr, hrm, hm⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hr'
    exact Nat.pos_of_ne_zero hr'
  exact Nat.mul_le_mul_left 2 (Nat.le_of_dvd hpos hd)

/-- Squarefree Euler index, `p` a prime of `(a + 1) / 2` with `q % p = 1`: the number of
divisors of `a + 1` that are multiples of `p` is at most the number of primes of `u` that are
not 1 modulo `p` plus the number of primes `r` of `m` with `r % p = 1` and `p ∣ e_r`.
No published source was checked; novelty not verified. -/
theorem card_divisors_filter_le_card_exits_add_card_high_of_squarefree_eulerIndex
    {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hp : p.Prime) (hpn : p ∣ (a + 1) / 2) (hqp : q % p = 1) :
    ((a + 1).divisors.filter (fun D => p ∣ D)).card ≤
      (u.primeFactors.filter (fun y => y % p ≠ 1)).card +
        (m.primeFactors.filter (fun r => r % p = 1 ∧ p ∣ N.factorization r)).card := by
  classical
  let S := (a + 1).divisors.filter (fun D => p ∣ D)
  let R := m.primeFactors.filter (fun r => r % p = 1)
  let H := m.primeFactors.filter (fun r => r % p = 1 ∧ p ∣ N.factorization r)
  let L := m.primeFactors.filter (fun r => r % p = 1 ∧ ¬ p ∣ N.factorization r)
  obtain ⟨-, hn, hq4⟩ := eisx_half_data h hq hN hqm
  have hp2 : p ≠ 2 := fun he => hn.not_two_dvd_nat (he ▸ hpn)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hσ := eisx_sigma_special_eq h hq hN hqm hT
  have hex (D : ℕ) : ∃ r, D ∈ S → r ∈ R ∧ orderOf (q : ZMod r) = D := by
    by_cases hD : D ∈ S
    · obtain ⟨hDa, hpD⟩ := Finset.mem_filter.mp hD
      have hDa' := (Nat.mem_divisors.mp hDa).1
      have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDa' (Nat.succ_pos a)
      have hD3 := hp3.trans (Nat.le_of_dvd hD0 hpD)
      obtain ⟨r, hr, hrs, hord, hrD⟩ := exists_prime_dvd_sigma_orderOf_eq hq hq3 hD3 hDa'
      have hrp : r % p = 1 := by
        have hmod := Nat.mod_mod_of_dvd r hpD
        rw [hrD] at hmod
        exact hmod.symm.trans (Nat.mod_eq_of_lt hp.one_lt)
      have hr2 : r ≠ 2 := by
        intro he
        rw [he, Nat.mod_eq_of_lt (by omega : 2 < p)] at hrp
        omega
      rw [hσ] at hrs
      have hrbu := (hr.dvd_mul.mp hrs).resolve_left (eisx_not_dvd_two hr hr2)
      have hrm : r ∣ m := by
        rw [hmul]
        rcases hr.dvd_mul.mp hrbu with hdb | hdu
        · exact (hr.dvd_of_dvd_pow hdb).mul_left u
        · exact hdu.mul_right b
      exact ⟨r, fun _ => ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hr, hrm, hm⟩, hrp⟩, hord⟩⟩
    · exact ⟨0, fun hD' => (hD hD').elim⟩
  choose f hf using hex
  have hSR : S.card ≤ R.card := by
    refine Finset.card_le_card_of_injOn f (fun D hD => (hf D hD).1) ?_
    intro D hD E hE he
    exact (hf D hD).2.symm.trans
      ((congrArg (fun r : ℕ => orderOf (q : ZMod r)) he).trans (hf E hE).2)
  have hH : R.filter (fun r => p ∣ N.factorization r) = H := by
    ext r
    simp only [R, H, Finset.mem_filter, and_assoc]
  have hL : R.filter (fun r => ¬ p ∣ N.factorization r) = L := by
    ext r
    simp only [R, L, Finset.mem_filter, and_assoc]
  have hsplit : (R.filter (fun r => p ∣ N.factorization r)).card +
      (R.filter (fun r => ¬ p ∣ N.factorization r)).card = R.card :=
    Finset.card_filter_add_card_filter_not (fun r => p ∣ N.factorization r)
  rw [hH, hL] at hsplit
  have hlo := card_low_one_mod_le_card_not_one_mod_of_squarefree_eulerIndex
    h hq hN hqm hT hu hJ hp hqp
  change L.card ≤ _ at hlo
  change S.card ≤ _ + H.card
  omega

private lemma eisx_two_mul_le_card_divisors {p v : ℕ} (hp : p.Prime) (hv : v ≠ 0)
    (hn : Odd (p ^ v)) : 2 * v ≤ ((2 * p ^ v).divisors.filter (fun D => p ∣ D)).card := by
  have hvp : padicValNat p (p ^ v) = v := calc
    _ = (p ^ v).factorization p := by rw [Nat.padicValNat_def, Nat.factorization_def _ hp]
    _ = v := by rw [hp.factorization_pow, Finsupp.single_eq_same]
  have hpf : (p ^ v).primeFactors = {p} := by
    ext r
    rw [Finset.mem_singleton]
    constructor
    · intro hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      exact (Nat.prime_dvd_prime_iff_eq hrp hp).mp
        (hrp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr))
    · intro hr
      subst r
      exact Nat.mem_primeFactors.mpr ⟨hp, dvd_pow_self p hv, pow_ne_zero _ hp.ne_zero⟩
  have hc := two_mul_padicValNat_mul_card_le_card_divisors_filter hn hp
  rw [hvp, hpf, Finset.card_singleton, mul_one] at hc
  exact hc

private lemma eisx_eq_or_dvd_succ_of_dvd_sigma {q a p v y : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hy : y.Prime) (hy2 : y ≠ 2) (hym : y % p ≠ 1)
    (hlen : a + 1 = 2 * p ^ v) (hys : y ∣ σ 1 (q ^ a)) : y = p ∨ y ∣ q + 1 := by
  have : Fact y.Prime := ⟨hy⟩
  rcases (prime_dvd_sigma_prime_pow hq hy hys).2 with ⟨-, hya⟩ | ⟨hgt, hda, hdy⟩
  · rw [hlen] at hya
    have hypp := (hy.dvd_mul.mp hya).resolve_left (eisx_not_dvd_two hy hy2)
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hy hp).mp (hy.dvd_of_dvd_pow hypp))
  · right
    have hpd : ¬ p ∣ orderOf (q : ZMod y) := by
      intro hd
      have hmod : 1 % p = y % p := (Nat.modEq_iff_dvd' hy.one_lt.le).mpr (hd.trans hdy)
      exact hym (hmod.symm.trans (Nat.mod_eq_of_lt hp.one_lt))
    have hcop := (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right v
    rw [hlen] at hda
    have hd2 := hcop.dvd_of_dvd_mul_right hda
    have hdeq : orderOf (q : ZMod y) = 2 := by
      have := Nat.le_of_dvd two_pos hd2
      omega
    have hq2 : (q : ZMod y) ^ 2 = 1 := by
      rw [← hdeq]
      exact pow_orderOf_eq_one _
    have hz : ((q : ZMod y) - 1) * ((q : ZMod y) + 1) = 0 := calc
      _ = (q : ZMod y) ^ 2 - 1 := by ring
      _ = 0 := by rw [hq2, sub_self]
    rcases mul_eq_zero.mp hz with hone | hplus
    · have he : (q : ZMod y) = 1 := sub_eq_zero.mp hone
      rw [he, orderOf_one] at hgt
      exact (lt_irrefl _ hgt).elim
    · apply (ZMod.natCast_eq_zero_iff (q + 1) y).mp
      simpa only [Nat.cast_add, Nat.cast_one] using hplus

/-- Squarefree Euler index, `(a + 1) / 2 = p ^ v` with `p` prime and `q % p = 1`: then
`2 * v ≤ ω(q + 1) + #{r ∣ m : r % p = 1, p ∣ e_r}`.
No published source was checked; novelty not verified. -/
theorem two_mul_le_card_primeFactors_succ_add_card_high_of_squarefree_eulerIndex
    {N q a m b u p v : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (eulerIndex q a m))
    (hp : p.Prime) (hn : (a + 1) / 2 = p ^ v) (hqp : q % p = 1) :
    2 * v ≤ (q + 1).primeFactors.card +
      (m.primeFactors.filter (fun r => r % p = 1 ∧ p ∣ N.factorization r)).card := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨ha, hodd, hq4⟩ := eisx_half_data h hq hN hqm
  have hpn : p ∣ (a + 1) / 2 := hn.symm ▸ dvd_pow_self p hv
  have hdiv := eisx_two_mul_le_card_divisors hp hv (hn ▸ hodd)
  have hlen : a + 1 = 2 * p ^ v := ha.trans (congrArg (fun z : ℕ => 2 * z) hn)
  rw [← hlen] at hdiv
  have hupper := card_divisors_filter_le_card_exits_add_card_high_of_squarefree_eulerIndex
    h hq hN hqm hT hu hJ hp hpn hqp
  have hJu := eulerIndex_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have huo : Odd u := hJu ▸ odd_eulerIndex h hq hN hqm
  have hσ := eisx_sigma_special_eq h hq hN hqm hT
  let Q := (q + 1).primeFactors
  have hQ : 2 ∈ Q := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (by omega), Nat.succ_ne_zero q⟩
  have hsub : u.primeFactors.filter (fun y => y % p ≠ 1) ⊆ insert p (Q.erase 2) := by
    intro y hy
    obtain ⟨hyU, hym⟩ := Finset.mem_filter.mp hy
    have hy' := Nat.prime_of_mem_primeFactors hyU
    have hyu := Nat.dvd_of_mem_primeFactors hyU
    have hy2 : y ≠ 2 := fun he => huo.not_two_dvd_nat (he ▸ hyu)
    have hys : y ∣ σ 1 (q ^ a) := by
      rw [hσ]
      exact (hyu.mul_left (b ^ 2)).mul_left 2
    rcases eisx_eq_or_dvd_succ_of_dvd_sigma hq hp hy' hy2 hym hlen hys with he | hyd
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hy2, Nat.mem_primeFactors.mpr ⟨hy', hyd, Nat.succ_ne_zero q⟩⟩)
  have herase : (Q.erase 2).card + 1 = Q.card := by
    have hnQ : 2 ∉ Q.erase 2 := by simp
    rw [← Finset.card_insert_of_notMem hnQ, Finset.insert_erase hQ]
  have hexits : (u.primeFactors.filter (fun y => y % p ≠ 1)).card ≤ Q.card := by
    have hs := Finset.card_le_card hsub
    have hi := Finset.card_insert_le p (Q.erase 2)
    omega
  exact hdiv.trans (hupper.trans (Nat.add_le_add_right hexits _))

end OddPerfect

#print axioms OddPerfect.card_low_one_mod_le_card_not_one_mod_of_squarefree_eulerIndex
#print axioms OddPerfect.two_mul_le_factorization_of_dvd_factorization
#print axioms OddPerfect.card_divisors_filter_le_card_exits_add_card_high_of_squarefree_eulerIndex
#print axioms OddPerfect.two_mul_le_card_primeFactors_succ_add_card_high_of_squarefree_eulerIndex
