import OddPerfect.EulerIndexSquarefreeModThree
import OddPerfect.EulerIndexCofactors

/-!
# A squarefree Euler index and a Fermat prime dividing q + 1

Setting: N = q^a m^2 odd perfect with special prime q, J = σ(m^2)/q^a the Euler index,
σ(q^a)/2 = b^2 u with u squarefree, n = (a + 1)/2. Let L = 2^(2^i) + 1 be a prime with i ≥ 1
(L = 5, 17, 257, 65537) that divides q + 1. If J is squarefree, some common prime p of b and u
has a row σ(p^e) that is an odd power of q; then e + 1 is prime, q ≡ 1 mod e + 1 and p^(e - 2)
divides n. So n is not squarefree and a ≥ 49. For q ≡ 4 mod 5 the exponent e is at least 6, so
p^4 divides n and a ≥ 161. `EulerIndexSquarefreeModThree` has this for q ≡ 2 mod 3, where 3 plays
the part of L; here q ≡ 1 mod 3 is allowed, for example q ≡ 4 mod 5.

The proof: L divides σ(q^a). No x^2 + x + 1 is an odd power of q, because -7 is not a square
modulo L. If no common prime has a row that is a power of q, each prime of u has a row with a
prime cofactor and each prime of b outside u has a row that is a power of q. As a prime of u,
L sits in a row σ(x^e) = L q^w with x ≡ 1 mod L and L ∣ e + 1; the factor σ(x^(L - 1)) exceeds
L, so q divides it, and q ≡ 1 mod L. As a prime of b outside u, the row σ(L^e) ≡ 1 mod L would
be an odd power of q, which is -1 mod L.

These are necessary conditions. A squarefree Euler index is not excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eisf_even_half {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  omega

private lemma eisf_sq_mul_squarefree (n : ℕ) :
    ∃ b u : ℕ, n = b ^ 2 * u ∧ Squarefree u := by
  obtain ⟨b, u, h₁, h₂⟩ := exists_sq_mul_squarefree n
  exact ⟨b, u, by solve_by_elim only [Eq.symm, h₁, h₂], by assumption⟩

private lemma eisf_prod_dvd {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma eisf_factor_dvd {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    eisf_prod_dvd (Finset.singleton_subset_iff.mpr hp) f

private lemma eisf_dvd_prod_iff {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
    q ∣ (∏ p ∈ S, f p) ↔ ∃ p ∈ S, q ∣ f p := by
  constructor
  · induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact fun hd => False.elim (hq.ne_one (Nat.dvd_one.mp hd))
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp, hq.dvd_mul]
      rintro (hd | hd)
      · exact ⟨p, Finset.mem_insert_self _ _, hd⟩
      · obtain ⟨r, hr, hdr⟩ := ih hd
        exact ⟨r, Finset.mem_insert_of_mem hr, hdr⟩
  · rintro ⟨p, hp, hd⟩
    exact hd.trans (eisf_factor_dvd f hp)

private lemma eisf_coprime_of_mul_dvd {x y u : ℕ} (hu : Squarefree u) (hd : x * y ∣ u) :
    Nat.Coprime x y := by
  by_contra hc
  have hg : Nat.gcd x y ≠ 1 := hc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpx := hpg.trans (Nat.gcd_dvd_left x y)
  have hpy := hpg.trans (Nat.gcd_dvd_right x y)
  have hu' : IsUnit p := hu p ((mul_dvd_mul hpx hpy).trans hd)
  exact hp.ne_one (Nat.dvd_one.mp hu'.dvd)

private lemma eisf_sigma_mul_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  have he := sigma_prime_pow_mul_pred hp e
  rw [mul_comm (σ 1 (p ^ e)) (p - 1)] at he
  have := pow_pos hp.pos (e + 1)
  omega

private lemma eisf_factorization_pos {p n : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.pos_of_ne_zero hp

private lemma eisf_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma eisf_pow_dvd_half_of_pure {q a p e w k : ℕ} (hq : q.Prime)
    (hp : p.Prime) (hpo : Odd p) (ha : Odd a) (hk : k ≤ e + 1)
    (hsigma : p ^ k ∣ σ 1 (q ^ a)) (hrow : σ 1 (p ^ e) = q ^ w) :
    p ^ (k - 1) ∣ (a + 1) / 2 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp hpo
    omega
  let P := p ^ k
  let n := (a + 1) / 2
  have h2n : a + 1 = 2 * n := by
    have := Nat.odd_iff.mp ha
    dsimp [n]
    omega
  have hn : n ≠ 0 := by omega
  have hPpow : P ∣ p ^ (e + 1) := pow_dvd_pow p hk
  have hqzero : (↑((q - 1) * σ 1 (q ^ a)) : ZMod P) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hsigma.mul_left _)
  have hqone : (q : ZMod P) ^ (a + 1) = 1 := by
    calc
      _ = (↑((q - 1) * σ 1 (q ^ a) + 1) : ZMod P) := by
        rw [eisf_sigma_mul_add_one hq, Nat.cast_pow]
      _ = 1 := by rw [Nat.cast_add, hqzero, Nat.cast_one, zero_add]
  have hpzero : (p : ZMod P) ^ (e + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hPpow
  have hpeq := congrArg (fun z : ℕ => (z : ZMod P)) (eisf_sigma_mul_add_one hp e)
  change (↑((p - 1) * σ 1 (p ^ e) + 1) : ZMod P) = ↑(p ^ (e + 1)) at hpeq
  rw [hrow, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, hpzero] at hpeq
  have hpmone : (↑(p - 1) : ZMod P) * (q : ZMod P) ^ w = -1 := by
    calc
      _ = (↑(p - 1) : ZMod P) * (q : ZMod P) ^ w + 1 - 1 := by ring
      _ = -1 := by rw [hpeq, zero_sub]
  have hqw : ((q : ZMod P) ^ w) ^ (2 * n) = 1 := by
    rw [← pow_mul, mul_comm w (2 * n), ← h2n, pow_mul (q : ZMod P) (a + 1) w, hqone, one_pow]
  have hxone : ((↑(p - 1) : ZMod P) ^ 2) ^ n = 1 := by
    calc
      _ = (((↑(p - 1) : ZMod P) * (q : ZMod P) ^ w) ^ (2 * n)) := by
        rw [mul_pow, hqw, mul_one, pow_mul (↑(p - 1) : ZMod P) 2 n]
      _ = 1 := by rw [hpmone, pow_mul (-1 : ZMod P) 2 n]; norm_num
  let x := (p - 1) ^ 2
  have hx : 1 < x := Nat.one_lt_pow two_ne_zero (show 1 < p - 1 by omega)
  have hxn : 1 < x ^ n := Nat.one_lt_pow hn hx
  have hxpred : x - 1 = p * (p - 2) := by
    have hxpos : 1 ≤ x := hx.le
    dsimp [x] at hxpos ⊢
    zify [hxpos, show 1 ≤ p by omega, show 2 ≤ p by omega]
    ring
  have hxcast : (↑(x ^ n) : ZMod P) = 1 := by
    simpa only [x, Nat.cast_pow] using hxone
  have hdiv : P ∣ x ^ n - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hxn.le, hxcast, Nat.cast_one, sub_self]
  have hnotx : ¬ p ∣ x := by
    intro hd
    have hpd := hp.dvd_of_dvd_pow (show p ∣ (p - 1) ^ 2 from hd)
    have := Nat.le_of_dvd (by omega : 0 < p - 1) hpd
    omega
  have hnot2 : ¬ p ∣ p - 2 := by
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < p - 2) hd
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hlte := Nat.multiplicity_pow_sub_pow (p := p) (x := x) (y := 1)
    hpo hx (by rw [hxpred]; exact dvd_mul_right _ _) hnotx hn
  have hx0 : x - 1 ≠ 0 := by omega
  have hvx : multiplicity p (x - 1) = 1 := by
    have h1 : 1 ≤ multiplicity p (x - 1) := (multiplicity_dvd_iff_le hx0).mp (by
      rw [pow_one, hxpred]
      exact dvd_mul_right _ _)
    have h2 : ¬ 2 ≤ multiplicity p (x - 1) := by
      intro h2
      obtain ⟨t, ht⟩ := (multiplicity_dvd_iff_le hx0).mpr h2
      rw [hxpred, pow_two, mul_assoc] at ht
      exact hnot2 ⟨t, Nat.eq_of_mul_eq_mul_left hp.pos ht⟩
    omega
  rw [one_pow, hvx] at hlte
  have hle : k ≤ multiplicity p (x ^ n - 1) :=
    (multiplicity_dvd_iff_le (by omega : x ^ n - 1 ≠ 0)).mp hdiv
  exact (multiplicity_dvd_iff_le hn).mpr (by omega)

private lemma eisf_impure_rows {u : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0)
    {S : Finset ℕ} {f : ℕ → ℕ} (hsub : u.primeFactors ⊆ S)
    (hprod : (∏ p ∈ S, f p) = u) (hf : ∀ p ∈ u.primeFactors, f p ≠ 1) :
    (∀ p ∈ S, p ∉ u.primeFactors → f p = 1) ∧
      (∀ p ∈ u.primeFactors, ∀ r, r.Prime → r ∣ f p → r = (f p).minFac) := by
  have howner {p t r : ℕ} (hp : p ∈ S) (ht : t ∈ S) (hr : r.Prime)
      (hrp : r ∣ f p) (hrt : r ∣ f t) : p = t := by
    by_contra hne
    have hpt : insert p ({t} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact ht
    have hd := eisf_prod_dvd hpt f
    rw [Finset.prod_insert (show p ∉ ({t} : Finset ℕ) from
      fun hm => hne (Finset.mem_singleton.mp hm)), Finset.prod_singleton, hprod] at hd
    have hc : Nat.gcd (f p) (f t) = 1 := eisf_coprime_of_mul_dvd hu hd
    exact hr.ne_one (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hrp hrt))
  let g (p : ℕ) := (f p).minFac
  have hg (p : ℕ) (hp : p ∈ u.primeFactors) : (g p).Prime := Nat.minFac_prime (hf p hp)
  have hfdvd {p : ℕ} (hp : p ∈ S) : f p ∣ u := hprod ▸ eisf_factor_dvd f hp
  have hmem {p r : ℕ} (hp : p ∈ S) (hr : r.Prime) (hd : r ∣ f p) :
      r ∈ u.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, hd.trans (hfdvd hp), hu0⟩
  have hinj : Set.InjOn g (↑u.primeFactors : Set ℕ) := by
    intro p hp t ht he
    exact howner (hsub hp) (hsub ht) (hg p hp) (Nat.minFac_dvd (f p))
      (he.symm ▸ (show g t ∣ f t from Nat.minFac_dvd (f t)))
  have himage : u.primeFactors.image g = u.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      exact hmem (hsub hp) (hg p hp) (Nat.minFac_dvd (f p))
    · have hcard : (u.primeFactors.image g).card = u.primeFactors.card :=
        Finset.card_image_iff.mpr hinj
      exact hcard.symm.le
  have hcover {r : ℕ} (hr : r ∈ u.primeFactors) : ∃ t ∈ u.primeFactors, g t = r :=
    Finset.mem_image.mp (himage.symm ▸ hr)
  constructor
  · intro p hp hpu
    by_contra hne
    obtain ⟨r, hr, hrp⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨t, ht, he⟩ := hcover (hmem hp hr hrp)
    have hrt : r ∣ f t := he ▸ (show g t ∣ f t from Nat.minFac_dvd (f t))
    have hpt := howner hp (hsub ht) hr hrp hrt
    exact hpu (hpt.symm ▸ ht)
  · intro p hp r hr hrp
    obtain ⟨t, ht, he⟩ := hcover (hmem (hsub hp) hr hrp)
    have hrt : r ∣ f t := he ▸ (show g t ∣ f t from Nat.minFac_dvd (f t))
    have hpt := howner (hsub hp) (hsub ht) hr hrp hrt
    exact he.symm.trans (congrArg g hpt.symm)

private lemma eisf_fermat_size {L i : ℕ} (hi : 1 ≤ i) (hLi : L = 2 ^ 2 ^ i + 1) :
    5 ≤ L := by
  have htwo : (0 : ℕ) < 2 := by decide
  have hpow : 2 ≤ 2 ^ i := Nat.pow_le_pow_right htwo hi
  have hfour : 4 ≤ 2 ^ 2 ^ i := Nat.pow_le_pow_right htwo hpow
  omega

private lemma eisf_fermat_mod_four {L i : ℕ} (hi : 1 ≤ i)
    (hLi : L = 2 ^ 2 ^ i + 1) : L % 4 = 1 := by
  have hpow : 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hi
  have hd : 4 ∣ 2 ^ 2 ^ i := pow_dvd_pow 2 hpow
  omega

private lemma eisf_fermat_mod_seven {L i : ℕ} (hi : 1 ≤ i)
    (hLi : L = 2 ^ 2 ^ i + 1) : L % 7 = 3 ∨ L % 7 = 5 := by
  have hcycle (j : ℕ) :
      (2 ^ 2 ^ (j + 1) : ℕ) % 7 = 4 ∨ (2 ^ 2 ^ (j + 1) : ℕ) % 7 = 2 := by
    induction j with
    | zero => decide
    | succ j ih =>
      have hstep : (2 ^ 2 ^ (j + 1 + 1) : ℕ) = (2 ^ 2 ^ (j + 1)) ^ 2 := by
        rw [pow_succ (2 : ℕ) (j + 1), pow_mul]
      change (2 ^ 2 ^ (j + 1 + 1) : ℕ) % 7 = 4 ∨
        (2 ^ 2 ^ (j + 1 + 1) : ℕ) % 7 = 2
      rw [hstep, pow_two, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rcases hcycle j with h | h <;> omega

private lemma eisf_cast_eq_neg_one {q L : ℕ} (hLq : L ∣ q + 1) :
    (q : ZMod L) = -1 := by
  have hz : (↑(q + 1 : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hLq
  rw [Nat.cast_add, Nat.cast_one] at hz
  linear_combination hz

private lemma eisf_odd_pow_neg_one {q w L : ℕ} (hLq : L ∣ q + 1) (hw : Odd w) :
    (q : ZMod L) ^ w = -1 := by
  obtain ⟨j, hj⟩ := hw
  have hwj : w = 2 * j + 1 := by omega
  rw [eisf_cast_eq_neg_one hLq, hwj, pow_add, pow_mul,
    show (-1 : ZMod L) ^ 2 = 1 by ring, one_pow, pow_one, one_mul]

private lemma eisf_one_ne_neg_one {L : ℕ} (hL5 : 5 ≤ L) : (1 : ZMod L) ≠ -1 := by
  intro he
  have hz : (↑(2 : ℕ) : ZMod L) = 0 := by
    rw [Nat.cast_ofNat]
    linear_combination he
  have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  omega

private lemma eisf_ne_of_dvd_succ {q L : ℕ} (hL : L.Prime) (hLq : L ∣ q + 1) :
    L ≠ q := by
  rintro rfl
  exact hL.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl L)).mp hLq))

private lemma eisf_fermat_sq_neg_one {L i : ℕ} (hi : 1 ≤ i)
    (hLi : L = 2 ^ 2 ^ i + 1) : ∃ z : ZMod L, z ^ 2 = -1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hd : L ∣ 2 ^ 2 ^ (j + 1) + 1 := by rw [← hLi]
  refine ⟨(2 : ZMod L) ^ (2 ^ j : ℕ), ?_⟩
  rw [← pow_mul, ← pow_succ (2 : ℕ) j]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using eisf_cast_eq_neg_one hd

private lemma eisf_reciprocity_seven {L : ℕ} (hL : L.Prime) (hL4 : L % 4 = 1)
    (hL7 : L ≠ 7) (hs : ∃ z : ZMod L, z ^ 2 = 7) :
    ∃ z : ZMod 7, z ^ 2 = (L : ZMod 7) := by
  have : Fact L.Prime := ⟨hL⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7L : (7 : ℕ) ≠ L := Ne.symm hL7
  have hL2 : L ≠ 2 := by omega
  have h72 : (7 : ℕ) ≠ 2 := by decide
  have hsq : IsSquare (↑(7 : ℕ) : ZMod L) ↔ IsSquare (L : ZMod 7) := by
    apply ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one <;> assumption
  have hrec : (∃ z : ZMod L, z ^ 2 = (↑(7 : ℕ) : ZMod L)) ↔
      (∃ z : ZMod 7, z ^ 2 = (L : ZMod 7)) := by
    simpa only [IsSquare, pow_two, eq_comm] using hsq
  exact hrec.mp (by simpa only [Nat.cast_ofNat] using hs)

/-- Let `L = 2 ^ 2 ^ i + 1` be a prime with `i ≥ 1` that divides `q + 1`. Then no
`x ^ 2 + x + 1` is an odd power of `q`.
No published source was checked; novelty not verified. -/
theorem sq_add_add_one_ne_pow_of_fermat_dvd_succ {x q w L i : ℕ}
    (hL : L.Prime) (hi : 1 ≤ i) (hLi : L = 2 ^ 2 ^ i + 1) (hLq : L ∣ q + 1) (hw : Odd w) :
    x ^ 2 + x + 1 ≠ q ^ w := by
  intro he
  have hc := congrArg (fun t : ℕ => (t : ZMod L)) he
  push_cast at hc
  rw [eisf_odd_pow_neg_one hLq hw] at hc
  have hs : (2 * (x : ZMod L) + 1) ^ 2 = -7 := by
    linear_combination 4 * hc
  obtain ⟨z, hz⟩ := eisf_fermat_sq_neg_one hi hLi
  have hseven : ∃ y : ZMod L, y ^ 2 = 7 := by
    refine ⟨(2 * (x : ZMod L) + 1) * z, ?_⟩
    calc
      _ = (-7 : ZMod L) * (-1) := by rw [mul_pow, hs, hz]
      _ = 7 := by ring
  have hmod := eisf_fermat_mod_seven hi hLi
  obtain ⟨y, hy⟩ := eisf_reciprocity_seven hL (eisf_fermat_mod_four hi hLi) (by omega) hseven
  rcases hmod with h3 | h5
  · have hz3 : (L : ZMod 7) = 3 := by
      calc
        _ = (↑(3 : ℕ) : ZMod 7) := by rw [← ZMod.natCast_mod, h3]
        _ = 3 := by decide
    exact (by decide : ¬ ∃ t : ZMod 7, t ^ 2 = 3) ⟨y, hy.trans hz3⟩
  · have hz5 : (L : ZMod 7) = 5 := by
      calc
        _ = (↑(5 : ℕ) : ZMod 7) := by rw [← ZMod.natCast_mod, h5]
        _ = 5 := by decide
    exact (by decide : ¬ ∃ t : ZMod 7, t ^ 2 = 5) ⟨y, hy.trans hz5⟩

private lemma eisf_odd_weight {p e q w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : Even e) (he0 : e ≠ 0) (hq : q.Prime) (hq4 : q % 4 = 1)
    (hrow : σ 1 (p ^ e) = q ^ w) : Odd w := by
  rcases odd_weight_or_three_pow_four hp hp2 he he0 hq hrow with hw | ⟨_, _, hq11, _⟩
  · exact hw
  · omega

private lemma eisf_length_dvd_of_fermat {p e L i : ℕ} (hp : p.Prime) (he : Even e)
    (hL : L.Prime) (hLi : L = 2 ^ 2 ^ i + 1) (hd : L ∣ σ 1 (p ^ e)) : L ∣ e + 1 := by
  rcases (prime_dvd_sigma_prime_pow hp hL hd).2 with ⟨_, hd⟩ | ⟨hord, hde, hdL⟩
  · exact hd
  · have ho : Odd (e + 1) := by
      obtain ⟨j, hj⟩ := he
      exact ⟨j, by omega⟩
    have hc : Nat.Coprime (e + 1) (2 ^ 2 ^ i) :=
      (Nat.coprime_two_right.mpr ho).pow_right _
    have hpred : L - 1 = 2 ^ 2 ^ i := by rw [hLi, Nat.add_sub_cancel]
    rw [hpred] at hdL
    have hd1 := Nat.dvd_gcd hde hdL
    rw [show Nat.gcd (e + 1) (2 ^ 2 ^ i) = 1 from hc] at hd1
    exact (hord.ne' (Nat.dvd_one.mp hd1)).elim

private lemma eisf_length_lt_sigma {p : ℕ} (hp : p.Prime) {L : ℕ} (hL : 2 ≤ L) :
    L < σ 1 (p ^ (L - 1)) := by
  have hsum (n : ℕ) : n ≤ ∑ j ∈ Finset.range n, p ^ j := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := pow_pos hp.pos n
      omega
  have hlast := Nat.one_lt_pow (show L - 1 ≠ 0 by omega) hp.one_lt
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
  have := hsum (L - 1)
  omega

private lemma eisf_cofactor_eq_prime {c u L : ℕ} (hu : Squarefree u) (hcu : c ∣ u)
    (hL : L.Prime) (hLc : L ∣ c) (honly : ∀ r, r.Prime → r ∣ c → r = L) : c = L := by
  obtain ⟨k, hk⟩ := hLc
  have hk1 : k = 1 := by
    by_contra hne
    obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hne
    have hrc : r ∣ c := by rw [hk]; exact hrk.mul_left L
    have hLk : L ∣ k := honly r hr hrc ▸ hrk
    have hsq : L * L ∣ c := by rw [hk]; exact mul_dvd_mul (dvd_refl L) hLk
    exact hL.ne_one (Nat.dvd_one.mp (hu L (hsq.trans hcu)).dvd)
  rw [hk, hk1, mul_one]

private lemma eisf_fermat_cofactor_impossible {p e q w L i : ℕ}
    (hp : p.Prime) (he : Even e) (hq : q.Prime) (hL : L.Prime) (hL5 : 5 ≤ L)
    (hLi : L = 2 ^ 2 ^ i + 1) (hLq : L ∣ q + 1) (hrow : σ 1 (p ^ e) = q ^ w * L) :
    False := by
  have hLrow : L ∣ σ 1 (p ^ e) := hrow.symm ▸ dvd_mul_left L (q ^ w)
  have hlen := eisf_length_dvd_of_fermat hp he hL hLi hLrow
  have hshort : σ 1 (p ^ (L - 1)) ∣ q ^ w * L := by
    rw [← hrow]
    apply ForcingClosed.sigma_prime_pow_dvd_of_dvd hp
    rwa [Nat.sub_add_cancel hL.one_lt.le]
  have hqnd : ¬ q ∣ σ 1 (p ^ (L - 1)) := by
    intro hd
    rcases prime_dvd_sigma_prime_pow_of_prime_length hp hq hL hd with heq | hmod
    · exact eisf_ne_of_dvd_succ hL hLq heq.symm
    · have hc : (q : ZMod L) = 1 := by rw [← ZMod.natCast_mod, hmod, Nat.cast_one]
      exact eisf_one_ne_neg_one hL5 (hc.symm.trans (eisf_cast_eq_neg_one hLq))
  have hcop := (hq.coprime_iff_not_dvd.mpr hqnd).symm
  have hdL := (hcop.pow_right w).dvd_of_dvd_mul_left hshort
  exact (not_lt_of_ge (Nat.le_of_dvd hL.pos hdL)) (eisf_length_lt_sigma hp hL.two_le)

/-- Let the Euler index be squarefree, `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, and let
a prime `L = 2 ^ 2 ^ i + 1` with `i ≥ 1` divide `q + 1`. Then some common prime `p` of `b` and
`u` has a row `σ(p ^ e)` that is an odd power of `q`. For it `e + 1` is prime,
`q % (e + 1) = 1` and `p ^ (e - 2) ∣ (a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem pure_common_prime_of_squarefree_eulerIndex_of_fermat_dvd_succ {N q a m b u L i : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m))
    (hL : L.Prime) (hi : 1 ≤ i) (hLi : L = 2 ^ 2 ^ i + 1) (hLq : L ∣ q + 1) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ (N.factorization p + 1).Prime ∧
      q % (N.factorization p + 1) = 1 ∧ p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧
      ∃ w, Odd w ∧ σ 1 (p ^ N.factorization p) = q ^ w := by
  obtain ⟨hm, hqa, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hL5 := eisf_fermat_size hi hLi
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hmpf : m.primeFactors = u.primeFactors ∪ b.primeFactors := by
    rw [hmul, Nat.primeFactors_mul hu0 hb0]
  have hsub : u.primeFactors ⊆ m.primeFactors := by
    rw [hmpf]
    exact fun _ hp => Finset.mem_union.mpr (Or.inl hp)
  have hpmq {p : ℕ} (hp : p ∈ m.primeFactors) : p ≠ q :=
    fun he => hqm (he ▸ Nat.dvd_of_mem_primeFactors hp)
  have heven {p : ℕ} (hp : p ∈ m.primeFactors) :
      N.factorization p = 2 * m.factorization p := by
    have he := hfac p (hpmq hp)
    rw [Nat.factorization_pow] at he
    exact he
  have hpos {p : ℕ} (hp : p ∈ m.primeFactors) : 2 ≤ N.factorization p := by
    have := heven hp
    have := eisf_factorization_pos hp
    omega
  have hEven {p : ℕ} (hp : p ∈ m.primeFactors) : Even (N.factorization p) :=
    ⟨m.factorization p, by have := heven hp; omega⟩
  have hodd {p : ℕ} (hp : p ∈ m.primeFactors) : Odd p :=
    (eisf_odd_m h hN).of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hnot2 {p : ℕ} (hp : p ∈ m.primeFactors) : p ≠ 2 := by
    have := Nat.odd_iff.mp (hodd hp)
    omega
  have huval {p : ℕ} (hp : p ∈ u.primeFactors) : u.factorization p = 1 := by
    have := hu.natFactorization_le_one p
    have := eisf_factorization_pos hp
    omega
  let row (p : ℕ) := σ 1 (p ^ N.factorization p)
  let c (p : ℕ) := ordCompl[q] (row p)
  have hsplit (p : ℕ) : q ^ (row p).factorization q * c p = row p := by
    change ordProj[q] (row p) * ordCompl[q] (row p) = row p
    rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hpower {p : ℕ} (hc : c p = 1) : row p = q ^ (row p).factorization q := by
    have hs := hsplit p
    rw [hc, mul_one] at hs
    exact hs.symm
  by_cases hcommon : ∃ p ∈ u.primeFactors, p ∣ b ∧ c p = 1
  · obtain ⟨p, hp, hpb, hc⟩ := hcommon
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpu := Nat.dvd_of_mem_primeFactors hp
    have hpM := hsub hp
    have he2 := hpos hpM
    have he0 : N.factorization p ≠ 0 := by omega
    have he := hEven hpM
    have hpow := hpower hc
    have hw := eisf_odd_weight hpp (hnot2 hpM) he he0 hq hq4 hpow
    have hev : N.factorization p = 2 * (1 + b.factorization p) := by
      rw [heven hpM, hmul, Nat.factorization_mul hu0 hb0, Finsupp.add_apply, huval hp]
    have hdiv : p ^ (N.factorization p - 1) ∣ σ 1 (q ^ a) := by
      have hbd : p ^ b.factorization p ∣ b := by
        have : Fact p.Prime := ⟨hpp⟩
        rw [Nat.factorization_def _ hpp]
        exact pow_multiplicity_dvd _ _
      have hpowb : p ^ (2 * b.factorization p) ∣ b ^ 2 := by
        rw [mul_comm 2, pow_mul]
        exact pow_dvd_pow_of_dvd hbd 2
      have he1 : N.factorization p - 1 = 2 * b.factorization p + 1 := by omega
      rw [he1, pow_succ, eisf_even_half h hq hN hqm, hT]
      exact (mul_dvd_mul hpowb hpu).mul_left 2
    have hle : N.factorization p - 1 ≤ N.factorization p + 1 := by omega
    have hd := eisf_pow_dvd_half_of_pure hq hpp (hodd hpM) ha hle hdiv hpow
    rw [show N.factorization p - 1 - 1 = N.factorization p - 2 by omega] at hd
    exact ⟨p, hpp, hpb, hpu,
      prime_succ_of_sigma_prime_pow_eq_prime_pow hpp (hnot2 hpM) he he0 hq hpow,
      receiver_mod_index_of_pure hpp (hnot2 hpM) he2 hq hpow, hd, _, hw, hpow⟩
  have hf (p : ℕ) (hp : p ∈ u.primeFactors) : c p ≠ 1 := by
    intro hc
    by_cases hpb : p ∣ b
    · exact hcommon ⟨p, hp, hpb, hc⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpu := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨he2, hrow⟩ :=
      sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hpp hpu hpb
    have he0 : N.factorization p ≠ 0 := by omega
    have hpow := hpower hc
    have hw := eisf_odd_weight hpp (hnot2 (hsub hp)) (hEven (hsub hp)) he0 hq hq4 hpow
    exact sq_add_add_one_ne_pow_of_fermat_dvd_succ hL hi hLi hLq hw (hrow.symm.trans hpow)
  have hcprod : (∏ p ∈ m.primeFactors, c p) = u :=
    (prod_ordCompl_sigma_eq_eulerIndex h hq hN hqm).trans
      (eulerIndex_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ)
  obtain ⟨hout, honly⟩ := eisf_impure_rows hu hu0 hsub hcprod hf
  have hLσ : L ∣ σ 1 (q ^ a) := by
    rw [← hqa]
    exact hLq.trans (succ_dvd_sigma_special hq (hqa ▸ ha))
  rw [eisf_even_half h hq hN hqm, hT] at hLσ
  have hnotdiv2 : ¬ L ∣ 2 := fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    omega
  have hLbu := (hL.dvd_mul.mp hLσ).resolve_left hnotdiv2
  have hLb_or_u : L ∣ b ∨ L ∣ u :=
    (hL.dvd_mul.mp hLbu).imp (fun hd => hL.dvd_of_dvd_pow hd) id
  have hLu : ¬ L ∣ u := by
    intro hd
    rw [← hcprod] at hd
    obtain ⟨p, hp, hLc⟩ := (eisf_dvd_prod_iff hL m.primeFactors c).mp hd
    have hpu : p ∈ u.primeFactors := by
      by_contra hnot
      rw [hout p hp hnot] at hLc
      exact hL.ne_one (Nat.dvd_one.mp hLc)
    have hcd : c p ∣ u := hcprod ▸ eisf_factor_dvd c hp
    have hcp : c p = L :=
      eisf_cofactor_eq_prime hu hcd hL hLc fun r hr hrc =>
        (honly p hpu r hr hrc).trans (honly p hpu L hL hLc).symm
    have hs := (hsplit p).symm
    rw [hcp] at hs
    exact eisf_fermat_cofactor_impossible (Nat.prime_of_mem_primeFactors hp) (hEven hp)
      hq hL hL5 hLi hLq hs
  have hLb : L ∣ b := hLb_or_u.resolve_right hLu
  have hLm : L ∈ m.primeFactors := by
    rw [hmpf]
    exact Finset.mem_union.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hL, hLb, hb0⟩))
  have hLnot : L ∉ u.primeFactors := fun hp => hLu (Nat.dvd_of_mem_primeFactors hp)
  have hLpow := hpower (hout L hLm hLnot)
  have hLe0 : N.factorization L ≠ 0 := by have := hpos hLm; omega
  have hw := eisf_odd_weight hL (hnot2 hLm) (hEven hLm) hLe0 hq hq4 hLpow
  have hc1 : (↑(row L) : ZMod L) = 1 := by
    change (↑(σ 1 (L ^ N.factorization L)) : ZMod L) = 1
    rw [sigma_one_apply_prime_pow hL]
    push_cast
    simp [Finset.sum_range_succ']
  rw [hLpow, Nat.cast_pow, eisf_odd_pow_neg_one hLq hw] at hc1
  exact (eisf_one_ne_neg_one hL5 hc1.symm).elim

/-- The case `L = 5`: a squarefree Euler index and `q % 5 = 4`.
No published source was checked; novelty not verified. -/
theorem pure_common_prime_of_squarefree_eulerIndex_of_four_mod_five {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m))
    (hq5 : q % 5 = 4) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ (N.factorization p + 1).Prime ∧
      q % (N.factorization p + 1) = 1 ∧ p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧
      ∃ w, Odd w ∧ σ 1 (p ^ N.factorization p) = q ^ w := by
  exact pure_common_prime_of_squarefree_eulerIndex_of_fermat_dvd_succ (L := 5) (i := 1)
    h hq hN hqm hT hu hJ (by decide) (by decide) (by decide) (by omega)

private lemma eisf_common_row_data {N q a m b u p : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m))
    (hp : p.Prime) (hpb : p ∣ b) (hpu : p ∣ u) :
    p ≠ 2 ∧ Even (N.factorization p) ∧ 4 ≤ N.factorization p := by
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hpm : p ∣ m := hpu.trans (hmul.symm ▸ dvd_mul_right u b)
  have hpq : p ≠ q := fun he => hqm (he ▸ hpm)
  have hpo := (eisf_odd_m h hN).of_dvd_nat hpm
  have he := factorization_eq_of_squarefree_eulerIndex h hq hN hqm hT hu hJ hp hpq
  have hbu := eisf_factorization_pos (Nat.mem_primeFactors.mpr ⟨hp, hpu, hu0⟩)
  have hbb := eisf_factorization_pos (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb0⟩)
  exact ⟨fun hp2 => hpo.not_two_dvd_nat (hp2 ▸ dvd_refl p),
    ⟨u.factorization p + b.factorization p, by omega⟩, by omega⟩

/-- If the Euler index is squarefree and a prime `L = 2 ^ 2 ^ i + 1` with `i ≥ 1` divides
`q + 1`, the square of a prime divides `(a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem exists_sq_dvd_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ {N q a m L i : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m))
    (hL : L.Prime) (hi : 1 ≤ i) (hLi : L = 2 ^ 2 ^ i + 1) (hLq : L ∣ q + 1) :
    ∃ p, p.Prime ∧ p ^ 2 ∣ (a + 1) / 2 := by
  obtain ⟨b, u, hT, hu⟩ := eisf_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, hp, hpb, hpu, -, -, hd, -⟩ :=
    pure_common_prime_of_squarefree_eulerIndex_of_fermat_dvd_succ h hq hN hqm hT hu hJ
      hL hi hLi hLq
  have he4 := (eisf_common_row_data h hq hN hqm hT hu hJ hp hpb hpu).2.2
  exact ⟨p, hp, (pow_dvd_pow p (by omega : 2 ≤ N.factorization p - 2)).trans hd⟩

/-- If the Euler index is squarefree and a prime `L = 2 ^ 2 ^ i + 1` with `i ≥ 1` divides
`q + 1`, then `(a + 1) / 2` is not squarefree.
No published source was checked; novelty not verified. -/
theorem not_squarefree_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ
    {N q a m L i : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m))
    (hL : L.Prime) (hi : 1 ≤ i) (hLi : L = 2 ^ 2 ^ i + 1) (hLq : L ∣ q + 1) :
    ¬ Squarefree ((a + 1) / 2) := by
  intro hs
  obtain ⟨p, hp, hd⟩ :=
    exists_sq_dvd_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ h hq hN hqm hJ
      hL hi hLi hLq
  rw [pow_two] at hd
  exact hp.ne_one (Nat.dvd_one.mp (hs p hd).dvd)

/-- If the Euler index is squarefree and a prime `L = 2 ^ 2 ^ i + 1` with `i ≥ 1` divides
`q + 1`, then `49 ≤ a`.
No published source was checked; novelty not verified. -/
theorem forty_nine_le_of_squarefree_eulerIndex_of_fermat_dvd_succ {N q a m L i : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m))
    (hL : L.Prime) (hi : 1 ≤ i) (hLi : L = 2 ^ 2 ^ i + 1) (hLq : L ∣ q + 1) :
    49 ≤ a := by
  obtain ⟨b, u, hT, hu⟩ := eisf_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, hp, hpb, hpu, -, -, hd, w, hw, hrow⟩ :=
    pure_common_prime_of_squarefree_eulerIndex_of_fermat_dvd_succ h hq hN hqm hT hu hJ
      hL hi hLi hLq
  obtain ⟨hp2, he, he4⟩ := eisf_common_row_data h hq hN hqm hT hu hJ hp hpb hpu
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hn : 0 < (a + 1) / 2 := by
    have := Nat.odd_iff.mp ha
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hn25 : 25 ≤ (a + 1) / 2 := by
    by_cases he6 : 6 ≤ N.factorization p
    · have hp4 : p ^ 4 ∣ (a + 1) / 2 :=
        (pow_dvd_pow p (by omega : 4 ≤ N.factorization p - 2)).trans hd
      have h81 : 81 ≤ p ^ 4 := Nat.pow_le_pow_left hp3 4
      have := h81.trans (Nat.le_of_dvd hn hp4)
      omega
    have heq : N.factorization p = 4 := by
      obtain ⟨j, hj⟩ := he
      omega
    have hp_ne3 : p ≠ 3 := by
      intro hp_eq
      rw [heq, hp_eq] at hrow
      have h121 : σ 1 (3 ^ 4) = 11 ^ 2 := by
        rw [sigma_one_apply_prime_pow Nat.prime_three]
        norm_num [Finset.sum_range_succ]
      have hw0 : w ≠ 0 := by
        obtain ⟨j, hj⟩ := hw
        omega
      have hd11 : q ∣ 11 ^ 2 := (h121.symm.trans hrow) ▸ dvd_pow_self q hw0
      have hq11 : q = 11 :=
        (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow hd11)
      have hq4 := (mod_four_special h hq (hqa ▸ ha)).1
      omega
    have hp_ne4 : p ≠ 4 := fun hp_eq => (by decide : ¬ Nat.Prime 4) (hp_eq ▸ hp)
    have hp5 : 5 ≤ p := by omega
    have hp_sq : p ^ 2 ∣ (a + 1) / 2 :=
      (pow_dvd_pow p (by omega : 2 ≤ N.factorization p - 2)).trans hd
    exact (show 25 ≤ p ^ 2 from Nat.pow_le_pow_left hp5 2).trans (Nat.le_of_dvd hn hp_sq)
  omega

private lemma eisf_odd_prime_pow_four_dvd_half_succ {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) (hq5 : q % 5 = 4) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ p ^ 4 ∣ (a + 1) / 2 := by
  obtain ⟨b, u, hT, hu⟩ := eisf_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, hp, hpb, hpu, -, hmod, hd, -⟩ :=
    pure_common_prime_of_squarefree_eulerIndex_of_four_mod_five h hq hN hqm hT hu hJ hq5
  obtain ⟨hp2, he, he4⟩ := eisf_common_row_data h hq hN hqm hT hu hJ hp hpb hpu
  have he_ne4 : N.factorization p ≠ 4 := by
    intro heq
    rw [heq] at hmod
    omega
  have he6 : 6 ≤ N.factorization p := by
    obtain ⟨j, hj⟩ := he
    omega
  exact ⟨p, hp, hp2, (pow_dvd_pow p (by omega : 4 ≤ N.factorization p - 2)).trans hd⟩

/-- If the Euler index is squarefree and `q % 5 = 4`, the fourth power of a prime divides
`(a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem exists_pow_four_dvd_half_succ_of_squarefree_eulerIndex_of_four_mod_five {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) (hq5 : q % 5 = 4) :
    ∃ p, p.Prime ∧ p ^ 4 ∣ (a + 1) / 2 := by
  obtain ⟨p, hp, -, hd⟩ := eisf_odd_prime_pow_four_dvd_half_succ h hq hN hqm hJ hq5
  exact ⟨p, hp, hd⟩

/-- If the Euler index is squarefree and `q % 5 = 4`, then `161 ≤ a`.
No published source was checked; novelty not verified. -/
theorem one_hundred_sixty_one_le_of_squarefree_eulerIndex_of_four_mod_five {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) (hq5 : q % 5 = 4) :
    161 ≤ a := by
  obtain ⟨p, hp, hp2, hd⟩ := eisf_odd_prime_pow_four_dvd_half_succ h hq hN hqm hJ hq5
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hn : 0 < (a + 1) / 2 := by
    have := Nat.odd_iff.mp ha
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h81 : 81 ≤ p ^ 4 := Nat.pow_le_pow_left hp3 4
  have hn81 := h81.trans (Nat.le_of_dvd hn hd)
  omega

end OddPerfect

#print axioms OddPerfect.sq_add_add_one_ne_pow_of_fermat_dvd_succ
#print axioms OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_fermat_dvd_succ
#print axioms OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_four_mod_five
#print axioms OddPerfect.exists_sq_dvd_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ
#print axioms OddPerfect.not_squarefree_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ
#print axioms OddPerfect.forty_nine_le_of_squarefree_eulerIndex_of_fermat_dvd_succ
#print axioms OddPerfect.exists_pow_four_dvd_half_succ_of_squarefree_eulerIndex_of_four_mod_five
#print axioms OddPerfect.one_hundred_sixty_one_le_of_squarefree_eulerIndex_of_four_mod_five
