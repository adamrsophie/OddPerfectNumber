import OddPerfect.EulerIndexSquarefreeCube
import OddPerfect.SpecialHalfSquareRows
import OddPerfect.ForcingClosed
import OddPerfect.PureRows

/-!
# A squarefree Euler index and a special prime 2 modulo 3

Setting: N = q^a m^2 odd perfect with special prime q, J = σ(m^2)/q^a the Euler index,
σ(q^a)/2 = b^2 u with u squarefree. If J is squarefree, then m = u b, and the parts of the rows
σ(p^e) of the primes p of m that are prime to q are pairwise coprime with product u. If no row of
a prime of u is a power of q, each prime of u has a row with a prime cofactor, and each prime of
b outside u has a row that is a power of q. For q ≡ 2 mod 3 no row p^2 + p + 1 is divisible by
q, and 3 divides σ(q^a). The prime 3 then leads to a contradiction: as a prime of u it sits in
a row with a second prime 1 mod 3; as a prime of b outside u its row σ(3^e) would be a power
q^w of q, but σ(3^e) ≡ 1 mod 3 while w is odd and q^w ≡ 2 mod 3. So a common prime p of b and
u has a row that is a power q^w of q. Modulo 3 this forces p ≡ 1 mod 3 and e ≡ 4 mod 6; e + 1
is prime, q ≡ 1 mod e + 1, and p^(e - 2) divides (a + 1)/2. In particular (a + 1)/2 is not
squarefree and a ≥ 97. Also u ≤ b^2 and q^a < 2 b^4. These are necessary conditions; a
squarefree Euler index is not excluded.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eism_even_half {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  omega

private lemma eism_sq_mul_squarefree (n : ℕ) :
    ∃ b u : ℕ, n = b ^ 2 * u ∧ Squarefree u := by
  obtain ⟨b, u, h₁, h₂⟩ := exists_sq_mul_squarefree n
  exact ⟨b, u, by solve_by_elim only [Eq.symm, h₁, h₂], by assumption⟩

private lemma eism_primeFactors_pow (x : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (x ^ k).primeFactors = x.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, hn⟩
    exact ⟨hp, hp.dvd_of_dvd_pow hd, fun hz => hn (by rw [hz, zero_pow hk])⟩
  · rintro ⟨hp, hd, hn⟩
    exact ⟨hp, hd.trans (dvd_pow_self x hk), pow_ne_zero k hn⟩

private lemma eism_prod_dvd {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma eism_factor_dvd {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    eism_prod_dvd (Finset.singleton_subset_iff.mpr hp) f

private lemma eism_dvd_prod_iff {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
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
    exact hd.trans (eism_factor_dvd f hp)

private lemma eism_sigma_prime_pow_product (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, σ 1 (p ^ e p)) = σ 1 (∏ p ∈ S, p ^ e p) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, isMultiplicative_sigma.map_one]
  | @insert p S hp ih =>
    have hpp := hS p (Finset.mem_insert_self _ _)
    have hpr : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hc : Nat.Coprime p (∏ r ∈ S, r ^ e r) := by
      apply hpp.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨r, hr, hdr⟩ := (eism_dvd_prod_iff hpp S (fun r => r ^ e r)).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq hpp (hpr r hr)).mp (hpp.dvd_of_dvd_pow hdr)
      exact hp (he.symm ▸ hr)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, ih hpr]
    exact (isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (e p))).symm

private lemma eism_sigma_product {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p)) = σ 1 n := by
  have hprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  exact (eism_sigma_prime_pow_product _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)).trans
    (congrArg (fun x => σ 1 x) hprod)

private lemma eism_coprime_of_mul_dvd {x y u : ℕ} (hu : Squarefree u) (hd : x * y ∣ u) :
    Nat.Coprime x y := by
  by_contra hc
  have hg : Nat.gcd x y ≠ 1 := hc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpx := hpg.trans (Nat.gcd_dvd_left x y)
  have hpy := hpg.trans (Nat.gcd_dvd_right x y)
  have hu' : IsUnit p := hu p ((mul_dvd_mul hpx hpy).trans hd)
  exact hp.ne_one (Nat.dvd_one.mp hu'.dvd)

private lemma eism_sigma_mul_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  have he := sigma_prime_pow_mul_pred hp e
  rw [mul_comm (σ 1 (p ^ e)) (p - 1)] at he
  have := pow_pos hp.pos (e + 1)
  omega

private lemma eism_factorization_pos {p n : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.pos_of_ne_zero hp

private lemma eism_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma eism_pow_dvd_half_of_pure {q a p e w k : ℕ} (hq : q.Prime)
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
        rw [eism_sigma_mul_add_one hq, Nat.cast_pow]
      _ = 1 := by rw [Nat.cast_add, hqzero, Nat.cast_one, zero_add]
  have hpzero : (p : ZMod P) ^ (e + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hPpow
  have hpeq := congrArg (fun z : ℕ => (z : ZMod P)) (eism_sigma_mul_add_one hp e)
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

private lemma eism_prod_pow (S : Finset ℕ) (q : ℕ) (v : ℕ → ℕ) :
    (∏ p ∈ S, q ^ v p) = q ^ (∑ p ∈ S, v p) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
  | @insert p S hp ih => rw [Finset.prod_insert hp, Finset.sum_insert hp, ih, pow_add]

private lemma eism_ordCompl_product {q a u : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (S : Finset ℕ) (f : ℕ → ℕ) (hf0 : ∀ p ∈ S, f p ≠ 0)
    (hf : (∏ p ∈ S, f p) = q ^ a * u) :
    (∏ p ∈ S, ordCompl[q] (f p)) = u := by
  let C := ∏ p ∈ S, ordCompl[q] (f p)
  let W := ∑ p ∈ S, (f p).factorization q
  have he : q ^ W * C = q ^ a * u := by
    change q ^ (∑ p ∈ S, (f p).factorization q) * (∏ p ∈ S, ordCompl[q] (f p)) = _
    rw [← eism_prod_pow, ← Finset.prod_mul_distrib, ← hf]
    refine Finset.prod_congr rfl fun p _ => ?_
    change ordProj[q] (f p) * ordCompl[q] (f p) = f p
    rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hCq : Nat.Coprime C q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨p, hp, hpd⟩ := (eism_dvd_prod_iff hq S (fun r => ordCompl[q] (f r))).mp hd
    exact (hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq (hf0 p hp))) hpd
  have huq := (hq.coprime_iff_not_dvd.mpr hqu).symm
  apply Nat.dvd_antisymm
  · exact (hCq.pow_right a).dvd_of_dvd_mul_left (he ▸ dvd_mul_left C (q ^ W))
  · exact (huq.pow_right W).dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left u (q ^ a))

private lemma eism_impure_rows {u : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0)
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
    have hd := eism_prod_dvd hpt f
    rw [Finset.prod_insert (show p ∉ ({t} : Finset ℕ) from
      fun hm => hne (Finset.mem_singleton.mp hm)), Finset.prod_singleton, hprod] at hd
    have hc : Nat.gcd (f p) (f t) = 1 := eism_coprime_of_mul_dvd hu hd
    exact hr.ne_one (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hrp hrt))
  let g (p : ℕ) := (f p).minFac
  have hg (p : ℕ) (hp : p ∈ u.primeFactors) : (g p).Prime := Nat.minFac_prime (hf p hp)
  have hfdvd {p : ℕ} (hp : p ∈ S) : f p ∣ u := hprod ▸ eism_factor_dvd f hp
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

private lemma eism_three_dvd_special {q a : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    (ha : Odd a) : 3 ∣ σ 1 (q ^ a) := by
  have hord : orderOf (q : ZMod 3) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← ZMod.natCast_mod, hq3]
    exact orderOf_eq_prime (by decide) (by decide)
  have hd : orderOf (q : ZMod 3) ∣ a + 1 := by
    rw [hord]
    obtain ⟨k, hk⟩ := ha
    exact ⟨k + 1, by omega⟩
  exact dvd_sigma_prime_pow_of_orderOf_dvd hq Nat.prime_three (by omega) (by omega) hd

private lemma eism_phi3_dvd_of_three_dvd_row {p e : ℕ} (hp : p.Prime) (he : e % 2 = 0)
    (h3 : 3 ∣ σ 1 (p ^ e)) : phi3 p ∣ σ 1 (p ^ e) := by
  have hlen : 3 ∣ e + 1 := by
    rcases (prime_dvd_sigma_prime_pow hp Nat.prime_three h3).2 with ⟨_, hd⟩ | ⟨h1, hd, ho⟩
    · exact hd
    · have ho2 : orderOf (p : ZMod 3) ∣ 2 := ho
      have heq := ((Nat.dvd_prime Nat.prime_two).mp ho2).resolve_left (by omega)
      rw [heq] at hd
      obtain ⟨k, hk⟩ := hd
      omega
  rw [← sigma_prime_sq hp]
  exact ForcingClosed.sigma_prime_pow_dvd_of_dvd hp (show 2 + 1 ∣ e + 1 from hlen)

private lemma eism_exists_other_prime_of_phi3 {p : ℕ} (hp : p.Prime) :
    ∃ s, s.Prime ∧ s % 3 = 1 ∧ s ∣ phi3 p := by
  have hgt : 3 < phi3 p := by
    have := hp.two_le
    have := pow_pos hp.pos 2
    unfold phi3
    omega
  have hother : ∃ s, s.Prime ∧ s ≠ 3 ∧ s ∣ phi3 p := by
    by_cases h3 : 3 ∣ phi3 p
    · obtain ⟨k, hk⟩ := h3
      obtain ⟨s, hs, hsk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
      refine ⟨s, hs, ?_, ?_⟩
      · rintro rfl
        apply not_nine_dvd_phi3 p
        rw [hk]
        exact (show 3 * 3 ∣ 3 * k from mul_dvd_mul (dvd_refl 3) hsk)
      · rw [hk]
        exact hsk.mul_left 3
    · obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (show phi3 p ≠ 1 by omega)
      exact ⟨s, hs, fun he => h3 (he ▸ hsd), hsd⟩
  obtain ⟨s, hs, hs3, hd⟩ := hother
  exact ⟨s, hs, prime_dvd_phi3_mod_three hs hs3 hd, hd⟩

private lemma eism_even_geom_of_pair_zero (x : ZMod 3) (hx : x * (1 + x) = 0)
    (j : ℕ) : (∑ i ∈ Finset.range (2 * j + 1), x ^ i) = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega,
      Finset.sum_range_succ _ ((2 * j + 1) + 1), Finset.sum_range_succ _ (2 * j + 1), ih]
    have hterms : x ^ (2 * j + 1) + x ^ ((2 * j + 1) + 1) = 0 := by
      calc
        _ = x ^ (2 * j) * (x * (1 + x)) := by
          rw [pow_succ x (2 * j + 1), pow_succ x (2 * j)]
          ring
        _ = 0 := by rw [hx, mul_zero]
    rw [add_assoc, hterms, add_zero]

/-- Let `p` be an odd prime, `e > 0` even, and `q` a prime with `q % 4 = 1` and `q % 3 = 2`.
If `σ(p ^ e) = q ^ w`, then `p % 3 = 1`, `e % 6 = 4` and `w` is odd.
No published source was checked; novelty not verified. -/
theorem mod_three_of_sigma_prime_pow_eq_prime_pow_two_mod_three {p e q w : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (he : Even e) (he0 : e ≠ 0) (hq : q.Prime) (hq4 : q % 4 = 1)
    (hq3 : q % 3 = 2) (hrow : σ 1 (p ^ e) = q ^ w) :
    p % 3 = 1 ∧ e % 6 = 4 ∧ Odd w := by
  have hw : Odd w := by
    rcases odd_weight_or_three_pow_four hp hp2 he he0 hq hrow with hw | ⟨_, _, hq11, _⟩
    · exact hw
    · omega
  have htwo : (↑(2 : ℕ) : ZMod 3) = 2 := by decide
  have hqcast : (q : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod, hq3]
    exact htwo
  have hpow : (q : ZMod 3) ^ w = 2 := by
    obtain ⟨j, hj⟩ := hw
    have hwj : w = 2 * j + 1 := by omega
    rw [hqcast, hwj, pow_add, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow,
      pow_one, one_mul]
  have hsum : (∑ i ∈ Finset.range (e + 1), (p : ZMod 3) ^ i) = 2 := by
    rw [sigma_one_apply_prime_pow hp] at hrow
    simpa only [Nat.cast_sum, Nat.cast_pow, hpow] using
      congrArg (fun z : ℕ => (z : ZMod 3)) hrow
  have hp3 : p % 3 = 1 := by
    by_contra hn
    have hx : (p : ZMod 3) * (1 + (p : ZMod 3)) = 0 := by
      have hc : p % 3 = 0 ∨ p % 3 = 2 := by omega
      rcases hc with h | h
      · have h0 : (p : ZMod 3) = 0 := by
          rw [← ZMod.natCast_mod, h]
          decide
        rw [h0, zero_mul]
      · have h2 : (p : ZMod 3) = 2 := by
          rw [← ZMod.natCast_mod, h]
          exact htwo
        exact h2.symm ▸ (by decide : (2 : ZMod 3) * (1 + 2) = 0)
    obtain ⟨j, hj⟩ := he
    have hj' : e = 2 * j := by omega
    rw [hj'] at hsum
    exact (by decide : (1 : ZMod 3) ≠ 2)
      ((eism_even_geom_of_pair_zero (p : ZMod 3) hx j).symm.trans hsum)
  have hpcast : (p : ZMod 3) = 1 := by
    rw [← ZMod.natCast_mod, hp3]
    decide
  have hlen : ((e + 1 : ℕ) : ZMod 3) = 2 := by
    simpa only [hpcast, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      using hsum
  have hmod := (ZMod.natCast_eq_natCast_iff' (e + 1) 2 3).mp (hlen.trans htwo.symm)
  rw [Nat.mod_eq_of_lt (by decide : 2 < 3)] at hmod
  obtain ⟨j, hj⟩ := he
  exact ⟨hp3, by omega, hw⟩

/-- Let the Euler index be squarefree, `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, and
`q % 3 = 2`. Then some common prime `p` of `b` and `u` has a row `σ(p ^ e)` that is an odd
power of `q`. For it `p % 3 = 1`, `e % 6 = 4`, `e + 1` is prime, `q % (e + 1) = 1` and
`p ^ (e - 2) ∣ (a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem pure_common_prime_of_squarefree_eulerIndex_two_mod_three {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m))
    (hq3 : q % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ p % 3 = 1 ∧ N.factorization p % 6 = 4 ∧
      (N.factorization p + 1).Prime ∧ q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧
      ∃ w, Odd w ∧ σ 1 (p ^ N.factorization p) = q ^ w := by
  obtain ⟨hm, hqa, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨hu0, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hk : m / (u * b) = 1 := by
    rw [hmul, Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hu0 hb0))]
  have hJu : eulerIndex q a m = u := by
    have he := (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).2
    simpa only [hk, one_pow, mul_one] using he
  have hum : u ∣ m := hmul.symm ▸ dvd_mul_right u b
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
    have := eism_factorization_pos hp
    omega
  have hEven {p : ℕ} (hp : p ∈ m.primeFactors) : Even (N.factorization p) :=
    ⟨m.factorization p, by have := heven hp; omega⟩
  have huval {p : ℕ} (hp : p ∈ u.primeFactors) : u.factorization p = 1 := by
    have := hu.natFactorization_le_one p
    have := eism_factorization_pos hp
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
    have hpo := (eism_odd_m h hN).of_dvd_nat (hpu.trans hum)
    have hp2 : p ≠ 2 := by
      have := Nat.odd_iff.mp hpo
      omega
    have he2 := hpos (hsub hp)
    have he0 : N.factorization p ≠ 0 := by omega
    have he := hEven (hsub hp)
    have hpow := hpower hc
    obtain ⟨hp3, he6, hw⟩ :=
      mod_three_of_sigma_prime_pow_eq_prime_pow_two_mod_three hpp hp2 he he0 hq hq4 hq3 hpow
    have hev : N.factorization p = 2 * (1 + b.factorization p) := by
      rw [heven (hsub hp), hmul, Nat.factorization_mul hu0 hb0, Finsupp.add_apply, huval hp]
    have hdiv : p ^ (N.factorization p - 1) ∣ σ 1 (q ^ a) := by
      have hbd : p ^ b.factorization p ∣ b := by
        have : Fact p.Prime := ⟨hpp⟩
        rw [Nat.factorization_def _ hpp]
        exact pow_multiplicity_dvd _ _
      have hpowb : p ^ (2 * b.factorization p) ∣ b ^ 2 := by
        rw [mul_comm 2, pow_mul]
        exact pow_dvd_pow_of_dvd hbd 2
      have he1 : N.factorization p - 1 = 2 * b.factorization p + 1 := by omega
      rw [he1, pow_succ, eism_even_half h hq hN hqm, hT]
      exact (mul_dvd_mul hpowb hpu).mul_left 2
    have hle : N.factorization p - 1 ≤ N.factorization p + 1 := by omega
    have hd := eism_pow_dvd_half_of_pure hq hpp hpo ha hle hdiv hpow
    rw [show N.factorization p - 1 - 1 = N.factorization p - 2 by omega] at hd
    exact ⟨p, hpp, hpb, hpu, hp3, he6,
      prime_succ_of_sigma_prime_pow_eq_prime_pow hpp hp2 he he0 hq hpow,
      receiver_mod_index_of_pure hpp hp2 he2 hq hpow, hd, _, hw, hpow⟩
  have hf (p : ℕ) (hp : p ∈ u.primeFactors) : c p ≠ 1 := by
    intro hc
    by_cases hpb : p ∣ b
    · exact hcommon ⟨p, hp, hpb, hc⟩
    have hmval : m.factorization p = 1 := by
      rw [hmul, Nat.factorization_mul hu0 hb0, Finsupp.add_apply, huval hp,
        Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
    have hrow : row p = phi3 p := by
      change σ 1 (p ^ N.factorization p) = phi3 p
      rw [heven (hsub hp), hmval, mul_one]
      exact sigma_prime_sq (Nat.prime_of_mem_primeFactors hp)
    have hpow := hrow.symm.trans (hpower hc)
    have hw : (row p).factorization q ≠ 0 := by
      intro hz
      rw [hz, pow_zero] at hpow
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      unfold phi3 at hpow
      omega
    apply not_dvd_sq_add_add_one_of_mod_three_eq_two hq hq3 (y := p)
    change q ∣ phi3 p
    rw [hpow]
    exact dvd_pow_self q hw
  have hrows : (∏ p ∈ m.primeFactors, row p) = q ^ a * u := by
    rw [← hJu, ← sigma_sq_eq_mul_eulerIndex h hq hN hqm,
      ← eism_sigma_product (pow_ne_zero 2 hm), eism_primeFactors_pow m two_ne_zero]
    exact Finset.prod_congr rfl fun p hp => by
      change σ 1 (p ^ N.factorization p) = σ 1 (p ^ (m ^ 2).factorization p)
      rw [hfac p (hpmq hp)]
  have hcprod : (∏ p ∈ m.primeFactors, c p) = u :=
    eism_ordCompl_product hq (fun hd => hqm (hd.trans hum)) m.primeFactors row
      (fun p hp => (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne')
      hrows
  obtain ⟨hout, honly⟩ := eism_impure_rows hu hu0 hsub hcprod hf
  have h3σ := eism_three_dvd_special hq hq3 ha
  rw [eism_even_half h hq hN hqm, hT] at h3σ
  have h3bu := (Nat.prime_three.dvd_mul.mp h3σ).resolve_left (by decide : ¬ 3 ∣ 2)
  have h3b_or_u : 3 ∣ b ∨ 3 ∣ u :=
    (Nat.prime_three.dvd_mul.mp h3bu).imp (fun hd => Nat.prime_three.dvd_of_dvd_pow hd) id
  have h3u : ¬ 3 ∣ u := by
    intro hd
    rw [← hcprod] at hd
    obtain ⟨p, hp, h3c⟩ := (eism_dvd_prod_iff Nat.prime_three m.primeFactors c).mp hd
    have hpu : p ∈ u.primeFactors := by
      by_contra hnot
      rw [hout p hp hnot] at h3c
      exact (by decide : ¬ 3 ∣ 1) h3c
    have h3row : 3 ∣ row p := by
      rw [← hsplit p]
      exact h3c.mul_left _
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hmod : N.factorization p % 2 = 0 := by
      have := heven hp
      omega
    have hphi := eism_phi3_dvd_of_three_dvd_row hpp hmod h3row
    obtain ⟨s, hs, hs3, hsd⟩ := eism_exists_other_prime_of_phi3 hpp
    have hsrow : s ∣ row p := hsd.trans hphi
    rw [← hsplit p] at hsrow
    have hsc : s ∣ c p := (hs.dvd_mul.mp hsrow).resolve_left fun hdq => by
      have heq := (Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hdq)
      exact (by decide : (2 : ℕ) ≠ 1) (hq3.symm.trans (heq ▸ hs3))
    have heq := (honly p hpu s hs hsc).trans (honly p hpu 3 Nat.prime_three h3c).symm
    exact (by decide : ¬ (3 : ℕ) % 3 = 1) (heq ▸ hs3)
  have h3b : 3 ∣ b := h3b_or_u.resolve_right h3u
  have h3bm : 3 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3b, hb0⟩
  have h3m : 3 ∈ m.primeFactors := by
    rw [hmpf]
    exact Finset.mem_union.mpr (Or.inr h3bm)
  have h3not : 3 ∉ u.primeFactors := fun hp => h3u (Nat.dvd_of_mem_primeFactors hp)
  have h3pow := hpower (hout 3 h3m h3not)
  have he3 : N.factorization 3 ≠ 0 := by have := hpos h3m; omega
  have h3mod := (mod_three_of_sigma_prime_pow_eq_prime_pow_two_mod_three Nat.prime_three
    (by decide) (hEven h3m) he3 hq hq4 hq3 h3pow).1
  exact ((by decide : ¬ (3 : ℕ) % 3 = 1) h3mod).elim

/-- If the Euler index is squarefree and `q % 3 = 2`, the square of a prime `p` with
`p % 3 = 1` divides `(a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem exists_sq_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2) :
    ∃ p, p.Prime ∧ p % 3 = 1 ∧ p ^ 2 ∣ (a + 1) / 2 := by
  obtain ⟨b, u, hT, hu⟩ := eism_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, hp, -, -, hp3, he6, -, -, hd, -⟩ :=
    pure_common_prime_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hT hu hJ hq3
  exact ⟨p, hp, hp3, (pow_dvd_pow p (by omega : 2 ≤ N.factorization p - 2)).trans hd⟩

/-- If the Euler index is squarefree and `q % 3 = 2`, then `(a + 1) / 2` is not squarefree.
No published source was checked; novelty not verified. -/
theorem not_squarefree_half_succ_of_squarefree_eulerIndex_two_mod_three {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2) :
    ¬ Squarefree ((a + 1) / 2) := by
  intro hs
  obtain ⟨p, hp, -, hd⟩ := exists_sq_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three
    h hq hN hqm hJ hq3
  rw [pow_two] at hd
  exact hp.ne_one (Nat.dvd_one.mp (hs p hd).dvd)

/-- If the Euler index is squarefree and `q % 3 = 2`, then `97 ≤ a`.
No published source was checked; novelty not verified. -/
theorem ninety_seven_le_of_squarefree_eulerIndex_two_mod_three {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2) :
    97 ≤ a := by
  obtain ⟨p, hp, hp3, hd⟩ :=
    exists_sq_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hJ hq3
  have hp7 : 7 ≤ p := by
    have hp4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
    have := hp.two_le
    omega
  have ha := (EqSupport.euler_frame h hq hN hqm).2.2.1
  have hn : 0 < (a + 1) / 2 := by
    have := Nat.odd_iff.mp ha
    omega
  have h49 : 49 ≤ (a + 1) / 2 :=
    (show 49 ≤ p ^ 2 from Nat.pow_le_pow_left hp7 2).trans (Nat.le_of_dvd hn hd)
  omega

private lemma eism_quotient_one {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m)) :
    m / (u * b) = 1 ∧ b ≠ 0 := by
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hne : u * b ≠ 0 := hmul ▸ hm
  refine ⟨?_, (mul_ne_zero_iff.mp hne).2⟩
  rw [hmul, Nat.div_self (Nat.pos_of_ne_zero hne)]

/-- If the Euler index is squarefree, `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, and
`q % 3 = 2`, then `u ≤ b ^ 2`.
No published source was checked; novelty not verified. -/
theorem le_sq_of_squarefree_eulerIndex_two_mod_three {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m))
    (hq3 : q % 3 = 2) :
    u ≤ b ^ 2 := by
  obtain ⟨hk, hb0⟩ := eism_quotient_one h hq hN hqm hT hu hJ
  have hle := half_sigma_le_pow_four_of_rows_coprime h hq hN hqm hT hu
    (fun _ _ _ => not_dvd_sq_add_add_one_of_mod_three_eq_two hq hq3)
  rw [hk, mul_one, hT] at hle
  have hle' : u * b ^ 2 ≤ b ^ 2 * b ^ 2 := calc
    _ = b ^ 2 * u := mul_comm _ _
    _ ≤ b ^ 4 := hle
    _ = _ := by ring
  exact le_of_not_gt fun hgt =>
    (not_lt_of_ge hle') (Nat.mul_lt_mul_of_pos_right hgt (pow_pos (Nat.pos_of_ne_zero hb0) 2))

/-- Under the same hypotheses, `q ^ a < 2 * b ^ 4`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_squarefree_eulerIndex_two_mod_three {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m))
    (hq3 : q % 3 = 2) :
    q ^ a < 2 * b ^ 4 := by
  have hk := (eism_quotient_one h hq hN hqm hT hu hJ).1
  simpa only [hk, mul_one] using
    special_pow_lt_of_rows_coprime h hq hN hqm hT hu
      (fun _ _ _ => not_dvd_sq_add_add_one_of_mod_three_eq_two hq hq3)

end OddPerfect

#print axioms OddPerfect.mod_three_of_sigma_prime_pow_eq_prime_pow_two_mod_three
#print axioms OddPerfect.pure_common_prime_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.exists_sq_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.not_squarefree_half_succ_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.ninety_seven_le_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.le_sq_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.special_pow_lt_of_squarefree_eulerIndex_two_mod_three
