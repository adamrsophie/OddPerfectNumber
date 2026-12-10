import OddPerfect.PureRowsTwoModThree
import OddPerfect.EulerIndexCofactors

/-!
# Euler index squarefree away from 3, q = 2 mod 3

Let N = q^a m^2 be odd perfect, J = σ(m^2)/q^a its Euler index, σ(q^a)/2 = b^2 u with u
squarefree, n = (a + 1)/2. `EulerIndexSquarefreeModThree` and `PureRowsTwoModThree` treat a
squarefree J for q = 2 mod 3. Here only the part of J prime to 3 is assumed squarefree:
J = 3^j J' with J' squarefree and prime to 3, any j. Then m = u b 3^k, and for q = 2 mod 3
the same conclusions hold: a common prime p = 1 mod 3 of b and u whose row is a power of q,
p^2 ∣ n, n not squarefree, a ≥ 97, q ≥ 41.

Reason: the cofactors c_x = (row of x)/(its power of q) over the primes x of m have product
J. A cofactor divisible by 3 belongs to a prime x = 1 mod 3 with a row length divisible by 3,
so it is divisible by x^2 + x + 1 = 3 (primes 1 mod 3), and those primes are not q. Hence
every cofactor other than 1 contains a prime of u other than 3, and different cofactors
contain different such primes. The row of 3 and the rows of the primes of u outside b are not
powers of q. Counting gives a common prime with a pure row.

A necessary condition only. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma eisat_even_half {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    σ 1 (q ^ a) = 2 * (σ 1 (q ^ a) / 2) := by
  have hn : ¬ Odd (σ 1 (q ^ a)) := by
    intro hs
    have ho := Nat.odd_mul.mpr ⟨hs, odd_eulerIndex h hq hN hqm⟩
    rw [sigma_special_mul_eulerIndex h hq hN hqm, Nat.odd_iff] at ho
    omega
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  omega

private lemma eisat_sq_mul_squarefree (n : ℕ) :
    ∃ b u : ℕ, n = b ^ 2 * u ∧ Squarefree u := by
  obtain ⟨b, u, h₁, h₂⟩ := exists_sq_mul_squarefree n
  exact ⟨b, u, by solve_by_elim only [Eq.symm, h₁, h₂], by assumption⟩

private lemma eisat_prod_dvd {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma eisat_sigma_mul_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  have he := sigma_prime_pow_mul_pred hp e
  rw [mul_comm (σ 1 (p ^ e)) (p - 1)] at he
  have := pow_pos hp.pos (e + 1)
  omega

private lemma eisat_factorization_pos {p n : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.pos_of_ne_zero hp

private lemma eisat_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma eisat_phi3_dvd_of_three_dvd_row {p e : ℕ} (hp : p.Prime) (he : e % 2 = 0)
    (h3 : 3 ∣ σ 1 (p ^ e)) : phi3 p ∣ σ 1 (p ^ e) := by
  have hlen : 3 ∣ e + 1 := by
    rcases (prime_dvd_sigma_prime_pow hp Nat.prime_three h3).2 with ⟨_, hd⟩ | ⟨_, hd, ho⟩
    · exact hd
    · have ho2 : orderOf (p : ZMod 3) ∣ 2 := ho
      have heq := ((Nat.dvd_prime Nat.prime_two).mp ho2).resolve_left (by omega)
      rw [heq] at hd
      obtain ⟨k, hk⟩ := hd
      omega
  rw [← sigma_prime_sq hp]
  exact ForcingClosed.sigma_prime_pow_dvd_of_dvd hp (show 2 + 1 ∣ e + 1 from hlen)

private lemma eisat_exists_other_prime_of_phi3 {p : ℕ} (hp : p.Prime) :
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

private lemma eisat_sigma_succ_mul {p : ℕ} (hp : p.Prime) (j : ℕ) :
    σ 1 (p ^ (j + 1)) = 1 + p * σ 1 (p ^ j) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
    Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

private lemma eisat_pow_pred_eq {p e q w : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hrow : σ 1 (p ^ e) = q ^ w) : q ^ w - 1 = p * σ 1 (p ^ (e - 1)) := by
  cases e with
  | zero => exact (he rfl).elim
  | succ j =>
    have hs := eisat_sigma_succ_mul hp j
    rw [← hrow]
    change σ 1 (p ^ (j + 1)) - 1 = p * σ 1 (p ^ j)
    omega

private lemma eisat_split (q x : ℕ) :
    q ^ x.factorization q * ordCompl[q] x = x := by
  rw [Nat.ordProj_mul_ordCompl_eq_self]

private lemma eisat_not_dvd_three_pow {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    ¬ p ∣ 3 ^ k := by
  intro hd
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hd))

private lemma eisat_prime_ne_three_of_not_pow {x : ℕ} (hx : x ≠ 0)
    (hpow : ¬ ∃ k, x = 3 ^ k) :
    ∃ p, p.Prime ∧ p ≠ 3 ∧ p ∣ x := by
  have hc : ordCompl[3] x ≠ 1 :=
    fun he => hpow ((ordCompl_eq_one_iff_exists_eq_pow Nat.prime_three hx).mp he)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hc
  refine ⟨p, hp, ?_, ?_⟩
  · intro he
    exact (Nat.prime_three.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl Nat.prime_three hx))
      (he ▸ hpd)
  · rw [← eisat_split 3 x]
    exact hpd.mul_left _

private lemma eisat_no_square_dvd {p J : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hJ : Squarefree (ordCompl[3] J)) : ¬ p ^ 2 ∣ J := by
  intro hd
  have hcop : Nat.Coprime (p ^ 2) (3 ^ J.factorization 3) :=
    (hp.coprime_iff_not_dvd.mpr (eisat_not_dvd_three_pow hp hp3)).pow_left _
  rw [← eisat_split 3 J] at hd
  have hpd := hcop.dvd_of_dvd_mul_left hd
  rw [pow_two] at hpd
  exact hp.ne_one (Nat.dvd_one.mp (hJ p hpd).dvd)

private lemma eisat_shape {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) (hJ : Squarefree (ordCompl[3] (eulerIndex q a m))) :
    ∃ k, m = u * b * 3 ^ k ∧ eulerIndex q a m = u * (3 ^ k) ^ 2 := by
  obtain ⟨hd, he⟩ := mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu
  let v := m / (u * b)
  have hm := (EqSupport.euler_frame h hq hN hqm).1
  have hv : u * b * v = m := Nat.mul_div_cancel' hd
  have hv0 : v ≠ 0 := fun hz => hm (by rw [← hv, hz, mul_zero])
  have hindex : eulerIndex q a m = u * v ^ 2 := he
  have hvpow : ∃ k, v = 3 ^ k := by
    by_contra hn
    obtain ⟨p, hp, hp3, hpv⟩ := eisat_prime_ne_three_of_not_pow hv0 hn
    apply eisat_no_square_dvd hp hp3 hJ
    rw [hindex]
    exact (pow_dvd_pow_of_dvd hpv 2).mul_left u
  obtain ⟨k, hk⟩ := hvpow
  rw [hk] at hv hindex
  exact ⟨k, hv.symm, hindex⟩

private lemma eisat_prime_of_impure {p e q : ℕ} (hp : p.Prime) (he : e % 2 = 0)
    (hq : q.Prime) (hq3 : q % 3 = 2) (hc : ordCompl[q] (σ 1 (p ^ e)) ≠ 1) :
    ∃ r, r.Prime ∧ r ≠ 3 ∧ r ∣ ordCompl[q] (σ 1 (p ^ e)) := by
  let row := σ 1 (p ^ e)
  let c := ordCompl[q] row
  have hs : q ^ row.factorization q * c = row := eisat_split q row
  have hrow0 : row ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'
  have hc0 : c ≠ 0 := fun hz => hrow0 (by rw [← hs, hz, mul_zero])
  by_cases hpow : ∃ j, c = 3 ^ j
  · obtain ⟨j, hj⟩ := hpow
    have hj0 : j ≠ 0 := by
      intro hz
      apply hc
      change c = 1
      rw [hj, hz, pow_zero]
    have hd : 3 ∣ c := by
      rw [hj]
      exact dvd_pow_self 3 hj0
    have hrow : 3 ∣ row := by
      rw [← hs]
      exact hd.mul_left _
    obtain ⟨r, hr, hr3, hrd⟩ := eisat_exists_other_prime_of_phi3 hp
    have hrq : r ≠ q := by
      intro heq
      have hmod : q % 3 = 1 := heq ▸ hr3
      omega
    have hrrow : r ∣ row := hrd.trans (eisat_phi3_dvd_of_three_dvd_row hp he hrow)
    rw [← hs] at hrrow
    exact ⟨r, hr, by omega, (hr.dvd_mul.mp hrrow).resolve_left fun hdiv =>
      hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdiv))⟩
  · exact eisat_prime_ne_three_of_not_pow hc0 hpow

private lemma eisat_unique_owner {S : Finset ℕ} {c : ℕ → ℕ} {J p x z : ℕ}
    (hprod : (∏ t ∈ S, c t) = J) (hJ : Squarefree (ordCompl[3] J))
    (hp : p.Prime) (hp3 : p ≠ 3) (hx : x ∈ S) (hz : z ∈ S)
    (hpx : p ∣ c x) (hpz : p ∣ c z) : x = z := by
  by_contra hne
  have hsub : insert x ({z} : Finset ℕ) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hx
    · exact hz
  have hd := eisat_prod_dvd hsub c
  have hnot : x ∉ ({z} : Finset ℕ) := fun ht => hne (Finset.mem_singleton.mp ht)
  rw [Finset.prod_insert hnot, Finset.prod_singleton, hprod] at hd
  apply eisat_no_square_dvd hp hp3 hJ
  rw [pow_two]
  exact (mul_dvd_mul hpx hpz).trans hd

private lemma eisat_count {S U : Finset ℕ} {c : ℕ → ℕ}
    (h3S : 3 ∈ S) (hUS : U ⊆ S) (h3 : c 3 ≠ 1)
    (hfind : ∀ x ∈ S, c x ≠ 1 → ∃ y ∈ U.erase 3, y ∣ c x)
    (huniq : ∀ {x z y}, x ∈ S → z ∈ S → y ∈ U.erase 3 →
      y ∣ c x → y ∣ c z → x = z) :
    ∃ x ∈ U.erase 3, c x = 1 := by
  classical
  by_contra hnone
  /- If all primes in this set have impure rows, their cofactors need one extra witness. -/
  let D := insert 3 (U.erase 3)
  have hDS : D ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h3S
    · exact hUS (Finset.mem_erase.mp hx').2
  have hw (x : ℕ) (hx : x ∈ D) : ∃ y ∈ U.erase 3, y ∣ c x := by
    apply hfind x (hDS hx)
    intro he
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h3 he
    · exact hnone ⟨x, hx', he⟩
  let f (x : ℕ) := if hx : x ∈ D then Classical.choose (hw x hx) else 3
  have hf (x : ℕ) (hx : x ∈ D) : f x ∈ U.erase 3 ∧ f x ∣ c x := by
    simpa [f, hx] using (Classical.choose_spec (hw x hx))
  have hinj : Set.InjOn f (↑D : Set ℕ) := by
    intro x hx z hz he
    exact huniq (hDS hx) (hDS hz) (hf x hx).1 (hf x hx).2 (he.symm ▸ (hf z hz).2)
  have himage : D.image f ⊆ U.erase 3 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hf x hx).1
  have hle := Finset.card_le_card himage
  have hcard : (D.image f).card = D.card := Finset.card_image_iff.mpr hinj
  have h3not : 3 ∉ U.erase 3 := by simp
  have hD : D.card = (U.erase 3).card + 1 := Finset.card_insert_of_notMem h3not
  omega

private lemma eisat_pow_dvd_half {p e q w a k : ℕ} (hp : p.Prime) (hpo : Odd p)
    (he : e ≠ 0) (hq : q.Prime) (ha : Odd a)
    (hrow : σ 1 (p ^ e) = q ^ w) (hk : p ^ k ∣ σ 1 (q ^ a)) :
    p ^ (k - 1) ∣ (a + 1) / 2 := by
  have hpred := eisat_pow_pred_eq hp he hrow
  have hpos : 0 < q ^ w - 1 := by
    rw [hpred]
    exact Nat.mul_pos hp.pos (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))
  have hx : 1 < q ^ w := by omega
  have hdp : p ∣ q ^ w - 1 := by
    rw [hpred]
    exact dvd_mul_right _ _
  have hnot : ¬ p ∣ q ^ w := by
    intro hd
    have hd' := Nat.dvd_sub hd hdp
    rw [Nat.sub_sub_self hx.le] at hd'
    exact hp.ne_one (Nat.dvd_one.mp hd')
  have hd : p ^ k ∣ q ^ (a + 1) - 1 := by
    have hqpred := eisat_sigma_mul_add_one hq a
    rw [show q ^ (a + 1) - 1 = (q - 1) * σ 1 (q ^ a) by omega]
    exact hk.mul_left _
  have hdk : p ^ k ∣ (q ^ w) ^ (a + 1) - 1 := by
    rw [← pow_mul, mul_comm w (a + 1), pow_mul]
    exact hd.trans (Nat.sub_one_dvd_pow_sub_one _ _)
  have ha1 : a + 1 ≠ 0 := Nat.succ_ne_zero a
  have hne : (q ^ w) ^ (a + 1) - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (Nat.one_lt_pow ha1 hx)).ne'
  have : Fact p.Prime := ⟨hp⟩
  /- Lifting the exponent at the base q ^ w loses exactly one factor of p. -/
  have hv := padicValNat_pow_pred_eq_one_of_sigma_eq hp he hrow
  rw [Nat.padicValNat_def] at hv
  have hlte := Nat.multiplicity_pow_sub_pow (p := p) (x := q ^ w) (y := 1)
    hpo hx hdp hnot (n := a + 1) ha1
  rw [one_pow, hv] at hlte
  have hle : k ≤ multiplicity p ((q ^ w) ^ (a + 1) - 1) :=
    (multiplicity_dvd_iff_le hne).mp hdk
  rw [hlte] at hle
  have hkp : k - 1 ≤ multiplicity p (a + 1) := by omega
  have hpa : p ^ (k - 1) ∣ a + 1 := (multiplicity_dvd_iff_le ha1).mpr hkp
  have hhalf : a + 1 = 2 * ((a + 1) / 2) := by
    have := Nat.odd_iff.mp ha
    omega
  have hp2 : ¬ p ∣ 2 := by
    intro hd'
    have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd'
    have := Nat.odd_iff.mp hpo
    omega
  have hcop : Nat.Coprime (p ^ (k - 1)) 2 := (hp.coprime_iff_not_dvd.mpr hp2).pow_left _
  rw [hhalf] at hpa
  exact hcop.dvd_of_dvd_mul_left hpa

/-- If the part of the Euler index prime to `3` is squarefree and
`σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, then `m = u * b * 3 ^ k` for some `k`.
No published source was checked; novelty not verified. -/
theorem exists_eq_mul_three_pow_of_squarefree_ordCompl_three_eulerIndex {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (ordCompl[3] (eulerIndex q a m))) :
    ∃ k, m = u * b * 3 ^ k := by
  obtain ⟨k, hm, -⟩ := eisat_shape h hq hN hqm hT hu hJ
  exact ⟨k, hm⟩

/-- `q = 2 mod 3` and the part of the Euler index prime to `3` squarefree: some common prime
`p = 1 mod 3` of `b` and `u` has a row that is a power of `q`, with the same data as in the
squarefree case.
No published source was checked; novelty not verified. -/
theorem pure_common_prime_of_squarefree_ordCompl_three_eulerIndex {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : Squarefree (ordCompl[3] (eulerIndex q a m))) (hq3 : q % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p ∣ u ∧ p % 3 = 1 ∧ N.factorization p % 6 = 4 ∧
      (N.factorization p + 1).Prime ∧ q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧
      ∃ w, Odd w ∧ σ 1 (p ^ N.factorization p) = q ^ w := by
  obtain ⟨hm, hqa, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  obtain ⟨k, hmul, hJu⟩ := eisat_shape h hq hN hqm hT hu hJ
  have hub0 : u * b ≠ 0 := fun hz => hm (by rw [hmul, hz, zero_mul])
  obtain ⟨hu0, hb0⟩ := mul_ne_zero_iff.mp hub0
  have hk0 : (3 : ℕ) ^ k ≠ 0 := pow_ne_zero _ Nat.prime_three.ne_zero
  have hum : u ∣ m := by
    rw [hmul]
    exact (dvd_mul_right u b).trans (dvd_mul_right _ _)
  have hbm : b ∣ m := by
    rw [hmul]
    exact (dvd_mul_left b u).trans (dvd_mul_right _ _)
  have hsub : u.primeFactors ⊆ m.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hum, hm⟩
  have hpo {p : ℕ} (hp : p ∈ m.primeFactors) : Odd p :=
    (eisat_odd_m h hN).of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hp2 {p : ℕ} (hp : p ∈ m.primeFactors) : p ≠ 2 := by
    have := Nat.odd_iff.mp (hpo hp)
    omega
  have heven {p : ℕ} (hp : p ∈ m.primeFactors) :
      N.factorization p = 2 * m.factorization p := by
    have hpq : p ≠ q := fun he => hqm (he ▸ Nat.dvd_of_mem_primeFactors hp)
    have he := hfac p hpq
    rw [Nat.factorization_pow] at he
    exact he
  have hEven {p : ℕ} (hp : p ∈ m.primeFactors) : Even (N.factorization p) :=
    ⟨m.factorization p, by have := heven hp; omega⟩
  have he0 {p : ℕ} (hp : p ∈ m.primeFactors) : N.factorization p ≠ 0 := by
    have := heven hp
    have := eisat_factorization_pos hp
    omega
  have huval {p : ℕ} (hp : p ∈ u.primeFactors) : u.factorization p = 1 := by
    have := hu.natFactorization_le_one p
    have := eisat_factorization_pos hp
    omega
  have hev {p : ℕ} (hp : p ∈ u.primeFactors) (hp3 : p ≠ 3) :
      N.factorization p = 2 * (1 + b.factorization p) := by
    have hv3 : ((3 : ℕ) ^ k).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd
        (eisat_not_dvd_three_pow (Nat.prime_of_mem_primeFactors hp) hp3)
    rw [heven (hsub hp), hmul, Nat.factorization_mul hub0 hk0, Finsupp.add_apply, hv3,
      add_zero, Nat.factorization_mul hu0 hb0, Finsupp.add_apply, huval hp]
  have h3m : 3 ∈ m.primeFactors := by
    have hsucc := succ_dvd_sigma_special (N := N) hq (hqa ▸ ha)
    rw [hqa] at hsucc
    have h3σ : 3 ∣ σ 1 (q ^ a) :=
      (Nat.dvd_of_mod_eq_zero (show (q + 1) % 3 = 0 by omega)).trans hsucc
    rw [eisat_even_half h hq hN hqm, hT] at h3σ
    have h3bu := (Nat.prime_three.dvd_mul.mp h3σ).resolve_left (by decide : ¬ 3 ∣ 2)
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ?_, hm⟩
    rcases Nat.prime_three.dvd_mul.mp h3bu with h3b | h3u
    · exact (Nat.prime_three.dvd_of_dvd_pow h3b).trans hbm
    · exact h3u.trans hum
  let row (p : ℕ) := σ 1 (p ^ N.factorization p)
  let c (p : ℕ) := ordCompl[q] (row p)
  have hpower {p : ℕ} (hc : c p = 1) : row p = q ^ (row p).factorization q := by
    have hs : q ^ (row p).factorization q * c p = row p := eisat_split q (row p)
    rw [hc, mul_one] at hs
    exact hs.symm
  have hpure {p : ℕ} (hp : p ∈ m.primeFactors) (hc : c p = 1) :
      p % 3 = 1 ∧ N.factorization p % 6 = 4 ∧ Odd ((row p).factorization q) :=
    mod_three_of_sigma_prime_pow_eq_prime_pow_two_mod_three
      (Nat.prime_of_mem_primeFactors hp) (hp2 hp) (hEven hp) (he0 hp) hq hq4 hq3 (hpower hc)
  have h3 : c 3 ≠ 1 := fun hc => (by decide : ¬ (3 : ℕ) % 3 = 1) (hpure h3m hc).1
  have hfind (p : ℕ) (hp : p ∈ m.primeFactors) (hc : c p ≠ 1) :
      ∃ r ∈ u.primeFactors.erase 3, r ∣ c p := by
    have he : N.factorization p % 2 = 0 := by
      have := heven hp
      omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨r, hr, hr3, hrc⟩ := eisat_prime_of_impure hpp he hq hq3 hc
    have hcd : c p ∣ eulerIndex q a m :=
      ordCompl_sigma_dvd_eulerIndex h hq hN hqm hpp (Nat.dvd_of_mem_primeFactors hp)
    have hrJ := hrc.trans hcd
    rw [hJu] at hrJ
    have hru := (hr.dvd_mul.mp hrJ).resolve_right fun hd =>
      eisat_not_dvd_three_pow hr hr3 (hr.dvd_of_dvd_pow hd)
    exact ⟨r, Finset.mem_erase.mpr ⟨hr3, Nat.mem_primeFactors.mpr ⟨hr, hru, hu0⟩⟩, hrc⟩
  have hprod : (∏ p ∈ m.primeFactors, c p) = eulerIndex q a m :=
    prod_ordCompl_sigma_eq_eulerIndex h hq hN hqm
  obtain ⟨p, hp, hc⟩ := eisat_count h3m hsub h3 hfind (by
    intro x z y hx hz hy hxy hzy
    obtain ⟨hy3, hyu⟩ := Finset.mem_erase.mp hy
    exact eisat_unique_owner hprod hJ (Nat.prime_of_mem_primeFactors hyu) hy3 hx hz hxy hzy)
  obtain ⟨hp3, hpu⟩ := Finset.mem_erase.mp hp
  have hpm := hsub hpu
  have hpp := Nat.prime_of_mem_primeFactors hpu
  have hpd := Nat.dvd_of_mem_primeFactors hpu
  have hv := hev hpu hp3
  obtain ⟨hpmod, he6, hw⟩ := hpure hpm hc
  have hpb : p ∣ b := by
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hv
    omega
  obtain ⟨hl, -, hql⟩ := prime_succ_five_mod_six_of_sigma_prime_pow_eq_prime_pow
    hpp (hp2 hpm) (hEven hpm) (he0 hpm) hq hq4 hq3 (hpower hc)
  have hdiv : p ^ (N.factorization p - 1) ∣ σ 1 (q ^ a) := by
    have hbd : p ^ b.factorization p ∣ b :=
      (hpp.pow_dvd_iff_le_factorization hb0).mpr le_rfl
    have hpowb : p ^ (2 * b.factorization p) ∣ b ^ 2 := by
      rw [mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd hbd 2
    have he1 : N.factorization p - 1 = 2 * b.factorization p + 1 := by omega
    rw [he1, pow_succ, eisat_even_half h hq hN hqm, hT]
    exact (mul_dvd_mul hpowb hpd).mul_left 2
  have hd := eisat_pow_dvd_half hpp (hpo hpm) (he0 hpm) hq ha (hpower hc) hdiv
  rw [show N.factorization p - 1 - 1 = N.factorization p - 2 by omega] at hd
  exact ⟨p, hpp, hpb, hpd, hpmod, he6, hl, hql, hd, _, hw, hpower hc⟩

/-- In the same setting some prime `p = 1 mod 3` has `p ^ 2 ∣ (a + 1) / 2`.
No published source was checked; novelty not verified. -/
theorem exists_sq_dvd_half_succ_of_squarefree_ordCompl_three_eulerIndex {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (ordCompl[3] (eulerIndex q a m))) (hq3 : q % 3 = 2) :
    ∃ p, p.Prime ∧ p % 3 = 1 ∧ p ^ 2 ∣ (a + 1) / 2 := by
  obtain ⟨b, u, hT, hu⟩ := eisat_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, hp, -, -, hp3, he6, -, -, hd, -⟩ :=
    pure_common_prime_of_squarefree_ordCompl_three_eulerIndex h hq hN hqm hT hu hJ hq3
  exact ⟨p, hp, hp3, (pow_dvd_pow p (by omega : 2 ≤ N.factorization p - 2)).trans hd⟩

/-- In the same setting `(a + 1) / 2` is not squarefree.
No published source was checked; novelty not verified. -/
theorem not_squarefree_half_succ_of_squarefree_ordCompl_three_eulerIndex {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (ordCompl[3] (eulerIndex q a m))) (hq3 : q % 3 = 2) :
    ¬ Squarefree ((a + 1) / 2) := by
  intro hs
  obtain ⟨p, hp, -, hd⟩ :=
    exists_sq_dvd_half_succ_of_squarefree_ordCompl_three_eulerIndex h hq hN hqm hJ hq3
  rw [pow_two] at hd
  exact hp.ne_one (Nat.dvd_one.mp (hs p hd).dvd)

/-- In the same setting `a ≥ 97`.
No published source was checked; novelty not verified. -/
theorem ninety_seven_le_of_squarefree_ordCompl_three_eulerIndex {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (ordCompl[3] (eulerIndex q a m))) (hq3 : q % 3 = 2) :
    97 ≤ a := by
  obtain ⟨p, hp, hp3, hd⟩ :=
    exists_sq_dvd_half_succ_of_squarefree_ordCompl_three_eulerIndex h hq hN hqm hJ hq3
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

/-- In the same setting `q ≥ 41`.
No published source was checked; novelty not verified. -/
theorem forty_one_le_special_of_squarefree_ordCompl_three_eulerIndex {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (ordCompl[3] (eulerIndex q a m))) (hq3 : q % 3 = 2) :
    41 ≤ q := by
  by_contra hn
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  obtain ⟨b, u, hT, hu⟩ := eisat_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, -, -, -, -, he6, hl, hql, -, -⟩ :=
    pure_common_prime_of_squarefree_ordCompl_three_eulerIndex h hq hN hqm hT hu hJ hq3
  exact mod_prime_five_mod_six_ne_one_of_lt_forty_one hq hq4 hq3 (by omega)
    (N.factorization p + 1) hl (by omega) hql

end OddPerfect

#print axioms OddPerfect.exists_eq_mul_three_pow_of_squarefree_ordCompl_three_eulerIndex
#print axioms OddPerfect.pure_common_prime_of_squarefree_ordCompl_three_eulerIndex
#print axioms OddPerfect.exists_sq_dvd_half_succ_of_squarefree_ordCompl_three_eulerIndex
#print axioms OddPerfect.not_squarefree_half_succ_of_squarefree_ordCompl_three_eulerIndex
#print axioms OddPerfect.ninety_seven_le_of_squarefree_ordCompl_three_eulerIndex
#print axioms OddPerfect.forty_one_le_special_of_squarefree_ordCompl_three_eulerIndex
