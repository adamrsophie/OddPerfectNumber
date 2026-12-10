import OddPerfect.EulerIndexSquarefreeModThree
import OddPerfect.SpecialHalfSquarePureRows

/-!
# Rows that are powers of a special prime 2 modulo 3

Let q be a prime with q ≡ 1 mod 4 and q ≡ 2 mod 3, p an odd prime and e > 0 even. If
σ(p^e) = q^w, then l = e + 1 is a prime with l ≡ 5 mod 6 and q ≡ 1 mod l. So when q - 1 has no
prime factor 5 mod 6 (for example q = 5, 17, 29, 53), no row of an odd perfect number
N = q^a m^2 is a power of q. Then every prime of m has a row with a second prime, and
3^ω(m) is at most the Euler index J = σ(m^2)/q^a (for every N, 3^k ≤ J where k counts the
primes of m whose row is not a power of q). A squarefree Euler index with q ≡ 2 mod 3 needs a
row that is a power of q, so it needs a prime l ≡ 5 mod 6 of q - 1; hence q ≥ 41, and b and u
(where σ(q^a)/2 = b^2 u, u squarefree) have at least two common primes. These are necessary
conditions; a squarefree Euler index is not excluded for q ≥ 41.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma prtm_odd_m {N q a m : ℕ} (h : OddPerfect N) (hN : N = q ^ a * m ^ 2) :
    Odd m :=
  h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)

private lemma prtm_odd_sigma {p e : ℕ} (hp : p.Prime) (hpo : Odd p) (he : Even e) :
    Odd (σ 1 (p ^ e)) := by
  have hpcast : (p : ZMod 2) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 2).mpr
      (by rw [Nat.odd_iff.mp hpo, Nat.mod_eq_of_lt (by decide : 1 < 2)])
  have hcast : (↑(σ 1 (p ^ e)) : ZMod 2) = ↑(e + 1) := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
    simp only [Nat.cast_pow, hpcast, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  rw [Nat.odd_iff]
  obtain ⟨k, hk⟩ := he
  omega

private lemma prtm_prime_not_dvd_prod {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ s, ¬ q ∣ f p) : ¬ q ∣ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Nat.dvd_one] using hq.ne_one
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    intro hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with hd | hd
    · exact hs p (Finset.mem_insert_self p s) hd
    · exact ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)) hd

private lemma prtm_sigma_prod_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {n : ℕ}
    (hn : n ≠ 0) : (∏ p ∈ s, σ 1 (p ^ n.factorization p)) ∣ σ 1 n := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    let k := ordCompl[p] n
    have hnk : p ^ n.factorization p * k = n := by
      change ordProj[p] n * ordCompl[p] n = n
      rw [Nat.ordProj_mul_ordCompl_eq_self]
    have hk : k ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hnk
      exact hn hnk.symm
    have he : ∀ r ∈ s, n.factorization r = k.factorization r := by
      intro r hr
      have hne : r ≠ p := by rintro rfl; exact hp hr
      have hf := congrArg (fun x : ℕ => x.factorization r) hnk
      rw [Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) hk, Finsupp.add_apply,
        hpp.factorization_pow, Finsupp.single_apply, ite_eq_right (Ne.symm hne), zero_add] at hf
      exact hf.symm
    have heq : (∏ r ∈ s, σ 1 (r ^ n.factorization r)) =
        ∏ r ∈ s, σ 1 (r ^ k.factorization r) :=
      Finset.prod_congr rfl fun r hr => by rw [he r hr]
    have hc : Nat.Coprime (p ^ n.factorization p) k :=
      (Nat.coprime_ordCompl hpp hn).pow_left _
    have hσ : σ 1 (p ^ n.factorization p) * σ 1 k = σ 1 n :=
      (isMultiplicative_sigma.map_mul_of_coprime hc).symm.trans
        (congrArg (fun x : ℕ => σ 1 x) hnk)
    have ht : (∏ r ∈ s, σ 1 (r ^ k.factorization r)) ∣ σ 1 k := by
      apply ih <;> first | exact hs' | exact hk
    rw [Finset.prod_insert hp, heq, ← hσ]
    exact mul_dvd_mul (dvd_refl _) ht

private lemma prtm_prod_bounds (s : Finset ℕ) (f g : ℕ → ℕ)
    (hs : ∀ p ∈ s, 3 ≤ f p ∧ f p ∣ g p) :
    (3 ^ s.card ≤ ∏ p ∈ s, f p) ∧ (∏ p ∈ s, f p) ∣ ∏ p ∈ s, g p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨hle, hd⟩ := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
    have hfp := hs p (Finset.mem_insert_self p s)
    have hcard : (insert p s).card = s.card + 1 := Finset.card_insert_of_notMem hp
    rw [hcard, pow_succ, Finset.prod_insert hp,
      Finset.prod_insert hp, mul_comm (3 ^ s.card) 3]
    exact ⟨Nat.mul_le_mul hfp.1 hle, mul_dvd_mul hfp.2 hd⟩

private lemma prtm_sq_mul_squarefree (n : ℕ) :
    ∃ b u : ℕ, n = b ^ 2 * u ∧ Squarefree u := by
  obtain ⟨b, u, h₁, h₂⟩ := exists_sq_mul_squarefree n
  exact ⟨b, u, by solve_by_elim only [Eq.symm, h₁, h₂], by assumption⟩

/-- Let `p` be an odd prime, `e > 0` even, and `q` a prime with `q % 4 = 1` and `q % 3 = 2`.
If `σ(p ^ e) = q ^ w`, then `e + 1` is a prime with `(e + 1) % 6 = 5` and `q % (e + 1) = 1`.
No published source was checked; novelty not verified. -/
theorem prime_succ_five_mod_six_of_sigma_prime_pow_eq_prime_pow {p e q w : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (he : Even e) (he0 : e ≠ 0) (hq : q.Prime) (hq4 : q % 4 = 1)
    (hq3 : q % 3 = 2) (hrow : σ 1 (p ^ e) = q ^ w) :
    (e + 1).Prime ∧ (e + 1) % 6 = 5 ∧ q % (e + 1) = 1 := by
  have he6 := (mod_three_of_sigma_prime_pow_eq_prime_pow_two_mod_three
    hp hp2 he he0 hq hq4 hq3 hrow).2.1
  exact ⟨prime_succ_of_sigma_prime_pow_eq_prime_pow hp hp2 he he0 hq hrow, by omega,
    receiver_mod_index_of_pure hp hp2 (by omega) hq hrow⟩

/-- A prime `q` with `q % 4 = 1`, `q % 3 = 2` and `q < 41` is not `1` modulo any prime `l`
with `l % 6 = 5`.
No published source was checked; novelty not verified. -/
theorem mod_prime_five_mod_six_ne_one_of_lt_forty_one {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hq3 : q % 3 = 2) (hlt : q < 41) :
    ∀ l, l.Prime → l % 6 = 5 → q % l ≠ 1 := by
  intro l hl hl6 hmod
  have hq_cases : q = 5 ∨ q = 17 ∨ q = 29 := by
    omega
  have hq_le : q ≤ 29 := by
    rcases hq_cases with h5 | h17 | h29 <;> omega
  have hdvd : l ∣ q - 1 := by
    refine ⟨q / l, ?_⟩
    have hdiv := Nat.mod_add_div q l
    rw [hmod] at hdiv
    omega
  have hq_pos : 0 < q - 1 := by
    have := hq.two_le
    omega
  have hl_le := (Nat.le_of_dvd hq_pos hdvd).trans (show q - 1 ≤ 28 by omega)
  have hl_cases : l = 5 ∨ l = 11 ∨ l = 17 ∨ l = 23 := by
    have := hl.two_le
    omega
  rcases hq_cases with rfl | rfl | rfl <;>
    rcases hl_cases with rfl | rfl | rfl | rfl <;> norm_num at hmod

/-- If `q % 3 = 2` and `q` is not `1` modulo any prime `l` with `l % 6 = 5`, no row of a prime
`p ≠ q` of an odd perfect number `N = q ^ a * m ^ 2` is a power of `q`.
No published source was checked; novelty not verified. -/
theorem sigma_ne_special_pow_of_two_mod_three {N q a m p w : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hq3 : q % 3 = 2) (hno : ∀ l, l.Prime → l % 6 = 5 → q % l ≠ 1)
    (hp : p.Prime) (hpm : p ∣ m) :
    σ 1 (p ^ N.factorization p) ≠ q ^ w := by
  intro hrow
  obtain ⟨hm, hqa, ha, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  have hpq : p ≠ q := fun he => hqm (he ▸ hpm)
  have hmo : Odd m := h.odd.of_dvd_nat (hN ▸ (dvd_pow_self m two_ne_zero).mul_left _)
  have hp2 : p ≠ 2 := by
    have := Nat.odd_iff.mp (hmo.of_dvd_nat hpm)
    omega
  have he : N.factorization p = 2 * m.factorization p := by
    have hf := hfac p hpq
    rw [Nat.factorization_pow] at hf
    exact hf
  have heven : Even (N.factorization p) := ⟨m.factorization p, by omega⟩
  have he0 : N.factorization p ≠ 0 := by
    have := hp.factorization_pos_of_dvd hm hpm
    omega
  obtain ⟨hl, hl6, hql⟩ :=
    prime_succ_five_mod_six_of_sigma_prime_pow_eq_prime_pow hp hp2 heven he0 hq hq4 hq3 hrow
  exact hno _ hl hl6 hql

/-- The primes of `m` whose row is not a power of `q` number at most `log_3 J`.
No published source was checked; novelty not verified. -/
theorem three_pow_card_impure_primeFactors_le_eulerIndex {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    3 ^ (m.primeFactors.filter (fun p => σ 1 (p ^ N.factorization p) ≠
        q ^ padicValNat q (σ 1 (p ^ N.factorization p)))).card ≤
      eulerIndex q a m := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  let row (p : ℕ) := σ 1 (p ^ N.factorization p)
  let F := m.primeFactors.filter (fun p => row p ≠ q ^ padicValNat q (row p))
  let c (p : ℕ) := ordCompl[q] (row p)
  have hpdata : ∀ p ∈ F, p.Prime ∧ p ∣ m ∧ p ≠ q := by
    intro p hp
    have hmp := (Finset.mem_filter.mp hp).1
    have hpm := Nat.dvd_of_mem_primeFactors hmp
    exact ⟨Nat.prime_of_mem_primeFactors hmp, hpm, fun he => hqm (he ▸ hpm)⟩
  have hrow0 : ∀ p ∈ F, row p ≠ 0 :=
    fun p hp => (sigma_pos 1 _ (pow_ne_zero _ (hpdata p hp).1.ne_zero)).ne'
  have hsplit (p : ℕ) : ordProj[q] (row p) * c p = row p := by
    change ordProj[q] (row p) * ordCompl[q] (row p) = row p
    rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hc (p : ℕ) (hp : p ∈ F) : 3 ≤ c p ∧ c p ∣ row p := by
    obtain ⟨hpp, hpm, hpq⟩ := hpdata p hp
    have hrowodd : Odd (row p) := by
      apply prtm_odd_sigma hpp ((prtm_odd_m h hN).of_dvd_nat hpm)
      rw [hfac p hpq, Nat.factorization_pow]
      change Even (2 * m.factorization p)
      exact ⟨m.factorization p, by omega⟩
    have hd : c p ∣ row p := by
      rw [← hsplit p]
      exact dvd_mul_left _ _
    have hcodd := hrowodd.of_dvd_nat hd
    have hc1 : c p ≠ 1 := by
      intro he
      have hsp := hsplit p
      rw [he, mul_one] at hsp
      have : Fact q.Prime := ⟨hq⟩
      have hv : (row p).factorization q = padicValNat q (row p) := by
        rw [Nat.factorization_def _ hq, Nat.padicValNat_def]
      exact (Finset.mem_filter.mp hp).2
        (by simpa only [← hv] using hsp.symm)
    exact ⟨by have := Nat.odd_iff.mp hcodd; omega, hd⟩
  have hrows : (∏ p ∈ F, row p) ∣ σ 1 (m ^ 2) := by
    have heq : (∏ p ∈ F, row p) = ∏ p ∈ F, σ 1 (p ^ (m ^ 2).factorization p) :=
      Finset.prod_congr rfl fun p hp => by dsimp [row]; rw [hfac p (hpdata p hp).2.2]
    rw [heq]
    exact prtm_sigma_prod_dvd (fun p hp => (hpdata p hp).1) (pow_ne_zero 2 hm)
  obtain ⟨hle, hd⟩ := prtm_prod_bounds F c row hc
  have hcop : Nat.Coprime (∏ p ∈ F, c p) (q ^ a) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    apply prtm_prime_not_dvd_prod hq
    intro p hp
    exact hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq (hrow0 p hp))
  have hJ := hd.trans hrows
  rw [sigma_sq_eq_mul_eulerIndex h hq hN hqm] at hJ
  have hJpos : 0 < eulerIndex q a m :=
    lt_of_lt_of_le (by decide) (three_le_eulerIndex h hq hN hqm)
  exact hle.trans (Nat.le_of_dvd hJpos (hcop.dvd_of_dvd_mul_left hJ))

/-- If `q % 3 = 2` and no prime `l` with `l % 6 = 5` has `q % l = 1`, then
`3 ^ ω(m) ≤ J`: every prime of `m` has a row with a prime factor other than `q`.
No published source was checked; novelty not verified. -/
theorem three_pow_card_primeFactors_le_eulerIndex_of_two_mod_three {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hq3 : q % 3 = 2) (hno : ∀ l, l.Prime → l % 6 = 5 → q % l ≠ 1) :
    3 ^ m.primeFactors.card ≤ eulerIndex q a m := by
  have hfilter : m.primeFactors.filter (fun p => σ 1 (p ^ N.factorization p) ≠
      q ^ padicValNat q (σ 1 (p ^ N.factorization p))) = m.primeFactors := by
    ext p
    constructor
    · exact fun hp => (Finset.mem_filter.mp hp).1
    · intro hp
      exact Finset.mem_filter.mpr ⟨hp, sigma_ne_special_pow_of_two_mod_three h hq hN hqm hq3 hno
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  rw [← hfilter]
  exact three_pow_card_impure_primeFactors_le_eulerIndex h hq hN hqm

/-- If the Euler index is squarefree and `q % 3 = 2`, some prime `l` with `l % 6 = 5` has
`q % l = 1`.
No published source was checked; novelty not verified. -/
theorem exists_prime_five_mod_six_of_squarefree_eulerIndex_two_mod_three {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2) :
    ∃ l, l.Prime ∧ l % 6 = 5 ∧ q % l = 1 := by
  obtain ⟨b, u, hT, hu⟩ := prtm_sq_mul_squarefree (σ 1 (q ^ a) / 2)
  obtain ⟨p, -, -, -, -, he6, hl, hql, -, -⟩ :=
    pure_common_prime_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hT hu hJ hq3
  exact ⟨N.factorization p + 1, hl, by omega, hql⟩

/-- If the Euler index is squarefree and `q % 3 = 2`, then `41 ≤ q`.
No published source was checked; novelty not verified. -/
theorem forty_one_le_special_of_squarefree_eulerIndex_two_mod_three {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hJ : Squarefree (eulerIndex q a m)) (hq3 : q % 3 = 2) :
    41 ≤ q := by
  by_contra hn
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (mod_four_special h hq (hqa ▸ ha)).1
  obtain ⟨l, hl, hl6, hql⟩ :=
    exists_prime_five_mod_six_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hJ hq3
  exact mod_prime_five_mod_six_ne_one_of_lt_forty_one hq hq4 hq3 (by omega) l hl hl6 hql

/-- If `q % 3 = 2` and `q < 41` (so `q` is 5, 17 or 29), the Euler index is not squarefree.
No published source was checked; novelty not verified. -/
theorem not_squarefree_eulerIndex_of_two_mod_three_of_lt_forty_one {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hq3 : q % 3 = 2) (hlt : q < 41) :
    ¬ Squarefree (eulerIndex q a m) := by
  intro hJ
  exact (not_le_of_gt hlt)
    (forty_one_le_special_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hJ hq3)

/-- If the Euler index is squarefree, `σ(q ^ a) / 2 = b ^ 2 * u` with `u` squarefree, and
`q % 3 = 2`, then `b` and `u` have at least two common primes.
No published source was checked; novelty not verified. -/
theorem two_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hJ : Squarefree (eulerIndex q a m))
    (hq3 : q % 3 = 2) :
    2 ≤ (Nat.gcd b u).primeFactors.card := by
  obtain ⟨p, hp, hpb, hpu, -, he6, -, -, hd, -⟩ :=
    pure_common_prime_of_squarefree_eulerIndex_two_mod_three h hq hN hqm hT hu hJ hq3
  obtain ⟨r, hr, hrb, hru, hrnd⟩ :=
    exists_prime_dvd_gcd_not_dvd_half_succ_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  have hpd : p ∣ (a + 1) / 2 :=
    (dvd_pow_self p (by omega : N.factorization p - 2 ≠ 0)).trans hd
  have hne : p ≠ r := fun he => hrnd (he ▸ hpd)
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hmul := eq_mul_of_squarefree_eulerIndex h hq hN hqm hT hu hJ
  obtain ⟨-, hb0⟩ : u ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hmul ▸ hm)
  have hg0 : Nat.gcd b u ≠ 0 := by
    intro hz
    have hgb := Nat.gcd_dvd_left b u
    rw [hz] at hgb
    exact hb0 (Nat.eq_zero_of_zero_dvd hgb)
  have hsub : insert p ({r} : Finset ℕ) ⊆ (Nat.gcd b u).primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_gcd hpb hpu, hg0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr, Nat.dvd_gcd hrb hru, hg0⟩
  have hnotMem : p ∉ ({r} : Finset ℕ) := fun hm' => hne (Finset.mem_singleton.mp hm')
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_singleton] at hcard
  exact hcard

end OddPerfect

#print axioms OddPerfect.prime_succ_five_mod_six_of_sigma_prime_pow_eq_prime_pow
#print axioms OddPerfect.mod_prime_five_mod_six_ne_one_of_lt_forty_one
#print axioms OddPerfect.sigma_ne_special_pow_of_two_mod_three
#print axioms OddPerfect.three_pow_card_impure_primeFactors_le_eulerIndex
#print axioms OddPerfect.three_pow_card_primeFactors_le_eulerIndex_of_two_mod_three
#print axioms OddPerfect.exists_prime_five_mod_six_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.forty_one_le_special_of_squarefree_eulerIndex_two_mod_three
#print axioms OddPerfect.not_squarefree_eulerIndex_of_two_mod_three_of_lt_forty_one
#print axioms OddPerfect.two_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three
