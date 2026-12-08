import OddPerfect.SpecialHalfSquareRows

/-!
# Half the special divisor sum: the bare receivers of the square rows

Setting: N = q^a m^2 odd perfect with special prime q, σ(q^a)/2 = T = b^2 u with u squarefree,
h = m/(u b), s = b h, J = σ(m^2)/q^a = u h^2. Call a prime r a bare receiver if r ≡ 1 mod 3,
r ∣ u and r ∤ s, and let R be their product. The rows p^2 + p + 1 of the primes p of exponent
2 divide σ(m^2) = q^a J, and their prime factors are 3 or 1 mod 3, so their product divides
q^a 3 s R h^2; it exceeds the product of the p^2, and the other prime powers of m^2 divide s^4.
Hence m^2 ≤ 3 q^a R s^5 h^2, and with q^a < 2T, T h = b m: q^a < 12 b^7 h^5 R for every N.
Each bare receiver has exponent 2 in N and its row carries exactly one factor 3, so the number
of bare receivers is at most v_3(J) ≤ v_3(N). With at most one bare receiver r, its row is
prime to r and divides 3 q^a s h^2, which gives q^a < 432 b^15 h^13, and on the branch
m ≤ q^a, q^a < 3538944 b^28. When 3 ∤ N there is no bare receiver
(`prime_dvd_mul_of_not_three_dvd_of_dvd_free`).
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shv_sigma_eq {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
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

private lemma shv_special_lt_sigma {q a : ℕ} (hq : q.Prime) (ha : Odd a) :
    q ^ a < σ 1 (q ^ a) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by have := ha.pos; omega⟩
  rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ _ (j + 1),
    ← sigma_one_apply_prime_pow hq]
  have hj := sigma_pos 1 (q ^ j) (pow_ne_zero _ hq.ne_zero)
  omega

private lemma shv_prod_dvd_of_le_factorization {S : Finset ℕ} {e : ℕ → ℕ} {n : ℕ}
    (hn : n ≠ 0) (he : ∀ p ∈ S, 0 < e p ∧ e p ≤ n.factorization p) :
    (∏ p ∈ S, p ^ e p) ∣ n := by
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact ((he p hp).1.trans_le (he p hp).2).ne'
  calc
    _ ∣ ∏ p ∈ S, p ^ n.factorization p := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      exact pow_dvd_pow p (he p hp).2
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      rw [← Finset.prod_sdiff hsub]
      exact dvd_mul_left _ _
    _ = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn

private lemma shv_prod_large_rows_dvd {N q a m u c : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hu : Squarefree u) (hmul : m = u * c) :
    (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p ≠ 2),
      p ^ N.factorization p) ∣ c ^ 4 := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have huc : u * c ≠ 0 := hmul ▸ hm
  have hu0 : u ≠ 0 := fun hz => huc (by rw [hz, zero_mul])
  have hc0 : c ≠ 0 := fun hz => huc (by rw [hz, mul_zero])
  apply shv_prod_dvd_of_le_factorization (pow_ne_zero _ hc0)
  intro p hp
  obtain ⟨hpO, hne⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hpO
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hpN
  have hpos : 0 < N.factorization p := Nat.pos_of_ne_zero hpN
  refine ⟨hpos, ?_⟩
  have hf := hfac p hpq
  rw [Nat.factorization_pow] at hf
  change N.factorization p = 2 * m.factorization p at hf
  have hfm : m.factorization p = u.factorization p + c.factorization p := by
    rw [hmul, Nat.factorization_mul hu0 hc0, Finsupp.add_apply]
  have hup := hu.natFactorization_le_one p
  rw [Nat.factorization_pow]
  change N.factorization p ≤ 4 * c.factorization p
  omega

private lemma shv_geom_three (y : ℕ) :
    (∑ i ∈ Finset.range 3, y ^ i) = y ^ 2 + y + 1 := by
  rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
    Finset.sum_range_zero]
  ring

private lemma shv_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp, shv_geom_three]

private lemma shv_cofactor {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) : m = u * (b * (m / (u * b))) :=
  (Nat.mul_div_cancel' (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1).symm.trans
    (mul_assoc _ _ _)

private lemma shv_prod_dvd_prod {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma shv_dvd_prod {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    shv_prod_dvd_prod (Finset.singleton_subset_iff.mpr hp) f

private lemma shv_sq_rows_dvd {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p = 2),
      (p ^ 2 + p + 1)) ∣ q ^ a * eulerIndex q a m := by
  let O := N.primeFactors.erase q
  let S2 := O.filter (fun p : ℕ => N.factorization p = 2)
  let x (p : ℕ) := p ^ N.factorization p
  let s (p : ℕ) := σ 1 (x p)
  have hsub : S2 ⊆ O := fun _ hp => (Finset.mem_filter.mp hp).1
  have hpO (p : ℕ) (hp : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hmass : m ^ 2 = ∏ p ∈ O, x p := sq_eq_ordinary_prod h hq hN hqm
  have hrows : σ 1 (m ^ 2) = ∏ p ∈ O, s p := by
    rw [hmass]
    exact sigma_prod_prime_powers O N.factorization hpO
  have hs2 : (∏ p ∈ S2, (p ^ 2 + p + 1)) = ∏ p ∈ S2, s p := by
    apply Finset.prod_congr rfl
    intro p hp
    change p ^ 2 + p + 1 = σ 1 (p ^ N.factorization p)
    rw [(Finset.mem_filter.mp hp).2, shv_sigma_sq (hpO p (hsub hp))]
  change (∏ p ∈ S2, (p ^ 2 + p + 1)) ∣ _
  rw [hs2, ← sigma_sq_eq_mul_eulerIndex h hq hN hqm, hrows]
  exact shv_prod_dvd_prod hsub s

private lemma shv_receivers_subset {N q a m u c : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hu : Squarefree u) (hmul : m = u * c) :
    u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ c) ⊆
      (N.primeFactors.erase q).filter (fun r => N.factorization r = 2) := by
  obtain ⟨hm, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  have huc : u * c ≠ 0 := hmul ▸ hm
  obtain ⟨hu0, hc0⟩ := mul_ne_zero_iff.mp huc
  intro r hr
  obtain ⟨hru, -, hrc⟩ := Finset.mem_filter.mp hr
  have hp := Nat.prime_of_mem_primeFactors hru
  have hrm : r ∣ m := hmul.symm ▸ (Nat.dvd_of_mem_primeFactors hru).trans (dvd_mul_right u c)
  have hrq : r ≠ q := fun he => hqm (he ▸ hrm)
  have hmN : m ∣ N := hN ▸ (dvd_pow_self m two_ne_zero).mul_left _
  have hrN : r ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hrm.trans hmN, h.ne_zero⟩
  have huval : u.factorization r = 1 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hru
    have := hu.natFactorization_le_one r
    omega
  have hmval : m.factorization r = 1 := by
    calc
      m.factorization r = (u * c).factorization r := congrArg (fun n => n.factorization r) hmul
      _ = 1 := by
        rw [Nat.factorization_mul hu0 hc0, Finsupp.add_apply, huval,
          Nat.factorization_eq_zero_of_not_dvd hrc, add_zero]
  have hf := hfac r hrq
  rw [Nat.factorization_pow] at hf
  change N.factorization r = 2 * m.factorization r at hf
  rw [hmval, mul_one] at hf
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrq, hrN⟩, hf⟩

private lemma shv_squarefree_dvd {u n : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0)
    (hd : ∀ p ∈ u.primeFactors, p ∣ n) : u ∣ n := by
  by_cases hn : n = 0
  · subst n
    exact dvd_zero u
  apply (Nat.factorization_le_iff_dvd hu0 hn).mp
  intro p
  by_cases hp : p ∈ u.primeFactors
  · have hpn : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd p hp, hn⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hpn
    exact (hu.natFactorization_le_one p).trans (Nat.pos_of_ne_zero hpn)
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
    rw [hp]
    exact Nat.zero_le _

private lemma shv_coprime_prod {S : Finset ℕ} {n : ℕ} (hc : ∀ r ∈ S, Nat.Coprime n r) :
    Nat.Coprime n (∏ r ∈ S, r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hrs ih =>
    rw [Finset.prod_insert hrs]
    exact (hc r (Finset.mem_insert_self r S)).mul_right
      (ih fun p hp => hc p (Finset.mem_insert_of_mem hp))

private lemma shv_rows_dvd_receivers {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) :
    (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p = 2),
      (p ^ 2 + p + 1)) ∣
      q ^ a * (3 * (b * (m / (u * b))) *
        (∏ r ∈ u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))), r) *
        (m / (u * b)) ^ 2) := by
  let k := m / (u * b)
  let c := b * k
  let S2 := (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p = 2)
  let P := ∏ p ∈ S2, (p ^ 2 + p + 1)
  let F := u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ c)
  let G := u.primeFactors.filter (fun r => r % 3 = 2 ∧ ¬ r ∣ c)
  let R := ∏ r ∈ F, r
  let W := ∏ r ∈ G, r
  change P ∣ q ^ a * (3 * c * R * k ^ 2)
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hmul : m = u * c := shv_cofactor h hq hN hqm hT hu
  have huc : u * c ≠ 0 := hmul ▸ hm
  have hu0 := (mul_ne_zero_iff.mp huc).1
  have hcover : u ∣ 3 * c * R * W := by
    apply shv_squarefree_dvd hu hu0
    intro r hr
    by_cases hrc : r ∣ c
    · exact (hrc.trans (dvd_mul_left c 3)).trans
        ((dvd_mul_right _ R).trans (dvd_mul_right _ W))
    · have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hmod with hz | h1 | h2
      · have hr3 : 3 = r :=
          (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hr)).mp
            (Nat.dvd_of_mod_eq_zero hz)
        rw [← hr3]
        exact (dvd_mul_right 3 c).trans ((dvd_mul_right _ R).trans (dvd_mul_right _ W))
      · have hrF : r ∈ F := Finset.mem_filter.mpr ⟨hr, h1, hrc⟩
        have hrd : r ∣ R := shv_dvd_prod id hrF
        exact hrd.trans ((dvd_mul_left R (3 * c)).trans (dvd_mul_right _ W))
      · have hrG : r ∈ G := Finset.mem_filter.mpr ⟨hr, h2, hrc⟩
        have hrd : r ∣ W := shv_dvd_prod id hrG
        exact hrd.trans (dvd_mul_left W _)
  have hcop : Nat.Coprime P W := by
    apply shv_coprime_prod
    intro r hr
    obtain ⟨hru, hr2, -⟩ := Finset.mem_filter.mp hr
    have hrp := Nat.prime_of_mem_primeFactors hru
    apply Nat.Coprime.symm
    apply hrp.coprime_iff_not_dvd.mpr
    intro hd
    change r ∣ ∏ p ∈ S2, (p ^ 2 + p + 1) at hd
    obtain ⟨p, -, hdp⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).mp hd
    exact not_dvd_sq_add_add_one_of_mod_three_eq_two hrp hr2 hdp
  have hJ : eulerIndex q a m = u * k ^ 2 :=
    (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).2
  have hdvd : P ∣ q ^ a * (u * k ^ 2) := by
    rw [← hJ]
    exact shv_sq_rows_dvd h hq hN hqm
  apply hcop.dvd_of_dvd_mul_left
  calc
    P ∣ q ^ a * ((3 * c * R * W) * k ^ 2) :=
      hdvd.trans (mul_dvd_mul (dvd_refl _) (mul_dvd_mul hcover (dvd_refl _)))
    _ = W * (q ^ a * (3 * c * R * k ^ 2)) := by ring

private lemma shv_three_dvd_row {r : ℕ} (hr : r % 3 = 1) : 3 ∣ r ^ 2 + r + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  calc
    (r ^ 2 + r + 1) % 3 = (((r % 3) ^ 2 % 3 + r % 3) % 3 + 1 % 3) % 3 := by
      rw [Nat.add_mod (r ^ 2 + r) 1 3, Nat.add_mod (r ^ 2) r 3, Nat.pow_mod]
    _ = (((1 : ℕ) ^ 2 % 3 + 1) % 3 + 1 % 3) % 3 := by rw [hr]
    _ = 0 := by decide

private lemma shv_row_coprime {r : ℕ} (hr : r.Prime) : Nat.Coprime (r ^ 2 + r + 1) r := by
  apply Nat.Coprime.symm
  apply hr.coprime_iff_not_dvd.mpr
  intro hd
  have hsum : r ∣ r ^ 2 + r := dvd_add (dvd_pow_self r two_ne_zero) (dvd_refl r)
  have hsub := Nat.dvd_sub hd hsum
  have hdiff : r ^ 2 + r + 1 - (r ^ 2 + r) = 1 := by omega
  rw [hdiff] at hsub
  have hle := Nat.le_of_dvd one_pos hsub
  exact (not_le_of_gt hr.one_lt) hle

/-- For every odd perfect `N = q ^ a * m ^ 2` with special prime `q` and
`σ 1 (q ^ a) / 2 = b ^ 2 * u`, `u` squarefree, `h = m / (u * b)`:
`q ^ a < 12 * b ^ 7 * h ^ 5 * R`, where `R` is the product of the primes `r ≡ 1 mod 3` dividing
`u` and not `b * h`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_receivers {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) :
    q ^ a < 12 * b ^ 7 * (m / (u * b)) ^ 5 *
      ∏ r ∈ u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))), r := by
  obtain ⟨hm, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  let k := m / (u * b)
  let c := b * k
  let F := u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ c)
  let R := ∏ r ∈ F, r
  change q ^ a < 12 * b ^ 7 * k ^ 5 * R
  have hmul : m = u * c := shv_cofactor h hq hN hqm hT hu
  have huc : u * c ≠ 0 := hmul ▸ hm
  have hc0 : c ≠ 0 := (mul_ne_zero_iff.mp huc).2
  have hcpos := Nat.pos_of_ne_zero hc0
  have hbk : b * k ≠ 0 := hc0
  have hkpos := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hbk).2
  have hRpos : 0 < R :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun r hr =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).ne_zero)
  let O := N.primeFactors.erase q
  let S2 := O.filter (fun p : ℕ => N.factorization p = 2)
  let S4 := O.filter (fun p : ℕ => N.factorization p ≠ 2)
  let x (p : ℕ) := p ^ N.factorization p
  let A := ∏ p ∈ S2, x p
  let B := ∏ p ∈ S4, x p
  let P := ∏ p ∈ S2, (p ^ 2 + p + 1)
  have hmass : m ^ 2 = ∏ p ∈ O, x p := sq_eq_ordinary_prod h hq hN hqm
  have hAP : A ≤ P := by
    apply Finset.prod_le_prod
    intro p hp
    change p ^ N.factorization p ≤ p ^ 2 + p + 1
    rw [(Finset.mem_filter.mp hp).2]
    omega
  have hsplit : A * B = m ^ 2 := by
    rw [hmass]
    dsimp only [A, B, S2, S4]
    apply Finset.prod_filter_mul_prod_filter_not
  have hpos : 0 < q ^ a * (3 * c * R * k ^ 2) :=
    Nat.mul_pos (pow_pos hq.pos _) (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by decide) hcpos) hRpos) (pow_pos hkpos _))
  have hP : P ≤ q ^ a * (3 * c * R * k ^ 2) :=
    Nat.le_of_dvd hpos (shv_rows_dvd_receivers h hq hN hqm hT hu)
  have hB : B ≤ c ^ 4 :=
    Nat.le_of_dvd (pow_pos hcpos _) (shv_prod_large_rows_dvd h hq hN hqm hu hmul)
  have hmassBound : m ^ 2 ≤ q ^ a * (3 * c * R * k ^ 2) * c ^ 4 := calc
    _ = A * B := hsplit.symm
    _ ≤ P * c ^ 4 := Nat.mul_le_mul hAP hB
    _ ≤ _ := Nat.mul_le_mul_right _ hP
  have hlt : q ^ a * k < 2 * (b * m) := calc
    _ < σ 1 (q ^ a) * k := Nat.mul_lt_mul_of_pos_right (shv_special_lt_sigma hq ha) hkpos
    _ = (2 * (b ^ 2 * u)) * k := by rw [shv_sigma_eq h hq hN hqm hT]
    _ = _ := by rw [hmul]; dsimp only [c]; ring
  have hbound : (q ^ a * k ^ 2) * q ^ a < (q ^ a * k ^ 2) * (12 * b ^ 7 * k ^ 5 * R) := calc
    _ = (q ^ a * k) ^ 2 := by ring
    _ < (2 * (b * m)) ^ 2 := Nat.pow_lt_pow_left hlt two_ne_zero
    _ = (4 * b ^ 2) * m ^ 2 := by ring
    _ ≤ (4 * b ^ 2) * (q ^ a * (3 * c * R * k ^ 2) * c ^ 4) :=
      Nat.mul_le_mul_left _ hmassBound
    _ = _ := by dsimp only [c]; ring
  exact Nat.lt_of_mul_lt_mul_left hbound

/-- The number of these primes is at most the exponent of `3` in the Euler index.
No published source was checked; novelty not verified. -/
theorem card_receivers_le_eulerIndex {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) :
    (u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b)))).card ≤
      (eulerIndex q a m).factorization 3 := by
  let c := b * (m / (u * b))
  let F := u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ c)
  let S2 := (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p = 2)
  change F.card ≤ (eulerIndex q a m).factorization 3
  have hsub : F ⊆ S2 := shv_receivers_subset h hq hN hqm hu (shv_cofactor h hq hN hqm hT hu)
  have hthree : 3 ^ F.card ∣ ∏ r ∈ F, (r ^ 2 + r + 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    exact shv_three_dvd_row (Finset.mem_filter.mp hr).2.1
  have hd : 3 ^ F.card ∣ q ^ a * eulerIndex q a m :=
    hthree.trans ((shv_prod_dvd_prod hsub (fun p => p ^ 2 + p + 1)).trans
      (shv_sq_rows_dvd h hq hN hqm))
  obtain ⟨-, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hq4 := (mod_four_special h hq (hqa ▸ ha)).1
  have h3q : ¬ 3 ∣ q := by
    intro hdq
    have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hdq
    omega
  have hcop : Nat.Coprime (3 ^ F.card) (q ^ a) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3q).pow _ _
  have hJdvd := hcop.dvd_of_dvd_mul_left hd
  have hJ0 : eulerIndex q a m ≠ 0 := by
    have := three_le_eulerIndex h hq hN hqm
    omega
  have hv := ((Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))
    hJ0).mpr hJdvd) 3
  rw [Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same] at hv
  exact hv

/-- The exponent of `3` in the Euler index is at most its exponent in `N`.
No published source was checked; novelty not verified. -/
theorem eulerIndex_factorization_three_le {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    (eulerIndex q a m).factorization 3 ≤ N.factorization 3 := by
  have hJ0 : eulerIndex q a m ≠ 0 := by
    have := three_le_eulerIndex h hq hN hqm
    omega
  have hm2N : m ^ 2 ∣ N := hN ▸ dvd_mul_left (m ^ 2) (q ^ a)
  exact ((Nat.factorization_le_iff_dvd hJ0 h.ne_zero).mpr
    ((eulerIndex_dvd_sq h hq hN hqm).trans hm2N)) 3

/-- With at most one such prime, `q ^ a < 432 * b ^ 15 * h ^ 13`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_receivers_card_le_one {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hR : (u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b)))).card ≤ 1) :
    q ^ a < 432 * b ^ 15 * (m / (u * b)) ^ 13 := by
  let k := m / (u * b)
  let c := b * k
  let F := u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ c)
  let R := ∏ r ∈ F, r
  change F.card ≤ 1 at hR
  change q ^ a < 432 * b ^ 15 * k ^ 13
  have hbound : q ^ a < 12 * b ^ 7 * k ^ 5 * R :=
    special_pow_lt_of_receivers h hq hN hqm hT hu
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hmul : m = u * c := shv_cofactor h hq hN hqm hT hu
  have huc : u * c ≠ 0 := hmul ▸ hm
  have hbk : b * k ≠ 0 := (mul_ne_zero_iff.mp huc).2
  have hbpos := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hbk).1
  have hkpos := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hbk).2
  by_cases hzero : F.card = 0
  · have hempty := Finset.card_eq_zero.mp hzero
    have hRone : R = 1 := by simp only [R, hempty, Finset.prod_empty]
    rw [hRone] at hbound
    have hscale : 0 < 36 * b ^ 8 * k ^ 8 :=
      Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hbpos _)) (pow_pos hkpos _)
    calc
      _ < 12 * b ^ 7 * k ^ 5 * 1 := hbound
      _ ≤ (12 * b ^ 7 * k ^ 5) * (36 * b ^ 8 * k ^ 8) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hscale)
      _ = _ := by ring
  · have hone : F.card = 1 := by omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hone
    have hrF : r ∈ F := hr.symm ▸ Finset.mem_singleton_self r
    have hRr : R = r := by simp only [R, hr, Finset.prod_singleton]
    rw [hRr] at hbound
    have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrF).1
    have hrS := shv_receivers_subset h hq hN hqm hu hmul hrF
    have hd : r ^ 2 + r + 1 ∣ q ^ a * (3 * c * R * k ^ 2) :=
      (shv_dvd_prod (fun p => p ^ 2 + p + 1) hrS).trans
        (shv_rows_dvd_receivers h hq hN hqm hT hu)
    have hdiv : r ^ 2 + r + 1 ∣ q ^ a * (3 * c * k ^ 2) := by
      apply (shv_row_coprime hrp).dvd_of_dvd_mul_left
      calc
        _ ∣ q ^ a * (3 * c * R * k ^ 2) := hd
        _ = _ := by rw [hRr]; ring
    have hpos : 0 < q ^ a * (3 * c * k ^ 2) :=
      Nat.mul_pos (pow_pos hq.pos _) (Nat.mul_pos
        (Nat.mul_pos (by decide) (Nat.mul_pos hbpos hkpos)) (pow_pos hkpos _))
    have hrlt : r ^ 2 < q ^ a * (3 * c * k ^ 2) :=
      (show r ^ 2 < r ^ 2 + r + 1 by omega).trans_le (Nat.le_of_dvd hpos hdiv)
    have hsq : q ^ a * q ^ a < q ^ a * (432 * b ^ 15 * k ^ 13) := calc
      _ = (q ^ a) ^ 2 := (pow_two _).symm
      _ < (12 * b ^ 7 * k ^ 5 * r) ^ 2 := Nat.pow_lt_pow_left hbound two_ne_zero
      _ = (144 * b ^ 14 * k ^ 10) * r ^ 2 := by ring
      _ ≤ (144 * b ^ 14 * k ^ 10) * (q ^ a * (3 * c * k ^ 2)) :=
        Nat.mul_le_mul_left _ hrlt.le
      _ = _ := by dsimp only [c]; ring
    exact Nat.lt_of_mul_lt_mul_left hsq

/-- If `3` divides the Euler index at most once, then `q ^ a < 432 * b ^ 15 * h ^ 13`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_eulerIndex_three_le_one {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : (eulerIndex q a m).factorization 3 ≤ 1) :
    q ^ a < 432 * b ^ 15 * (m / (u * b)) ^ 13 := by
  exact special_pow_lt_of_receivers_card_le_one h hq hN hqm hT hu
    ((card_receivers_le_eulerIndex h hq hN hqm hT hu).trans hJ)

/-- On the branch `m ≤ q ^ a`, with at most one such prime, `q ^ a < 3538944 * b ^ 28`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_receivers_card_le_one_of_le_special_pow {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hR : (u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b)))).card ≤ 1)
    (hle : m ≤ q ^ a) :
    q ^ a < 3538944 * b ^ 28 := by
  have hquot := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  calc
    q ^ a < 432 * b ^ 15 * (m / (u * b)) ^ 13 :=
      special_pow_lt_of_receivers_card_le_one h hq hN hqm hT hu hR
    _ ≤ 432 * b ^ 15 * (2 * b) ^ 13 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hquot.le 13)
    _ = 3538944 * b ^ 28 := by ring

end OddPerfect

#print axioms OddPerfect.special_pow_lt_of_receivers
#print axioms OddPerfect.card_receivers_le_eulerIndex
#print axioms OddPerfect.eulerIndex_factorization_three_le
#print axioms OddPerfect.special_pow_lt_of_receivers_card_le_one
#print axioms OddPerfect.special_pow_lt_of_eulerIndex_three_le_one
#print axioms OddPerfect.special_pow_lt_of_receivers_card_le_one_of_le_special_pow
