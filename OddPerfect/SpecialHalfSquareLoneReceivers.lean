import OddPerfect.SpecialHalfSquareReceivers

/-!
# Half the special divisor sum: bare receivers that do not receive from each other

Setting and notation of `SpecialHalfSquareReceivers`: Q = q^a, h = m/(u b), s = b h, R the
product of the bare receivers (primes r ≡ 1 mod 3 with r ∣ u, r ∤ s), E = 12 b^7 h^5,
D = 3 s h^2, so that Q < E R and the rows r^2 + r + 1 of the bare receivers divide Q D R. If no
bare receiver divides the row of another one (any number of bare receivers), the product of
their rows is prime to R, so it divides Q D, and R^2 < Q D; with Q < E R this gives
q^a < E^2 D = 432 b^15 h^13, and q^a < 3538944 b^28 on the branch m ≤ q^a. Since the Euler index
is u h^2 with u squarefree, 3 ∤ h gives v_3(J) ≤ 1 and the same bounds (a sharper form of the
case v_3(J) ≤ 2 of `SpecialHalfSquareReceiverPairs`).
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shl_geom_three (y : ℕ) :
    (∑ i ∈ Finset.range 3, y ^ i) = y ^ 2 + y + 1 := by
  rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
    Finset.sum_range_zero]
  ring

private lemma shl_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp, shl_geom_three]

private lemma shl_cofactor {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) : m = u * (b * (m / (u * b))) :=
  (Nat.mul_div_cancel' (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1).symm.trans
    (mul_assoc _ _ _)

private lemma shl_prod_dvd_prod {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma shl_dvd_prod {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    shl_prod_dvd_prod (Finset.singleton_subset_iff.mpr hp) f

private lemma shl_sq_rows_dvd {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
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
    rw [(Finset.mem_filter.mp hp).2, shl_sigma_sq (hpO p (hsub hp))]
  change (∏ p ∈ S2, (p ^ 2 + p + 1)) ∣ _
  rw [hs2, ← sigma_sq_eq_mul_eulerIndex h hq hN hqm, hrows]
  exact shl_prod_dvd_prod hsub s

private lemma shl_receivers_subset {N q a m u c : ℕ} (h : OddPerfect N) (hq : q.Prime)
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

private lemma shl_squarefree_dvd {u n : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0)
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

private lemma shl_coprime_prod {S : Finset ℕ} {n : ℕ} (hc : ∀ r ∈ S, Nat.Coprime n r) :
    Nat.Coprime n (∏ r ∈ S, r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hrs ih =>
    rw [Finset.prod_insert hrs]
    exact (hc r (Finset.mem_insert_self r S)).mul_right
      (ih fun p hp => hc p (Finset.mem_insert_of_mem hp))

private lemma shl_rows_dvd_receivers {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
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
  have hmul : m = u * c := shl_cofactor h hq hN hqm hT hu
  have huc : u * c ≠ 0 := hmul ▸ hm
  have hu0 := (mul_ne_zero_iff.mp huc).1
  have hcover : u ∣ 3 * c * R * W := by
    apply shl_squarefree_dvd hu hu0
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
        have hrd : r ∣ R := shl_dvd_prod id hrF
        exact hrd.trans ((dvd_mul_left R (3 * c)).trans (dvd_mul_right _ W))
      · have hrG : r ∈ G := Finset.mem_filter.mpr ⟨hr, h2, hrc⟩
        have hrd : r ∣ W := shl_dvd_prod id hrG
        exact hrd.trans (dvd_mul_left W _)
  have hcop : Nat.Coprime P W := by
    apply shl_coprime_prod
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
    exact shl_sq_rows_dvd h hq hN hqm
  apply hcop.dvd_of_dvd_mul_left
  calc
    P ∣ q ^ a * ((3 * c * R * W) * k ^ 2) :=
      hdvd.trans (mul_dvd_mul (dvd_refl _) (mul_dvd_mul hcover (dvd_refl _)))
    _ = W * (q ^ a * (3 * c * R * k ^ 2)) := by ring

private lemma shl_row_coprime {r : ℕ} (hr : r.Prime) : Nat.Coprime (r ^ 2 + r + 1) r := by
  apply Nat.Coprime.symm
  apply hr.coprime_iff_not_dvd.mpr
  intro hd
  have hsum : r ∣ r ^ 2 + r := dvd_add (dvd_pow_self r two_ne_zero) (dvd_refl r)
  have hsub := Nat.dvd_sub hd hsum
  have hdiff : r ^ 2 + r + 1 - (r ^ 2 + r) = 1 := by omega
  rw [hdiff] at hsub
  have hle := Nat.le_of_dvd one_pos hsub
  exact (not_le_of_gt hr.one_lt) hle

private lemma shl_prod_sq_le_rows (S : Finset ℕ) :
    (∏ r ∈ S, r) ^ 2 ≤ ∏ r ∈ S, (r ^ 2 + r + 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hrs ih =>
    simp only [Finset.prod_insert hrs, mul_pow]
    exact Nat.mul_le_mul (by omega) ih

/-- If no bare receiver divides the row `r ^ 2 + r + 1` of another bare receiver, then
`q ^ a < 432 * b ^ 15 * h ^ 13`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_receivers_pairwise_not_dvd {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hR : ∀ r ∈ u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))),
      ∀ r' ∈ u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))),
      r ≠ r' → ¬ r' ∣ r ^ 2 + r + 1) :
    q ^ a < 432 * b ^ 15 * (m / (u * b)) ^ 13 := by
  let k := m / (u * b)
  let c := b * k
  let F := u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ c)
  let R := ∏ r ∈ F, r
  let P := ∏ r ∈ F, (r ^ 2 + r + 1)
  change ∀ r ∈ F, ∀ r' ∈ F, r ≠ r' → ¬ r' ∣ r ^ 2 + r + 1 at hR
  change q ^ a < 432 * b ^ 15 * k ^ 13
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hmul : m = u * c := shl_cofactor h hq hN hqm hT hu
  have huc : u * c ≠ 0 := hmul ▸ hm
  have hc0 : c ≠ 0 := (mul_ne_zero_iff.mp huc).2
  have hbk : b * k ≠ 0 := hc0
  have hkpos := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hbk).2
  have hsub : F ⊆ (N.primeFactors.erase q).filter (fun r => N.factorization r = 2) :=
    shl_receivers_subset h hq hN hqm hu hmul
  have hrows : P ∣ q ^ a * (3 * c * R * k ^ 2) :=
    (shl_prod_dvd_prod hsub (fun r => r ^ 2 + r + 1)).trans
      (shl_rows_dvd_receivers h hq hN hqm hT hu)
  have hcop : Nat.Coprime P R := by
    apply shl_coprime_prod
    intro r' hr'
    have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr').1
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    change r' ∣ ∏ r ∈ F, (r ^ 2 + r + 1) at hd
    obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
    by_cases he : r = r'
    · subst r
      exact hp.coprime_iff_not_dvd.mp (shl_row_coprime hp).symm hdr
    · exact hR r hr r' hr' he hdr
  have hdiv : P ∣ q ^ a * (3 * c * k ^ 2) := by
    apply hcop.dvd_of_dvd_mul_left
    calc
      P ∣ q ^ a * (3 * c * R * k ^ 2) := hrows
      _ = R * (q ^ a * (3 * c * k ^ 2)) := by ring
  have hpos : 0 < q ^ a * (3 * c * k ^ 2) :=
    Nat.mul_pos (pow_pos hq.pos _) (Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hc0)) (pow_pos hkpos _))
  have hR2 : R ^ 2 ≤ q ^ a * (3 * c * k ^ 2) :=
    (shl_prod_sq_le_rows F).trans (Nat.le_of_dvd hpos hdiv)
  have hbound : q ^ a < 12 * b ^ 7 * k ^ 5 * R :=
    special_pow_lt_of_receivers h hq hN hqm hT hu
  have hsq : q ^ a * q ^ a < q ^ a * (432 * b ^ 15 * k ^ 13) := calc
    _ = (q ^ a) ^ 2 := (pow_two _).symm
    _ < (12 * b ^ 7 * k ^ 5 * R) ^ 2 := Nat.pow_lt_pow_left hbound two_ne_zero
    _ = (144 * b ^ 14 * k ^ 10) * R ^ 2 := by ring
    _ ≤ (144 * b ^ 14 * k ^ 10) * (q ^ a * (3 * c * k ^ 2)) :=
      Nat.mul_le_mul_left _ hR2
    _ = _ := by dsimp only [c]; ring
  exact Nat.lt_of_mul_lt_mul_left hsq

/-- On the branch `m ≤ q ^ a`: if no bare receiver divides the row of another one, then
`q ^ a < 3538944 * b ^ 28`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_receivers_pairwise_not_dvd_of_le_special_pow {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hR : ∀ r ∈ u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))),
      ∀ r' ∈ u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))),
      r ≠ r' → ¬ r' ∣ r ^ 2 + r + 1)
    (hle : m ≤ q ^ a) :
    q ^ a < 3538944 * b ^ 28 := by
  have hquot := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  calc
    q ^ a < 432 * b ^ 15 * (m / (u * b)) ^ 13 :=
      special_pow_lt_of_receivers_pairwise_not_dvd h hq hN hqm hT hu hR
    _ ≤ 432 * b ^ 15 * (2 * b) ^ 13 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hquot.le 13)
    _ = 3538944 * b ^ 28 := by ring

/-- If `3` does not divide `h = m / (u * b)`, then `3` divides the Euler index at most once.
No published source was checked; novelty not verified. -/
theorem eulerIndex_factorization_three_le_one_of_not_three_dvd {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (h3 : ¬ 3 ∣ m / (u * b)) :
    (eulerIndex q a m).factorization 3 ≤ 1 := by
  let k := m / (u * b)
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hmul : m = u * (b * k) := shl_cofactor h hq hN hqm hT hu
  have huc : u * (b * k) ≠ 0 := hmul ▸ hm
  obtain ⟨hu0, hbk⟩ := mul_ne_zero_iff.mp huc
  have hk0 := (mul_ne_zero_iff.mp hbk).2
  have hJ : eulerIndex q a m = u * k ^ 2 :=
    (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).2
  rw [hJ, Nat.factorization_mul hu0 (pow_ne_zero _ hk0), Finsupp.add_apply,
    Nat.factorization_pow]
  change u.factorization 3 + 2 * k.factorization 3 ≤ 1
  rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ k from h3), mul_zero, add_zero]
  exact hu.natFactorization_le_one 3

/-- If `3` does not divide `h = m / (u * b)`, then `q ^ a < 432 * b ^ 15 * h ^ 13`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_not_three_dvd_cofactor {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (h3 : ¬ 3 ∣ m / (u * b)) :
    q ^ a < 432 * b ^ 15 * (m / (u * b)) ^ 13 := by
  exact special_pow_lt_of_eulerIndex_three_le_one h hq hN hqm hT hu
    (eulerIndex_factorization_three_le_one_of_not_three_dvd h hq hN hqm hT hu h3)

/-- On the branch `m ≤ q ^ a`: if `3` does not divide `h = m / (u * b)`, then
`q ^ a < 3538944 * b ^ 28`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_not_three_dvd_cofactor_of_le_special_pow {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (h3 : ¬ 3 ∣ m / (u * b))
    (hle : m ≤ q ^ a) :
    q ^ a < 3538944 * b ^ 28 := by
  exact special_pow_lt_of_receivers_card_le_one_of_le_special_pow h hq hN hqm hT hu
    ((card_receivers_le_eulerIndex h hq hN hqm hT hu).trans
      (eulerIndex_factorization_three_le_one_of_not_three_dvd h hq hN hqm hT hu h3)) hle

end OddPerfect

#print axioms OddPerfect.special_pow_lt_of_receivers_pairwise_not_dvd
#print axioms OddPerfect.special_pow_lt_of_receivers_pairwise_not_dvd_of_le_special_pow
#print axioms OddPerfect.eulerIndex_factorization_three_le_one_of_not_three_dvd
#print axioms OddPerfect.special_pow_lt_of_not_three_dvd_cofactor
#print axioms OddPerfect.special_pow_lt_of_not_three_dvd_cofactor_of_le_special_pow
