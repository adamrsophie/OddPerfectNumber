import OddPerfect.SpecialHalfSquareReceivers
import OddPerfect.RowProductGap

/-!
# Half the special divisor sum: a bound for any number of bare receivers

Setting and notation of `SpecialHalfSquareReceivers`: Q = q^a, h = m/(u b), s = b h, R the
product of the k bare receivers (primes r ≡ 1 mod 3 with r ∣ u, r ∤ s), E = 3 s h^2. The rows
r^2 + r + 1 of the bare receivers divide Q E R; write Q E R = B ∏ rows. With U = u/R and
M = 2 b^2 U E, the special row q^(a+1) - 1 = 2 (q - 1) b^2 U R gives the identity of
`RowProductGap`, so R ≤ (k M^2)^((5^k - 1)/4), with no hypothesis on the rows. Since
b^2 U = T/R < Q/R < 12 b^7 h^5, M < 72 b^8 h^8 and
q^a < 12 b^7 h^5 (5184 k b^16 h^16)^((5^k - 1)/4). As k ≤ v_3(J) = v_3(u) + 2 v_3(h), this is a
bound on q^a in terms of b and h alone for every odd perfect N, and a polynomial bound in b and h
whenever v_3(N) is bounded.
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shg_sigma_eq {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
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

private lemma shg_prod_dvd_of_le_factorization {S : Finset ℕ} {e : ℕ → ℕ} {n : ℕ}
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

private lemma shg_geom_three (y : ℕ) :
    (∑ i ∈ Finset.range 3, y ^ i) = y ^ 2 + y + 1 := by
  rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
    Finset.sum_range_zero]
  ring

private lemma shg_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp, shg_geom_three]

private lemma shg_cofactor {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) : m = u * (b * (m / (u * b))) :=
  (Nat.mul_div_cancel' (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1).symm.trans
    (mul_assoc _ _ _)

private lemma shg_prod_dvd_prod {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma shg_dvd_prod {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    shg_prod_dvd_prod (Finset.singleton_subset_iff.mpr hp) f

private lemma shg_sq_rows_dvd {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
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
    rw [(Finset.mem_filter.mp hp).2, shg_sigma_sq (hpO p (hsub hp))]
  change (∏ p ∈ S2, (p ^ 2 + p + 1)) ∣ _
  rw [hs2, ← sigma_sq_eq_mul_eulerIndex h hq hN hqm, hrows]
  exact shg_prod_dvd_prod hsub s

private lemma shg_receivers_subset {N q a m u c : ℕ} (h : OddPerfect N) (hq : q.Prime)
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

private lemma shg_squarefree_dvd {u n : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0)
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

private lemma shg_coprime_prod {S : Finset ℕ} {n : ℕ} (hc : ∀ r ∈ S, Nat.Coprime n r) :
    Nat.Coprime n (∏ r ∈ S, r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hrs ih =>
    rw [Finset.prod_insert hrs]
    exact (hc r (Finset.mem_insert_self r S)).mul_right
      (ih fun p hp => hc p (Finset.mem_insert_of_mem hp))

private lemma shg_rows_dvd_receivers {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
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
  have hmul : m = u * c := shg_cofactor h hq hN hqm hT hu
  have huc : u * c ≠ 0 := hmul ▸ hm
  have hu0 := (mul_ne_zero_iff.mp huc).1
  have hcover : u ∣ 3 * c * R * W := by
    apply shg_squarefree_dvd hu hu0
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
        have hrd : r ∣ R := shg_dvd_prod id hrF
        exact hrd.trans ((dvd_mul_left R (3 * c)).trans (dvd_mul_right _ W))
      · have hrG : r ∈ G := Finset.mem_filter.mpr ⟨hr, h2, hrc⟩
        have hrd : r ∣ W := shg_dvd_prod id hrG
        exact hrd.trans (dvd_mul_left W _)
  have hcop : Nat.Coprime P W := by
    apply shg_coprime_prod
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
    exact shg_sq_rows_dvd h hq hN hqm
  apply hcop.dvd_of_dvd_mul_left
  calc
    P ∣ q ^ a * ((3 * c * R * W) * k ^ 2) :=
      hdvd.trans (mul_dvd_mul (dvd_refl _) (mul_dvd_mul hcover (dvd_refl _)))
    _ = W * (q ^ a * (3 * c * R * k ^ 2)) := by ring

private lemma shg_cofactor_nonzero {m u b : ℕ} (hm : m ≠ 0) (hd : u * b ∣ m) :
    u ≠ 0 ∧ b ≠ 0 ∧ m / (u * b) ≠ 0 := by
  have hmul : u * b * (m / (u * b)) ≠ 0 := by
    rw [Nat.mul_div_cancel' hd]
    exact hm
  obtain ⟨hub, hd0⟩ := mul_ne_zero_iff.mp hmul
  obtain ⟨hu, hb⟩ := mul_ne_zero_iff.mp hub
  exact ⟨hu, hb, hd0⟩

private lemma shg_sigma_geom {q : ℕ} (hq : q.Prime) (a : ℕ) :
    (q - 1) * σ 1 (q ^ a) + 1 = q ^ (a + 1) := by
  have hq2 := hq.two_le
  have hpred : q - 1 + 1 = q := by omega
  induction a with
  | zero =>
    calc
      _ = (q - 1) * 1 + 1 := by
        rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ _ 0, Finset.sum_range_zero,
          pow_zero, zero_add]
      _ = q := by rw [mul_one, hpred]
      _ = _ := (pow_one q).symm
  | succ a ih =>
    calc
      (q - 1) * σ 1 (q ^ (a + 1)) + 1 =
          ((q - 1) * σ 1 (q ^ a) + 1) + (q - 1) * q ^ (a + 1) := by
        rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ _ (a + 1),
          ← sigma_one_apply_prime_pow hq]
        ring
      _ = (q - 1 + 1) * q ^ (a + 1) := by rw [ih]; ring
      _ = q * q ^ (a + 1) := by rw [hpred]
      _ = q ^ (a + 1 + 1) := (pow_succ' _ _).symm

private lemma shg_card_bound_mono {i j b d : ℕ} (hij : i ≤ j) (hb : b ≠ 0) (hd : d ≠ 0) :
    (5184 * i * b ^ 16 * d ^ 16) ^ ((5 ^ i - 1) / 4) ≤
      (5184 * j * b ^ 16 * d ^ 16) ^ ((5 ^ j - 1) / 4) := by
  by_cases hj : j = 0
  · have hi : i = j := by omega
    rw [hi]
  have hbase : 5184 * i * b ^ 16 * d ^ 16 ≤ 5184 * j * b ^ 16 * d ^ 16 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hij))
  have hpos : 1 ≤ 5184 * j * b ^ 16 * d ^ 16 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hj))
      (pow_pos (Nat.pos_of_ne_zero hb) _)) (pow_pos (Nat.pos_of_ne_zero hd) _)
  have hpow : (5 : ℕ) ^ i ≤ 5 ^ j := Nat.pow_le_pow_right (by decide) hij
  have hexp : (5 ^ i - 1) / 4 ≤ (5 ^ j - 1) / 4 := by omega
  exact (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right hpos hexp)

/-- For `k` bare receivers,
`q ^ a < 12 * b ^ 7 * h ^ 5 * (5184 * k * b ^ 16 * h ^ 16) ^ ((5 ^ k - 1) / 4)`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_receivers_card {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) :
    q ^ a < 12 * b ^ 7 * (m / (u * b)) ^ 5 *
      (5184 *
        (u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b)))).card *
        b ^ 16 * (m / (u * b)) ^ 16) ^
        ((5 ^
          (u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b)))).card - 1) / 4)
  := by
  let d := m / (u * b)
  let c := b * d
  let F := u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ c)
  let R := ∏ r ∈ F, r
  let E := 3 * c * d ^ 2
  let P := ∏ r ∈ F, (r ^ 2 + r + 1)
  change q ^ a < 12 * b ^ 7 * d ^ 5 *
    (5184 * F.card * b ^ 16 * d ^ 16) ^ ((5 ^ F.card - 1) / 4)
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  obtain ⟨hu0, hb0, hd0⟩ := shg_cofactor_nonzero hm
    (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hbpos := Nat.pos_of_ne_zero hb0
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hq2 := hq.two_le
  have hRdvd : R ∣ u := by
    have hdvd : (∏ r ∈ F, r ^ (1 : ℕ)) ∣ u := by
      apply shg_prod_dvd_of_le_factorization (e := fun _ => 1) hu0
      intro r hr
      have hru := (Finset.mem_filter.mp hr).1
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hru
      exact ⟨one_pos, Nat.pos_of_ne_zero hru⟩
    simpa only [R, pow_one] using hdvd
  let U := u / R
  have huR : u = U * R := (Nat.mul_div_cancel' hRdvd).symm.trans (mul_comm _ _)
  have hUR0 : U * R ≠ 0 := huR ▸ hu0
  have hUpos := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hUR0).1
  have hsub := shg_receivers_subset h hq hN hqm hu (shg_cofactor h hq hN hqm hT hu)
  have hPd : P ∣ q ^ a * (E * R) := calc
    P ∣ q ^ a * (3 * c * R * d ^ 2) :=
      (shg_prod_dvd_prod hsub (fun r => r ^ 2 + r + 1)).trans
        (shg_rows_dvd_receivers h hq hN hqm hT hu)
    _ = _ := by dsimp only [E]; ring
  obtain ⟨B, hB⟩ := hPd
  have hsigma := shg_sigma_eq h hq hN hqm hT
  have hsum := shg_sigma_geom hq a
  have hgeom : q ^ (a + 1) - 1 = (q - 1) * (2 * b ^ 2 * U * R) := calc
    _ = (q - 1) * σ 1 (q ^ a) := by omega
    _ = _ := by rw [hsigma, huR]; ring
  have hsiglt : (q - 1) * σ 1 (q ^ a) < (q - 1) * (2 * q ^ a) := calc
    _ < q ^ (a + 1) := by omega
    _ = q * q ^ a := pow_succ' _ _
    _ ≤ ((q - 1) * 2) * q ^ a := Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_assoc _ _ _
  have hTlt : b ^ 2 * u < q ^ a := by
    have hlt := Nat.lt_of_mul_lt_mul_left hsiglt
    rw [hsigma] at hlt
    omega
  have hqpow : q ^ a ≤ q ^ (a + 1) := calc
    _ = q ^ a * 1 := (mul_one _).symm
    _ ≤ q ^ a * q := Nat.mul_le_mul_left _ hq.pos
    _ = _ := (pow_succ _ _).symm
  have hrange (r : ℕ) (hr : r ∈ F) : 1 ≤ r ∧ r < q ^ (a + 1) := by
    have hru := (Finset.mem_filter.mp hr).1
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) (Nat.dvd_of_mem_primeFactors hru)
    have huT : u ≤ b ^ 2 * u := calc
      _ = 1 * u := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (pow_pos hbpos _)
    exact ⟨(Nat.prime_of_mem_primeFactors hru).pos,
      ((hle.trans huT).trans_lt hTlt).trans_le hqpow⟩
  let M := 2 * b ^ 2 * U * E
  have hEpos : 0 < E :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hbpos hdpos)) (pow_pos hdpos _)
  have hMpos : 1 ≤ M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hbpos _)) hUpos) hEpos
  have hRpow : (∏ r ∈ F, r ^ 2) = R ^ 2 := by
    simp only [R, pow_two, Finset.prod_mul_distrib]
  have hid : (q - 1) * M * q ^ (a + 1) * ∏ r ∈ F, r ^ 2 =
      q * B * (q ^ (a + 1) - 1) * ∏ r ∈ F, (r ^ 2 + r + 1) := calc
    _ = (q - 1) * (2 * b ^ 2 * U * R) * q * (q ^ a * (E * R)) := by
      rw [hRpow, pow_succ q a]
      dsimp only [M]
      ring
    _ = (q ^ (a + 1) - 1) * q * (P * B) := by rw [← hgeom, hB]
    _ = q * B * (q ^ (a + 1) - 1) * P := by ring
  have hRle : R ≤ (F.card * M ^ 2) ^ ((5 ^ F.card - 1) / 4) :=
    prod_le_of_row_gap hq2 hMpos hrange hid
  have hbound : q ^ a < 12 * b ^ 7 * d ^ 5 * R :=
    special_pow_lt_of_receivers h hq hN hqm hT hu
  have hBU : b ^ 2 * U < 12 * b ^ 7 * d ^ 5 := by
    have hcancel : R * (b ^ 2 * U) < R * (12 * b ^ 7 * d ^ 5) := calc
      _ = b ^ 2 * u := by rw [huR]; ring
      _ < q ^ a := hTlt
      _ < 12 * b ^ 7 * d ^ 5 * R := hbound
      _ = _ := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left hcancel
  have hMle : M ≤ 72 * b ^ 8 * d ^ 8 := calc
    _ = (b ^ 2 * U) * (2 * E) := by dsimp only [M]; ring
    _ ≤ (12 * b ^ 7 * d ^ 5) * (2 * E) := Nat.mul_le_mul_right _ hBU.le
    _ = _ := by dsimp only [E, c]; ring
  have hbase : F.card * M ^ 2 ≤ 5184 * F.card * b ^ 16 * d ^ 16 := calc
    _ ≤ F.card * (72 * b ^ 8 * d ^ 8) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hMle 2)
    _ = _ := by ring
  exact hbound.trans_le
    (Nat.mul_le_mul_left _ (hRle.trans (Nat.pow_le_pow_left hbase _)))

/-- With `e` the exponent of `3` in `N`,
`q ^ a < 12 * b ^ 7 * h ^ 5 * (5184 * e * b ^ 16 * h ^ 16) ^ ((5 ^ e - 1) / 4)`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_three_factorization {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) :
    q ^ a < 12 * b ^ 7 * (m / (u * b)) ^ 5 *
      (5184 * N.factorization 3 * b ^ 16 * (m / (u * b)) ^ 16) ^
        ((5 ^ N.factorization 3 - 1) / 4) := by
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  obtain ⟨-, hb0, hd0⟩ := shg_cofactor_nonzero hm
    (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1
  have hcard := (card_receivers_le_eulerIndex h hq hN hqm hT hu).trans
    (eulerIndex_factorization_three_le h hq hN hqm)
  exact (special_pow_lt_of_receivers_card h hq hN hqm hT hu).trans_le
    (Nat.mul_le_mul_left _ (shg_card_bound_mono hcard hb0 hd0))

/-- A bound on `q ^ a` in terms of `b` and `h` alone: with `t = 1 + 2 * v_3(h)`,
`q ^ a < 12 * b ^ 7 * h ^ 5 * (5184 * t * b ^ 16 * h ^ 16) ^ ((5 ^ t - 1) / 4)`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_cofactor_three_factorization {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) :
    q ^ a < 12 * b ^ 7 * (m / (u * b)) ^ 5 *
      (5184 * (1 + 2 * (m / (u * b)).factorization 3) * b ^ 16 * (m / (u * b)) ^ 16) ^
        ((5 ^ (1 + 2 * (m / (u * b)).factorization 3) - 1) / 4) := by
  let d := m / (u * b)
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  obtain ⟨hmul, hJ⟩ := mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu
  obtain ⟨hu0, hb0, hd0⟩ := shg_cofactor_nonzero hm hmul
  have hval : (eulerIndex q a m).factorization 3 ≤ 1 + 2 * d.factorization 3 := by
    have hd : d ≠ 0 := hd0
    change eulerIndex q a m = u * d ^ 2 at hJ
    rw [hJ, Nat.factorization_mul hu0 (pow_ne_zero 2 hd), Finsupp.add_apply,
      Nat.factorization_pow]
    change u.factorization 3 + 2 * d.factorization 3 ≤ 1 + 2 * d.factorization 3
    exact Nat.add_le_add_right (hu.natFactorization_le_one 3) _
  have hcard := (card_receivers_le_eulerIndex h hq hN hqm hT hu).trans hval
  exact (special_pow_lt_of_receivers_card h hq hN hqm hT hu).trans_le
    (Nat.mul_le_mul_left _ (shg_card_bound_mono hcard hb0 hd0))

/-- On the branch `m ≤ q ^ a`, with `e` the exponent of `3` in `N`,
`q ^ a < 384 * b ^ 12 * (339738624 * e * b ^ 32) ^ ((5 ^ e - 1) / 4)`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_three_factorization_of_le_special_pow {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (hle : m ≤ q ^ a) :
    q ^ a < 384 * b ^ 12 * (339738624 * N.factorization 3 * b ^ 32) ^
      ((5 ^ N.factorization 3 - 1) / 4) := by
  let d := m / (u * b)
  have hquot : d < 2 * b := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  have hscale : 12 * b ^ 7 * d ^ 5 ≤ 384 * b ^ 12 := calc
    _ ≤ 12 * b ^ 7 * (2 * b) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hquot.le 5)
    _ = _ := by ring
  have hbase : 5184 * N.factorization 3 * b ^ 16 * d ^ 16 ≤
      339738624 * N.factorization 3 * b ^ 32 := calc
    _ ≤ 5184 * N.factorization 3 * b ^ 16 * (2 * b) ^ 16 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hquot.le 16)
    _ = _ := by ring
  exact (special_pow_lt_of_three_factorization h hq hN hqm hT hu).trans_le
    (Nat.mul_le_mul hscale (Nat.pow_le_pow_left hbase _))

end OddPerfect

#print axioms OddPerfect.special_pow_lt_of_receivers_card
#print axioms OddPerfect.special_pow_lt_of_three_factorization
#print axioms OddPerfect.special_pow_lt_of_cofactor_three_factorization
#print axioms OddPerfect.special_pow_lt_of_three_factorization_of_le_special_pow
