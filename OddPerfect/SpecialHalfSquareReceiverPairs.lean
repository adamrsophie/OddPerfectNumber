import OddPerfect.SpecialHalfSquareReceivers
import OddPerfect.PairGcd

/-!
# Half the special divisor sum: two bare receivers

Setting and notation of `SpecialHalfSquareReceivers`: Q = q^a, s = b h, R the product of the
bare receivers (primes r ≡ 1 mod 3 with r ∣ u, r ∤ s), E = 12 b^7 h^5 and D = 3 s h^2, so that
Q < E R, and the rows r^2 + r + 1 of the bare receivers divide Q D R. With at most two bare
receivers x, y: if neither row contains the other prime, the two rows divide Q D and
R^2 < Q D; if only the row of x contains y, the rows divide Q D y, so x^2 y < Q D, and with
y ≤ 3 x^2, R^4 < 3 (Q D)^3; if each row contains the other prime, then
x^2 + y^2 + x + y + 1 = 5 x y (`invariant_of_dvd_phi3`), the larger is less than 5 times the
smaller, q divides at most one of the two rows (`prime_dvd_phi3_pair_eq_three_or_seven`), and
the other row divides D times the other prime, so R < 125 D^2. In every case
q^a < 3 E^4 D^3 = 1679616 b^31 h^29. The number of bare receivers is at most v_3(J) ≤ v_3(N),
so this holds whenever 3 divides N at most twice, and on the branch m ≤ q^a,
q^a < 1679616 · 2^29 · b^60.
Restricted result: q^a < m is not proved in general.
No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma shp_geom_three (y : ℕ) :
    (∑ i ∈ Finset.range 3, y ^ i) = y ^ 2 + y + 1 := by
  rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
    Finset.sum_range_zero]
  ring

private lemma shp_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp, shp_geom_three]

private lemma shp_cofactor {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u)
    (hu : Squarefree u) : m = u * (b * (m / (u * b))) :=
  (Nat.mul_div_cancel' (mul_dvd_and_eulerIndex_eq_of_half_sigma_eq h hq hN hqm hT hu).1).symm.trans
    (mul_assoc _ _ _)

private lemma shp_prod_dvd_prod {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff hST]
  exact dvd_mul_left _ _

private lemma shp_dvd_prod {S : Finset ℕ} (f : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    f p ∣ ∏ r ∈ S, f r := by
  simpa only [Finset.prod_singleton] using
    shp_prod_dvd_prod (Finset.singleton_subset_iff.mpr hp) f

private lemma shp_sq_rows_dvd {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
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
    rw [(Finset.mem_filter.mp hp).2, shp_sigma_sq (hpO p (hsub hp))]
  change (∏ p ∈ S2, (p ^ 2 + p + 1)) ∣ _
  rw [hs2, ← sigma_sq_eq_mul_eulerIndex h hq hN hqm, hrows]
  exact shp_prod_dvd_prod hsub s

private lemma shp_receivers_subset {N q a m u c : ℕ} (h : OddPerfect N) (hq : q.Prime)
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

private lemma shp_squarefree_dvd {u n : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0)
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

private lemma shp_coprime_prod {S : Finset ℕ} {n : ℕ} (hc : ∀ r ∈ S, Nat.Coprime n r) :
    Nat.Coprime n (∏ r ∈ S, r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hrs ih =>
    rw [Finset.prod_insert hrs]
    exact (hc r (Finset.mem_insert_self r S)).mul_right
      (ih fun p hp => hc p (Finset.mem_insert_of_mem hp))

private lemma shp_rows_dvd_receivers {N q a m b u : ℕ} (h : OddPerfect N) (hq : q.Prime)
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
  have hmul : m = u * c := shp_cofactor h hq hN hqm hT hu
  have huc : u * c ≠ 0 := hmul ▸ hm
  have hu0 := (mul_ne_zero_iff.mp huc).1
  have hcover : u ∣ 3 * c * R * W := by
    apply shp_squarefree_dvd hu hu0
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
        have hrd : r ∣ R := shp_dvd_prod id hrF
        exact hrd.trans ((dvd_mul_left R (3 * c)).trans (dvd_mul_right _ W))
      · have hrG : r ∈ G := Finset.mem_filter.mpr ⟨hr, h2, hrc⟩
        have hrd : r ∣ W := shp_dvd_prod id hrG
        exact hrd.trans (dvd_mul_left W _)
  have hcop : Nat.Coprime P W := by
    apply shp_coprime_prod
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
    exact shp_sq_rows_dvd h hq hN hqm
  apply hcop.dvd_of_dvd_mul_left
  calc
    P ∣ q ^ a * ((3 * c * R * W) * k ^ 2) :=
      hdvd.trans (mul_dvd_mul (dvd_refl _) (mul_dvd_mul hcover (dvd_refl _)))
    _ = W * (q ^ a * (3 * c * R * k ^ 2)) := by ring

private lemma shp_sq_lt_row (x : ℕ) : x ^ 2 < phi3 x := by
  unfold phi3
  omega

private lemma shp_pair_sq_lt_rows {x y : ℕ} (hy : 0 < y) :
    (x * y) ^ 2 < phi3 x * phi3 y := calc
  _ = x ^ 2 * y ^ 2 := by ring
  _ < phi3 x * y ^ 2 := Nat.mul_lt_mul_of_pos_right (shp_sq_lt_row x) (pow_pos hy 2)
  _ ≤ _ := Nat.mul_le_mul_left _ (shp_sq_lt_row y).le

private lemma shp_rows_coprime_left {x y : ℕ} (hx : x.Prime) (hxy : ¬ x ∣ phi3 y) :
    Nat.Coprime (phi3 x * phi3 y) x :=
  ((phi3_coprime_self x).symm.mul_right (hx.coprime_iff_not_dvd.mpr hxy)).symm

private lemma shp_small_bound {E D : ℕ} (hE : 0 < E) (hD : 0 < D) :
    E ^ 2 * D ≤ 3 * E ^ 4 * D ^ 3 := calc
  _ = (E ^ 2 * D) * 1 := (mul_one _).symm
  _ ≤ (E ^ 2 * D) * (3 * E ^ 2 * D ^ 2) :=
    Nat.mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hE 2)) (pow_pos hD 2))
  _ = _ := by ring

private lemma shp_no_cross_bound {Q E D x y : ℕ} (hQ : 0 < Q) (hD : 0 < D)
    (hy : 0 < y) (hcop : Nat.Coprime (phi3 x * phi3 y) (x * y))
    (hrows : phi3 x * phi3 y ∣ Q * (D * (x * y))) (hbound : Q < E * (x * y)) :
    Q < E ^ 2 * D := by
  have hd : phi3 x * phi3 y ∣ Q * D := hcop.dvd_of_dvd_mul_left (by
    rw [show (x * y) * (Q * D) = Q * (D * (x * y)) by ring]
    exact hrows)
  have hR : (x * y) ^ 2 < Q * D :=
    (shp_pair_sq_lt_rows hy).trans_le (Nat.le_of_dvd (Nat.mul_pos hQ hD) hd)
  have hs : Q * Q < Q * (E ^ 2 * D) := calc
    _ = Q ^ 2 := (pow_two _).symm
    _ < (E * (x * y)) ^ 2 := Nat.pow_lt_pow_left hbound two_ne_zero
    _ = E ^ 2 * (x * y) ^ 2 := by ring
    _ ≤ E ^ 2 * (Q * D) := Nat.mul_le_mul_left _ hR.le
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hs

private lemma shp_one_cross_bound {Q E D x y : ℕ} (hQ : 0 < Q) (hD : 0 < D)
    (hx : x.Prime) (hy : 0 < y) (hyx : y ∣ phi3 x) (hxy : ¬ x ∣ phi3 y)
    (hrows : phi3 x * phi3 y ∣ Q * (D * (x * y))) (hbound : Q < E * (x * y)) :
    Q < 3 * E ^ 4 * D ^ 3 := by
  have hd : phi3 x * phi3 y ∣ y * (Q * D) :=
    (shp_rows_coprime_left hx hxy).dvd_of_dvd_mul_left (by
      rw [show x * (y * (Q * D)) = Q * (D * (x * y)) by ring]
      exact hrows)
  have hs : y * (x ^ 2 * y) < y * (Q * D) := calc
    _ = (x * y) ^ 2 := by ring
    _ < phi3 x * phi3 y := shp_pair_sq_lt_rows hy
    _ ≤ _ := Nat.le_of_dvd (Nat.mul_pos hy (Nat.mul_pos hQ hD)) hd
  have hprod := Nat.lt_of_mul_lt_mul_left hs
  have hxx : x ≤ x ^ 2 := calc
    _ = x * 1 := (mul_one _).symm
    _ ≤ x * x := Nat.mul_le_mul_left _ hx.pos
    _ = _ := (pow_two _).symm
  have hx1 : 1 ≤ x ^ 2 := hx.pos.trans_le hxx
  have hyn : y ≤ 3 * x ^ 2 := calc
    _ ≤ phi3 x := Nat.le_of_dvd ((Nat.zero_le _).trans_lt (shp_sq_lt_row x)) hyx
    _ ≤ _ := by unfold phi3; omega
  have hR : (x * y) ^ 4 ≤ 3 * (x ^ 2 * y) ^ 3 := calc
    _ = (x ^ 4 * y ^ 3) * y := by ring
    _ ≤ (x ^ 4 * y ^ 3) * (3 * x ^ 2) := Nat.mul_le_mul_left _ hyn
    _ = _ := by ring
  have hcancel : Q ^ 3 * Q < Q ^ 3 * (3 * E ^ 4 * D ^ 3) := calc
    _ = Q ^ 4 := by ring
    _ < (E * (x * y)) ^ 4 := Nat.pow_lt_pow_left hbound (by decide)
    _ = E ^ 4 * (x * y) ^ 4 := by ring
    _ ≤ E ^ 4 * (3 * (x ^ 2 * y) ^ 3) := Nat.mul_le_mul_left _ hR
    _ ≤ E ^ 4 * (3 * (Q * D) ^ 3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod.le 3))
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hcancel

private lemma shp_mutual_side {q a D x y : ℕ} (hq : q.Prime) (hD : 0 < D) (hy : 0 < y)
    (hyx : y < 5 * x) (hqx : ¬ q ∣ phi3 x)
    (hrows : phi3 x * phi3 y ∣ q ^ a * (D * (x * y))) :
    x * y < 125 * D ^ 2 := by
  have hcop : Nat.Coprime (phi3 x) (q ^ a) := by
    simpa only [pow_one] using (hq.coprime_iff_not_dvd.mpr hqx).symm.pow 1 a
  have hd0 := hcop.dvd_of_dvd_mul_left ((dvd_mul_right (phi3 x) (phi3 y)).trans hrows)
  have hd : phi3 x ∣ D * y := (phi3_coprime_self x).dvd_of_dvd_mul_left (by
    rw [show x * (D * y) = D * (x * y) by ring]
    exact hd0)
  have hs : x * x < x * (5 * D) := calc
    _ = x ^ 2 := (pow_two _).symm
    _ < phi3 x := shp_sq_lt_row x
    _ ≤ D * y := Nat.le_of_dvd (Nat.mul_pos hD hy) hd
    _ < D * (5 * x) := Nat.mul_lt_mul_of_pos_left hyx hD
    _ = _ := by ring
  have hxD := Nat.lt_of_mul_lt_mul_left hs
  have hyD : y < 25 * D := calc
    _ < 5 * x := hyx
    _ ≤ 5 * (5 * D) := Nat.mul_le_mul_left _ hxD.le
    _ = _ := by ring
  calc
    _ < (5 * D) * y := Nat.mul_lt_mul_of_pos_right hxD hy
    _ ≤ (5 * D) * (25 * D) := Nat.mul_le_mul_left _ hyD.le
    _ = _ := by ring

private lemma shp_two_rows_bound {q a E D x y : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hE : 12 ≤ E) (hD : 3 ≤ D) (hx : x.Prime) (hy : y.Prime)
    (hrows : phi3 x * phi3 y ∣ q ^ a * (D * (x * y))) (hbound : q ^ a < E * (x * y)) :
    q ^ a < 3 * E ^ 4 * D ^ 3 := by
  have hQ := pow_pos hq.pos a
  have hDp : 0 < D := by omega
  have hswap : phi3 y * phi3 x ∣ q ^ a * (D * (y * x)) := by
    rw [mul_comm y x, mul_comm (phi3 y) (phi3 x)]
    exact hrows
  have hswapBound : q ^ a < E * (y * x) := by
    rw [mul_comm y x]
    exact hbound
  by_cases hyx : y ∣ phi3 x
  · by_cases hxy : x ∣ phi3 y
    · have hinv := invariant_of_dvd_phi3 hxy hyx
      have hgy : y < 5 * x := Nat.lt_of_mul_lt_mul_left (calc
        y * y = y ^ 2 := (pow_two _).symm
        _ < 5 * x * y := by omega
        _ = y * (5 * x) := by ring)
      have hgx : x < 5 * y := Nat.lt_of_mul_lt_mul_left (calc
        x * x = x ^ 2 := (pow_two _).symm
        _ < 5 * x * y := by omega
        _ = x * (5 * y) := by ring)
      have hR : x * y < 125 * D ^ 2 := by
        by_cases hqx : q ∣ phi3 x
        · have hqy : ¬ q ∣ phi3 y := by
            intro hqy
            rcases prime_dvd_phi3_pair_eq_three_or_seven hxy hyx hq hqx hqy with he | he <;>
              omega
          rw [mul_comm x y]
          exact shp_mutual_side hq hDp hx.pos hgx hqy hswap
        · exact shp_mutual_side hq hDp hy.pos hgy hqx hrows
      have hlarge : 125 ≤ 3 * E ^ 3 * D := calc
        _ ≤ 3 * (12 : ℕ) ^ 3 * 3 := by decide
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE 3)) hD
      calc
        q ^ a < E * (x * y) := hbound
        _ ≤ E * (125 * D ^ 2) := Nat.mul_le_mul_left _ hR.le
        _ = (E * D ^ 2) * 125 := by ring
        _ ≤ (E * D ^ 2) * (3 * E ^ 3 * D) := Nat.mul_le_mul_left _ hlarge
        _ = _ := by ring
    · exact shp_one_cross_bound hQ hDp hx hy.pos hyx hxy hrows hbound
  · by_cases hxy : x ∣ phi3 y
    · exact shp_one_cross_bound hQ hDp hy hx.pos hxy hyx hswap hswapBound
    · have hcopx := shp_rows_coprime_left hx hxy
      have hcopy : Nat.Coprime (phi3 x * phi3 y) y := by
        rw [mul_comm (phi3 x) (phi3 y)]
        exact shp_rows_coprime_left hy hyx
      exact (shp_no_cross_bound hQ hDp hy.pos (hcopx.mul_right hcopy) hrows hbound).trans_le
        (shp_small_bound (by omega) hDp)

/-- With at most two primes `r ≡ 1 mod 3` dividing `u` and not `b * h`,
`q ^ a < 1679616 * b ^ 31 * h ^ 29`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_receivers_card_le_two {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hR : (u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b)))).card ≤
      2) :
    q ^ a < 1679616 * b ^ 31 * (m / (u * b)) ^ 29 := by
  let k := m / (u * b)
  let c := b * k
  let E := 12 * b ^ 7 * k ^ 5
  let D := 3 * c * k ^ 2
  let F := u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ c)
  let S2 := (N.primeFactors.erase q).filter (fun r => N.factorization r = 2)
  change F.card ≤ 2 at hR
  change q ^ a < 1679616 * b ^ 31 * k ^ 29
  obtain ⟨hm, hqa, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hmul : m = u * c := shp_cofactor h hq hN hqm hT hu
  have huc : u * c ≠ 0 := hmul ▸ hm
  have hbk : b * k ≠ 0 := (mul_ne_zero_iff.mp huc).2
  have hb := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hbk).1
  have hk := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hbk).2
  have hE : 12 ≤ E := calc
    12 = 12 * 1 * 1 := by decide
    _ ≤ E := Nat.mul_le_mul (Nat.mul_le_mul_left _ (pow_pos hb 7)) (pow_pos hk 5)
  have hD : 3 ≤ D := calc
    3 = 3 * 1 * 1 := by decide
    _ ≤ D := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_pos hb hk)) (pow_pos hk 2)
  have htarget : 3 * E ^ 4 * D ^ 3 = 1679616 * b ^ 31 * k ^ 29 := by
    dsimp only [E, D, c]
    ring
  rw [← htarget]
  by_cases hs : F.card ≤ 1
  · have hbound : q ^ a < 432 * b ^ 15 * k ^ 13 :=
      special_pow_lt_of_receivers_card_le_one h hq hN hqm hT hu hs
    have heq : E ^ 2 * D = 432 * b ^ 15 * k ^ 13 := by
      dsimp only [E, D, c]
      ring
    rw [← heq] at hbound
    exact hbound.trans_le (shp_small_bound (by omega) (by omega))
  have hcard : F.card = 2 := by omega
  obtain ⟨x, y, hxy, hF⟩ := Finset.card_eq_two.mp hcard
  have hp (r : ℕ) (hr : r ∈ F) : r.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
  have hx := hp x (by rw [hF]; exact Finset.mem_insert_self _ _)
  have hy := hp y (by rw [hF]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hsub : F ⊆ S2 := shp_receivers_subset h hq hN hqm hu hmul
  have hrows : (∏ r ∈ F, phi3 r) ∣ q ^ a * (D * (∏ r ∈ F, r)) := by
    change (∏ r ∈ F, (r ^ 2 + r + 1)) ∣ _
    calc
      _ ∣ ∏ r ∈ S2, (r ^ 2 + r + 1) := shp_prod_dvd_prod hsub _
      _ ∣ q ^ a * (3 * c * (∏ r ∈ F, r) * k ^ 2) :=
        shp_rows_dvd_receivers h hq hN hqm hT hu
      _ = _ := by dsimp only [D]; ring
  have hbound : q ^ a < E * (∏ r ∈ F, r) :=
    special_pow_lt_of_receivers h hq hN hqm hT hu
  have hprod : (∏ r ∈ F, r) = x * y := by rw [hF, Finset.prod_pair hxy]
  rw [hprod] at hrows hbound
  rw [hF, Finset.prod_pair hxy] at hrows
  exact shp_two_rows_bound hq (mod_four_special h hq (hqa ▸ ha)).1 hE hD hx hy hrows hbound

/-- If `3` divides the Euler index at most twice, then `q ^ a < 1679616 * b ^ 31 * h ^ 29`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_eulerIndex_three_le_two {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u)
    (hJ : (eulerIndex q a m).factorization 3 ≤ 2) :
    q ^ a < 1679616 * b ^ 31 * (m / (u * b)) ^ 29 :=
  special_pow_lt_of_receivers_card_le_two h hq hN hqm hT hu
    ((card_receivers_le_eulerIndex h hq hN hqm hT hu).trans hJ)

/-- If `3` divides `N` at most twice, then `q ^ a < 1679616 * b ^ 31 * h ^ 29`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_three_factorization_le_two {N q a m b u : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (h3 : N.factorization 3 ≤ 2) :
    q ^ a < 1679616 * b ^ 31 * (m / (u * b)) ^ 29 :=
  special_pow_lt_of_eulerIndex_three_le_two h hq hN hqm hT hu
    ((eulerIndex_factorization_three_le h hq hN hqm).trans h3)

/-- On the branch `m ≤ q ^ a`, if `3` divides `N` at most twice, then
`q ^ a < 1679616 * 2 ^ 29 * b ^ 60`.
No published source was checked; novelty not verified. -/
theorem special_pow_lt_of_three_factorization_le_two_of_le_special_pow {N q a m b u : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hT : σ 1 (q ^ a) / 2 = b ^ 2 * u) (hu : Squarefree u) (h3 : N.factorization 3 ≤ 2)
    (hle : m ≤ q ^ a) :
    q ^ a < 1679616 * 2 ^ 29 * b ^ 60 := by
  have hquot := div_mul_lt_two_mul_of_le_special_pow h hq hN hqm hT hu hle
  calc
    q ^ a < 1679616 * b ^ 31 * (m / (u * b)) ^ 29 :=
      special_pow_lt_of_three_factorization_le_two h hq hN hqm hT hu h3
    _ ≤ 1679616 * b ^ 31 * (2 * b) ^ 29 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hquot.le 29)
    _ = _ := by ring

end OddPerfect

#print axioms OddPerfect.special_pow_lt_of_receivers_card_le_two
#print axioms OddPerfect.special_pow_lt_of_eulerIndex_three_le_two
#print axioms OddPerfect.special_pow_lt_of_three_factorization_le_two
#print axioms OddPerfect.special_pow_lt_of_three_factorization_le_two_of_le_special_pow
