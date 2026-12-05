import OddPerfect.EulerProductGap

/-!
# A gap around 2 with exact components

Let q be a prime, q and a congruent to 1 modulo 4, X a finite set of odd primes other than q
with even exponents e p, and T a finite set of odd numbers t ≥ 3 outside X and other than q.
If no product σ(q^a)/q^a · ∏_{p ∈ S} σ(p^(e p))/p^(e p) over a subset S of X equals 2, then
σ(q^a)/q^a · ∏_{p ∈ X} σ(p^(e p))/p^(e p) · ∏_{t ∈ T} t/(t − 1)
differs from 2 by at least 1/(2 (12 n)^(2^n − 1)) whenever 2 |X| + |T| + 2 ≤ n. The bound does
not depend on a or on the exponents e p. It is far from sharp; its use is that it is explicit
and uniform in the exponents. A statement about rational numbers; no odd perfect number is
assumed. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private def ecg_prod (l : List (ℕ × ℕ)) : ℚ := (l.map fun x => (x.2 : ℚ) / x.1).prod

private abbrev ecg_I (p k : ℕ) : ℚ :=
  ((σ 1 (p ^ k) : ℕ) : ℚ) / ((p ^ k : ℕ) : ℚ)

private def ecg_pos (p : ℕ) : ℕ × ℕ := (p - 1, p)

private def ecg_neg (p k : ℕ) : ℕ × ℕ := (p ^ (k + 1), p ^ (k + 1) - 1)

private def ecg_comp (p k : ℕ) : List (ℕ × ℕ) := [ecg_pos p, ecg_neg p k]

private def ecg_good (x : ℕ × ℕ) : Prop := Odd x.2 ∧ x.1 + 1 = x.2 ∧ 2 ≤ x.1

private lemma ecg_prod_nil : ecg_prod [] = 1 := by simp [ecg_prod]

private lemma ecg_prod_cons (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    ecg_prod (x :: l) = (x.2 : ℚ) / x.1 * ecg_prod l := by
  simp [ecg_prod]

private lemma ecg_prod_append (l r : List (ℕ × ℕ)) :
    ecg_prod (l ++ r) = ecg_prod l * ecg_prod r := by
  simp only [ecg_prod, List.map_append, List.prod_append]

private lemma ecg_perm {l r : List (ℕ × ℕ)} (h : l.Perm r) : ecg_prod l = ecg_prod r := by
  unfold ecg_prod
  exact (h.map _).prod_eq

private lemma ecg_sigma_eq {p k : ℕ} (hp : p.Prime) :
    ecg_I p k = (p : ℚ) / ((p - 1 : ℕ) : ℚ) *
      (((p ^ (k + 1) - 1 : ℕ) : ℚ) / ((p ^ (k + 1) : ℕ) : ℚ)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have h1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℚ) ≠ 0 := by linarith
  change ((σ 1 (p ^ k) : ℕ) : ℚ) / ((p ^ k : ℕ) : ℚ) = _
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sub hp.one_le,
    Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
  push_cast
  rw [← geom_sum_mul (p : ℚ) (k + 1)]
  field_simp
  ring

private lemma ecg_prod_pair {p k : ℕ} (hp : p.Prime) (r : List (ℕ × ℕ)) :
    ecg_prod (ecg_pos p :: ecg_neg p k :: r) = ecg_I p k * ecg_prod r := by
  rw [ecg_prod_cons, ecg_prod_cons, ecg_sigma_eq hp]
  exact (mul_assoc _ _ _).symm

private lemma ecg_mul_den : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1 ≠ 0) →
    ecg_prod l * (((l.map Prod.fst).prod : ℕ) : ℚ) = (((l.map Prod.snd).prod : ℕ) : ℚ)
  | [], _ => by simp [ecg_prod]
  | x :: l, h => by
    have ih := ecg_mul_den l fun y hy => h y (List.mem_cons_of_mem x hy)
    have hx : ((x.1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h x (by simp)
    have e : (x.2 : ℚ) / x.1 * x.1 = x.2 := div_mul_cancel₀ _ hx
    simp only [ecg_prod_cons, List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [← ih]
    linear_combination (ecg_prod l * (((l.map Prod.fst).prod : ℕ) : ℚ)) * e

private lemma ecg_odd_prod : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, Odd x.2) →
    Odd (l.map Prod.snd).prod
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.prod_cons]
    exact (h x (by simp)).mul (ecg_odd_prod l fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma ecg_good_cons {x : ℕ × ℕ} {r : List (ℕ × ℕ)}
    (hx : ecg_good x) (hr : ∀ y ∈ r, ecg_good y) :
    ∀ y ∈ x :: r, ecg_good y := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hx
  · exact hr y hy

private lemma ecg_good_append {l r : List (ℕ × ℕ)}
    (hl : ∀ x ∈ l, ecg_good x) (hr : ∀ x ∈ r, ecg_good x) :
    ∀ x ∈ l ++ r, ecg_good x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hl x hx
  · exact hr x hx

private lemma ecg_frac_eq {A B : ℕ} (hB : B ≠ 0) {v : List (ℕ × ℕ)}
    (hv : ∀ x ∈ v, ecg_good x) (h : (A : ℚ) / B * ecg_prod v = 2) :
    A * (v.map Prod.snd).prod = 2 * B * (v.map Prod.fst).prod := by
  have hm := ecg_mul_den v (fun x hx => by have := (hv x hx).2.2; omega)
  have hB' : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have he : (A : ℚ) * ecg_prod v = 2 * B :=
    (div_eq_iff hB').mp (by rwa [← div_mul_eq_mul_div])
  have hr : (A : ℚ) * ((v.map Prod.snd).prod : ℕ) =
      2 * (B : ℚ) * ((v.map Prod.fst).prod : ℕ) := by
    rw [← hm, ← mul_assoc, he]
  exact_mod_cast hr

private lemma ecg_odd_ne {A B : ℕ} (hA : Odd A) (hB : B ≠ 0) {v : List (ℕ × ℕ)}
    (hv : ∀ x ∈ v, ecg_good x) : (A : ℚ) / B * ecg_prod v ≠ 2 := by
  intro h
  have hn := ecg_frac_eq hB hv h
  have ho := ecg_odd_prod v (fun x hx => (hv x hx).1)
  obtain ⟨j, hj⟩ := hA.mul ho
  rw [mul_assoc] at hn
  omega

private lemma ecg_even_den {v : List (ℕ × ℕ)} (hne : v ≠ [])
    (hv : ∀ x ∈ v, ecg_good x) : ∃ d, (v.map Prod.fst).prod = 2 * d := by
  cases v with
  | nil => exact (hne rfl).elim
  | cons x r =>
    obtain ⟨⟨j, hj⟩, hx, _⟩ := hv x (by simp)
    have hxe : x.1 = 2 * j := by omega
    rw [List.map_cons, List.prod_cons, hxe]
    exact ⟨j * (r.map Prod.fst).prod, mul_assoc _ _ _⟩

private lemma ecg_special_ne {q a A B : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (ha4 : a % 4 = 1) (hA : Odd A) (hB : B ≠ 0) {v : List (ℕ × ℕ)} (hne : v ≠ [])
    (hv : ∀ x ∈ v, ecg_good x) : ecg_I q a * ((A : ℚ) / B) * ecg_prod v ≠ 2 := by
  intro h
  have hf : (((σ 1 (q ^ a) * A : ℕ) : ℚ) / ((q ^ a * B : ℕ) : ℚ)) * ecg_prod v = 2 := by
    rw [Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
    exact h
  have hn := ecg_frac_eq (mul_ne_zero (pow_ne_zero a hq.ne_zero) hB) hv hf
  have hσ4 : σ 1 (q ^ a) % 4 = 2 := by
    rw [AbundancyGap.sigma_mod_four hq hq4]
    omega
  obtain ⟨d, hd⟩ := ecg_even_den hne hv
  obtain ⟨j, hj⟩ := hA.mul (ecg_odd_prod v (fun x hx => (hv x hx).1))
  let C := A * (v.map Prod.snd).prod
  have hC4 : C % 4 = 1 ∨ C % 4 = 3 := by dsimp only [C]; omega
  have hL4 : (σ 1 (q ^ a) * C) % 4 = 2 := by
    rw [Nat.mul_mod, hσ4]
    rcases hC4 with h4 | h4 <;> rw [h4]
  change (σ 1 (q ^ a) * (A * (v.map Prod.snd).prod)) % 4 = 2 at hL4
  rw [← mul_assoc, hn, hd,
    show 2 * (q ^ a * B) * (2 * d) = 4 * (q ^ a * B * d) by ring] at hL4
  omega

private lemma ecg_sigma_odd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : Even k) :
    Odd (σ 1 (p ^ k)) := by
  rw [Nat.odd_iff, sigma_one_apply_prime_pow hp, Finset.sum_nat_mod]
  have hpmod := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hterm : ∀ i ∈ Finset.range (k + 1), p ^ i % 2 = 1 := by
    intro i _
    rw [Nat.pow_mod, hpmod]
    simp
  rw [Finset.sum_congr rfl hterm]
  have hs : (∑ _i ∈ Finset.range (k + 1), (1 : ℕ)) = k + 1 := by simp
  rw [hs]
  obtain ⟨d, hd⟩ := hk
  omega

private lemma ecg_exact_prod (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ Even (e p)) :
    (∏ p ∈ S, ecg_I p (e p)) =
        ((∏ p ∈ S, σ 1 (p ^ e p) : ℕ) : ℚ) / ((∏ p ∈ S, p ^ e p : ℕ) : ℚ) ∧
      Odd (∏ p ∈ S, σ 1 (p ^ e p)) ∧ (∏ p ∈ S, p ^ e p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  · have hterm : ∀ p ∈ S, σ 1 (p ^ e p) % 2 = 1 := by
      intro p hp
      obtain ⟨hpp, hp2, hep⟩ := hS p hp
      exact Nat.odd_iff.mp (ecg_sigma_odd hpp hp2 hep)
    rw [Nat.odd_iff, Finset.prod_nat_mod, Finset.prod_congr rfl hterm]
    simp
  · rw [Finset.prod_ne_zero_iff]
    exact fun p hp => pow_ne_zero (e p) (hS p hp).1.ne_zero

private lemma ecg_prime_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le
  omega

private lemma ecg_pos_good {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ecg_good (ecg_pos p) := by
  have h3 := ecg_prime_three hp hp2
  exact ⟨hp.odd_of_ne_two hp2, by change p - 1 + 1 = p; omega,
    by change 2 ≤ p - 1; omega⟩

private lemma ecg_pos_inj {p r : ℕ} (h : ecg_pos p = ecg_pos r) : p = r :=
  congrArg Prod.snd h

private lemma ecg_pos_ne_neg {p : ℕ} (hp : 0 < p) (r k : ℕ) : ecg_pos p ≠ ecg_neg r k := by
  intro h
  have h1 : p - 1 = r ^ (k + 1) := congrArg Prod.fst h
  have h2 : p = r ^ (k + 1) - 1 := congrArg Prod.snd h
  omega

private lemma ecg_mem_tail {x y : ℕ × ℕ} {r : List (ℕ × ℕ)} (hne : x ≠ y)
    (h : x ∈ y :: r) : x ∈ r :=
  (List.mem_cons.1 h).resolve_left hne

private lemma ecg_sub_cases {x y : ℕ × ℕ} {s r : List (ℕ × ℕ)}
    (hsub : s.Sublist (x :: y :: r)) (hne : x ≠ y) (hnr : x ∉ r)
    (hcl : y ∈ s → x ∈ s) :
    s.Sublist r ∨ (∃ t, s = x :: t ∧ t.Sublist r) ∨
      ∃ t, s = x :: y :: t ∧ t.Sublist r := by
  rcases List.sublist_cons_iff.1 hsub with h | ⟨t, rfl, ht⟩
  · rcases List.sublist_cons_iff.1 h with hr | ⟨t, rfl, ht⟩
    · exact Or.inl hr
    · exact (hnr (ht.subset (ecg_mem_tail hne (hcl (by simp))))).elim
  · rcases List.sublist_cons_iff.1 ht with hr | ⟨u, rfl, hu⟩
    · exact Or.inr (Or.inl ⟨t, rfl, hr⟩)
    · exact Or.inr (Or.inr ⟨u, rfl, hu⟩)

private lemma ecg_sub_ne {q a : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (ha4 : a % 4 = 1)
    (X : Finset ℕ) (e : ℕ → ℕ)
    (hX : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ Even (e p))
    (hne : ∀ S ⊆ X, ecg_I q a * (∏ p ∈ S, ecg_I p (e p)) ≠ 2)
    (M : List (ℕ × ℕ)) (hM : ∀ x ∈ M, ecg_good x) (hMq : ecg_pos q ∉ M)
    (hMX : ∀ p ∈ X, ecg_pos p ∉ M)
    (K : List ℕ) (hK : K.Nodup) (hKX : ∀ p ∈ K, p ∈ X)
    (S : Finset ℕ) (hS : S ⊆ X) (hSK : ∀ p ∈ K, p ∉ S)
    (U : List (ℕ × ℕ)) (hU : ∀ x ∈ U, ecg_good x) (s : List (ℕ × ℕ))
    (hsub : s.Sublist (K.flatMap (fun p => ecg_comp p (e p)) ++
      ecg_pos q :: ecg_neg q a :: M))
    (hcl : ∀ p ∈ K, ecg_neg p (e p) ∈ s → ecg_pos p ∈ s)
    (hcq : ecg_neg q a ∈ s → ecg_pos q ∈ s) :
    (∏ p ∈ S, ecg_I p (e p)) * ecg_prod U * ecg_prod s ≠ 2 := by
  revert hK hKX S hS hSK U hU s hsub hcl hcq
  induction K with
  | nil =>
    intro _ _ S hS _ U hU s hsub _ hcq
    rw [List.flatMap_nil, List.nil_append] at hsub
    obtain ⟨hval, hA, hB⟩ := ecg_exact_prod S e (fun p hp =>
      let h := hX p (hS hp)
      ⟨h.1, h.2.1, h.2.2.2⟩)
    have hodd (r : List (ℕ × ℕ)) (hr : ∀ x ∈ r, ecg_good x) :
        (∏ p ∈ S, ecg_I p (e p)) * ecg_prod U * ecg_prod r ≠ 2 := by
      rw [hval, mul_assoc, ← ecg_prod_append]
      exact ecg_odd_ne hA hB (ecg_good_append hU hr)
    rcases ecg_sub_cases hsub (ecg_pos_ne_neg hq.pos q a) hMq hcq with
      hr | ⟨r, rfl, hr⟩ | ⟨r, rfl, hr⟩
    · exact hodd s fun x hx => hM x (hr.subset hx)
    · exact hodd _ (ecg_good_cons (ecg_pos_good hq (by omega)) (fun x hx => hM x (hr.subset hx)))
    · have hv : (∏ p ∈ S, ecg_I p (e p)) * ecg_prod U *
          ecg_prod (ecg_pos q :: ecg_neg q a :: r) =
          ecg_I q a * (∏ p ∈ S, ecg_I p (e p)) * ecg_prod (U ++ r) := by
        rw [ecg_prod_pair hq, ecg_prod_append]
        ring
      rw [hv]
      by_cases hemp : U ++ r = []
      · rw [hemp, ecg_prod_nil, mul_one]
        exact hne S hS
      · rw [hval]
        exact ecg_special_ne hq hq4 ha4 hA hB hemp
          (ecg_good_append hU (fun x hx => hM x (hr.subset hx)))
  | cons p K ih =>
    intro hK hKX S hS hSK U hU s hsub hcl hcq
    have hpX := hKX p (by simp)
    obtain ⟨hp, hp2, hpq, _⟩ := hX p hpX
    obtain ⟨hpK, hnod⟩ := List.nodup_cons.1 hK
    have hKX' : ∀ j ∈ K, j ∈ X := fun j hj => hKX j (List.mem_cons_of_mem p hj)
    have hSK' : ∀ j ∈ K, j ∉ S := fun j hj => hSK j (List.mem_cons_of_mem p hj)
    have hjp (j : ℕ) (hj : j ∈ K) : j ≠ p := fun he => hpK (he ▸ hj)
    have hpe := ecg_pos_ne_neg hp.pos p (e p)
    let R := K.flatMap (fun j => ecg_comp j (e j)) ++ ecg_pos q :: ecg_neg q a :: M
    have hpR : ecg_pos p ∉ R := by
      intro hm
      change ecg_pos p ∈ K.flatMap (fun j => ecg_comp j (e j)) ++
        ecg_pos q :: ecg_neg q a :: M at hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨j, hj, hjm⟩ := List.mem_flatMap.1 hm
        simp only [ecg_comp, List.mem_cons, List.not_mem_nil, or_false] at hjm
        rcases hjm with he | he
        · exact hjp j hj (ecg_pos_inj he.symm)
        · exact ecg_pos_ne_neg hp.pos j (e j) he
      · simp only [List.mem_cons] at hm
        rcases hm with he | he | hm
        · exact hpq (ecg_pos_inj he)
        · exact ecg_pos_ne_neg hp.pos q a he
        · exact hMX p hpX hm
    rw [List.flatMap_cons] at hsub
    change s.Sublist (ecg_pos p :: ecg_neg p (e p) :: R) at hsub
    rcases ecg_sub_cases hsub hpe hpR (hcl p (by simp)) with
      hr | ⟨r, rfl, hr⟩ | ⟨r, rfl, hr⟩
    · exact ih hnod hKX' S hS hSK' U hU s hr
        (fun j hj => hcl j (List.mem_cons_of_mem p hj)) hcq
    · have h := ih hnod hKX' S hS hSK' (ecg_pos p :: U)
          (ecg_good_cons (ecg_pos_good hp hp2) hU) r hr
          (fun j hj hm => ecg_mem_tail (fun he => hjp j hj (ecg_pos_inj he))
            (hcl j (List.mem_cons_of_mem p hj) (List.mem_cons_of_mem _ hm)))
          (fun hm => ecg_mem_tail (fun he => hpq (ecg_pos_inj he).symm)
            (hcq (List.mem_cons_of_mem _ hm)))
      rw [ecg_prod_cons] at h ⊢
      convert h using 1
      ring
    · have hpS := hSK p (by simp)
      have hins : ∀ j ∈ K, j ∉ insert p S := by
        intro j hj hm
        rcases Finset.mem_insert.1 hm with he | hm
        · exact hjp j hj he
        · exact hSK' j hj hm
      have htail {j : ℕ} (hj : 0 < j) (hjp' : j ≠ p)
          (hm : ecg_pos j ∈ ecg_pos p :: ecg_neg p (e p) :: r) : ecg_pos j ∈ r :=
        ecg_mem_tail (ecg_pos_ne_neg hj p (e p))
          (ecg_mem_tail (fun he => hjp' (ecg_pos_inj he)) hm)
      have h := ih hnod hKX' (insert p S) (Finset.insert_subset hpX hS) hins U hU r hr
          (fun j hj hm => htail (hX j (hKX' j hj)).1.pos (hjp j hj)
            (hcl j (List.mem_cons_of_mem p hj)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))
          (fun hm => htail hq.pos hpq.symm
            (hcq (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))
      rw [Finset.prod_insert hpS] at h
      rw [ecg_prod_pair hp]
      convert h using 1
      ring

private lemma ecg_memM (T : Finset ℕ) (hT : ∀ t ∈ T, 3 ≤ t ∧ Odd t) :
    ∀ x ∈ T.toList.map ecg_pos, ecg_good x := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h3, hodd⟩ := hT t (Finset.mem_toList.1 ht)
  exact ⟨hodd, by change t - 1 + 1 = t; omega, by change 2 ≤ t - 1; omega⟩

private lemma ecg_prodM (T : Finset ℕ) (hT : ∀ t ∈ T, 3 ≤ t) :
    ecg_prod (T.toList.map ecg_pos) = ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) := by
  unfold ecg_prod
  rw [List.map_map, Finset.prod_map_toList]
  refine Finset.prod_congr rfl fun t ht => ?_
  have h1 : 1 ≤ t := by have := hT t ht; omega
  show (t : ℚ) / ((t - 1 : ℕ) : ℚ) = _
  rw [Nat.cast_sub h1, Nat.cast_one]

private lemma ecg_blocks_prod (e : ℕ → ℕ) (K : List ℕ) (hK : ∀ p ∈ K, p.Prime) :
    ecg_prod (K.flatMap (fun p => ecg_comp p (e p))) =
      (K.map (fun p => ecg_I p (e p))).prod := by
  induction K with
  | nil => rfl
  | cons p K ih =>
    rw [List.flatMap_cons, List.map_cons, List.prod_cons]
    change ecg_prod (ecg_pos p :: ecg_neg p (e p) :: K.flatMap (fun j => ecg_comp j (e j))) = _
    rw [ecg_prod_pair (hK p (by simp)), ih (fun j hj => hK j (List.mem_cons_of_mem p hj))]

private lemma ecg_blocks_length (e : ℕ → ℕ) (K : List ℕ) :
    (K.flatMap (fun p => ecg_comp p (e p))).length = 2 * K.length := by
  induction K with
  | nil => rfl
  | cons p K ih =>
    rw [List.flatMap_cons, List.length_append]
    change 2 + (K.flatMap (fun j => ecg_comp j (e j))).length = 2 * (K.length + 1)
    omega

private lemma ecg_good_shape {x : ℕ × ℕ} (h : ecg_good x) :
    2 ≤ x.1 ∧ (x.2 = x.1 + 1 ∨ x.2 + 1 = x.1) :=
  ⟨h.2.2, Or.inl h.2.1.symm⟩

private lemma ecg_pow_le {p k : ℕ} : p ≤ p ^ (k + 1) := Nat.le_self_pow (by omega) p

private lemma ecg_neg_shape {p k : ℕ} (hp : 3 ≤ p) :
    2 ≤ (ecg_neg p k).1 ∧ ((ecg_neg p k).2 = (ecg_neg p k).1 + 1 ∨
      (ecg_neg p k).2 + 1 = (ecg_neg p k).1) := by
  have hw := ecg_pow_le (p := p) (k := k)
  exact ⟨by change 2 ≤ p ^ (k + 1); omega,
    Or.inr (by change p ^ (k + 1) - 1 + 1 = p ^ (k + 1); omega)⟩

private lemma ecg_pos_lt_neg {p k : ℕ} (hp : 0 < p) : (ecg_pos p).1 < (ecg_neg p k).1 := by
  have hw := ecg_pow_le (p := p) (k := k)
  change p - 1 < p ^ (k + 1)
  omega

/-- The exact abundancy factors at the special prime and the ordinary primes, multiplied by
the ratios from the remaining odd integers, differ from 2 by at least
`1 / (2 (12 n)^(2^n − 1))` under the stated cardinality and subset hypotheses.
The bound is uniform in the exponents. No published source was checked; novelty not verified. -/
theorem inv_le_abs_two_sub_special_mul_exact_mul_prod {q a n : ℕ} (hq : q.Prime)
    (hq4 : q % 4 = 1) (ha4 : a % 4 = 1) (X T : Finset ℕ) (e : ℕ → ℕ)
    (hX : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ Even (e p))
    (hT : ∀ t ∈ T, 3 ≤ t ∧ Odd t ∧ t ≠ q ∧ t ∉ X)
    (hne : ∀ S ⊆ X, ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
      ∏ p ∈ S, (((σ 1 (p ^ e p) : ℕ) : ℚ) / ((p ^ e p : ℕ) : ℚ)) ≠ 2)
    (hn : 2 * X.card + T.card + 2 ≤ n) :
    1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤
      |2 - ((σ 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
        (∏ p ∈ X, (((σ 1 (p ^ e p) : ℕ) : ℚ) / ((p ^ e p : ℕ) : ℚ))) *
        ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))| := by
  let K := X.toList
  let M := T.toList.map ecg_pos
  let L := K.flatMap (fun p => ecg_comp p (e p)) ++ ecg_pos q :: ecg_neg q a :: M
  have hKX : ∀ p ∈ K, p ∈ X := fun _ hp => Finset.mem_toList.1 hp
  have hq2 : q ≠ 2 := by omega
  have hM : ∀ x ∈ M, ecg_good x := ecg_memM T (fun t ht => ⟨(hT t ht).1, (hT t ht).2.1⟩)
  have hMq : ecg_pos q ∉ M := by
    intro hm
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hm
    exact (hT t (Finset.mem_toList.1 ht)).2.2.1 (ecg_pos_inj he)
  have hMX : ∀ p ∈ X, ecg_pos p ∉ M := by
    intro p hp hm
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hm
    have hep : t = p := ecg_pos_inj he
    exact (hT t (Finset.mem_toList.1 ht)).2.2.2 (hep.symm ▸ hp)
  have hKval := ecg_blocks_prod e K (fun p hp => (hX p (hKX p hp)).1)
  change ecg_prod (K.flatMap (fun p => ecg_comp p (e p))) =
    (X.toList.map (fun p => ecg_I p (e p))).prod at hKval
  rw [Finset.prod_map_toList] at hKval
  have hMval : ecg_prod M = ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) :=
    ecg_prodM T (fun t ht => (hT t ht).1)
  have hval : ecg_I q a * (∏ p ∈ X, ecg_I p (e p)) *
      (∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))) = ecg_prod L := by
    change _ = ecg_prod (K.flatMap (fun p => ecg_comp p (e p)) ++
      ecg_pos q :: ecg_neg q a :: M)
    rw [ecg_prod_append, hKval, ecg_prod_pair hq, hMval]
    ring
  change _ ≤ |2 - ecg_I q a * (∏ p ∈ X, ecg_I p (e p)) *
    (∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)))|
  rw [hval]
  change _ ≤ |2 - (L.map fun x => (x.2 : ℚ) / x.1).prod|
  apply inv_le_abs_two_sub_list_prod n (by omega) L
  · intro x hx
    change x ∈ K.flatMap (fun p => ecg_comp p (e p)) ++ ecg_pos q :: ecg_neg q a :: M at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨hpp, hp2, _, _⟩ := hX p (hKX p hp)
      simp only [ecg_comp, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ecg_good_shape (ecg_pos_good hpp hp2)
      · exact ecg_neg_shape (ecg_prime_three hpp hp2)
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ecg_good_shape (ecg_pos_good hq hq2)
      · exact ecg_neg_shape (ecg_prime_three hq hq2)
      · exact ecg_good_shape (hM x hx)
  · change (K.flatMap (fun p => ecg_comp p (e p)) ++
      ecg_pos q :: ecg_neg q a :: M).length ≤ n
    rw [List.length_append, ecg_blocks_length]
    change 2 * X.toList.length + ((T.toList.map ecg_pos).length + 1 + 1) ≤ n
    rw [List.length_map, Finset.length_toList, Finset.length_toList]
    omega
  · intro s hs hcl
    obtain ⟨s', hps, hsub⟩ := hs
    change ecg_prod s ≠ 2
    rw [← ecg_perm hps]
    have hc (x y : ℕ × ℕ) (hx : x ∈ L) (hy : y ∈ s') (hxy : x.1 < y.1) : x ∈ s' :=
      hps.mem_iff.2 (hcl x hx y (hps.mem_iff.1 hy) hxy)
    have hordinary : ∀ p ∈ K, ecg_neg p (e p) ∈ s' → ecg_pos p ∈ s' := by
      intro p hp hn'
      have hx : ecg_pos p ∈ L := by
        change ecg_pos p ∈ K.flatMap (fun j => ecg_comp j (e j)) ++
          ecg_pos q :: ecg_neg q a :: M
        exact List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨p, hp, by simp [ecg_comp]⟩))
      exact hc _ _ hx hn' (ecg_pos_lt_neg (hX p (hKX p hp)).1.pos)
    have hspecial : ecg_neg q a ∈ s' → ecg_pos q ∈ s' := by
      intro h
      have hx : ecg_pos q ∈ L := by simp [L]
      exact hc _ _ hx h (ecg_pos_lt_neg hq.pos)
    have h := ecg_sub_ne hq hq4 ha4 X e hX hne M hM hMq hMX K
      X.nodup_toList hKX ∅ (Finset.empty_subset X) (by simp) [] (by simp) s'
      hsub hordinary hspecial
    rw [Finset.prod_empty, ecg_prod_nil, mul_one, one_mul] at h
    exact h

end OddPerfect

#print axioms OddPerfect.inv_le_abs_two_sub_special_mul_exact_mul_prod
