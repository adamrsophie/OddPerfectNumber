import OddPerfect.PeelLayers

/-!
# The index core: the set of removed layers

Setting: `N = q^a m^2` odd perfect with special prime `q`, `D` the index core and
`c = v_q(σ(D))`. For an ordinary prime `p` with exponent `e`, write `e + 1 = t q^j` with `t`
prime to `q`. If `p^t ≡ 1` modulo `q`, the `j` numbers `p^(t q^k)`, `k < j`, are the layers of
`p`. Over all ordinary primes the layers form a set `L` of `a − c` numbers. Every layer is 1
modulo `2 q` and is a prime raised to an odd exponent (the exponent `e` is even, so `t` is
odd), and `D (∏ L)^(q − 1) ≤ m^2`. If `m ≤ q^a` then `q^c (∏ L)^(q − 1) < 2 q^(2a)`.

The module `PeelLayers` bounds the product of the layers from below by the ranked product of
the numbers `2 q i + 1`. The set itself is exposed here so that a sparser list of candidates
(prime powers with odd exponent) can be used. A general counting lemma is included: if every
member of a finite set `L` lies in a finite set `C` of positive numbers at most `M` or is at
least `M`, and `L` has at least as many members as `C`, then
`(∏ C) M^(|L| − |C|) ≤ ∏ L`. Statements about a hypothetical odd perfect number; nothing is
excluded. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma ils_inter_sdiff (S T : Finset ℕ) :
    (S ∩ T).card + (S \ T).card = S.card ∧
      (∏ x ∈ S ∩ T, x) * (∏ x ∈ S \ T, x) = ∏ x ∈ S, x := by
  have hd : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun x hi hs =>
    (Finset.mem_sdiff.mp hs).2 (Finset.mem_inter.mp hi).2
  have hu : (S ∩ T) ∪ (S \ T) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  constructor
  · rw [← Finset.card_union_of_disjoint hd, hu]
  · rw [← Finset.prod_union hd, hu]

/-- Suppose the candidates are positive and at most the cutoff, and a set with at least as
many members contains only candidates or numbers at least the cutoff. Its product bounds
the candidate product times the cutoff raised to the difference in cardinalities.
No published source was checked; novelty not verified. -/
theorem prod_mul_pow_card_sub_le_prod {C L : Finset ℕ} {M : ℕ}
    (hC : ∀ x ∈ C, 0 < x ∧ x ≤ M) (hL : ∀ x ∈ L, x ∈ C ∨ M ≤ x) (hb : C.card ≤ L.card) :
    (∏ x ∈ C, x) * M ^ (L.card - C.card) ≤ ∏ x ∈ L, x := by
  obtain ⟨hLc, hLp⟩ := ils_inter_sdiff L C
  obtain ⟨hCc, hCp⟩ := ils_inter_sdiff C L
  rw [Finset.inter_comm C L] at hCc hCp
  have hUpper : (∏ x ∈ C \ L, x) ≤ M ^ (C \ L).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun x hx => (hC x (Finset.mem_sdiff.mp hx).1).2
  have hLower : M ^ (L \ C).card ≤ ∏ x ∈ L \ C, x := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun x hx =>
      (hL x (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2
  have he : (C \ L).card + (L.card - C.card) = (L \ C).card := by omega
  calc
    _ = ((∏ x ∈ L ∩ C, x) * (∏ x ∈ C \ L, x)) * M ^ (L.card - C.card) := by rw [hCp]
    _ ≤ ((∏ x ∈ L ∩ C, x) * M ^ (C \ L).card) * M ^ (L.card - C.card) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hUpper)
    _ = (∏ x ∈ L ∩ C, x) * M ^ (L \ C).card := by rw [mul_assoc, ← pow_add, he]
    _ ≤ (∏ x ∈ L ∩ C, x) * (∏ x ∈ L \ C, x) := Nat.mul_le_mul_left _ hLower
    _ = _ := hLp

private lemma ils_mod_two_mul {q x : ℕ} (hq : 1 < q) (hqodd : q % 2 = 1)
    (hxodd : x % 2 = 1) (hm : x % q = 1) : x % (2 * q) = 1 := by
  let u := x / q
  have he : 1 + q * u = x := by simpa only [u, hm] using Nat.mod_add_div x q
  have hq' : q = 2 * (q / 2) + 1 := by omega
  have hx' : x = 1 + u + 2 * (q / 2 * u) := by
    calc
      x = 1 + q * u := he.symm
      _ = 1 + ((2 * (q / 2) + 1) * u) := by rw [← hq']
      _ = _ := by ring
  have hu : u = 2 * (u / 2) := by omega
  have hx : x = 1 + 2 * q * (u / 2) := by
    calc
      x = 1 + q * u := he.symm
      _ = 1 + q * (2 * (u / 2)) := by rw [← hu]
      _ = _ := by ring
  have hz : (2 * q * (u / 2)) % (2 * q) = 0 := Nat.mod_eq_zero_of_dvd ⟨_, rfl⟩
  rw [hx, Nat.add_mod, hz, add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hq (by omega : q ≤ 2 * q))

private lemma ils_geom_sum {q : ℕ} (hq : 0 < q) (j : ℕ) :
    (q - 1) * (∑ k ∈ Finset.range j, q ^ k) = q ^ j - 1 := by
  have h (n : ℕ) : (q - 1) * (∑ k ∈ Finset.range n, q ^ k) + 1 = q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
      calc
        _ = ((q - 1) + 1) * q ^ n := by ring
        _ = _ := by rw [Nat.sub_add_cancel hq, pow_succ, mul_comm]
  have hj := h j
  omega

private lemma ils_layer_finset {q : ℕ} (hq : q.Prime) (hqodd : Odd q) (s : Finset ℕ)
    (t j : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Odd p) (ht : ∀ p ∈ s, Odd (t p)) :
    ∃ L : Finset ℕ, L.card = (∑ p ∈ s, if p ^ t p % q = 1 then j p else 0) ∧
      (∀ x ∈ L, x % (2 * q) = 1 ∧ ∃ p ∈ s, ∃ k, Odd k ∧ x = p ^ k) ∧
      (∏ x ∈ L, x) ^ (q - 1) ≤ ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, by simp, by simp, by simp⟩
  | @insert p s hp ih =>
    have hps : p ∈ insert p s := Finset.mem_insert_self p s
    have hpp := hs p hps
    obtain ⟨L, hcard, hmem, hprod⟩ := ih
      (fun r hr => hs r (Finset.mem_insert_of_mem hr))
      (fun r hr => ht r (Finset.mem_insert_of_mem hr))
    have hkeep (x : ℕ) (hx : x ∈ L) :
        x % (2 * q) = 1 ∧ ∃ r ∈ insert p s, ∃ k, Odd k ∧ x = r ^ k := by
      obtain ⟨hm, r, hr, k, hk, he⟩ := hmem x hx
      exact ⟨hm, r, Finset.mem_insert_of_mem hr, k, hk, he⟩
    by_cases hm : p ^ t p % q = 1
    · have htp := ht p hps
      let y (k : ℕ) := (p ^ t p) ^ (q ^ k)
      let R := (Finset.range (j p)).image y
      have hinj : Set.InjOn y (↑(Finset.range (j p)) : Set ℕ) := by
        have hbase : 1 < p ^ t p := Nat.one_lt_pow htp.pos.ne' hpp.1.one_lt
        have hmono : StrictMono y := by
          intro k l hkl
          exact (Nat.pow_lt_pow_iff_right hbase).mpr
            ((Nat.pow_lt_pow_iff_right hq.one_lt).mpr hkl)
        intro k _ l _ he
        exact hmono.injective he
      have hdis : Disjoint L R := by
        refine Finset.disjoint_left.mpr ?_
        intro x hx hxR
        obtain ⟨_, r, hr, _, _, he⟩ := hmem x hx
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hxR
        have hd : p ∣ y k := (dvd_pow_self p htp.pos.ne').trans
          (dvd_pow_self _ (pow_ne_zero k hq.ne_zero))
        rw [hk, he] at hd
        have hrp := (hs r (Finset.mem_insert_of_mem hr)).1
        have hpr := (Nat.prime_dvd_prime_iff_eq hpp.1 hrp).mp (hpp.1.dvd_of_dvd_pow hd)
        exact hp (hpr.symm ▸ hr)
      have hRcard : R.card = j p := by
        change ((Finset.range (j p)).image y).card = j p
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      refine ⟨L ∪ R, ?_, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdis, hcard, hRcard, Finset.sum_insert hp,
          ite_eq_left hm, add_comm]
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hkeep x hx
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
          have hyo : y k % 2 = 1 :=
            Nat.odd_iff.mp ((hpp.2.pow : Odd (p ^ t p)).pow : Odd (y k))
          have hym : y k % q = 1 := by
            change (p ^ t p) ^ (q ^ k) % q = 1
            rw [Nat.pow_mod, hm, one_pow, Nat.mod_eq_of_lt hq.one_lt]
          refine ⟨ils_mod_two_mul hq.one_lt (Nat.odd_iff.mp hqodd) hyo hym,
            p, hps, t p * q ^ k, htp.mul (hqodd.pow : Odd (q ^ k)), ?_⟩
          exact (pow_mul p (t p) (q ^ k)).symm
      · have hRprod : (∏ x ∈ R, x) = ∏ k ∈ Finset.range (j p), y k := by
          change (∏ x ∈ (Finset.range (j p)).image y, x) = _
          rw [Finset.prod_image]
          intro k hk l hl he
          exact hinj hk hl he
        have hrow : (∏ k ∈ Finset.range (j p), y k) ^ (q - 1) =
            (p ^ t p) ^ (q ^ j p - 1) := by
          dsimp only [y]
          rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm _ (q - 1), ils_geom_sum hq.pos]
        rw [Finset.prod_union hdis, mul_pow, hRprod, hrow, Finset.prod_insert hp, mul_comm]
        exact Nat.mul_le_mul_left _ hprod
    · refine ⟨L, ?_, hkeep, ?_⟩
      · rw [hcard, Finset.sum_insert hp, ite_eq_right hm, zero_add]
      · rw [Finset.prod_insert hp]
        have hfactor : 1 ≤ (p ^ t p) ^ (q ^ j p - 1) := pow_pos (pow_pos hpp.1.pos _) _
        exact hprod.trans (by simpa only [one_mul] using Nat.mul_le_mul_right _ hfactor)

/-- The removed layers form a set whose cardinality is the special exponent minus the core
divisor sum valuation. Every layer is one modulo twice the special prime and is a prime
raised to an odd exponent. The square part bounds the core times the layer product raised
to one less than the special prime.
No published source was checked; novelty not verified. -/
theorem exists_layer_finset_indexCore {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    ∃ L : Finset ℕ, L.card = a - (σ 1 (indexCore N q)).factorization q ∧
      (∀ x ∈ L, x % (2 * q) = 1 ∧ ∃ p k, p.Prime ∧ Odd k ∧ x = p ^ k) ∧
      indexCore N q * (∏ x ∈ L, x) ^ (q - 1) ≤ m ^ 2 := by
  by_cases hq2 : q = 2
  · subst q
    have ha : a = 0 := by
      by_contra ha
      apply h.not_two_dvd
      rw [hN]
      exact (dvd_pow_self 2 ha).mul_right (m ^ 2)
    have hm : 0 < m ^ 2 :=
      Nat.pos_of_ne_zero (fun he => h.ne_zero (by rw [hN, he, mul_zero]))
    refine ⟨∅, by simp [ha], by simp, ?_⟩
    simpa only [Finset.prod_empty, one_pow, mul_one] using
      Nat.le_of_dvd hm (indexCore_dvd_sq h hq hN hqm)
  · let s := N.primeFactors.erase q
    let t (p : ℕ) := ordCompl[q] (N.factorization p + 1)
    let j (p : ℕ) := (N.factorization p + 1).factorization q
    have ht (p : ℕ) : 0 < t p := Nat.ordCompl_pos q (Nat.succ_ne_zero _)
    have hsplit : m ^ 2 = indexCore N q * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := by
      rw [sq_eq_ordinary_prod h hq hN hqm]
      unfold indexCore
      change (∏ p ∈ s, p ^ N.factorization p) =
        (∏ p ∈ s, p ^ (t p - 1)) * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hlen : N.factorization p + 1 = t p * q ^ j p := by
        change N.factorization p + 1 =
          ordCompl[q] (N.factorization p + 1) * q ^ (N.factorization p + 1).factorization q
        rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
      have hsum : (t p - 1) + t p * (q ^ j p - 1) + 1 = t p * q ^ j p := by
        calc
          _ = t p * ((q ^ j p - 1) + 1) := by
            rw [mul_add, mul_one]
            have := ht p
            omega
          _ = _ := by rw [Nat.sub_add_cancel (pow_pos hq.pos (j p))]
      have he : N.factorization p = (t p - 1) + t p * (q ^ j p - 1) := by omega
      conv_lhs => rw [he, pow_add, pow_mul]
    have hsub : a - (σ 1 (indexCore N q)).factorization q =
        ∑ p ∈ s, if p ^ t p % q = 1 then j p else 0 := by
      have he : a = (σ 1 (indexCore N q)).factorization q +
          ∑ p ∈ s, if p ^ t p % q = 1 then j p else 0 := by
        simpa only [activePrimes, Finset.sum_filter] using special_exponent_eq_add_sum h hq hN hqm
      omega
    have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ Odd p := by
      have hpN := (Finset.mem_erase.mp hp).2
      exact ⟨Nat.prime_of_mem_primeFactors hpN,
        h.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpN)⟩
    have hm0 : m ≠ 0 := fun hm => h.ne_zero (by simp [hN, hm])
    have htodd (p : ℕ) (hp : p ∈ s) : Odd (t p) := by
      have hpq := (Finset.mem_erase.mp hp).1
      have hev : Even (N.factorization p) := by
        rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm0),
          Finsupp.add_apply, hq.factorization_pow, Finsupp.single_apply,
          ite_eq_right (Ne.symm hpq), zero_add, Nat.factorization_pow, Finsupp.smul_apply,
          smul_eq_mul]
        exact even_two_mul _
      exact hev.add_one.of_dvd_nat (Nat.ordCompl_dvd _ q)
    obtain ⟨L, hcard, hmem, hprod⟩ := ils_layer_finset hq (hq.odd_of_ne_two hq2) s t j hs htodd
    refine ⟨L, hcard.trans hsub.symm, ?_, ?_⟩
    · intro x hx
      obtain ⟨hm, p, hp, k, hk, he⟩ := hmem x hx
      exact ⟨hm, p, k, (hs p hp).1, hk, he⟩
    · calc
        _ ≤ indexCore N q * ∏ p ∈ s, (p ^ t p) ^ (q ^ j p - 1) := Nat.mul_le_mul_left _ hprod
        _ = m ^ 2 := hsplit.symm

/-- If the square root of the square part is at most the special power, there is a layer set
whose size is the special exponent minus the core divisor sum valuation. Each layer is one
modulo twice the special prime and is a prime raised to an odd exponent. The special prime
raised to the core divisor sum valuation times the layer product raised to one less than
the special prime is less than twice the squared special power.
No published source was checked; novelty not verified. -/
theorem exists_layer_finset_lt_of_le_special_pow {N q a m : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a) :
    ∃ L : Finset ℕ, L.card = a - (σ 1 (indexCore N q)).factorization q ∧
      (∀ x ∈ L, x % (2 * q) = 1 ∧ ∃ p k, p.Prime ∧ Odd k ∧ x = p ^ k) ∧
      q ^ (σ 1 (indexCore N q)).factorization q * (∏ x ∈ L, x) ^ (q - 1) < 2 * q ^ (2 * a) := by
  obtain ⟨L, hcard, hmem, hmass⟩ := exists_layer_finset_indexCore h hq hN hqm
  refine ⟨L, hcard, hmem, ?_⟩
  let D := indexCore N q
  let c := (σ 1 D).factorization q
  let F := ∏ x ∈ L, x
  change q ^ c * F ^ (q - 1) < 2 * q ^ (2 * a)
  have hCpos := sigma_pos 1 _ (indexCore_ne_zero N q)
  have hqD : q ^ c < 2 * D :=
    (Nat.le_of_dvd hCpos (Nat.ordProj_dvd (σ 1 D) q)).trans_lt
      (sigma_indexCore_lt_two_mul h hq hN hqm)
  have hF : 0 < F := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun x hx => by
    intro h0
    have hm := (hmem x hx).1
    rw [h0, Nat.zero_mod] at hm
    exact zero_ne_one hm)
  have hbound : m ^ 2 ≤ q ^ (2 * a) := by
    rw [mul_comm 2 a, pow_mul]
    exact Nat.pow_le_pow_left hle 2
  calc
    _ < (2 * D) * F ^ (q - 1) := mul_lt_mul_of_pos_right hqD (pow_pos hF _)
    _ = 2 * (D * F ^ (q - 1)) := mul_assoc _ _ _
    _ ≤ 2 * q ^ (2 * a) := Nat.mul_le_mul_left 2 (hmass.trans hbound)

end OddPerfect

#print axioms OddPerfect.prod_mul_pow_card_sub_le_prod
#print axioms OddPerfect.exists_layer_finset_indexCore
#print axioms OddPerfect.exists_layer_finset_lt_of_le_special_pow
