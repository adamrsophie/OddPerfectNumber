import OddPerfect.SquareRowTable
import OddPerfect.SpecialPrime

/-!
# Square rows above a checked table

Setting: N = q^a m^2 odd perfect with special prime q, q minus 1 equal to three times a power
of two, and a table of the levels 1 to V accepted by the checker of `SquareRowTable`. If
m ≤ q^a, then some prime p with p^2 exactly dividing N has q^(V+1) dividing p^2 + p + 1. The
hypotheses are the facts a data module proves by evaluation: the kept roots of the table,
integer weights for them, a forced prime above a bound B for some of them, and a prime whose
row has no factor q and costs more than the weights of the remaining kept roots.

No special prime is excluded and q^a < m is not proved: the conclusion is a row above the
table. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect.SquareRowTable

private lemma sql_weight_cons (ws : List (ℕ × ℕ)) (x c p : ℕ) :
    weightOf ((x, c) :: ws) p = if p = x then c else weightOf ws p := by
  by_cases h : p = x
  · subst p
    unfold weightOf
    rw [List.lookup_cons]
    simp
  · simp only [h, ↓reduceIte]
    unfold weightOf
    rw [List.lookup_cons]
    split
    · rename_i hb
      exact False.elim (h (beq_iff_eq.mp hb))
    · rfl

/-- If every listed weight is at least one, so is the weight returned for any key.
No published source was checked; novelty not verified. -/
theorem one_le_weightOf {ws : List (ℕ × ℕ)} (hpos : ∀ e ∈ ws, 1 ≤ e.2) (p : ℕ) :
    1 ≤ weightOf ws p := by
  induction ws with
  | nil => exact le_rfl
  | cons e ws ih =>
    obtain ⟨x, c⟩ := e
    rw [sql_weight_cons]
    by_cases hp : p = x
    · simp only [hp, ↓reduceIte]
      exact hpos (x, c) (List.mem_cons.mpr (Or.inl rfl))
    · simp only [hp, ↓reduceIte]
      exact ih fun e he => hpos e (List.mem_cons.mpr (Or.inr he))

/-- A key absent from the list has weight one.
No published source was checked; novelty not verified. -/
theorem weightOf_eq_one_of_forall_ne {ws : List (ℕ × ℕ)} {p : ℕ} (h : ∀ e ∈ ws, e.1 ≠ p) :
    weightOf ws p = 1 := by
  induction ws with
  | nil => rfl
  | cons e ws ih =>
    obtain ⟨x, c⟩ := e
    have hp : p ≠ x := (h (x, c) (List.mem_cons.mpr (Or.inl rfl))).symm
    rw [sql_weight_cons]
    simp only [hp, ↓reduceIte]
    exact ih fun e he => h e (List.mem_cons.mpr (Or.inr he))

/-- A prime factor other than `q` has an even exponent of at least two in `q ^ a * m ^ 2`.
No published source was checked; novelty not verified. -/
theorem even_factorization_of_mem_erase {N q a m p : ℕ} (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hp : p ∈ N.primeFactors.erase q) :
    Even (N.factorization p) ∧ 2 ≤ N.factorization p := by
  obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
  obtain ⟨hpp, hpd, hN0⟩ := Nat.mem_primeFactors.mp hpN
  have hm : m ≠ 0 := by
    intro hm
    exact hN0 (by simp [hN, hm])
  have hqfac : q.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hd)
  have hfac : N.factorization p = 2 * m.factorization p := by
    rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
      Finsupp.smul_apply, hqfac]
    simp
  have hpos := (hpp.dvd_iff_one_le_factorization hN0).mp hpd
  exact ⟨⟨m.factorization p, by rw [hfac, two_mul]⟩, by omega⟩

private lemma sql_special_factorization {N q a m : ℕ} (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : N.factorization q = a := by
  have hm : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero q)
  rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
    Finsupp.smul_apply, hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqm]
  simp

/-- In this decomposition of an odd perfect number, the special exponent is odd.
No published source was checked; novelty not verified. -/
theorem odd_special_exponent {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : Odd a := by
  have hfac := sql_special_factorization hq hN hqm
  rw [← hfac]
  rcases Nat.even_or_odd (N.factorization q) with ⟨j, hj⟩ | ho
  · have ha : a = j + j := hfac.symm.trans hj
    exact absurd ⟨q ^ j * m, by rw [hN, ha]; ring⟩ (not_isSquare h)
  · exact ho

/-- Every odd prime divisor of the special prime plus one is an ordinary prime factor.
No published source was checked; novelty not verified. -/
theorem mem_erase_of_dvd_succ {N q a m t : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (ht : t.Prime) (ht2 : t ≠ 2)
    (htq : t ∣ q + 1) : t ∈ N.primeFactors.erase q := by
  have hqa := sql_special_factorization hq hN hqm
  have ha := odd_special_exponent h hq hN hqm
  obtain ⟨htN, hne⟩ := prime_dvd_of_dvd_succ_special h hq (hqa ▸ ha) ht ht2 htq
  exact Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨ht, htN, h.ne_zero⟩⟩

private lemma sql_sigma_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  calc
    (∑ i ∈ Finset.range (2 + 1), p ^ i) = 1 + p + p ^ 2 := by
      norm_num [Finset.sum_range_succ]
    _ = p ^ 2 + p + 1 := by ac_rfl

/-- A power of the special prime dividing an exact square row's divisor sum has exponent
at most the special exponent of the odd perfect number.
No published source was checked; novelty not verified. -/
theorem succ_le_special_exponent_of_square_row {N q a m p V : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hp : p.Prime)
    (he : N.factorization p = 2) (hd : q ^ (V + 1) ∣ p ^ 2 + p + 1) : V + 1 ≤ a := by
  have hqa := sql_special_factorization hq hN hqm
  have ha := odd_special_exponent h hq hN hqm
  have hq2 : q ≠ 2 := by
    rintro rfl
    apply h.not_two_dvd
    rw [hN]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by obtain ⟨j, hj⟩ := ha; omega)) _
  have hprod := pow_mul_sigma_dvd h hp
  rw [he] at hprod
  have hrow : σ 1 (p ^ 2) ∣ 2 * N := (dvd_mul_left _ _).trans hprod
  rw [sql_sigma_sq hp] at hrow
  have hcop : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr fun hqD =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqD)
  have hdiv := (hcop.pow_left (V + 1)).dvd_of_dvd_mul_left (hd.trans hrow)
  rw [← hqa]
  exact (hq.pow_dvd_iff_le_factorization h.ne_zero).mp hdiv

private lemma sql_two_not_dvd_square_row (p : ℕ) : ¬ 2 ∣ p ^ 2 + p + 1 := by
  have he : 2 ∣ p ^ 2 + p := by
    rw [show p ^ 2 + p = p * (p + 1) by ring]
    rcases Nat.even_or_odd p with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact dvd_mul_of_dvd_left (show 2 ∣ p from ⟨j, by omega⟩) _
    · exact dvd_mul_of_dvd_right (show 2 ∣ p + 1 from ⟨j + 1, by omega⟩) _
  intro hd
  exact (by decide : ¬ (2 : ℕ) ∣ 1) ((Nat.dvd_add_right he).mp hd)

/-- If the ordinary part's square root is at most the special prime power and the checked
table satisfies the weight and prime conditions, some exact square row sends more factors
of the special prime than the table has levels.
No published source was checked; novelty not verified. -/
theorem exists_square_row_above {N q a m k B V : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k * 3) (hle : m ≤ q ^ a)
    {tab : List (ℕ × ℕ × ℕ)} {kept inside weights insideWeights : List (ℕ × ℕ)}
    {forced : List (ℕ × ℕ × ℕ)}
    (htab : blockOK q [] tab = true) (hlen : tab.length = V)
    (hkept : keptRoots q [] tab = kept)
    (hw : ∀ e ∈ kept, q ^ (2 * e.1) ≤ weightOf weights e.2 * e.2 ^ 2)
    (hwcube : ∀ e ∈ weights, e.1 ^ 3 % q = 1) (hwpos : ∀ e ∈ weights, 1 ≤ e.2)
    (hB : (weights.map (fun e => max 1 e.2)).prod < (B + 1) ^ 2)
    (hforced : ∀ e ∈ forced, forcedOK q B (q ^ e.1) e.2.1 e.2.2 = true)
    (hsplit : ∀ e ∈ kept, e ∈ inside ∨ e ∈ forced.map (fun f => (f.1, f.2.1)))
    (hin : ∀ e ∈ inside, q ^ (2 * e.1) ≤ weightOf insideWeights e.2 * e.2 ^ 2)
    (hinpos : ∀ e ∈ insideWeights, 1 ≤ e.2)
    (hcost : ∃ s ∈ N.primeFactors.erase q, s ^ 3 % q ≠ 1 ∧ weightOf insideWeights s = 1 ∧
      (insideWeights.map (fun e => max 1 e.2)).prod < s ^ N.factorization s) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ q ^ (V + 1) ∣ p ^ 2 + p + 1 := by
  by_contra hex
  have hq3 : q ≠ 3 := by
    intro h3
    have hpow : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
    omega
  have hlosing (p : ℕ) (hp : p ∈ N.primeFactors.erase q)
      (hlt : p ^ N.factorization p <
        q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q)) :
      N.factorization p = 2 ∧ ((p ^ 2 + p + 1).factorization q, p) ∈ kept := by
    obtain ⟨he, hpv⟩ := square_row_of_pow_lt h hq hN hqm hk hp hlt
    have hpN := (Finset.mem_erase.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hpN
    have hv : (p ^ 2 + p + 1).factorization q ≤ V := by
      by_contra hleV
      have hd : q ^ (V + 1) ∣ p ^ 2 + p + 1 :=
        (hq.pow_dvd_iff_le_factorization (by omega : p ^ 2 + p + 1 ≠ 0)).mpr (by omega)
      exact hex ⟨p, hpN, he, hd⟩
    have hv0 : 0 < (p ^ 2 + p + 1).factorization q := by
      by_contra hn
      have hz : (p ^ 2 + p + 1).factorization q = 0 := by omega
      rw [hz, pow_zero] at hpv
      exact (not_lt_of_ge hpp.one_lt.le) hpv
    refine ⟨he, ?_⟩
    rw [← hkept]
    refine mem_keptRoots_of_blockOK hq hq3 htab hpp rfl hpv hv0 ?_
    change (p ^ 2 + p + 1).factorization q ≤ 0 + tab.length
    rw [zero_add, hlen]
    exact hv
  have hcontradiction {ws : List (ℕ × ℕ)} {s : ℕ}
      (hpos : ∀ e ∈ ws, 1 ≤ e.2)
      (hlose : ∀ p ∈ N.primeFactors.erase q, ∀ v, (v, p) ∈ kept → N.factorization p = 2 →
        q ^ (2 * v) ≤ weightOf ws p * p ^ 2)
      (hs : s ∈ N.primeFactors.erase q) (hcube : s ^ 3 % q ≠ 1) (hws : weightOf ws s = 1)
      (hlt : (ws.map (fun e => max 1 e.2)).prod < s ^ N.factorization s) : False := by
    have hrow (p : ℕ) (hp : p ∈ N.primeFactors.erase q) :
        q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q) ≤
          weightOf ws p * p ^ N.factorization p := by
      by_cases hpLt : p ^ N.factorization p <
          q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q)
      · obtain ⟨he, hm⟩ := hlosing p hp hpLt
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
        rw [he, sql_sigma_sq hpp]
        exact hlose p hp _ hm he
      · exact (le_of_not_gt hpLt).trans (by
          simpa only [one_mul] using Nat.mul_le_mul_right (p ^ N.factorization p)
            (one_le_weightOf hpos p))
    have hs0 := factorization_sigma_eq_zero_of_cube_ne_one hq hk
      (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hs).2) hcube
      (even_factorization_of_mem_erase hq hN hs).1
    exact (not_lt_of_ge hle)
      (special_pow_lt_of_weights h hq hN hqm (weightOf ws) hrow
        (prod_weightOf_le ws (N.primeFactors.erase q)) hs hs0 hws hlt)
  by_cases hactive : ∃ f ∈ forced, f.2.1 ∈ N.primeFactors ∧ N.factorization f.2.1 = 2
  · obtain ⟨f, hf, hx, he⟩ := hactive
    obtain ⟨s, hsp, hsB, hsq, hsd, hsc⟩ := exists_prime_of_forcedOK hq (hforced f hf)
    have hs2 : s ≠ 2 := fun heq => sql_two_not_dvd_square_row f.2.1 (heq ▸ hsd)
    have hsN := dvd_of_prime_dvd_square_row h (Nat.prime_of_mem_primeFactors hx) he hsp hs2 hsd
    have hs : s ∈ N.primeFactors.erase q :=
      Finset.mem_erase.mpr ⟨hsq, Nat.mem_primeFactors.mpr ⟨hsp, hsN, h.ne_zero⟩⟩
    have hws : weightOf weights s = 1 := by
      apply weightOf_eq_one_of_forall_ne
      intro e hew hes
      exact hsc (by simpa only [hes] using hwcube e hew)
    have hlt := hB.trans_le
      ((Nat.pow_le_pow_left (show B + 1 ≤ s by omega) 2).trans
        (Nat.pow_le_pow_right hsp.pos (even_factorization_of_mem_erase hq hN hs).2))
    exact hcontradiction hwpos (fun p _ v hm _ => hw (v, p) hm) hs hsc hws hlt
  · obtain ⟨s, hs, hsc, hws, hlt⟩ := hcost
    refine hcontradiction hinpos ?_ hs hsc hws hlt
    intro p hp v hm he
    rcases hsplit (v, p) hm with hinmem | hmap
    · exact hin (v, p) hinmem
    · obtain ⟨f, hf, hpair⟩ := List.mem_map.mp hmap
      have hfp : f.2.1 = p := congrArg Prod.snd hpair
      exfalso
      apply hactive
      refine ⟨f, hf, ?_⟩
      rw [hfp]
      exact ⟨(Finset.mem_erase.mp hp).2, he⟩

end OddPerfect.SquareRowTable

#print axioms OddPerfect.SquareRowTable.one_le_weightOf
#print axioms OddPerfect.SquareRowTable.weightOf_eq_one_of_forall_ne
#print axioms OddPerfect.SquareRowTable.even_factorization_of_mem_erase
#print axioms OddPerfect.SquareRowTable.odd_special_exponent
#print axioms OddPerfect.SquareRowTable.mem_erase_of_dvd_succ
#print axioms OddPerfect.SquareRowTable.succ_le_special_exponent_of_square_row
#print axioms OddPerfect.SquareRowTable.exists_square_row_above
