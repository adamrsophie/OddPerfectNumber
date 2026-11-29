import OddPerfect.SmallPrimes
import OddPerfect.SmallestPrime
import OddPerfect.Euler

/-!
# Abundancy contradictions from a short list of allowed primes

Write `f(p) = p / (p - 1)`. For an odd perfect number `N = q ^ a m ^ 2` with special prime
`q > 100`, the identity `σ(N)/N = 2` and `σ(N)/N < ∏_{p ∣ N} f(p)` give
`2 < f(q) ∏_O f ≤ (100/99) ∏_O f`, where `O` is the set of ordinary prime factors (those other
than `q`).

* `prod_div_sub_one_le_of_bound`: the exchange lemma with a bound `X`. If every element of `H`
  lies in `[2, X]`, every element of `S` is at least `2` and either lies in `H` or exceeds `X`,
  and `|S| ≤ |H|`, then `∏_S f ≤ ∏_H f`. A corollary of the landed
  `prod_div_sub_one_le_of_exchange`.
* `false_of_allowed_list`: if every ordinary prime satisfies a predicate `ok`, a duplicate free
  list `H` of numbers in `[2, X]` contains every prime `p ≤ X` with `ok p`, `ω(N) - 1 ≤ |H|`,
  and `100 ∏_H h < 2 · 99 ∏_H (h - 1)`, then there is a contradiction.
* `false_of_two_small`: if every ordinary prime is `s1`, `s2` or at least `X`, with
  `2 ≤ s1 < s2 < X`, `ω(N) - 1 ≤ c + 2`, and
  `100 s1 s2 X ^ c < 2 · 99 (s1 - 1)(s2 - 1)(X - 1) ^ c`, then there is a contradiction.

These are statements about any odd perfect number with the stated hypotheses; nothing is
excluded by them alone. The special exponent and the number of prime factors stay unbounded in
general.

Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect

private theorem allowed_g_one_le {x : ℕ} (hx : 2 ≤ x) : (1 : ℚ) ≤ (x : ℚ) / (x - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  rw [le_div_iff₀ (by linarith)]; linarith

private theorem allowed_g_anti {m x : ℕ} (hm : 2 ≤ m) (hx : m ≤ x) :
    (x : ℚ) / (x - 1) ≤ (m : ℚ) / (m - 1) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hx' : (m : ℚ) ≤ x := by exact_mod_cast hx
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem allowed_list_prod_div (l : List ℕ) (hl : ∀ t ∈ l, 1 ≤ t) :
    (l.map fun t : ℕ => (t : ℚ) / (t - 1)).prod =
      (l.prod : ℚ) / ((l.map (· - 1)).prod : ℕ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    simp only [List.map_cons, List.prod_cons]
    rw [ih (fun t ht => hl t (by simp [ht]))]
    push_cast [Nat.cast_sub ha]
    rw [div_mul_div_comm]

/-- **Exchange lemma with a bound.** Let `S`, `H` be finite sets of integers, every element of
`H` in `[2, X]`, every element of `S` at least `2` and either in `H` or above `X`, and
`|S| ≤ |H|`. Then `∏_{s ∈ S} s/(s - 1) ≤ ∏_{h ∈ H} h/(h - 1)`. -/
theorem prod_div_sub_one_le_of_bound {S H : Finset ℕ} {X : ℕ} (hS : ∀ s ∈ S, 2 ≤ s)
    (hH : ∀ t ∈ H, 2 ≤ t ∧ t ≤ X) (hSH : ∀ s ∈ S, s ∈ H ∨ X < s) (hcard : S.card ≤ H.card) :
    ∏ s ∈ S, (s : ℚ) / (s - 1) ≤ ∏ t ∈ H, (t : ℚ) / (t - 1) := by
  refine prod_div_sub_one_le_of_exchange hS (fun t ht => (hH t ht).1) ?_ hcard
  intro s hs hsH t ht
  rcases hSH s hs with h | h
  · exact absurd h hsH
  · exact (hH t ht).2.trans h.le

/-- The special prime of an odd perfect number `N = q ^ a m ^ 2` divides `N`. -/
private theorem allowed_q_mem {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) : q ∈ N.primeFactors := by
  have ha : a ≠ 0 := by
    rintro rfl
    apply OddPerfect.not_isSquare h
    exact ⟨m, by rw [hN]; ring⟩
  refine Nat.mem_primeFactors.mpr ⟨hq, ?_, h.pos.ne'⟩
  rw [hN]
  exact dvd_mul_of_dvd_left (dvd_pow_self q ha) _

/-- The first step of both contradictions: `2 < (100/99) ∏_O p/(p - 1)`, with `O` the prime
factors other than the special prime `q > 100`. -/
private theorem allowed_two_lt {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hq100 : 100 < q) :
    (2 : ℚ) < 100 / 99 * ∏ p ∈ N.primeFactors.erase q, (p : ℚ) / (p - 1) := by
  have hmem := allowed_q_mem h hq hN
  have h2 := two_lt_prod_primeFactors h
  rw [← Finset.mul_prod_erase _ _ hmem] at h2
  have hfq : (q : ℚ) / (q - 1) ≤ 100 / 99 := by
    have := allowed_g_anti (m := 100) (x := q) (by norm_num) hq100.le
    norm_num at this ⊢
    exact this
  have hO : 0 ≤ ∏ p ∈ N.primeFactors.erase q, (p : ℚ) / (p - 1) :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (allowed_g_one_le
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le)
  exact h2.trans_le (mul_le_mul_of_nonneg_right hfq hO)

/-- **Contradiction from a complete list of allowed primes.** Let `N = q ^ a m ^ 2` be odd
perfect with special prime `q > 100`. If every prime factor other than `q` satisfies `ok`, a
duplicate free list `H` of numbers in `[2, X]` contains every prime `p ≤ X` with `ok p`, the
number of prime factors other than `q` is at most the length of `H`, and
`100 ∏_H h < 2 · 99 ∏_H (h - 1)`, then there is a contradiction. The elements of `H` need not be
prime. This is a statement about any odd perfect number with these hypotheses; nothing is
excluded by it alone. Restricted result; no published source was checked; novelty not
verified. -/
theorem false_of_allowed_list {N q a m X : ℕ} {ok : ℕ → Prop} {H : List ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hq100 : 100 < q) (hok : ∀ p ∈ N.primeFactors, p ≠ q → ok p)
    (hH : H.Nodup ∧ ∀ x ∈ H, 2 ≤ x ∧ x ≤ X)
    (hcomplete : ∀ p, p.Prime → p ≤ X → ok p → p ∈ H)
    (hcard : N.primeFactors.card - 1 ≤ H.length)
    (hprod : 100 * H.prod < 2 * 99 * (H.map fun x => x - 1).prod) : False := by
  have h2 := allowed_two_lt h hq hN hq100
  have hmem := allowed_q_mem h hq hN
  have hex : ∏ p ∈ N.primeFactors.erase q, (p : ℚ) / (p - 1) ≤
      ∏ t ∈ H.toFinset, (t : ℚ) / (t - 1) := by
    refine prod_div_sub_one_le_of_bound (X := X) ?_ ?_ ?_ ?_
    · intro s hs
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hs)).two_le
    · intro t ht
      exact hH.2 t (List.mem_toFinset.mp ht)
    · intro s hs
      have hsP := Finset.mem_of_mem_erase hs
      have hsq := Finset.ne_of_mem_erase hs
      rcases le_or_gt s X with hle | hlt
      · exact Or.inl (List.mem_toFinset.mpr
          (hcomplete s (Nat.prime_of_mem_primeFactors hsP) hle (hok s hsP hsq)))
      · exact Or.inr hlt
    · rw [Finset.card_erase_of_mem hmem, List.toFinset_card_of_nodup hH.1]
      exact hcard
  have hlist : ∏ t ∈ H.toFinset, (t : ℚ) / (t - 1) =
      (H.prod : ℚ) / ((H.map (· - 1)).prod : ℕ) := by
    rw [List.prod_toFinset _ hH.1]
    exact allowed_list_prod_div H (fun t ht => (hH.2 t ht).1.trans' (by norm_num))
  rw [hlist] at hex
  have hBpos : (0 : ℚ) < (((H.map (· - 1)).prod : ℕ) : ℚ) := by
    have : 0 < (H.map (· - 1)).prod := List.prod_pos (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have := (hH.2 t ht).1; omega)
    exact_mod_cast this
  have hprodQ : ((100 * H.prod : ℕ) : ℚ) < ((2 * 99 * (H.map fun x => x - 1).prod : ℕ) : ℚ) := by
    exact_mod_cast hprod
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hprodQ
  have hratio : (H.prod : ℚ) / ((H.map (· - 1)).prod : ℕ) < 198 / 100 := by
    rw [div_lt_iff₀ hBpos]
    linarith
  linarith

/-- **Contradiction from two small primes.** Let `N = q ^ a m ^ 2` be odd perfect with special
prime `q > 100`. If every prime factor other than `q` is `s1`, `s2` or at least `X`, where
`2 ≤ s1 < s2 < X`, the number of prime factors other than `q` is at most `c + 2`, and
`100 s1 s2 X ^ c < 2 · 99 (s1 - 1)(s2 - 1)(X - 1) ^ c`, then there is a contradiction. This is a
statement about any odd perfect number with these hypotheses; nothing is excluded by it alone.
Restricted result; no published source was checked; novelty not verified. -/
theorem false_of_two_small {N q a m X c s1 s2 : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hq100 : 100 < q) (hs1 : 2 ≤ s1) (hs12 : s1 < s2) (hs2X : s2 < X)
    (hsmall : ∀ p ∈ N.primeFactors, p ≠ q → p = s1 ∨ p = s2 ∨ X ≤ p)
    (hcard : N.primeFactors.card - 1 ≤ c + 2)
    (hnum : 100 * s1 * s2 * X ^ c < 2 * 99 * (s1 - 1) * (s2 - 1) * (X - 1) ^ c) : False := by
  have h2 := allowed_two_lt h hq hN hq100
  have hmem := allowed_q_mem h hq hN
  set T : Finset ℕ := insert s1 (insert s2 (Finset.Ico X (X + c))) with hT
  have hs2T : s2 ∉ Finset.Ico X (X + c) := by
    rw [Finset.mem_Ico]; omega
  have hs1T : s1 ∉ insert s2 (Finset.Ico X (X + c)) := by
    rw [Finset.mem_insert, Finset.mem_Ico]; omega
  have hTcard : T.card = c + 2 := by
    rw [hT, Finset.card_insert_of_notMem hs1T, Finset.card_insert_of_notMem hs2T,
      Nat.card_Ico]
    omega
  have hex : ∏ p ∈ N.primeFactors.erase q, (p : ℚ) / (p - 1) ≤ ∏ t ∈ T, (t : ℚ) / (t - 1) := by
    refine prod_div_sub_one_le_of_exchange ?_ ?_ ?_ ?_
    · intro s hs
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hs)).two_le
    · intro t ht
      rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_Ico] at ht
      omega
    · intro s hs hsT t ht
      have hsP := Finset.mem_of_mem_erase hs
      have hsq := Finset.ne_of_mem_erase hs
      rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_Ico] at hsT ht
      have := hsmall s hsP hsq
      omega
    · rw [Finset.card_erase_of_mem hmem, hTcard]
      exact hcard
  have hX2 : 2 ≤ X := by omega
  have hIco : ∏ x ∈ Finset.Ico X (X + c), (x : ℚ) / (x - 1) ≤ ((X : ℚ) / (X - 1)) ^ c := by
    calc ∏ x ∈ Finset.Ico X (X + c), (x : ℚ) / (x - 1)
        ≤ ∏ _x ∈ Finset.Ico X (X + c), (X : ℚ) / (X - 1) := by
          apply Finset.prod_le_prod₀
          · intro x hx
            exact zero_le_one.trans (allowed_g_one_le (hX2.trans (Finset.mem_Ico.mp hx).1))
          · intro x hx
            exact allowed_g_anti hX2 (Finset.mem_Ico.mp hx).1
      _ = ((X : ℚ) / (X - 1)) ^ c := by
          rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hTprod : ∏ t ∈ T, (t : ℚ) / (t - 1) ≤
      (s1 : ℚ) / (s1 - 1) * ((s2 : ℚ) / (s2 - 1) * ((X : ℚ) / (X - 1)) ^ c) := by
    rw [hT, Finset.prod_insert hs1T, Finset.prod_insert hs2T]
    have h1 : (0 : ℚ) ≤ (s1 : ℚ) / (s1 - 1) := zero_le_one.trans (allowed_g_one_le hs1)
    have h2' : (0 : ℚ) ≤ (s2 : ℚ) / (s2 - 1) :=
      zero_le_one.trans (allowed_g_one_le (by omega))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIco h2') h1
  have hs1q : (2 : ℚ) ≤ s1 := by exact_mod_cast hs1
  have hs2q : (2 : ℚ) ≤ s2 := by exact_mod_cast (show 2 ≤ s2 by omega)
  have hXq : (2 : ℚ) ≤ X := by exact_mod_cast hX2
  have hD1 : (0 : ℚ) < (s1 : ℚ) - 1 := by linarith
  have hD2 : (0 : ℚ) < (s2 : ℚ) - 1 := by linarith
  have hD3 : (0 : ℚ) < ((X : ℚ) - 1) ^ c := pow_pos (by linarith) c
  have hform : (s1 : ℚ) / (s1 - 1) * ((s2 : ℚ) / (s2 - 1) * ((X : ℚ) / (X - 1)) ^ c) =
      ((s1 : ℚ) * ((s2 : ℚ) * (X : ℚ) ^ c)) / (((s1 : ℚ) - 1) * (((s2 : ℚ) - 1) *
        ((X : ℚ) - 1) ^ c)) := by
    rw [div_pow, div_mul_div_comm, div_mul_div_comm]
  have hnumQ : ((100 * s1 * s2 * X ^ c : ℕ) : ℚ) <
      ((2 * 99 * (s1 - 1) * (s2 - 1) * (X - 1) ^ c : ℕ) : ℚ) := by
    exact_mod_cast hnum
  push_cast [Nat.cast_sub (show 1 ≤ s1 by omega), Nat.cast_sub (show 1 ≤ s2 by omega),
    Nat.cast_sub (show 1 ≤ X by omega)] at hnumQ
  have hDpos : (0 : ℚ) < ((s1 : ℚ) - 1) * (((s2 : ℚ) - 1) * ((X : ℚ) - 1) ^ c) :=
    mul_pos hD1 (mul_pos hD2 hD3)
  have hratio : ((s1 : ℚ) * ((s2 : ℚ) * (X : ℚ) ^ c)) / (((s1 : ℚ) - 1) * (((s2 : ℚ) - 1) *
      ((X : ℚ) - 1) ^ c)) < 198 / 100 := by
    rw [div_lt_iff₀ hDpos]
    linarith
  rw [hform] at hTprod
  linarith

#print axioms OddPerfect.prod_div_sub_one_le_of_bound
#print axioms OddPerfect.false_of_allowed_list
#print axioms OddPerfect.false_of_two_small

end OddPerfect
