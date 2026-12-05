import OddPerfect.ExactComponentGap
import OddPerfect.ExceptionIndexHeight
import OddPerfect.SmallPrimes

/-!
# An index prime is bounded by its exceptions and its receivers

Setting: N = q^a m^2 odd perfect with special prime q, l an odd prime. An ordinary prime p
(a prime factor of N other than q) is covered when l divides e_p + 1, e_p its exponent in N,
and exceptional otherwise. Let E bound the number of exceptional primes and w ≥ 1 the number
of prime factors of N that are 1 modulo l, and assume that at least one ordinary prime is
covered. Put n = 2E + w + 2. If 16 w (12 n)^(2^n − 1) < 3^g − 1 then l < 4 w^2 g + 2; in
particular l < 4 w^2 (n + 1) 2^n + 2. For E = 0 and w = 1 this reads l < 130. So a prime l
that divides e_p + 1 for at least one ordinary prime is bounded in terms of the number of
ordinary exponents it misses and the number of prime factors of N in the class 1 modulo l.
The hypothesis that a covered prime exists is needed by the proof: without it the product
over the exceptional primes is the abundancy of N itself, which equals 2. Neither E nor w is
bounded here; a necessary condition only, nothing is excluded. For E = 0 the landed bounds
of the common index family are stated through the number of prime factors of the Euler index;
they are not compared here. No published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- If some ordinary prime is covered and the height inequality holds, the index prime is
less than four times the squared receiver bound times the height, plus two.
No published source was checked; novelty not verified. -/
theorem index_lt_of_exceptions_of_receivers {N q a m l E w g : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hE : ((N.primeFactors.erase q).filter (fun p => ¬ l ∣ N.factorization p + 1)).card ≤ E)
    (hw : (N.primeFactors.filter (fun s => s % l = 1)).card ≤ w) (hw1 : 1 ≤ w)
    (hcov : ∃ p ∈ N.primeFactors, p ≠ q ∧ l ∣ N.factorization p + 1)
    (hg : 16 * w * (12 * (2 * E + w + 2)) ^ (2 ^ (2 * E + w + 2) - 1) < 3 ^ g - 1) :
    l < 4 * w ^ 2 * g + 2 := by
  let n := 2 * E + w + 2
  let k : ℕ := 2 ^ n - 1
  let D : ℚ := (12 * (n : ℚ)) ^ k
  let Ex := (N.primeFactors.erase q).filter (fun p => ¬ l ∣ N.factorization p + 1)
  change 16 * w * (12 * n) ^ k < 3 ^ g - 1 at hg
  have hn : 0 < n := by
    dsimp only [n]
    omega
  have hg2 : 2 ≤ g := by
    have hpow : 1 ≤ (12 * n) ^ k := Nat.one_le_pow _ _ (by omega)
    have hlow : 16 ≤ 16 * w * (12 * n) ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw1) hpow
    by_contra hnot
    have hsmall : 3 ^ g ≤ 3 :=
      Nat.pow_le_pow_right (by decide : 1 ≤ (3 : ℕ)) (show g ≤ 1 by omega)
    omega
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := by
    rw [hqa]
    exact hao
  obtain ⟨hq4, ha4⟩ := special_mod_four h hq hodd
  rw [hqa] at ha4
  have hp2 {p : ℕ} (hp : p ∈ N.primeFactors) : p ≠ 2 := by
    intro he
    subst p
    exact h.not_two_dvd (Nat.dvd_of_mem_primeFactors hp)
  have hEx {p : ℕ} (hp : p ∈ Ex) :
      p ∈ N.primeFactors.erase q ∧ ¬ l ∣ N.factorization p + 1 := Finset.mem_filter.mp hp
  refine index_lt_of_exceptions_of_gap (δ := 1 / (2 * D)) h hq hN hqm hl hl2 hw hw1 hg2 ?_ ?_
  · intro T hT hTw
    refine inv_le_abs_two_sub_special_mul_exact_mul_prod (n := n) hq hq4 ha4 Ex T
      (fun p => N.factorization p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp (hEx hp).1
      have hpp := Nat.prime_of_mem_primeFactors hpN
      exact ⟨hpp, hp2 hpN, hpq, even_factorization_of_ne h hq hodd hpp hpq⟩
    · intro t ht
      obtain ⟨htO, htl⟩ := Finset.mem_filter.mp (hT ht)
      obtain ⟨htq, htN⟩ := Finset.mem_erase.mp htO
      have htp := Nat.prime_of_mem_primeFactors htN
      have ht2 := hp2 htN
      have ht3 : 3 ≤ t := by
        have := htp.two_le
        omega
      exact ⟨ht3, htp.odd_of_ne_two ht2, htq, fun htEx => (hEx htEx).2 htl⟩
    · intro S hS
      have ha : a ≠ 0 := by
        obtain ⟨j, hj⟩ := hao
        omega
      have hqin : q ∈ N.primeFactors := by
        refine Nat.mem_primeFactors.mpr ⟨hq, ?_, h.ne_zero⟩
        rw [hN]
        exact dvd_mul_of_dvd_left (dvd_pow_self q ha) _
      have hqS : q ∉ S := fun hmem => (Finset.mem_erase.mp (hEx (hS hmem)).1).1 rfl
      have hsub : insert q S ⊆ N.primeFactors := by
        refine Finset.insert_subset hqin ?_
        intro p hp
        exact (Finset.mem_erase.mp (hEx (hS hp)).1).2
      obtain ⟨p₀, hp₀N, hp₀q, hp₀l⟩ := hcov
      have hp₀S : p₀ ∉ insert q S := by
        intro hp
        rcases Finset.mem_insert.mp hp with he | hpS
        · exact hp₀q he
        · exact (hEx (hS hpS)).2 hp₀l
      have hlt := prod_abundancy_lt_two h.perfect hsub hp₀N hp₀S
      rw [Finset.prod_insert hqS, hqa] at hlt
      change abundancy (q ^ a) * (∏ p ∈ S, abundancy (p ^ N.factorization p)) ≠ 2
      exact hlt.ne
    · have hExcard : Ex.card ≤ E := hE
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 hExcard) hTw) 2
  · have h3 : 1 ≤ (3 : ℕ) ^ g := Nat.one_le_pow _ _ (by decide : 0 < (3 : ℕ))
    have hcast := (Nat.cast_lt (α := ℚ)).mpr hg
    push_cast [Nat.cast_sub h3] at hcast
    change 16 * (w : ℚ) * D < (3 : ℚ) ^ g - 1 at hcast
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have hD : 0 < D := pow_pos (mul_pos (by norm_num) hnq) k
    have hden : 0 < 2 * D := mul_pos (by norm_num) hD
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hden]
    calc
      8 * (w : ℚ) * (2 * D) = 16 * (w : ℚ) * D := by ring
      _ < _ := hcast

private theorem eib_sixteen_mul_le_pow {n : ℕ} (hn : 3 ≤ n) : 16 * n ≤ 3 ^ (n + 1) := by
  have h : ∀ j : ℕ, 16 * (j + 3) ≤ 3 ^ (j + 3 + 1) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [show j.succ + 3 + 1 = (j + 3 + 1) + 1 by omega, pow_succ]
      calc
        16 * (j.succ + 3) ≤ 16 * (j + 3) * 3 := by omega
        _ ≤ 3 ^ (j + 3 + 1) * 3 := Nat.mul_le_mul_right 3 ih
  have he : n - 3 + 3 = n := by omega
  simpa only [he] using h (n - 3)

/-- When some ordinary prime is covered, the number of exceptions and the number of
receivers alone give an explicit upper bound on the index prime.
No published source was checked; novelty not verified. -/
theorem index_lt_of_exceptions_of_receivers_explicit {N q a m l E w : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hE : ((N.primeFactors.erase q).filter (fun p => ¬ l ∣ N.factorization p + 1)).card ≤ E)
    (hw : (N.primeFactors.filter (fun s => s % l = 1)).card ≤ w) (hw1 : 1 ≤ w)
    (hcov : ∃ p ∈ N.primeFactors, p ≠ q ∧ l ∣ N.factorization p + 1) :
    l < 4 * w ^ 2 * ((2 * E + w + 3) * 2 ^ (2 * E + w + 2)) + 2 := by
  let n := 2 * E + w + 2
  let k : ℕ := 2 ^ n - 1
  let P : ℕ := 3 ^ ((n + 1) * k)
  refine index_lt_of_exceptions_of_receivers (g := (n + 1) * 2 ^ n)
    h hq hN hqm hl hl2 hE hw hw1 hcov ?_
  change 16 * w * (12 * n) ^ k < 3 ^ ((n + 1) * 2 ^ n) - 1
  have hn : w + 2 ≤ n := by
    dsimp only [n]
    omega
  have hbig := eib_sixteen_mul_le_pow (show 3 ≤ n by omega)
  have hbase : 12 * n ≤ 3 ^ (n + 1) := by omega
  have hcoef : 16 * w + 2 ≤ 3 ^ (n + 1) := by omega
  have hpow : (12 * n) ^ k ≤ P := by
    change (12 * n) ^ k ≤ 3 ^ ((n + 1) * k)
    rw [pow_mul]
    exact Nat.pow_le_pow_left hbase k
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by decide : 0 < (3 : ℕ))
  have hk : 2 ^ n = k + 1 := by
    have h2 : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_pow _ _ (by decide : 0 < (2 : ℕ))
    dsimp only [k]
    omega
  have hsplit : 3 ^ ((n + 1) * 2 ^ n) = P * 3 ^ (n + 1) := by
    rw [hk, Nat.mul_add, Nat.mul_one, pow_add]
  have hsmall := Nat.mul_le_mul_left (16 * w) hpow
  have hlarge := Nat.mul_le_mul_left P hcoef
  rw [Nat.mul_add, Nat.mul_comm P (16 * w), Nat.mul_comm P 2] at hlarge
  have hmargin (x y p z : ℕ) (hxy : x ≤ y) (hp : 1 ≤ p) (hz : y + 2 * p ≤ z) :
      x < z - 1 := by omega
  rw [hsplit]
  exact hmargin _ _ _ _ hsmall hP hlarge

end OddPerfect

#print axioms OddPerfect.index_lt_of_exceptions_of_receivers
#print axioms OddPerfect.index_lt_of_exceptions_of_receivers_explicit
