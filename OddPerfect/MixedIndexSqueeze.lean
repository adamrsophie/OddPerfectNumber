import OddPerfect.ReceiverSqueeze

/-!
# Receiver squeeze with a different index for every prime

Every prime p of a set T of prime factors of an odd perfect number N gets a prime
index sel p dividing e_p + 1, and every prime factor of the row Σ_{i < sel p} p^i is sel p or
lies in a set X of at most b numbers. Primes with the same index l and the same dominant
receiver d grow like a tower, so a class of M such primes has t M + c < ω(N) whenever
16 b^2 4^t < l and 4^c ≤ 16 b^2. Summing over the classes bounds the size of T, and if at
most s different indices are used, some used index is at most 16 b^2 4^(s b). At s = 1 this
is the landed bound for a common index. The statement bounds one used index: it does not
bound the largest index, nor the number of indices, and nothing is excluded. Method of the
landed receiver squeeze (see that module for the published source); no published source was
checked for the mixed form; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

open OddPerfect.TwoExcGen OddPerfect.ExcUniform OddPerfect.ExcX OddPerfect.Squeeze

/-- `l ≤ 3 ^ ((l - 1) / (2 b))` once `16 b ^ 2 < l`. -/
private theorem mis_le_three_pow {l b : ℕ} (hb : 1 ≤ b) (h : 16 * b ^ 2 < l) :
    l ≤ 3 ^ ((l - 1) / (2 * b)) := by
  obtain ⟨A, hA⟩ : ∃ A, A = (l - 1) / (2 * b) := ⟨_, rfl⟩
  rw [← hA]
  have hlA : l - 1 < 2 * b * (A + 1) := by
    have h1 := Nat.div_add_mod (l - 1) (2 * b)
    have h2 := Nat.mod_lt (l - 1) (show 2 * b > 0 by omega)
    rw [← hA] at h1
    have : 2 * b * (A + 1) = 2 * b * A + 2 * b := by ring
    omega
  have e : 2 * b * (4 * (2 * b)) = 16 * b ^ 2 := by ring
  have e4 : 2 * b * (4 * (2 * b)) < 2 * b * (A + 1) := by omega
  have h8b : 4 * (2 * b) < A + 1 := Nat.lt_of_mul_lt_mul_left e4
  have hsq := sq_le_four_mul_three_pow A (by omega)
  have k1 : 4 * (2 * b * (A + 1)) = 4 * (2 * b) * (A + 1) := by ring
  have k2 : 4 * (2 * b) * (A + 1) ≤ (A + 1) * (A + 1) := Nat.mul_le_mul_right _ h8b.le
  have k3 : (A + 1) ^ 2 = (A + 1) * (A + 1) := sq _
  omega

/-- A receiver above `p ^ ((l - 1) / (2 b))` is a prime factor of the row other than `l`. -/
private theorem mis_receiver {l b p d : ℕ} (hl : l.Prime) (hb : 1 ≤ b) (h16 : 16 * b ^ 2 < l)
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : p ^ ((l - 1) / (2 * b)) < d ^ (∑ i ∈ Finset.range l, p ^ i).factorization d) :
    d.Prime ∧ d ∣ ∑ i ∈ Finset.range l, p ^ i ∧ d ≠ l := by
  have hmem := mem_of_pow_lt (by omega) hd
  refine ⟨Nat.prime_of_mem_primeFactors hmem, Nat.dvd_of_mem_primeFactors hmem, ?_⟩
  have h16b : 16 ≤ 16 * b ^ 2 := Nat.le_mul_of_pos_right 16 (Nat.one_le_pow _ _ hb)
  exact receiver_ne hl (by omega) hp
    ((mis_le_three_pow hb h16).trans (Nat.pow_le_pow_left hp3 _)) hd

/-- Let `N` be an odd perfect number, `l` a prime, `b ≥ 1` with `16 b ^ 2 4 ^ t < l` and
`4 ^ c ≤ 16 b ^ 2`, and `C` a nonempty set of prime factors `p` of `N` with `l ∣ e_p + 1`
that share one receiver `d`: `p ^ ((l - 1) / (2 b)) < d ^ v_d(∑ i < l, p ^ i)`. Then
`t |C| + c < ω(N)`. No published source was checked; novelty not verified. -/
theorem mul_card_add_lt_card_primeFactors_of_common_receiver {N l b t c d : ℕ}
    (h : OddPerfect N) (hl : l.Prime) (hb : 1 ≤ b) (hc : 4 ^ c ≤ 16 * b ^ 2)
    (h2 : 16 * b ^ 2 * 4 ^ t < l) (C : Finset ℕ) (hC : C ⊆ N.primeFactors)
    (hne : C.Nonempty) (hidx : ∀ p ∈ C, l ∣ N.factorization p + 1)
    (hdom : ∀ p ∈ C,
      p ^ ((l - 1) / (2 * b)) < d ^ (∑ i ∈ Finset.range l, p ^ i).factorization d) :
    t * C.card + c < N.primeFactors.card := by
  classical
  have h4t : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by norm_num)
  have h16 : 16 * b ^ 2 < l := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h4t) h2
  have hP3 : ∀ p ∈ C, 3 ≤ p := fun p hp => by
    have h1 := odd_of_mem h (hC hp)
    have h2 := (Nat.prime_of_mem_primeFactors (hC hp)).two_le
    omega
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨hdP, -, hdl⟩ := mis_receiver hl hb h16 (Nat.prime_of_mem_primeFactors (hC hp0))
    (hP3 p0 hp0) (hdom p0 hp0)
  obtain ⟨A, hA⟩ : ∃ A, A = (l - 1) / (2 * b) := ⟨_, rfl⟩
  rw [← hA] at hdom
  obtain ⟨G, hG⟩ : ∃ G, G = (A + 1) / (4 * (2 * b)) := ⟨_, rfl⟩
  have hlA : l - 1 < 2 * b * (A + 1) := by
    have h1 := Nat.div_add_mod (l - 1) (2 * b)
    have h2 := Nat.mod_lt (l - 1) (show 2 * b > 0 by omega)
    rw [← hA] at h1
    have : 2 * b * (A + 1) = 2 * b * A + 2 * b := by ring
    omega
  have e3 : 2 * b * (4 ^ t * (4 * (2 * b))) = 16 * b ^ 2 * 4 ^ t := by ring
  have e4 : 2 * b * (4 ^ t * (4 * (2 * b))) < 2 * b * (A + 1) := by omega
  have e5 : 4 ^ t * (4 * (2 * b)) < A + 1 := Nat.lt_of_mul_lt_mul_left e4
  have hGs : 4 ^ t ≤ G := by
    rw [hG]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr e5.le
  have hG1 : 1 ≤ G := h4t.trans hGs
  have hcount : l < ∑ j ∈ Finset.range (A / G + 1), (A - G * j + 1) :=
    ExcS.count_gtS (S := 2 * b) (by omega) hA hG hG1 (by omega)
  have hgap : ∀ p ∈ C, ∀ p' ∈ C, p < p' → p ^ G < p' := by
    intro p hp p' hp' hlt
    exact pow_lt_of_common_receiver_power hl hdP hdl (Nat.prime_of_mem_primeFactors (hC hp))
      (Nat.prime_of_mem_primeFactors (hC hp')) hlt (Nat.ordProj_dvd _ _)
      (Nat.ordProj_dvd _ _) (hdom p hp)
      (lt_of_le_of_lt (Nat.pow_le_pow_left hlt.le A) (hdom p' hp')) hcount
  have hM1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨p0, hp0⟩
  obtain ⟨p, hp, hpb⟩ := RowLog.chain_ge G (C.card - 1) C (by omega) hP3 hgap
  have hexp : l - 1 ≤ N.factorization p := by
    have := Nat.le_of_dvd (by omega) (hidx p hp)
    omega
  have hsize : 3 ^ (G ^ (C.card - 1) * (l - 1)) ≤ N :=
    calc 3 ^ (G ^ (C.card - 1) * (l - 1)) = (3 ^ (G ^ (C.card - 1))) ^ (l - 1) := pow_mul _ _ _
      _ ≤ p ^ (l - 1) := Nat.pow_le_pow_left hpb _
      _ ≤ p ^ N.factorization p := Nat.pow_le_pow_right (by have := hP3 p hp; omega) hexp
      _ ≤ N := Nat.le_of_dvd h.pos (Nat.ordProj_dvd N p)
  have hub := lt_two_pow_four_pow h
  have hlt4 : G ^ (C.card - 1) * (l - 1) < 4 ^ N.primeFactors.card :=
    RowLog.lt_of_three_pow_lt (by omega)
  have htc : 4 ^ t * 4 ^ c ≤ l - 1 := by
    have k1 := Nat.mul_le_mul_left (4 ^ t) hc
    have k2 : 4 ^ t * (16 * b ^ 2) = 16 * b ^ 2 * 4 ^ t := by ring
    omega
  have hlow : (4 ^ t) ^ (C.card - 1) * (4 ^ t * 4 ^ c) ≤ G ^ (C.card - 1) * (l - 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hGs _) htc
  have heq : (4 ^ t) ^ (C.card - 1) * (4 ^ t * 4 ^ c) = 4 ^ (t * C.card + c) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    calc t * (C.card - 1) + (t + c) = t * (C.card - 1 + 1) + c := by ring
      _ = t * C.card + c := by rw [Nat.sub_add_cancel hM1]
  by_contra hge
  push Not at hge
  have h4 : 4 ^ N.primeFactors.card ≤ 4 ^ (t * C.card + c) :=
    Nat.pow_le_pow_right (by norm_num) hge
  omega

/-- Let `N` be an odd perfect number, `T` a set of prime factors of `N`, `X` a set of at most
`b ≥ 1` numbers, and `sel p` a prime dividing `e_p + 1` for every `p ∈ T` such that every prime
factor of `∑ i < sel p, p ^ i` is `sel p` or lies in `X`. If every used index `l` has a weight
`t l ≥ 1` with `16 b ^ 2 4 ^ (t l) < l`, then `|T|` is at most the sum over the used indices
`l` of the number of elements of `X` that are `1` mod `l`, times `(ω(N) - 3) / t l`. No
published source was checked; novelty not verified. -/
theorem card_le_sum_receivers_mul_of_selected_indices {N b : ℕ} (h : OddPerfect N)
    (hb : 1 ≤ b) (X T : Finset ℕ) (sel t : ℕ → ℕ) (hX : X.card ≤ b)
    (hT : T ⊆ N.primeFactors)
    (hsel : ∀ p ∈ T, (sel p).Prime ∧ sel p ∣ N.factorization p + 1)
    (hrec : ∀ p ∈ T, ∀ r, r.Prime → r ∣ ∑ i ∈ Finset.range (sel p), p ^ i →
      r = sel p ∨ r ∈ X)
    (ht : ∀ l ∈ T.image sel, 1 ≤ t l ∧ 16 * b ^ 2 * 4 ^ t l < l) :
    T.card ≤ ∑ l ∈ T.image sel,
      (X.filter fun r => r % l = 1).card * ((N.primeFactors.card - 3) / t l) := by
  classical
  have hP3 : ∀ p ∈ T, 3 ≤ p := fun p hp => by
    have h1 := odd_of_mem h (hT hp)
    have h2 := (Nat.prime_of_mem_primeFactors (hT hp)).two_le
    omega
  have h16 : ∀ p ∈ T, 16 * b ^ 2 < sel p := fun p hp => by
    obtain ⟨-, h2⟩ := ht (sel p) (Finset.mem_image_of_mem sel hp)
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num))) h2
  have hEc : X.card + 1 ≤ 2 * b := by omega
  have hdom : ∀ p ∈ T, ∃ d, p ^ ((sel p - 1) / (2 * b)) <
      d ^ (∑ i ∈ Finset.range (sel p), p ^ i).factorization d := by
    intro p hp
    refine dominant (hsel p hp).1.two_le (by have := hP3 p hp; omega) (Nat.div_mul_le_self _ _)
      (E := insert (sel p) X) (fun x hx => ?_) ((Finset.card_insert_le _ _).trans hEc)
    rcases hrec p hp x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx)
      with e | e
    · rw [e]; exact Finset.mem_insert_self _ X
    · exact Finset.mem_insert_of_mem e
  choose! dom hdom using hdom
  have hD : ∀ p ∈ T, dom p ∈ X.filter (fun r => r % sel p = 1) := by
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors (hT hp)
    obtain ⟨hdP, hdv, hdl⟩ :=
      mis_receiver (hsel p hp).1 hb (h16 p hp) hpP (hP3 p hp) (hdom p hp)
    refine Finset.mem_filter.mpr ⟨(hrec p hp _ hdP hdv).resolve_left hdl, ?_⟩
    rw [R_eq_sigma (hsel p hp).1.one_lt.le hpP] at hdv
    exact (prime_dvd_sigma_prime_pow_of_prime_length hpP hdP (hsel p hp).1 hdv).resolve_left hdl
  have hcls : ∀ l ∈ T.image sel, ∀ d ∈ X.filter (fun r => r % l = 1),
      (T.filter (fun p => sel p = l ∧ dom p = d)).card ≤ (N.primeFactors.card - 3) / t l := by
    intro l hl d _
    rcases (T.filter (fun p => sel p = l ∧ dom p = d)).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨p0, hp0, hsl0⟩ := Finset.mem_image.mp hl
      have hlP : l.Prime := by rw [← hsl0]; exact (hsel p0 hp0).1
      have hc2 : 4 ^ 2 ≤ 16 * b ^ 2 := by
        rw [show (4 : ℕ) ^ 2 = 16 * 1 by norm_num]
        exact Nat.mul_le_mul_left 16 (Nat.one_le_pow _ _ hb)
      have key := mul_card_add_lt_card_primeFactors_of_common_receiver (d := d) h hlP hb
        hc2 (ht l hl).2 _ (fun p hp => hT (Finset.mem_filter.mp hp).1) hne
        (fun p hp => by
          obtain ⟨hpT, hsl, -⟩ := Finset.mem_filter.mp hp
          rw [← hsl]
          exact (hsel p hpT).2)
        (fun p hp => by
          obtain ⟨hpT, hsl, hdd⟩ := Finset.mem_filter.mp hp
          rw [← hsl, ← hdd]
          exact hdom p hpT)
      rw [Nat.le_div_iff_mul_le (ht l hl).1, mul_comm]
      omega
  have hsub : T ⊆ (T.image sel).biUnion (fun l => (X.filter (fun r => r % l = 1)).biUnion
      (fun d => T.filter (fun p => sel p = l ∧ dom p = d))) := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨sel p, Finset.mem_image_of_mem _ hp,
      Finset.mem_biUnion.mpr ⟨dom p, hD p hp, Finset.mem_filter.mpr ⟨hp, rfl, rfl⟩⟩⟩
  calc T.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ l ∈ T.image sel, ((X.filter (fun r => r % l = 1)).biUnion
          (fun d => T.filter (fun p => sel p = l ∧ dom p = d))).card := Finset.card_biUnion_le
    _ ≤ ∑ l ∈ T.image sel, ∑ d ∈ X.filter (fun r => r % l = 1),
          (T.filter (fun p => sel p = l ∧ dom p = d)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ l ∈ T.image sel, ∑ _d ∈ X.filter (fun r => r % l = 1),
          (N.primeFactors.card - 3) / t l :=
        Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun d hd => hcls l hl d hd
    _ = _ := by simp only [Finset.sum_const, smul_eq_mul]

/-- Let `N` be an odd perfect number, `T` a nonempty set of prime factors of `N` with at most
two prime factors of `N` outside it, `X` a set of at most `b ≥ 1` numbers, and `sel p` a prime
dividing `e_p + 1` for every `p ∈ T` such that every prime factor of `∑ i < sel p, p ^ i` is
`sel p` or lies in `X`. If at most `s ≥ 1` different indices `sel p` occur, then some `p ∈ T`
has `sel p ≤ 16 b ^ 2 4 ^ (s b)`. This bounds one used index, not the largest one. No published
source was checked; novelty not verified. -/
theorem exists_selected_index_le_of_card_image_le {N b s : ℕ} (h : OddPerfect N)
    (hb : 1 ≤ b) (hs : 1 ≤ s) (X T : Finset ℕ) (sel : ℕ → ℕ) (hX : X.card ≤ b)
    (hT : T ⊆ N.primeFactors) (hne : T.Nonempty)
    (hout : (N.primeFactors \ T).card ≤ 2)
    (hsel : ∀ p ∈ T, (sel p).Prime ∧ sel p ∣ N.factorization p + 1)
    (hrec : ∀ p ∈ T, ∀ r, r.Prime → r ∣ ∑ i ∈ Finset.range (sel p), p ^ i →
      r = sel p ∨ r ∈ X)
    (hcard : (T.image sel).card ≤ s) :
    ∃ p ∈ T, sel p ≤ 16 * b ^ 2 * 4 ^ (s * b) := by
  classical
  by_contra hno
  push Not at hno
  have hsb : 1 ≤ s * b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have key : T.card ≤ ∑ l ∈ T.image sel,
      (X.filter fun r => r % l = 1).card * ((N.primeFactors.card - 3) / (s * b)) :=
    card_le_sum_receivers_mul_of_selected_indices h hb X T sel (fun _ => s * b) hX hT hsel hrec
      (fun l hl => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
        exact ⟨hsb, hno p hp⟩)
  have hsum : ∑ l ∈ T.image sel,
      (X.filter fun r => r % l = 1).card * ((N.primeFactors.card - 3) / (s * b)) ≤
      (T.image sel).card * (b * ((N.primeFactors.card - 3) / (s * b))) :=
    calc _ ≤ ∑ _l ∈ T.image sel, b * ((N.primeFactors.card - 3) / (s * b)) :=
          Finset.sum_le_sum fun _ _ =>
            Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hX)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have h1 : (T.image sel).card * (b * ((N.primeFactors.card - 3) / (s * b))) ≤
      s * (b * ((N.primeFactors.card - 3) / (s * b))) := Nat.mul_le_mul_right _ hcard
  have h2 : s * (b * ((N.primeFactors.card - 3) / (s * b))) ≤ N.primeFactors.card - 3 := by
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  have hω : N.primeFactors.card ≤ T.card + 2 := by
    have hsub : N.primeFactors ⊆ T ∪ (N.primeFactors \ T) := by
      intro p hp
      by_cases hpT : p ∈ T
      · exact Finset.mem_union_left _ hpT
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hpT⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le T (N.primeFactors \ T))
    omega
  have := hne.card_pos
  omega

/-- Let `N = q ^ a m ^ 2` be an odd perfect number in Euler form with special prime `q`,
`q ∤ m`, and `sel p` a prime dividing `e_p + 1` for every prime factor `p ≠ q`. If at most
`s ≥ 1` different indices `sel p` occur, then some prime factor `p ≠ q` has
`sel p ≤ 16 b ^ 2 4 ^ (s b)`, where `b` is one more than the number of prime factors of the
Euler index `J = σ(m ^ 2) / q ^ a`. This bounds one used index, not the largest one. No
published source was checked; novelty not verified. -/
theorem exists_selected_index_le_of_eulerIndex {N q a m s : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hs : 1 ≤ s) (sel : ℕ → ℕ)
    (hsel : ∀ p ∈ N.primeFactors, p ≠ q → (sel p).Prime ∧ sel p ∣ N.factorization p + 1)
    (hcard : ((N.primeFactors.erase q).image sel).card ≤ s) :
    ∃ p ∈ N.primeFactors, p ≠ q ∧
      sel p ≤ 16 * ((eulerIndex q a m).primeFactors.card + 1) ^ 2 *
        4 ^ (s * ((eulerIndex q a m).primeFactors.card + 1)) := by
  classical
  set J := eulerIndex q a m with hJdef
  set b := J.primeFactors.card + 1 with hbdef
  have hb1 : 1 ≤ b := Nat.le_add_left 1 _
  set X := insert q J.primeFactors with hXdef
  have hX : X.card ≤ b := Finset.card_insert_le _ _
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact h.ne_zero (by rw [hN]; simp)
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm0
  have hsig : σ 1 (m ^ 2) = q ^ a * J := sigma_sq_eq_mul_eulerIndex h hq hN hqm
  have hJ0 : J ≠ 0 := by
    intro e
    rw [e, mul_zero] at hsig
    exact (sigma_pos 1 _ hm2).ne' hsig
  set T := N.primeFactors.erase q with hTdef
  have hT : T ⊆ N.primeFactors := Finset.erase_subset _ _
  have hne : T.Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [hTdef]
    have := Finset.pred_card_le_card_erase (s := N.primeFactors) (a := q)
    have := seven_le_card_primeFactors h
    omega
  have hout : (N.primeFactors \ T).card ≤ 2 := by
    have hsub : N.primeFactors \ T ⊆ {q} := by
      intro x hx
      obtain ⟨hxN, hxT⟩ := Finset.mem_sdiff.mp hx
      rw [Finset.mem_singleton]
      by_contra hxq
      exact hxT (Finset.mem_erase.mpr ⟨hxq, hxN⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_singleton q).le.trans (by norm_num))
  have hTe : ∀ p ∈ T, p ∈ N.primeFactors ∧ p ≠ q := fun p hp =>
    ⟨Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp⟩
  have hselT : ∀ p ∈ T, (sel p).Prime ∧ sel p ∣ N.factorization p + 1 := fun p hp =>
    hsel p (hTe p hp).1 (hTe p hp).2
  have hrec : ∀ p ∈ T, ∀ r, r.Prime → r ∣ ∑ i ∈ Finset.range (sel p), p ^ i →
      r = sel p ∨ r ∈ X := by
    intro p hp r hr hrR
    right
    have hpq := (hTe p hp).2
    have hpP := Nat.prime_of_mem_primeFactors (hTe p hp).1
    have hfac : N.factorization p = (m ^ 2).factorization p := by
      rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm2, Finsupp.add_apply,
        Nat.factorization_pow, hq.factorization]
      simp [Ne.symm hpq]
    have hdv := R_dvd_sigma (hselT p hp).1 hpP (hselT p hp).2
    rw [hfac] at hdv
    have hrs : r ∣ q ^ a * J := by
      rw [← hsig]
      exact hrR.trans (hdv.trans (sigma_component_dvd hm2 hpP))
    rcases (Nat.Prime.dvd_mul hr).mp hrs with e | e
    · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow e)]
      exact Finset.mem_insert_self q _
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hr, e, hJ0⟩)
  obtain ⟨p, hp, hle⟩ :=
    exists_selected_index_le_of_card_image_le h hb1 hs X T sel hX hT hne hout hselT hrec hcard
  exact ⟨p, (hTe p hp).1, (hTe p hp).2, hle⟩

end OddPerfect

#print axioms OddPerfect.mul_card_add_lt_card_primeFactors_of_common_receiver
#print axioms OddPerfect.card_le_sum_receivers_mul_of_selected_indices
#print axioms OddPerfect.exists_selected_index_le_of_card_image_le
#print axioms OddPerfect.exists_selected_index_le_of_eulerIndex
