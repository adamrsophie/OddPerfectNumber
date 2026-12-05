import OddPerfect.RowCostNine
import OddPerfect.CoreValuation

/-!
# A full row budget read off the index core, on the branch m ≤ q^a

Let N = q^a m^2 be an odd perfect number with special prime q and index core D. Call a prime p
of D a core full row when the order of p modulo q equals v_p(D) + 1, and beneficial when
moreover p^(v_p(D)) < q^(2 v_q(σ(p^(v_p(D))))). On the branch m ≤ q^a, for every n at most the
number of ordinary primes of N,
9^(n − f) ∏ p^(v_p(D)) < ∏ q^(2 v_q(σ(p^(v_p(D))))),
both products over the beneficial core full rows, f the number of all core full rows; the
subtraction is truncated at zero. In particular a beneficial core full row exists. Every
quantity is computed from q, D and n. Branch specific: the hypothesis m ≤ q^a is used.
A necessary condition only; nothing is excluded. No published source was checked; novelty not
verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma crb_transfer (A B : Finset ℕ) (g : ℕ) (x y : ℕ → ℕ)
    (hA : ∀ p ∈ A, x p < y p → p ∈ B) (hB : ∀ p ∈ B, x p < y p)
    (hx : ∀ p ∈ B, 0 < x p)
    (h : 9 ^ g * (∏ p ∈ A, x p) < ∏ p ∈ A, y p) :
    9 ^ g * (∏ p ∈ B, x p) < ∏ p ∈ B, y p := by
  let Ab := A.filter (fun p => x p < y p)
  let An := A.filter (fun p => ¬ x p < y p)
  have hsplitA (f : ℕ → ℕ) :
      (∏ p ∈ Ab, f p) * (∏ p ∈ An, f p) = ∏ p ∈ A, f p := by
    dsimp only [Ab, An]
    apply Finset.prod_filter_mul_prod_filter_not
  have hAn : (∏ p ∈ An, y p) ≤ ∏ p ∈ An, x p :=
    Finset.prod_le_prod fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2
  have hAb : 9 ^ g * (∏ p ∈ Ab, x p) < ∏ p ∈ Ab, y p :=
    Nat.lt_of_mul_lt_mul_right (calc
      (9 ^ g * (∏ p ∈ Ab, x p)) * (∏ p ∈ An, y p) =
          9 ^ g * ((∏ p ∈ Ab, x p) * (∏ p ∈ An, y p)) := by rw [mul_assoc]
      _ ≤ 9 ^ g * ((∏ p ∈ Ab, x p) * (∏ p ∈ An, x p)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAn)
      _ = 9 ^ g * (∏ p ∈ A, x p) := by rw [hsplitA x]
      _ < ∏ p ∈ A, y p := h
      _ = (∏ p ∈ Ab, y p) * (∏ p ∈ An, y p) := (hsplitA y).symm)
  have hsub : Ab ⊆ B := by
    intro p hp
    obtain ⟨hpA, hlt⟩ := Finset.mem_filter.mp hp
    exact hA p hpA hlt
  have hsplitB (f : ℕ → ℕ) :
      (∏ p ∈ B \ Ab, f p) * (∏ p ∈ Ab, f p) = ∏ p ∈ B, f p := by
    apply Finset.prod_sdiff
    exact hsub
  have hdiff : (∏ p ∈ B \ Ab, x p) ≤ ∏ p ∈ B \ Ab, y p :=
    Finset.prod_le_prod fun p hp => (hB p (Finset.mem_sdiff.mp hp).1).le
  have hdiffpos : 0 < ∏ p ∈ B \ Ab, x p :=
    Finset.prod_pos fun p hp => hx p (Finset.mem_sdiff.mp hp).1
  calc
    9 ^ g * (∏ p ∈ B, x p) = (∏ p ∈ B \ Ab, x p) * (9 ^ g * (∏ p ∈ Ab, x p)) := by
      rw [← hsplitB x]
      ac_rfl
    _ < (∏ p ∈ B \ Ab, x p) * (∏ p ∈ Ab, y p) := Nat.mul_lt_mul_of_pos_left hAb hdiffpos
    _ ≤ (∏ p ∈ B \ Ab, y p) * (∏ p ∈ Ab, y p) := Nat.mul_le_mul_right _ hdiff
    _ = ∏ p ∈ B, y p := hsplitB y

private lemma crb_full_row {N q p : ℕ} (hq : q.Prime) (hp : p ∈ N.primeFactors.erase q)
    (hord : orderOf (p : ZMod q) = N.factorization p + 1) :
    (indexCore N q).factorization p = N.factorization p ∧ p ∈ (indexCore N q).primeFactors := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hpq, hpN⟩ := Finset.mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpN
  have hp0 : (p : ZMod q) ≠ 0 := fun hz => hpq
    ((Nat.prime_dvd_prime_iff_eq hq hpp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)).symm
  have hd : N.factorization p + 1 ∣ q - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one hp0
  have hqnd : ¬ q ∣ N.factorization p + 1 := by
    intro hqd
    have hq2 := hq.two_le
    have hle := Nat.le_of_dvd (by omega : 0 < q - 1) (hqd.trans hd)
    omega
  have he : (indexCore N q).factorization p = N.factorization p := by
    rw [factorization_indexCore hpq, Nat.factorization_eq_zero_of_not_dvd hqnd,
      pow_zero, Nat.div_one, Nat.add_sub_cancel]
  refine ⟨he, ?_⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
  rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hpN

/-- When the square root of the ordinary part is at most the special prime power, multiply
the core prime powers of the beneficial core full rows by nine raised to the truncated
difference between the given lower bound on the ordinary prime count and the core full row
count. This is less than the product of the special prime raised to twice its valuation in
each of those row divisor sums.
No published source was checked; novelty not verified. -/
theorem nine_pow_mul_prod_core_full_rows_lt {N q a m n : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a)
    (hn : n ≤ (N.primeFactors.erase q).card) :
    9 ^ (n - ((indexCore N q).primeFactors.filter (fun p : ℕ =>
        orderOf (p : ZMod q) = (indexCore N q).factorization p + 1)).card) *
      ∏ p ∈ (indexCore N q).primeFactors.filter (fun p : ℕ =>
          orderOf (p : ZMod q) = (indexCore N q).factorization p + 1 ∧
            p ^ (indexCore N q).factorization p <
              q ^ (2 * (σ 1 (p ^ (indexCore N q).factorization p)).factorization q)),
        p ^ (indexCore N q).factorization p <
    ∏ p ∈ (indexCore N q).primeFactors.filter (fun p : ℕ =>
        orderOf (p : ZMod q) = (indexCore N q).factorization p + 1 ∧
          p ^ (indexCore N q).factorization p <
            q ^ (2 * (σ 1 (p ^ (indexCore N q).factorization p)).factorization q)),
      q ^ (2 * (σ 1 (p ^ (indexCore N q).factorization p)).factorization q) := by
  let D := indexCore N q
  let O := N.primeFactors.erase q
  let FA := O.filter (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1)
  let G := O.filter (fun p : ℕ => orderOf (p : ZMod q) ≠ N.factorization p + 1)
  let FD := D.primeFactors.filter (fun p : ℕ => orderOf (p : ZMod q) = D.factorization p + 1)
  let x (p : ℕ) := p ^ D.factorization p
  let y (p : ℕ) := q ^ (2 * (σ 1 (x p)).factorization q)
  let Fb := D.primeFactors.filter (fun p : ℕ =>
    orderOf (p : ZMod q) = D.factorization p + 1 ∧ x p < y p)
  change 9 ^ (n - FD.card) * (∏ p ∈ Fb, x p) < ∏ p ∈ Fb, y p
  have hrow : ∀ p ∈ FA, D.factorization p = N.factorization p ∧ p ∈ D.primeFactors := by
    intro p hp
    obtain ⟨hpO, horder⟩ := Finset.mem_filter.mp hp
    exact crb_full_row hq hpO horder
  have hFD : FA ⊆ FD := by
    intro p hp
    obtain ⟨he, hpD⟩ := hrow p hp
    refine Finset.mem_filter.mpr ⟨hpD, ?_⟩
    rw [he]
    exact (Finset.mem_filter.mp hp).2
  have hcard := Finset.card_le_card hFD
  have hcount : FA.card + G.card = O.card := by
    dsimp only [FA, G]
    apply Finset.card_filter_add_card_filter_not
  change n ≤ O.card at hn
  have hexp : n - FD.card ≤ G.card := by omega
  have hbudget : 9 ^ G.card * (∏ p ∈ Fb, x p) < ∏ p ∈ Fb, y p := by
    apply crb_transfer FA Fb G.card x y
    · intro p hp hlt
      obtain ⟨hpD, horder⟩ := Finset.mem_filter.mp (hFD hp)
      exact Finset.mem_filter.mpr ⟨hpD, horder, hlt⟩
    · exact fun p hp => (Finset.mem_filter.mp hp).2.2
    · exact fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    · have hxFA : (∏ p ∈ FA, p ^ N.factorization p) = ∏ p ∈ FA, x p :=
        Finset.prod_congr rfl fun p hp => by
          dsimp only [x]
          rw [(hrow p hp).1]
      have hyFA :
          (∏ p ∈ FA, q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q)) =
            ∏ p ∈ FA, y p :=
        Finset.prod_congr rfl fun p hp => by
          dsimp only [y, x]
          rw [(hrow p hp).1]
      have hold : 9 ^ G.card * (∏ p ∈ FA, p ^ N.factorization p) <
          ∏ p ∈ FA, q ^ (2 * (σ 1 (p ^ N.factorization p)).factorization q) :=
        nine_pow_card_mul_prod_full_rows_lt h hq hN hqm hle
      rwa [hxFA, hyFA] at hold
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (9 : ℕ)) hexp)) hbudget

/-- When the square root of the ordinary part is at most the special prime power, raise the
special prime to twice its valuation in each beneficial core full row divisor sum. The product
exceeds nine raised to the truncated difference between the given lower bound on the ordinary
prime count and the core full row count.
No published source was checked; novelty not verified. -/
theorem nine_pow_lt_prod_core_full_rows {N q a m n : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hle : m ≤ q ^ a)
    (hn : n ≤ (N.primeFactors.erase q).card) :
    9 ^ (n - ((indexCore N q).primeFactors.filter (fun p : ℕ =>
        orderOf (p : ZMod q) = (indexCore N q).factorization p + 1)).card) <
      ∏ p ∈ (indexCore N q).primeFactors.filter (fun p : ℕ =>
        orderOf (p : ZMod q) = (indexCore N q).factorization p + 1 ∧
          p ^ (indexCore N q).factorization p <
            q ^ (2 * (σ 1 (p ^ (indexCore N q).factorization p)).factorization q)),
      q ^ (2 * (σ 1 (p ^ (indexCore N q).factorization p)).factorization q) := by
  let D := indexCore N q
  let x (p : ℕ) := p ^ D.factorization p
  let y (p : ℕ) := q ^ (2 * (σ 1 (x p)).factorization q)
  let Fb := D.primeFactors.filter (fun p : ℕ =>
    orderOf (p : ZMod q) = D.factorization p + 1 ∧ x p < y p)
  have hx : 1 ≤ ∏ p ∈ Fb, x p :=
    Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  exact lt_of_le_of_lt ((Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ hx))
    (nine_pow_mul_prod_core_full_rows_lt h hq hN hqm hle hn)

end OddPerfect

#print axioms OddPerfect.nine_pow_mul_prod_core_full_rows_lt
#print axioms OddPerfect.nine_pow_lt_prod_core_full_rows
