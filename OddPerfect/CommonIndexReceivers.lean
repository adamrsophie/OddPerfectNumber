import OddPerfect.CommonIndexSupport
import OddPerfect.Cyclotomic
import OddPerfect.EqualExponentReceiverSign
import OddPerfect.ShellCapacity

/-! # Receivers under a common index prime

Let `N = q ^ a * m ^ 2` be odd perfect, with special prime `q`, `q ∤ m`, and an odd
prime `l ≠ q` dividing every ordinary exponent plus one. If the Euler index has at most
`k` prime factors and `1 ≤ k`, all ordinary rows share at most `k` receivers other than `l`.
The proof splits on whether `l` divides the Euler index and uses shell capacity to bound the
tail product above `B` by `1 / (1 - 2 * k / (B - 1))` when `l < 286`, `20 * k ≤ l - 2`,
`l ≤ B`, and `2 * k < B - 1`.

Restricted result; no published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem commonIndex_dvd_row_of_mod_one {p l : ℕ} (hl : l.Prime) (hp : p % l = 1) :
    l ∣ ∑ i ∈ Finset.range l, p ^ i := by
  have hc : (p : ZMod l) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 l).mpr
      (by rw [hp, Nat.mod_eq_of_lt hl.one_lt])
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have hz : (l : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl l)
  simpa only [hc, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hz

/-- Under a common index prime `l ≠ q`, if the Euler index has at most `k ≥ 1` prime factors,
then one set of at most `k` primes other than `l` holds every prime factor other than `l` of
every row of length `l` of an ordinary prime. Restricted result; no published source was
checked; novelty not verified. -/
theorem exists_receivers_of_common_index {N q a m l k : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk1 : 1 ≤ k) (hk : (eulerIndex q a m).primeFactors.card ≤ k) :
    ∃ R : Finset ℕ, R.card ≤ k ∧ (∀ r ∈ R, r.Prime ∧ r ≠ l) ∧
      ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R := by
  let J := eulerIndex q a m
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hJm : J ∣ m ^ 2 := eulerIndex_dvd_sq h hq hN hqm
  have hJ0 : J ≠ 0 := fun h0 => (pow_ne_zero 2 hm) (Nat.eq_zero_of_zero_dvd (h0 ▸ hJm))
  have hsum : ∀ p : ℕ, p.Prime → σ 1 (p ^ (l - 1)) = ∑ i ∈ Finset.range l, p ^ i := by
    intro p hp
    rw [sigma_one_apply_prime_pow hp, Nat.sub_add_cancel hl.one_lt.le]
  have hrow : ∀ {p : ℕ}, EqSupport.Good N q p →
      (∑ i ∈ Finset.range l, p ^ i) ∣ q ^ a * J := by
    intro p hp
    rw [← hsum p hp.1]
    exact EqSupport.row_dvd_common h hq hN hqm hl hdiv hp
  have hsplit : ∀ {s : ℕ}, s.Prime → s ∣ q ^ a * J → s = q ∨ s ∣ J := by
    intro s hs hd
    rcases (Nat.Prime.dvd_mul hs).mp hd with hsq | hsJ
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hsq))
    · exact Or.inr hsJ
  by_cases hlJ : l ∣ J
  · have hlmem : l ∈ J.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlJ, hJ0⟩
    refine ⟨insert q (J.primeFactors.erase l), ?_, ?_, ?_⟩
    · calc
        (insert q (J.primeFactors.erase l)).card ≤ (J.primeFactors.erase l).card + 1 :=
          Finset.card_insert_le _ _
        _ = J.primeFactors.card := Finset.card_erase_add_one hlmem
        _ ≤ k := hk
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ⟨hq, hlq.symm⟩
      · obtain ⟨hrl, hrJ⟩ := Finset.mem_erase.mp hr
        exact ⟨Nat.prime_of_mem_primeFactors hrJ, hrl⟩
    · intro p hp hpq s hs hd
      by_cases hsl : s = l
      · exact Or.inl hsl
      · have hg : EqSupport.Good N q p :=
          ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpq⟩
        right
        rcases hsplit hs (hd.trans (hrow hg)) with hsq | hsJ
        · exact Finset.mem_insert.mpr (Or.inl hsq)
        · exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hsl, Nat.mem_primeFactors.mpr ⟨hs, hsJ, hJ0⟩⟩)
  · refine ⟨{q}, by simpa using hk1, ?_, ?_⟩
    · intro r hr
      have hrq : r = q := Finset.mem_singleton.mp hr
      subst r
      exact ⟨hq, hlq.symm⟩
    · intro p hp hpq s hs hd
      by_cases hsl : s = l
      · exact Or.inl hsl
      · have hg : EqSupport.Good N q p :=
          ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpq⟩
        right
        apply Finset.mem_singleton.mpr
        rcases hsplit hs (hd.trans (hrow hg)) with hsq | hsJ
        · exact hsq
        · by_contra hsq
          have hσ : s ∣ σ 1 (p ^ (l - 1)) := by rw [hsum p hg.1]; exact hd
          have hmod := (prime_dvd_sigma_prime_pow_of_prime_length hg.1 hs hl hσ).resolve_left hsl
          have hsg : EqSupport.Good N q s := by
            refine ⟨hs, ?_, hsq⟩
            rw [hN]
            exact (hsJ.trans hJm).mul_left _
          have hld := (commonIndex_dvd_row_of_mod_one hl hmod).trans (hrow hsg)
          exact hlJ ((hsplit hl hld).resolve_left hlq)

/-- Tail of the abundancy under a common index prime `l < 286`, `l ≠ q`: if the Euler index
has at most `k` prime factors and `20 * k ≤ l - 2`, the ordinary primes above a bound
`B ≥ l` contribute at most `1 / (1 - 2 k / (B - 1))` to the product of `p / (p - 1)`.
Restricted result; no published source was checked; novelty not verified. -/
theorem prod_ordinary_tail_le_of_common_index {N q a m l k B : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hlq : l ≠ q) (hl286 : l < 286)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk1 : 1 ≤ k) (hk : (eulerIndex q a m).primeFactors.card ≤ k) (h20 : 20 * k ≤ l - 2)
    (hB : l ≤ B) (hkB : k * 2 < B - 1) :
    ∏ p ∈ N.primeFactors.filter (fun p => p ≠ q ∧ B < p), ((p : ℚ) / ((p : ℚ) - 1)) ≤
      1 / (1 - ((k * 2 : ℕ) : ℚ) / ((B : ℚ) - 1)) := by
  obtain ⟨R, hRcard, hR, hsupport⟩ :=
    exists_receivers_of_common_index h hq hN hqm hl hlq hdiv hk1 hk
  refine prod_div_pred_le_of_supported_of_lt_286 (w := k) hl hl2 hl286 R _
    hR hRcard hk1 h20 hB ?_ hkB
  intro p hp
  obtain ⟨hpN, hpq, hpB⟩ := Finset.mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hpN, hpB, hsupport p hpN hpq⟩

end OddPerfect

#print axioms OddPerfect.exists_receivers_of_common_index
#print axioms OddPerfect.prod_ordinary_tail_le_of_common_index
