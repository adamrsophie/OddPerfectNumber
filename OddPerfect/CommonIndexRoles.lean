import OddPerfect.CommonIndexSupport
import OddPerfect.Cyclotomic
import OddPerfect.SpecialPrime

/-! # Prime roles under a common index

Let `N = q ^ a * m ^ 2` be odd perfect with special prime `q` and `q ∤ m`. An odd prime
`l ≠ q` is a common index prime if it divides every ordinary exponent plus one. An ordinary
row is the sum of the first `l` powers of an ordinary prime.

If `q % l ≠ 1`, every prime dividing an ordinary row other than `l` belongs to the prime
factors of the Euler index `J = eulerIndex q a m` with `l` erased. Kanold's divisibility makes
`l` an ordinary source. Its row exceeds `1` and is `1` modulo `l`, so it has a prime divisor
other than `l`. That prime belongs to `J` and is `1` modulo `l`, so its own row forces `l ∣ J`.
This reserves one prime factor of `J` outside the receiver set.

The special prime is at least `2 * l + 1` when `q % l = 1`. If it is `5`, then `3` divides
`N`; otherwise it is at least `13`. These facts follow from the special prime congruence and
the divisibility of `N` by `(q + 1) / 2`.

Restricted result; no published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem roles_dvd_row_of_mod_one {p l : ℕ} (hl : l.Prime) (hp : p % l = 1) :
    l ∣ ∑ i ∈ Finset.range l, p ^ i := by
  have hc : (p : ZMod l) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 l).mpr
      (by rw [hp, Nat.mod_eq_of_lt hl.one_lt])
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have hz : (l : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl l)
  simpa only [hc, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hz

/-- If the special prime is not `1` modulo the common index prime `l`, the ordinary rows
share a set of prime receivers other than `l` whose size plus one is at most `k`.

Restricted result; no published source was checked; novelty not verified. -/
theorem exists_receivers_of_common_index_of_special_mod_ne_one {N q a m l k : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl2 : l ≠ 2) (hlq : l ≠ q) (hq1 : q % l ≠ 1)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk : (eulerIndex q a m).primeFactors.card ≤ k) :
    ∃ R : Finset ℕ, R.card + 1 ≤ k ∧ (∀ r ∈ R, r.Prime ∧ r ≠ l) ∧
      ∀ p ∈ N.primeFactors, p ≠ q → ∀ s : ℕ, s.Prime →
        s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R := by
  let J := eulerIndex q a m
  obtain ⟨hm, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hJm : J ∣ m ^ 2 := eulerIndex_dvd_sq h hq hN hqm
  have hJ0 : J ≠ 0 := fun h0 => (pow_ne_zero 2 hm) (Nat.eq_zero_of_zero_dvd (h0 ▸ hJm))
  have hlLength : l - 1 + 1 = l := Nat.sub_add_cancel hl.one_lt.le
  have hsum : ∀ p : ℕ, p.Prime → σ 1 (p ^ (l - 1)) = ∑ i ∈ Finset.range l, p ^ i := by
    intro p hp
    rw [sigma_one_apply_prime_pow hp, hlLength]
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
  have hreceiver : ∀ {p s : ℕ}, EqSupport.Good N q p → s.Prime → s ≠ l →
      s ∣ (∑ i ∈ Finset.range l, p ^ i) → s ∣ J ∧ s % l = 1 := by
    intro p s hp hs hsl hd
    have hσ : s ∣ σ 1 (p ^ (l - 1)) := by
      rw [hsum p hp.1]
      exact hd
    have hmod := (prime_dvd_sigma_prime_pow_of_prime_length hp.1 hs hl hσ).resolve_left hsl
    have hsq : s ≠ q := fun heq => hq1 (heq ▸ hmod)
    exact ⟨(hsplit hs (hd.trans (hrow hp))).resolve_left hsq, hmod⟩
  have hlg : EqSupport.Good N q l := ⟨hl, dvd_of_dvd_succ h hq hodd hl hl2 hdiv, hlq⟩
  let L := ∑ i ∈ Finset.range l, l ^ i
  have hL1 : 1 < L := by
    have hsmall : 1 + l ≤ L := calc
      1 + l = ∑ i ∈ Finset.range 2, l ^ i := by simp [Finset.sum_range_succ]
      _ ≤ L := Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hl.two_le)
    have hlpos := hl.pos
    omega
  have hLmod : L % l = 1 := by
    have hLsum : L = (∑ i ∈ Finset.range (l - 1), l ^ (i + 1)) + 1 := calc
      L = ∑ i ∈ Finset.range (l - 1 + 1), l ^ i :=
        congrArg (fun n => ∑ i ∈ Finset.range n, l ^ i) hlLength.symm
      _ = _ := by rw [Finset.sum_range_succ', pow_zero]
    have htail : l ∣ ∑ i ∈ Finset.range (l - 1), l ^ (i + 1) :=
      Finset.dvd_sum fun i _ => dvd_pow_self l (Nat.succ_ne_zero i)
    rw [hLsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd htail, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hl.one_lt
  let s := L.minFac
  have hs : s.Prime := Nat.minFac_prime hL1.ne'
  have hsL : s ∣ L := Nat.minFac_dvd L
  have hsl : s ≠ l := by
    intro heq
    have hz := Nat.mod_eq_zero_of_dvd (show l ∣ L from heq ▸ hsL)
    rw [hLmod] at hz
    exact (by decide : (1 : ℕ) ≠ 0) hz
  obtain ⟨hsJ, hsmod⟩ := hreceiver hlg hs hsl hsL
  have hsg : EqSupport.Good N q s := by
    refine ⟨hs, ?_, fun heq => hq1 (heq ▸ hsmod)⟩
    rw [hN]
    exact (hsJ.trans hJm).mul_left _
  have hlJ : l ∣ J :=
    (hsplit hl ((roles_dvd_row_of_mod_one hl hsmod).trans (hrow hsg))).resolve_left hlq
  have hlmem : l ∈ J.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlJ, hJ0⟩
  refine ⟨J.primeFactors.erase l, ?_, ?_, ?_⟩
  · calc
      (J.primeFactors.erase l).card + 1 = J.primeFactors.card := Finset.card_erase_add_one hlmem
      _ ≤ k := hk
  · intro r hr
    obtain ⟨hrl, hrJ⟩ := Finset.mem_erase.mp hr
    exact ⟨Nat.prime_of_mem_primeFactors hrJ, hrl⟩
  · intro p hp hpq t ht hd
    by_cases htl : t = l
    · exact Or.inl htl
    · have hpg : EqSupport.Good N q p :=
        ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpq⟩
      have htJ := (hreceiver hpg ht htl hd).1
      exact Or.inr (Finset.mem_erase.mpr ⟨htl, Nat.mem_primeFactors.mpr ⟨ht, htJ, hJ0⟩⟩)

/-- A special prime that is `1` modulo an odd prime `l` is at least `2 * l + 1`.

Restricted result; no published source was checked; novelty not verified. -/
theorem two_mul_add_one_le_special_of_mod_one {N q l : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hodd : Odd (N.factorization q)) (hl : l.Prime) (hl2 : l ≠ 2) (hq1 : q % l = 1) :
    2 * l + 1 ≤ q := by
  have hq4 := (special_mod_four h hq hodd).1
  have hlodd : l % 2 = 1 := hl.eq_two_or_odd.resolve_left hl2
  have hq2 := hq.two_le
  have hsplit := Nat.mod_add_div q l
  rw [hq1] at hsplit
  have hbound (t : ℕ) (ht : 1 + l * t = q) : 2 ≤ t := by
    by_cases ht0 : t = 0
    · rw [ht0, mul_zero, add_zero] at ht
      omega
    by_cases ht1 : t = 1
    · rw [ht1, mul_one] at ht
      omega
    omega
  calc
    2 * l + 1 = 1 + l * 2 := by ac_rfl
    _ ≤ 1 + l * (q / l) := Nat.add_le_add_left (Nat.mul_le_mul_left l (hbound _ hsplit)) 1
    _ = q := hsplit

/-- If the special prime is `5`, then `3` is an ordinary prime factor.

Restricted result; no published source was checked; novelty not verified. -/
theorem three_mem_primeFactors_of_special_five {N : ℕ} (h : OddPerfect N)
    (hodd : Odd (N.factorization 5)) : 3 ∈ N.primeFactors := by
  have h3 : 3 ∣ N := half_succ_dvd h Nat.prime_five hodd
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, h.ne_zero⟩

/-- A special prime other than `5` is at least `13`.

Restricted result; no published source was checked; novelty not verified. -/
theorem thirteen_le_special_of_ne_five {N q : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hodd : Odd (N.factorization q)) (hq5 : q ≠ 5) : 13 ≤ q := by
  have hq4 := (special_mod_four h hq hodd).1
  have hq2 := hq.two_le
  have hq9 : q ≠ 9 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 9) hq
  omega

end OddPerfect

#print axioms OddPerfect.exists_receivers_of_common_index_of_special_mod_ne_one
#print axioms OddPerfect.two_mul_add_one_le_special_of_mod_one
#print axioms OddPerfect.three_mem_primeFactors_of_special_five
#print axioms OddPerfect.thirteen_le_special_of_ne_five
