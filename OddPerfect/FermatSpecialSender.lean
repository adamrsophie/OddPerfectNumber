import OddPerfect.SpecialIndexBound
import OddPerfect.IndexCoreSharp
import OddPerfect.Abundancy
import OddPerfect.ForcingClosed

/-!
# Fermat special primes: senders, and the special prime 5

Setting: N = q^a m^2 odd perfect with special prime q, and q - 1 a power of two (q = 5, 17,
257, 65537). A sender is a prime factor p of N with p ≡ 1 modulo q and q dividing e_p + 1.
For such q the special exponent is the sum of the valuations of e_p + 1 at q over the prime
factors p ≡ 1 modulo q. So a sender exists, there are at most a senders, and exactly one
when a = 1. With the bound of `SpecialIndexBound` this gives
q < 4 w^2 (2d + w + 3) 2^(2d + w + 2) + 2 for d ≥ ω(D) and w ≥ ω(D) + a, D the index core.

For q = 5: if 5 divides e_3 + 1 then 11^2 divides N and a = 1; if 5 also divides e_11 + 1
then 3221 divides N and 5 does not divide e_3221 + 1; in both cases 11 or 3221 divides the
index core. If 3 does not divide the index core, then 5 divides e_3 + 1.
The value a = 1 also follows from `factorization_five_eq_one_of_eleven` in `RadicalBound`
(3, 5 and 11 dividing N force the exponent of 5 to be 1); the proof here does not use it.

Statements about a hypothetical odd perfect number; no special prime is excluded and
neither ω(D) nor a is bounded. No published source was checked; novelty not verified.

Note on the list in the setting: 5, 17, 257 and 65537 are examples. No statement of this
library says that the list is complete, and the theorems of this module assume only that
q - 1 is a power of two.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma fss_ne_of_mod_one {p q : ℕ} (hp : p % q = 1) : p ≠ q := by
  rintro rfl
  simp at hp

/-- When the special prime minus one is a power of two, the active primes are exactly the
prime factors congruent to one modulo the special prime.
No published source was checked; novelty not verified. -/
theorem activePrimes_eq_filter_of_pred_two_pow {N q a m k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k) :
    activePrimes N q = N.primeFactors.filter (fun p => p % q = 1) := by
  obtain ⟨-, -, -, hfac⟩ := EqSupport.euler_frame h hq hN hqm
  ext p
  simp only [activePrimes, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hpq, hpN⟩, hpow⟩
    refine ⟨hpN, ?_⟩
    by_contra hmod
    have hpp := Nat.prime_of_mem_primeFactors hpN
    have hev : Even (N.factorization p) := by
      rw [hfac p hpq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact even_two_mul _
    have hodd : Odd (ordCompl[q] (N.factorization p + 1)) :=
      hev.add_one.of_dvd_nat (Nat.ordCompl_dvd _ q)
    generalize ordCompl[q] (N.factorization p + 1) = t at hpow hodd
    obtain ⟨r, hr⟩ := hodd
    have hpred : ¬ q ∣ p - 1 := by
      intro hd
      have he := Nat.add_mod (p - 1) 1 q
      rw [Nat.sub_add_cancel hpp.one_lt.le, Nat.dvd_iff_mod_eq_zero.mp hd, zero_add,
        Nat.mod_mod] at he
      exact hmod (he.trans (Nat.mod_eq_of_lt hq.one_lt))
    have hd : q ∣ p ^ t - 1 := by
      have he := Nat.mod_add_div (p ^ t) q
      rw [hpow] at he
      exact ⟨p ^ t / q, by omega⟩
    have hsigma := sigma_prime_pow_mul_pred hpp (t - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hsigma
    rw [← hsigma] at hd
    exact hmod (mod_eq_one_of_dvd_sigma_of_even hpp hq hk ⟨r, by omega⟩
      ((hq.dvd_mul.mp hd).resolve_right hpred))
  · rintro ⟨hpN, hmod⟩
    refine ⟨⟨fss_ne_of_mod_one hmod, hpN⟩, ?_⟩
    rw [Nat.pow_mod, hmod, one_pow]
    exact Nat.mod_eq_of_lt hq.one_lt

/-- For a special prime whose predecessor is a power of two, the special exponent is the
sum of the index valuations over prime factors congruent to one modulo that prime.
No published source was checked; novelty not verified. -/
theorem special_exponent_eq_sum_of_pred_two_pow {N q a m k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k) :
    a = ∑ p ∈ N.primeFactors.filter (fun p => p % q = 1),
      (N.factorization p + 1).factorization q := by
  have he := special_exponent_eq_add_sum h hq hN hqm
  rw [Nat.factorization_eq_zero_of_not_dvd
    (not_dvd_sigma_indexCore_of_pred_two_pow h hq hN hqm hk), zero_add,
    activePrimes_eq_filter_of_pred_two_pow h hq hN hqm hk] at he
  exact he

/-- If the special prime minus one is a power of two, some prime factor is congruent to one
modulo the special prime and has index divisible by it.
No published source was checked; novelty not verified. -/
theorem exists_sender_of_pred_two_pow {N q a m k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k) :
    ∃ p ∈ N.primeFactors, p % q = 1 ∧ q ∣ N.factorization p + 1 := by
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have he := special_exponent_eq_sum_of_pred_two_pow h hq hN hqm hk
  by_contra hn
  have hz : (∑ p ∈ N.primeFactors.filter (fun p => p % q = 1),
      (N.factorization p + 1).factorization q) = 0 := by
    refine Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd ?_
    obtain ⟨hpN, hp1⟩ := Finset.mem_filter.mp hp
    exact fun hd => hn ⟨p, hpN, hp1, hd⟩
  rw [hz] at he
  exact ha.pos.ne' he

/-- If the special prime minus one is a power of two, the number of senders is at most the
special exponent.
No published source was checked; novelty not verified. -/
theorem card_senders_le_special_exponent_of_pred_two_pow {N q a m k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k) :
    (N.primeFactors.filter (fun p => p % q = 1 ∧ q ∣ N.factorization p + 1)).card ≤ a := by
  let S := N.primeFactors.filter (fun p => p % q = 1 ∧ q ∣ N.factorization p + 1)
  let T := N.primeFactors.filter (fun p => p % q = 1)
  have hST : S ⊆ T := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp'.1, hp'.2.1⟩
  change S.card ≤ a
  calc
    S.card = ∑ _p ∈ S, (1 : ℕ) := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ p ∈ S, (N.factorization p + 1).factorization q := by
      refine Finset.sum_le_sum fun p hp => ?_
      exact hq.factorization_pos_of_dvd (Nat.succ_ne_zero _) (Finset.mem_filter.mp hp).2.2
    _ ≤ ∑ p ∈ T, (N.factorization p + 1).factorization q := Finset.sum_le_sum_of_subset hST
    _ = a := (special_exponent_eq_sum_of_pred_two_pow h hq hN hqm hk).symm

/-- If the special prime minus one is a power of two and the special exponent is one, there
is exactly one sender.
No published source was checked; novelty not verified. -/
theorem existsUnique_sender_of_pred_two_pow {N q m k : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ 1 * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k) :
    ∃! u, u ∈ N.primeFactors ∧ u % q = 1 ∧ q ∣ N.factorization u + 1 := by
  obtain ⟨u, hu⟩ := exists_sender_of_pred_two_pow h hq hN hqm hk
  refine ⟨u, hu, ?_⟩
  intro v hv
  have hc := card_senders_le_special_exponent_of_pred_two_pow h hq hN hqm hk
  exact Finset.card_le_one.mp hc v (Finset.mem_filter.mpr hv) u (Finset.mem_filter.mpr hu)

/-- The special prime is below the stated bound in terms of upper bounds on the core support
and the core support plus special exponent, when its predecessor is a power of two.
No published source was checked; novelty not verified. -/
theorem special_lt_of_pred_two_pow {N q a m k d w : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hk : q - 1 = 2 ^ k)
    (hd : (indexCore N q).primeFactors.card ≤ d)
    (hw : (indexCore N q).primeFactors.card + a ≤ w) :
    q < 4 * w ^ 2 * ((2 * d + w + 3) * 2 ^ (2 * d + w + 2)) + 2 := by
  obtain ⟨p, hpN, hp1, hpdiv⟩ := exists_sender_of_pred_two_pow h hq hN hqm hk
  obtain ⟨-, -, ha, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hapos := ha.pos
  exact special_lt_of_special_dvd_index h hq hN hqm
    ⟨p, hpN, fss_ne_of_mod_one hp1, hpdiv⟩ hd (by omega) (by omega)

private lemma fss_sigma_subrow_dvd {N p b : ℕ} (h : OddPerfect N) (hp : p.Prime)
    (hb : b + 1 ∣ N.factorization p + 1) : σ 1 (p ^ b) ∣ 2 * N := by
  rw [← h.sigma_eq]
  exact (ForcingClosed.sigma_prime_pow_dvd_of_dvd hp hb).trans
    (EqSupport.sigma_component_dvd' h.ne_zero hp)

/-- If five divides the index at three, then the square of eleven divides the odd perfect
number.
No published source was checked; novelty not verified. -/
theorem sq_eleven_dvd_of_five_dvd_three_index {N : ℕ} (h : OddPerfect N)
    (h3 : 5 ∣ N.factorization 3 + 1) : 11 ^ 2 ∣ N := by
  have hd := fss_sigma_subrow_dvd (b := 4) h Nat.prime_three h3
  have he : σ 1 (3 ^ 4) = 11 ^ 2 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    norm_num [Finset.sum_range_succ]
  rw [he] at hd
  exact Nat.Coprime.dvd_of_dvd_mul_left (by decide) hd

private lemma fss_not_abundant {N d : ℕ} (h : OddPerfect N) (hd : d ∣ N)
    (hσ : 2 * d < σ 1 d) : False := by
  rw [sigma_one_apply] at hσ
  have hab := (Nat.abundant_iff_sum_divisors.mpr hσ).of_dvd hd h.ne_zero
  exact ((Nat.perfect_iff_not_abundant_and_not_deficient h.pos.ne).mp h.perfect).1 hab

/-- With special prime five, if five divides the index at three, then the special exponent
is one.
The same value follows from `factorization_five_eq_one_of_eleven` (`RadicalBound`) once
eleven divides N.
No published source was checked; novelty not verified. -/
theorem special_exponent_eq_one_of_five_dvd_three_index {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ a * m ^ 2) (hm : ¬ 5 ∣ m) (h3 : 5 ∣ N.factorization 3 + 1) : a = 1 := by
  obtain ⟨-, hfac, ha, -⟩ := EqSupport.euler_frame h Nat.prime_five hN hm
  have ha4 := (special_mod_four h Nat.prime_five (hfac ▸ ha)).2
  rw [hfac] at ha4
  by_contra hne
  have h55 : 5 ^ 5 ∣ N := by
    rw [hN]
    exact (pow_dvd_pow 5 (by omega : 5 ≤ a)).mul_right _
  have h34 : 3 ^ 4 ∣ N := by
    have hle := Nat.le_of_dvd (Nat.succ_pos _) h3
    exact (Nat.prime_three.pow_dvd_iff_le_factorization h.ne_zero).mpr (by omega)
  have h11sq := sq_eleven_dvd_of_five_dvd_three_index h h3
  have hd : 5 ^ 5 * 3 ^ 4 * 11 ^ 2 ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h55 h34) h11sq
  apply fss_not_abundant h hd
  rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_apply_prime_pow Nat.prime_five, sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
  norm_num [Finset.sum_range_succ]

/-- With special prime five, if five divides the indices at three and eleven, then 3221
divides the odd perfect number and five does not divide the index at 3221.
No published source was checked; novelty not verified. -/
theorem dvd_of_five_dvd_three_index_of_five_dvd_eleven_index {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ a * m ^ 2) (hm : ¬ 5 ∣ m) (h3 : 5 ∣ N.factorization 3 + 1)
    (h11 : 5 ∣ N.factorization 11 + 1) :
    3221 ∣ N ∧ ¬ 5 ∣ N.factorization 3221 + 1 := by
  have hp11 : Nat.Prime 11 := by norm_num
  have hd := fss_sigma_subrow_dvd (b := 4) h hp11 h11
  have he : σ 1 (11 ^ 4) = 16105 := by
    rw [sigma_one_apply_prime_pow hp11]
    norm_num [Finset.sum_range_succ]
  rw [he] at hd
  have hpN : 3221 ∣ N := Nat.Coprime.dvd_of_dvd_mul_left (by norm_num)
    ((show 3221 ∣ 16105 by norm_num).trans hd)
  refine ⟨hpN, ?_⟩
  intro hp5
  have ha := special_exponent_eq_one_of_five_dvd_three_index h hN hm h3
  have hN' : N = 5 ^ 1 * m ^ 2 := by simpa only [ha] using hN
  obtain ⟨u, -, hu⟩ := existsUnique_sender_of_pred_two_pow (k := 2) h Nat.prime_five hN' hm
    (by decide)
  have h11N : 11 ∣ N :=
    (show 11 ∣ 11 ^ 2 by decide).trans (sq_eleven_dvd_of_five_dvd_three_index h h3)
  have hu11 : 11 = u := hu 11
    ⟨Nat.mem_primeFactors.mpr ⟨hp11, h11N, h.ne_zero⟩, by decide, h11⟩
  have hup : 3221 = u := hu 3221
    ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, hpN, h.ne_zero⟩, by decide, hp5⟩
  exact (by decide : (11 : ℕ) ≠ 3221) (hu11.trans hup.symm)

private lemma fss_dvd_indexCore_of_not_dvd_index {N q p : ℕ} (h : OddPerfect N)
    (hp : p.Prime) (hpq : p ≠ q) (hpN : p ∣ N) (hidx : ¬ q ∣ N.factorization p + 1) :
    p ∣ indexCore N q := by
  have he := factorization_indexCore_add_one (N := N) hpq
  rw [Nat.factorization_eq_zero_of_not_dvd hidx, pow_zero, Nat.div_one] at he
  have hpos := hp.factorization_pos_of_dvd h.ne_zero hpN
  exact Nat.dvd_of_factorization_pos (by omega)

/-- With special prime five, if five divides the index at three, then eleven or 3221 divides
the index core.
No published source was checked; novelty not verified. -/
theorem eleven_or_dvd_indexCore_of_five_dvd_three_index {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ a * m ^ 2) (hm : ¬ 5 ∣ m) (h3 : 5 ∣ N.factorization 3 + 1) :
    11 ∣ indexCore N 5 ∨ 3221 ∣ indexCore N 5 := by
  by_cases h11 : 5 ∣ N.factorization 11 + 1
  · obtain ⟨hpN, hp5⟩ := dvd_of_five_dvd_three_index_of_five_dvd_eleven_index h hN hm h3 h11
    exact Or.inr (fss_dvd_indexCore_of_not_dvd_index h (by norm_num) (by decide) hpN hp5)
  · have h11N : 11 ∣ N :=
      (show 11 ∣ 11 ^ 2 by decide).trans (sq_eleven_dvd_of_five_dvd_three_index h h3)
    exact Or.inl (fss_dvd_indexCore_of_not_dvd_index h (by norm_num) (by decide) h11N h11)

/-- With special prime five, if three does not divide the index core, then five divides the
index at three.
No published source was checked; novelty not verified. -/
theorem five_dvd_three_index_of_not_three_dvd_indexCore {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ a * m ^ 2) (hm : ¬ 5 ∣ m) (hD : ¬ 3 ∣ indexCore N 5) :
    5 ∣ N.factorization 3 + 1 := by
  obtain ⟨-, hfac, ha, -⟩ := EqSupport.euler_frame h Nat.prime_five hN hm
  have h3N : 3 ∣ N := half_succ_dvd h Nat.prime_five (hfac ▸ ha)
  by_contra h3
  exact hD (fss_dvd_indexCore_of_not_dvd_index h Nat.prime_three (by decide) h3N h3)

/-- With special prime five, if three does not divide the index core, then the special
exponent is one and either eleven or 3221 divides the index core.
No published source was checked; novelty not verified. -/
theorem special_exponent_eq_one_of_not_three_dvd_indexCore {N a m : ℕ} (h : OddPerfect N)
    (hN : N = 5 ^ a * m ^ 2) (hm : ¬ 5 ∣ m) (hD : ¬ 3 ∣ indexCore N 5) :
    a = 1 ∧ (11 ∣ indexCore N 5 ∨ 3221 ∣ indexCore N 5) := by
  have h3 := five_dvd_three_index_of_not_three_dvd_indexCore h hN hm hD
  exact ⟨special_exponent_eq_one_of_five_dvd_three_index h hN hm h3,
    eleven_or_dvd_indexCore_of_five_dvd_three_index h hN hm h3⟩

end OddPerfect

#print axioms OddPerfect.activePrimes_eq_filter_of_pred_two_pow
#print axioms OddPerfect.special_exponent_eq_sum_of_pred_two_pow
#print axioms OddPerfect.exists_sender_of_pred_two_pow
#print axioms OddPerfect.card_senders_le_special_exponent_of_pred_two_pow
#print axioms OddPerfect.existsUnique_sender_of_pred_two_pow
#print axioms OddPerfect.special_lt_of_pred_two_pow
#print axioms OddPerfect.sq_eleven_dvd_of_five_dvd_three_index
#print axioms OddPerfect.special_exponent_eq_one_of_five_dvd_three_index
#print axioms OddPerfect.dvd_of_five_dvd_three_index_of_five_dvd_eleven_index
#print axioms OddPerfect.eleven_or_dvd_indexCore_of_five_dvd_three_index
#print axioms OddPerfect.five_dvd_three_index_of_not_three_dvd_indexCore
#print axioms OddPerfect.special_exponent_eq_one_of_not_three_dvd_indexCore
