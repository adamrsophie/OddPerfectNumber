import OddPerfect.EqualExponentRowBudget
import OddPerfect.EqualExponentSupport
import OddPerfect.EulerIndexPairEmitters
import OddPerfect.Reciprocity
import OddPerfect.Steuerwald

/-!
# Equal exponents: receivers are `1 mod 4` when the index prime is `3 mod 4`

Let `N = q ^ a * m ^ 2` be an odd perfect number with special prime `q`, `q ∤ m`, and every
ordinary exponent equal to `l - 1` for an odd prime `l`. Write `J = eulerIndex q a m` and
`R_l(x) = ∑ i < l, x ^ i = σ(x ^ (l - 1))`. Suppose `l ≡ 3 mod 4`, `l ∤ a + 1` (so `l ∣ J`),
`ω(J) ≤ 5`, `R_l(l) < q` and `R_l(l)` has at least two prime factors.

Let `P = primeFactors(J) \ {l}` and `B = {r ∈ P : r ≡ 3 mod 4}`. For `s ∈ B` the cofactor
`R_l(s) / l` is `3 mod 4`, so it has a prime factor in `B` other than `s`; two primes `3 mod 4`
cannot divide each other's rows (quadratic reciprocity), so `B` is empty or has at least three
elements. Every prime factor of the seed `R_l(l)` is `1 mod 4` and lies in `P`, so `|B| ≤ 2`
and `B` is empty. Then every ordinary prime is `3 mod 4` or `1 mod 4 l`
(`ordinary_mod_four_of_free_seed`).

Restricted to the family where every ordinary exponent equals `l - 1`; the special exponent and
the number of prime factors of the Euler index stay unbounded in general; the family is not
excluded. Restricted result; no published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- A nonzero natural number whose prime factors are all `1 mod 4` is `1 mod 4`. -/
theorem mod_four_eq_one_of_forall_primeFactors {n : ℕ} (hn : n ≠ 0)
    (h : ∀ r ∈ n.primeFactors, r % 4 = 1) : n % 4 = 1 := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => rfl
  | prime p hp => exact h p (by simp [hp.primeFactors])
  | mul a b iha ihb =>
    have ha : a ≠ 0 := left_ne_zero_of_mul hn
    have hb : b ≠ 0 := right_ne_zero_of_mul hn
    rw [Nat.primeFactors_mul ha hb] at h
    rw [Nat.mul_mod, iha ha (fun r hr => h r (Finset.mem_union_left _ hr)),
      ihb hb (fun r hr => h r (Finset.mem_union_right _ hr))]

/-- A finite set with a relation that has no loops and no two-cycles, in which every element
has a successor inside the set, is empty or has at least three elements. -/
theorem eq_empty_or_three_le_card_of_successor {B : Finset ℕ} (E : ℕ → ℕ → Prop)
    (hloop : ∀ s ∈ B, ¬ E s s) (hcyc : ∀ s ∈ B, ∀ r ∈ B, E s r → ¬ E r s)
    (hsucc : ∀ s ∈ B, ∃ r ∈ B, E s r) : B = ∅ ∨ 3 ≤ B.card := by
  rcases B.eq_empty_or_nonempty with hB | ⟨s, hs⟩
  · exact Or.inl hB
  right
  obtain ⟨r, hr, hsr⟩ := hsucc s hs
  obtain ⟨t, ht, hrt⟩ := hsucc r hr
  have h1 : s ≠ r := by
    intro e
    rw [← e] at hsr
    exact hloop s hs hsr
  have h2 : r ≠ t := by
    intro e
    rw [← e] at hrt
    exact hloop r hr hrt
  have h3 : s ≠ t := by
    intro e
    rw [← e] at hrt
    exact hcyc s hs r hr hsr hrt
  have hsub : ({s, r, t} : Finset ℕ) ⊆ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e <;> rw [e] <;> assumption
  have hc : ({s, r, t} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h3]), Finset.card_pair h2]
  exact hc ▸ Finset.card_le_card hsub

/-- For a prime `l ≡ 3 mod 4`, every prime factor of the seed `∑ i < l, l ^ i` is `1 mod 4`:
it is `1 mod l`, hence a square modulo `l`, while `l` is a square modulo it. -/
theorem prime_dvd_seed_mod_four {l r : ℕ} (hl : l.Prime) (hl4 : l % 4 = 3) (hr : r.Prime)
    (hd : r ∣ ∑ i ∈ Finset.range l, l ^ i) : r % 4 = 1 := by
  have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl.one_lt.le
  have hσ : σ 1 (l ^ (l - 1)) = ∑ i ∈ Finset.range l, l ^ i := by
    rw [sigma_one_apply_prime_pow hl, hl1]
  have hl2 : l ≠ 2 := by omega
  have hodd : (∑ i ∈ Finset.range l, l ^ i) % 4 = 1 :=
    geom_sum_mod_four_of_three hl4 (hl.odd_of_ne_two hl2)
  rw [← hσ] at hd
  have hr2 : r ≠ 2 := by
    intro e
    rw [e] at hd
    have h0 := Nat.mod_eq_zero_of_dvd hd
    rw [hσ] at h0
    omega
  have hrl : r ≠ l := by
    intro e
    rw [e] at hd
    have h1 := sigma_prime_pow_mod_self hl (l - 1)
    rw [Nat.mod_eq_zero_of_dvd hd] at h1
    omega
  rcases prime_dvd_sigma_prime_pow_of_prime_length hl hr hl hd with e | hrmod
  · exact absurd e hrl
  have : Fact l.Prime := ⟨hl⟩
  have : Fact r.Prime := ⟨hr⟩
  have h1 : legendreSym l r = 1 := by
    rw [legendreSym, Int.cast_natCast, ← ZMod.natCast_mod r l, hrmod, Nat.cast_one, map_one]
  have h2 := legendreSym_receiver_of_dvd_sigma_even hl2 hr2 (hl.even_sub_one hl2) hd
  have hr4 : r % 4 = 1 ∨ r % 4 = 3 := by
    have := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
    omega
  rcases hr4 with e | e
  · exact e
  · rw [h1] at h2
    simp [hl4, e] at h2

namespace EqSign

/-- The `p`-adic valuation is the exponent in the factorization. -/
private lemma pv {p n : ℕ} (hp : p.Prime) : padicValNat p n = n.factorization p := by
  rw [Nat.factorization_def _ hp, Nat.padicValNat_def]

/-- Facts on the Euler index in the equal exponent family. -/
private lemma jfacts {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1) :
    eulerIndex q a m ≠ 0 ∧ ¬ q ∣ eulerIndex q a m ∧
      ∀ t ∈ (eulerIndex q a m).primeFactors, t ≠ l →
        t ∈ N.primeFactors ∧ t ≠ q ∧ t % l = 1 := by
  obtain ⟨hm, -, -, hfm⟩ := EqSupport.euler_frame h hq hN hqm
  have hJm : eulerIndex q a m ∣ m ^ 2 := eulerIndex_dvd_sq h hq hN hqm
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm
  have hJ0 : eulerIndex q a m ≠ 0 := fun h0 => hm2 (Nat.eq_zero_of_zero_dvd (h0 ▸ hJm))
  have hqJ : ¬ q ∣ eulerIndex q a m := fun hd => hqm (hq.dvd_of_dvd_pow (hd.trans hJm))
  refine ⟨hJ0, hqJ, fun t ht htl => ?_⟩
  have htp := Nat.prime_of_mem_primeFactors ht
  have htJ := Nat.dvd_of_mem_primeFactors ht
  have htq : t ≠ q := fun e => hqJ (e ▸ htJ)
  have htN : t ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨htp,
    by rw [hN]; exact (htJ.trans hJm).mul_left _, h.ne_zero⟩
  have hσ : σ 1 (m ^ 2) = q ^ a * eulerIndex q a m := sigma_sq_eq_mul_eulerIndex h hq hN hqm
  have htσ : t ∣ σ 1 (m ^ 2) := hσ ▸ htJ.mul_left _
  rw [isMultiplicative_sigma.multiplicative_factorization _ hm2, Finsupp.prod] at htσ
  obtain ⟨p, hp, hpd⟩ := htp.prime.exists_mem_finset_dvd htσ
  rw [Nat.support_factorization] at hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m ^ 2 := Nat.dvd_of_mem_primeFactors hp
  have hpq : p ≠ q := fun e => hqm (hq.dvd_of_dvd_pow (e ▸ hpm))
  have hpN : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp,
    by rw [hN]; exact hpm.mul_left _, h.ne_zero⟩
  rw [← hfm p hpq, hexp p hpN hpq] at hpd
  rcases prime_dvd_sigma_prime_pow_of_prime_length hpp htp hl hpd with e | e
  · exact absurd e htl
  · exact ⟨htN, htq, e⟩

/-- If the prime `l` divides `σ(p ^ (l - 1))`, then `p ≡ 1 mod l`. -/
private lemma mod_of_index_dvd {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (hd : l ∣ σ 1 (p ^ (l - 1))) : p % l = 1 := by
  have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl.one_lt.le
  rcases (prime_dvd_sigma_prime_pow hp hl hd).2 with ⟨e, -⟩ | ⟨h1, hdl, hdl'⟩
  · exact e
  · rw [hl1] at hdl
    have ho : orderOf (p : ZMod l) = l := ((Nat.dvd_prime hl).mp hdl).resolve_left (by omega)
    rw [ho] at hdl'
    have h2 := hl.two_le
    have := Nat.le_of_dvd (by omega) hdl'
    omega

/-- For `s ≡ 1 mod l`, the row of `s` is `l` times a number prime to `l`. -/
private lemma row_split {s l : ℕ} (hs : s.Prime) (hl : l.Prime) (hl2 : l ≠ 2)
    (hsl : s % l = 1) : ∃ U, σ 1 (s ^ (l - 1)) = l * U ∧ ¬ l ∣ U ∧ U ≠ 0 := by
  have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl.one_lt.le
  have hv := padicValNat_sigma_of_mod_eq_one hs hl hl2 hsl (a := l - 1)
  rw [pv hl, pv hl, hl1, hl.factorization_self] at hv
  have hσ0 : σ 1 (s ^ (l - 1)) ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hs.ne_zero)).ne'
  obtain ⟨U, hU⟩ := (hl.dvd_iff_one_le_factorization hσ0).mpr (by omega)
  have hU0 : U ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hU
    exact hσ0 hU
  refine ⟨U, hU, fun hlU => ?_, hU0⟩
  rw [hU, Nat.factorization_mul hl.ne_zero hU0, Finsupp.add_apply,
    hl.factorization_self] at hv
  have := (hl.dvd_iff_one_le_factorization hU0).mp hlU
  omega

/-- Two primes `3 mod 4` cannot divide each other's rows of even length minus one. -/
private lemma not_two_cycle {s r e : ℕ} (hs : s.Prime) (hr : r.Prime) (hs2 : s ≠ 2)
    (hr2 : r ≠ 2) (he : Even e) (hs4 : s % 4 = 3) (hr4 : r % 4 = 3)
    (hrs : r ∣ σ 1 (s ^ e)) : ¬ s ∣ σ 1 (r ^ e) := by
  intro hsr
  have : Fact s.Prime := ⟨hs⟩
  have : Fact r.Prime := ⟨hr⟩
  have h1 := legendreSym_receiver_of_dvd_sigma_even hs2 hr2 he hrs
  have h2 := legendreSym_eq_one_of_dvd_sigma_even (r := s) hr he hsr
  rw [h2] at h1
  simp [hs4, hr4] at h1

end EqSign

/-- Equal exponents, index prime `l ≡ 3 mod 4`, `l ∣ J`, `ω(J) ≤ 5`, and a seed row
`R_l(l) = ∑ i < l, l ^ i` below the special prime with at least two prime factors: every
ordinary prime `p` is `3 mod 4` or `1 mod 4 l`. Let `N = q ^ a * m ^ 2` be an odd perfect number
with special prime `q` and `q ∤ m`. Restricted to the family where every ordinary exponent
equals `l - 1`; the special exponent and the number of prime factors of the Euler index stay
unbounded in general; the family is not excluded. Restricted result; no published source was
checked; novelty not verified. -/
theorem ordinary_mod_four_of_free_seed {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1) (hl4 : l % 4 = 3)
    (hla : ¬ l ∣ a + 1) (hJ : (eulerIndex q a m).primeFactors.card ≤ 5)
    (hseed : 2 ≤ (∑ i ∈ Finset.range l, l ^ i).primeFactors.card)
    (hql : ∑ i ∈ Finset.range l, l ^ i < q) :
    ∀ p ∈ N.primeFactors, p ≠ q → p % 4 = 3 ∨ p % (4 * l) = 1 := by
  classical
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hq4 : q % 4 = 1 := (special_mod_four h hq hodd).1
  have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl.one_lt.le
  have hsig : ∀ x : ℕ, x.Prime → σ 1 (x ^ (l - 1)) = ∑ i ∈ Finset.range l, x ^ i :=
    fun x hx => by rw [sigma_one_apply_prime_pow hx, hl1]
  have hlodd : Odd l := hl.odd_of_ne_two hl2
  have he : Even (l - 1) := hl.even_sub_one hl2
  have hlN : l ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hl, ?_, h.ne_zero⟩
    by_contra hc
    exact not_all_exponents_eq_pred_prime h hq hodd hl hl2 hc hexp
  have hlq : l ≠ q := by
    intro e
    rw [e] at hl4
    omega
  obtain ⟨hJ0, -, hJs⟩ := EqSign.jfacts h hq hN hqm hl hexp
  -- `l` divides `J`.
  have hlJ : l ∈ (eulerIndex q a m).primeFactors := by
    have hv := padicValNat_eulerIndex_index_add h hq hN hqm hl hl2 hexp
    rw [EqSign.pv hl, EqSign.pv hl, Nat.factorization_eq_zero_of_not_dvd hla] at hv
    have h3 := hl.two_le
    exact Nat.mem_primeFactors.mpr
      ⟨hl, (hl.dvd_iff_one_le_factorization hJ0).mpr (by omega), hJ0⟩
  -- A prime factor of the row of an ordinary prime is `q` or a prime factor of `J`.
  have hfac : ∀ s ∈ N.primeFactors, s ≠ q → ∀ r : ℕ, r.Prime → r ∣ σ 1 (s ^ (l - 1)) →
      r = q ∨ r ∈ (eulerIndex q a m).primeFactors := by
    intro s hs hsq r hr hd
    have hrow := EqSupport.row_dvd h hq hN hqm hexp
      ⟨Nat.prime_of_mem_primeFactors hs, Nat.dvd_of_mem_primeFactors hs, hsq⟩
    rcases (Nat.Prime.dvd_mul hr).mp (hd.trans hrow) with e | e
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow e))
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hr, e, hJ0⟩)
  obtain ⟨P, hP⟩ : ∃ P, P = (eulerIndex q a m).primeFactors.erase l := ⟨_, rfl⟩
  have hPm : ∀ r, r ∈ P ↔ r ≠ l ∧ r ∈ (eulerIndex q a m).primeFactors := fun r => by
    rw [hP, Finset.mem_erase]
  -- A divisor of a row prime to `l` is `1 mod 4` unless it has a prime factor `3 mod 4`
  -- in `P`.
  have hcof : ∀ s ∈ N.primeFactors, s ≠ q → ∀ U : ℕ, U ∣ σ 1 (s ^ (l - 1)) → ¬ l ∣ U →
      U ≠ 0 → U % 4 = 1 ∨ ∃ r ∈ P, r ∣ U ∧ r % 4 = 3 := by
    intro s hs hsq U hU hlU hU0
    by_cases hex : ∃ r ∈ P, r ∣ U ∧ r % 4 = 3
    · exact Or.inr hex
    left
    simp only [not_exists, not_and] at hex
    refine mod_four_eq_one_of_forall_primeFactors hU0 fun r hr => ?_
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrU := Nat.dvd_of_mem_primeFactors hr
    rcases hfac s hs hsq r hrp (hrU.trans hU) with e | hrJ
    · rw [e]
      exact hq4
    · have hrl : r ≠ l := by
        intro e
        rw [e] at hrU
        exact hlU hrU
      obtain ⟨hrN, -, -⟩ := hJs r hrJ hrl
      have hr2 : r ≠ 2 := fun e => h.not_two_dvd (e ▸ Nat.dvd_of_mem_primeFactors hrN)
      have h3 := hex r ((hPm r).mpr ⟨hrl, hrJ⟩) hrU
      have := Nat.odd_iff.mp (hrp.odd_of_ne_two hr2)
      omega
  obtain ⟨B, hB⟩ : ∃ B, B = P.filter fun r => r % 4 = 3 := ⟨_, rfl⟩
  have hBm : ∀ s ∈ B, s ∈ N.primeFactors ∧ s ≠ q ∧ s % l = 1 ∧ s.Prime ∧ s ≠ 2 ∧
      s % 4 = 3 ∧ s ∈ P := by
    intro s hsB
    rw [hB, Finset.mem_filter] at hsB
    obtain ⟨hsl, hsJ⟩ := (hPm s).mp hsB.1
    obtain ⟨hsN, hsq, hsmod⟩ := hJs s hsJ hsl
    exact ⟨hsN, hsq, hsmod, Nat.prime_of_mem_primeFactors hsN,
      fun e => h.not_two_dvd (e ▸ Nat.dvd_of_mem_primeFactors hsN), hsB.2, hsB.1⟩
  -- Every element of `B` has a successor in `B`.
  have hBsucc : ∀ s ∈ B, ∃ r ∈ B, r ∣ σ 1 (s ^ (l - 1)) := by
    intro s hsB
    obtain ⟨hsN, hsq, hsmod, hsp, -, hs4, -⟩ := hBm s hsB
    obtain ⟨U, hU, hlU, hU0⟩ := EqSign.row_split hsp hl hl2 hsmod
    have hR4 : (σ 1 (s ^ (l - 1))) % 4 = 1 := by
      rw [hsig s hsp]
      exact geom_sum_mod_four_of_three hs4 hlodd
    have hU4 : U % 4 = 3 := by
      rw [hU, Nat.mul_mod, hl4] at hR4
      omega
    have hUd : U ∣ σ 1 (s ^ (l - 1)) := Dvd.intro_left l hU.symm
    rcases hcof s hsN hsq U hUd hlU hU0 with h1 | ⟨r, hrP, hrU, hr4⟩
    · omega
    · refine ⟨r, ?_, hrU.trans hUd⟩
      rw [hB]
      exact Finset.mem_filter.mpr ⟨hrP, hr4⟩
  have hBc : B = ∅ ∨ 3 ≤ B.card := by
    refine eq_empty_or_three_le_card_of_successor (fun s r => r ∣ σ 1 (s ^ (l - 1)))
      ?_ ?_ hBsucc
    · intro s hsB hss
      obtain ⟨-, -, -, hsp, -, -, -⟩ := hBm s hsB
      have h1 := sigma_prime_pow_mod_self hsp (l - 1)
      rw [Nat.mod_eq_zero_of_dvd hss] at h1
      omega
    · intro s hsB r hrB hsr hrs
      obtain ⟨-, -, -, hsp, hs2, hs4, -⟩ := hBm s hsB
      obtain ⟨-, -, -, hrp, hr2, hr4, -⟩ := hBm r hrB
      exact EqSign.not_two_cycle hsp hrp hs2 hr2 he hs4 hr4 hsr hrs
  -- The seed has its prime factors in `P`, all `1 mod 4`.
  have hseedP : (∑ i ∈ Finset.range l, l ^ i).primeFactors ⊆ P.filter fun r => r % 4 = 1 := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hr4 := prime_dvd_seed_mod_four hl hl4 hrp hrd
    rw [← hsig l hl] at hrd
    refine Finset.mem_filter.mpr ⟨(hPm r).mpr ⟨?_, ?_⟩, hr4⟩
    · intro e
      rw [e] at hrd
      have h1 := sigma_prime_pow_mod_self hl (l - 1)
      rw [Nat.mod_eq_zero_of_dvd hrd] at h1
      omega
    · rcases hfac l hlN hlq r hrp hrd with e | hrJ
      · exfalso
        rw [e] at hrd
        have hpos : 0 < σ 1 (l ^ (l - 1)) := sigma_pos 1 _ (pow_ne_zero _ hl.ne_zero)
        have hle := Nat.le_of_dvd hpos hrd
        rw [hsig l hl] at hle
        omega
      · exact hrJ
  have hPc : P.card + 1 = (eulerIndex q a m).primeFactors.card := by
    rw [hP]
    exact Finset.card_erase_add_one hlJ
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun r => r % 4 = 3)
  rw [← hB] at hsplit
  have hsub : (P.filter fun r => r % 4 = 1) ⊆ P.filter fun r => ¬ r % 4 = 3 := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have hc1 := Finset.card_le_card hseedP
  have hc2 := Finset.card_le_card hsub
  have hB0 : B = ∅ := by
    rcases hBc with e | e
    · exact e
    · omega
  have hPno : ∀ r ∈ P, ¬ r % 4 = 3 := by
    intro r hr h3
    have hrB : r ∈ B := by
      rw [hB]
      exact Finset.mem_filter.mpr ⟨hr, h3⟩
    rw [hB0] at hrB
    exact Finset.notMem_empty r hrB
  -- Conclusion for an ordinary prime.
  intro p hpN hpq
  have hpp := Nat.prime_of_mem_primeFactors hpN
  have hp2 : p ≠ 2 := fun e => h.not_two_dvd (e ▸ Nat.dvd_of_mem_primeFactors hpN)
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
    omega
  by_cases hpl : p = l
  · left
    rw [hpl]
    exact hl4
  by_cases hpm : p % l = 1
  · right
    obtain ⟨U, hU, hlU, hU0⟩ := EqSign.row_split hpp hl hl2 hpm
    have hU4 : U % 4 = 1 := by
      rcases hcof p hpN hpq U (Dvd.intro_left l hU.symm) hlU hU0 with e | ⟨r, hrP, -, hr4⟩
      · exact e
      · exact absurd hr4 (hPno r hrP)
    have hp41 : p % 4 = 1 := by
      rcases hp4 with e | e
      · exact e
      · have hR := geom_sum_mod_four_of_three e hlodd
        rw [← hsig p hpp, hU, Nat.mul_mod, hl4, hU4] at hR
        norm_num at hR
    have hcop : Nat.Coprime 4 l := by
      have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h4]
      exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hlodd)
    have hm4 : p ≡ 1 [MOD 4] := by
      unfold Nat.ModEq
      omega
    have hml : p ≡ 1 [MOD l] := by
      unfold Nat.ModEq
      rw [hpm, Nat.mod_eq_of_lt hl.one_lt]
    have h3 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm4, hml⟩
    unfold Nat.ModEq at h3
    rw [h3]
    have := hl.two_le
    exact Nat.mod_eq_of_lt (by omega)
  · left
    have hlR : ¬ l ∣ σ 1 (p ^ (l - 1)) := fun hd => hpm (EqSign.mod_of_index_dvd hpp hl hd)
    have hR0 : σ 1 (p ^ (l - 1)) ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hpp.ne_zero)).ne'
    have hR4 : σ 1 (p ^ (l - 1)) % 4 = 1 := by
      rcases hcof p hpN hpq _ dvd_rfl hlR hR0 with e | ⟨r, hrP, -, hr4⟩
      · exact e
      · exact absurd hr4 (hPno r hrP)
    rcases hp4 with e | e
    · have hR := geom_sum_mod_four_of_one (ℓ := l) e
      rw [← hsig p hpp, hR4, hl4] at hR
      omega
    · exact e

end OddPerfect

#print axioms OddPerfect.mod_four_eq_one_of_forall_primeFactors
#print axioms OddPerfect.eq_empty_or_three_le_card_of_successor
#print axioms OddPerfect.prime_dvd_seed_mod_four
#print axioms OddPerfect.ordinary_mod_four_of_free_seed
