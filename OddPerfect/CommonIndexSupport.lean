import OddPerfect.EqualExponentSupportModFour
import OddPerfect.EqualExponentSupportSplit
import OddPerfect.KanoldGeneral

/-!
# Support certificates under a common index prime

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and `l`
is an odd prime that divides `e_p + 1` for every ordinary prime `p` (the exponents `e_p` may
differ), and `l ≠ q`. Write `J = eulerIndex q a m` and `row(s) = ∑ i < l, s ^ i =
σ(s ^ (l - 1))`.

The landed checkers `supportCheckFour` and `splitCheck` were proved sound in the family where
every ordinary exponent equals `l - 1`. Their proofs use that hypothesis only in three places,
and each holds under the weaker one:

* for a good prime `s` (a prime factor of `N` other than `q`), `row(s) ∣ σ(s ^ e_s)` since
  `l ∣ e_s + 1`, and `σ(s ^ e_s) ∣ σ(m ^ 2) = q ^ a J` (`row_dvd_common`);
* an odd prime dividing `row(p)` for a good `p` divides `σ(s ^ e_p) ∣ σ(N) = 2 N`, so it
  divides `N`;
* the root source `l` divides `N` by Kanold's divisibility (`OddPerfect.dvd_of_dvd_succ`), and
  `l ≠ q` is a hypothesis.

Results: `supportCheckFour_sound_common` and `splitCheck_sound_common`. The case `q = l`
(possible in this family when `l` is `1` modulo `4`) is not covered. Nothing is excluded by
this module alone.

Restricted result; no published source was checked; novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect.EqSupport

open OddPerfect.EqChain (gm dvd_sigma_of_gm)
open OddPerfect.EqCount (Ctx neqOK_sound weight weight_le)

section Common

variable {N q a m l : ℕ}

/-- The row of a good source divides `q ^ a J`, when `l` divides every ordinary exponent plus
one. -/
theorem row_dvd_common (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) {s : ℕ}
    (hs : Good N q s) : σ 1 (s ^ (l - 1)) ∣ q ^ a * eulerIndex q a m := by
  obtain ⟨hm, -, -, hfm⟩ := euler_frame h hq hN hqm
  have hsN : s ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hs.1, hs.2.1, h.ne_zero⟩
  have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl.one_lt.le
  have hd : l - 1 + 1 ∣ (m ^ 2).factorization s + 1 := by
    rw [hl1, ← hfm s hs.2.2]; exact hdiv s hsN hs.2.2
  rw [← sigma_sq_eq_mul_eulerIndex h hq hN hqm]
  exact (OPNExample.sigma_prime_pow_dvd hs.1 hd).trans
    (sigma_component_dvd' (pow_ne_zero _ hm) hs.1)

/-- An odd prime dividing the row of a good source divides `N`. -/
theorem force_row_common (h : OddPerfect N) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) {p s : ℕ}
    (hp : Good N q p) (hs : s.Prime) (hs2 : s ≠ 2) (hsd : s ∣ σ 1 (p ^ (l - 1))) : s ∣ N := by
  have hpN : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2.1, h.ne_zero⟩
  have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl.one_lt.le
  have hd : l - 1 + 1 ∣ N.factorization p + 1 := by rw [hl1]; exact hdiv p hpN hp.2.2
  exact OPNStarter.force_prime h.perfect hp.1 rfl hs hs2
    (hsd.trans (OPNExample.sigma_prime_pow_dvd hp.1 hd))

/-- Soundness of the piece walk, when `l` divides every ordinary exponent plus one. -/
theorem piecesOK_sound_common (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) {k0 : ℕ}
    (hJ : (eulerIndex q a m).primeFactors.card ≤ k0) {G : List ℕ} (hG : ∀ s ∈ G, Good N q s) :
    ∀ (c : List (ℕ × ℕ × ℕ)) (P k : ℕ), piecesOK l (k0 + 2) G P k c = true →
      Holds q (eulerIndex q a m) P k → False := by
  set J := eulerIndex q a m with hJdef
  have hσ : σ 1 (m ^ 2) = q ^ a * J := sigma_sq_eq_mul_eulerIndex h hq hN hqm
  obtain ⟨hm, -, -, -⟩ := euler_frame h hq hN hqm
  have hJ0 : J ≠ 0 := by
    intro h0
    have := sigma_pos 1 (m ^ 2) (pow_ne_zero 2 hm)
    rw [hσ, h0, mul_zero] at this
    exact lt_irrefl 0 this
  intro c
  induction c with
  | nil =>
    intro P k hr hs
    obtain ⟨-, hPf, hk⟩ := hs
    simp only [piecesOK, decide_eq_true_eq] at hr
    have h1 := Finset.card_le_card (show P.primeFactors ⊆ insert q J.primeFactors from hPf)
    have h2 := Finset.card_insert_le q J.primeFactors
    omega
  | cons e rest ih =>
    obtain ⟨s, M, w⟩ := e
    intro P k hr hs
    simp only [piecesOK, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq,
      beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨⟨hsG, hM1⟩, hgm⟩, hcop⟩, hw⟩, hnext⟩ := hr
    have hgs := hG s hsG
    have hMrow : M ∣ q ^ a * J :=
      (dvd_sigma_of_gm hgs.1 hl.one_lt.le hgm).trans
        (row_dvd_common h hq hN hqm hl hdiv hgs)
    have hM0 : M ≠ 0 := by omega
    have hcop' : Nat.Coprime M P := hcop
    refine ih (P * M) (k + weight w) hnext ⟨mul_ne_zero hs.1 hM0, fun r hr => ?_, ?_⟩
    · rw [Nat.primeFactors_mul hs.1 hM0, Finset.mem_union] at hr
      rcases hr with hr | hr
      · exact hs.2.1 r hr
      · have hrP := Nat.prime_of_mem_primeFactors hr
        have hrd := (Nat.dvd_of_mem_primeFactors hr).trans hMrow
        rcases (Nat.Prime.dvd_mul hrP).mp hrd with h' | h'
        · exact Finset.mem_insert.mpr
            (Or.inl ((Nat.prime_dvd_prime_iff_eq hrP hq).mp (hrP.dvd_of_dvd_pow h')))
        · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hrP, h', hJ0⟩)
    · rw [Nat.Coprime.primeFactors_mul hcop'.symm, Finset.card_union_of_disjoint
        hcop'.symm.disjoint_primeFactors]
      have := weight_le hM1 hw
      have := hs.2.2
      omega

/-- A new source accepted by `srcsOKFour` is good, when `l` divides every ordinary exponent
plus one. -/
theorem srcsOKFour_sound_common (h : OddPerfect N) (hq : q.Prime)
    (hodd : Odd (N.factorization q)) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    ∀ (srcs : List (ℕ × ℕ)) (G : List ℕ), (∀ s ∈ G, Good N q s) → srcsOKFour l G srcs = true →
      ∀ s ∈ srcs.map Prod.fst, Good N q s := by
  have hq4 : q % 4 = 1 := (special_mod_four h hq hodd).1
  intro srcs
  induction srcs with
  | nil => intro G _ _ s hs; simp at hs
  | cons e rest ih =>
    obtain ⟨s, p⟩ := e
    intro G hG hc
    simp only [srcsOKFour, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨hpG, hsP⟩, hs4⟩, hgm⟩, hnext⟩ := hc
    have hsp := sPrime_sound hsP
    have hpg := hG p hpG
    have hsd : s ∣ σ 1 (p ^ (l - 1)) := dvd_sigma_of_gm hpg.1 hl.one_lt.le hgm
    have hsN : s ∣ N := force_row_common h hl hdiv hpg hsp (by rintro rfl; omega) hsd
    have hgood : Good N q s := ⟨hsp, hsN, by omega⟩
    have hG' : ∀ x ∈ s :: G, Good N q x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hgood
      · exact hG x hx
    intro x hx
    rw [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hgood
    · exact ih (s :: G) hG' hnext x hx

/-- A new source accepted by `srcsOKCase` is good, under the meaning `Ctx q qs ex` of the case,
when `l` divides every ordinary exponent plus one. -/
theorem srcsOKCase_sound_common (h : OddPerfect N) (hq : q.Prime)
    (hodd : Odd (N.factorization q)) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) {qs : Option ℕ}
    {ex : List ℕ} (hc : Ctx q qs ex) :
    ∀ (srcs : List (ℕ × ℕ)) (G : List ℕ), (∀ s ∈ G, Good N q s) →
      srcsOKCase l qs ex G srcs = true → ∀ s ∈ srcs.map Prod.fst, Good N q s := by
  have hq4 : q % 4 = 1 := (special_mod_four h hq hodd).1
  intro srcs
  induction srcs with
  | nil => intro G _ _ s hs; simp at hs
  | cons e rest ih =>
    obtain ⟨s, p⟩ := e
    intro G hG hcs
    simp only [srcsOKCase, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      beq_iff_eq] at hcs
    obtain ⟨⟨⟨⟨hsP, hs2⟩, hneq⟩, hsrc⟩, hnext⟩ := hcs
    have hsp := sPrime_sound hsP
    have hsq : s ≠ q := neqOK_sound hq4 hc hneq
    have hsN : s ∣ N := by
      rcases hsrc with ⟨hpG, hgm⟩ | hM
      · have hpg := hG p hpG
        have hsd : s ∣ σ 1 (p ^ (l - 1)) := dvd_sigma_of_gm hpg.1 hl.one_lt.le hgm
        exact force_row_common h hl hdiv hpg hsp (by rintro rfl; omega) hsd
      · cases hqs : qs with
        | none => simp only [hqs] at hM; exact absurd hM (by simp)
        | some Q =>
          simp only [hqs, beq_iff_eq] at hM
          rw [hc.1 Q hqs] at hM
          have hk : 1 + 1 ∣ N.factorization q + 1 := by
            obtain ⟨j, hj⟩ := hodd
            exact ⟨j + 1, by omega⟩
          have hσ : s ∣ σ 1 (q ^ 1) := by
            rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_one,
              pow_zero, pow_one]
            exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_comm]; exact hM)
          exact OPNStarter.force_prime h.perfect hq rfl hsp (by rintro rfl; omega)
            (hσ.trans (OPNExample.sigma_prime_pow_dvd hq hk))
    have hgood : Good N q s := ⟨hsp, hsN, hsq⟩
    have hG' : ∀ x ∈ s :: G, Good N q x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hgood
      · exact hG x hx
    intro x hx
    rw [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hgood
    · exact ih (s :: G) hG' hnext x hx

/-- An accepted case refutes `ω(J) ≤ k`, under the meaning `Ctx q qs ex` of the case, given
that the root source `l` is good and `l` divides every ordinary exponent plus one. -/
theorem caseOK_sound_common {k : ℕ} {qs : Option ℕ} {ex : List ℕ} {srcs : List (ℕ × ℕ)}
    {pieces : List (ℕ × ℕ × ℕ)} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hJ : (eulerIndex q a m).primeFactors.card ≤ k) (hlg : Good N q l) (hc : Ctx q qs ex)
    (hok : caseOK l (k + 2) qs ex srcs pieces = true) : False := by
  simp only [caseOK, Bool.and_eq_true] at hok
  obtain ⟨hsrc, hpc⟩ := hok
  obtain ⟨-, hqa, hao, -⟩ := euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hG0 : ∀ s ∈ [l], Good N q s := fun s hs => by
    rw [List.mem_singleton] at hs
    exact hs ▸ hlg
  have hS := srcsOKCase_sound_common h hq hodd hl hdiv hc srcs [l] hG0 hsrc
  have hG : ∀ s ∈ l :: srcs.map Prod.fst, Good N q s := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hlg
    · exact hS s hs
  cases hqs : qs with
  | none =>
    simp only [hqs] at hpc
    exact piecesOK_sound_common h hq hN hqm hl hdiv hJ hG pieces 1 0 hpc
      ⟨one_ne_zero, by simp, by simp⟩
  | some Q =>
    simp only [hqs] at hpc
    rw [hc.1 Q hqs] at hpc
    refine piecesOK_sound_common h hq hN hqm hl hdiv hJ hG pieces q 1 hpc
      ⟨hq.ne_zero, fun r hr => ?_, by rw [hq.primeFactors]; simp⟩
    rw [hq.primeFactors, Finset.mem_singleton] at hr
    exact Finset.mem_insert.mpr (Or.inl hr)

/-- The root source `l` is good: it divides `N` (Kanold's divisibility) and differs from `q`. -/
theorem root_good_common (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) : Good N q l := by
  obtain ⟨-, hqa, hao, -⟩ := euler_frame h hq hN hqm
  exact ⟨hl, OddPerfect.dvd_of_dvd_succ h hq (hqa ▸ hao) hl hl2 hdiv, hlq⟩

end Common

/-- Soundness of an accepted support certificate with sources that are `3` modulo `4`, in the
family where a prime `l ≠ q` divides `e_p + 1` for every ordinary prime `p` (exponents may
differ). An Euler index `J` with at most `k` prime factors and a certificate accepted with
target `k + 2` give a contradiction. The case `q = l` is not covered. Restricted result; no
published source was checked; novelty not verified. -/
theorem supportCheckFour_sound_common {N q a m l k : ℕ} {srcs : List (ℕ × ℕ)}
    {pieces : List (ℕ × ℕ × ℕ)} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl2 : l ≠ 2) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hJ : (eulerIndex q a m).primeFactors.card ≤ k)
    (hc : supportCheckFour l (k + 2) srcs pieces = true) : False := by
  simp only [supportCheckFour, Bool.and_eq_true] at hc
  obtain ⟨hsrc, hpc⟩ := hc
  obtain ⟨-, hqa, hao, -⟩ := euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hlg := root_good_common h hq hN hqm hl hl2 hlq hdiv
  have hG0 : ∀ s ∈ [l], Good N q s := fun s hs => by
    rw [List.mem_singleton] at hs
    exact hs ▸ hlg
  have hS := srcsOKFour_sound_common h hq hodd hl hdiv srcs [l] hG0 hsrc
  have hG : ∀ s ∈ l :: srcs.map Prod.fst, Good N q s := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hlg
    · exact hS s hs
  exact piecesOK_sound_common h hq hN hqm hl hdiv hJ hG pieces 1 0 hpc
    ⟨one_ne_zero, by simp, by simp⟩

/-- Soundness of an accepted split certificate, in the family where a prime `l ≠ q` divides
`e_p + 1` for every ordinary prime `p` (exponents may differ). An Euler index `J` with at most
`k` prime factors and a certificate accepted by `splitCheck` with target `k + 2` give a
contradiction. The case `q = l` is not covered. Restricted result; no published source was
checked; novelty not verified. -/
theorem splitCheck_sound_common {N q a m l k : ℕ} {msrcs : List (ℕ × ℕ)}
    {mpieces : List (ℕ × ℕ × ℕ)} {cases : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ))}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl2 : l ≠ 2) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hJ : (eulerIndex q a m).primeFactors.card ≤ k)
    (hc : splitCheck l (k + 2) msrcs mpieces cases = true) : False := by
  simp only [splitCheck, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hmain, hall⟩ := hc
  have hlg := root_good_common h hq hN hqm hl hl2 hlq hdiv
  by_cases hmem : q ∈ cases.map Prod.fst
  · obtain ⟨c, hcm, hcq⟩ := List.mem_map.mp hmem
    have hctx : Ctx q (some c.1) [] :=
      ⟨fun Q hQ => by rw [← hcq]; exact (Option.some.inj hQ).symm, by simp⟩
    exact caseOK_sound_common h hq hN hqm hl hdiv hJ hlg hctx (hall c hcm)
  · have hctx : Ctx q none (cases.map Prod.fst) :=
      ⟨fun Q hQ => by simp at hQ, fun r hr hrq => hmem (by rw [← hrq]; exact hr)⟩
    exact caseOK_sound_common h hq hN hqm hl hdiv hJ hlg hctx hmain

end OddPerfect.EqSupport

#print axioms OddPerfect.EqSupport.row_dvd_common
#print axioms OddPerfect.EqSupport.force_row_common
#print axioms OddPerfect.EqSupport.piecesOK_sound_common
#print axioms OddPerfect.EqSupport.srcsOKFour_sound_common
#print axioms OddPerfect.EqSupport.srcsOKCase_sound_common
#print axioms OddPerfect.EqSupport.caseOK_sound_common
#print axioms OddPerfect.EqSupport.root_good_common
#print axioms OddPerfect.EqSupport.supportCheckFour_sound_common
#print axioms OddPerfect.EqSupport.splitCheck_sound_common
