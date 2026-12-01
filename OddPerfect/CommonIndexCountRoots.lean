import OddPerfect.CommonIndexCountSteps
import OddPerfect.EulerIndexMissingRoot
import OddPerfect.CommonIndexCountReceivers
import OddPerfect.CommonIndexUniform
import OddPerfect.CommonIndexSevenAll
import OddPerfect.CommonIndexCountRootsData61
import OddPerfect.CommonIndexCountRootsData73
import OddPerfect.CommonIndexCountRootsData89
import OddPerfect.CommonIndexCountRootsData97
import OddPerfect.CommonIndexCountRootsData101
import OddPerfect.CommonIndexCountRootsData109
import OddPerfect.CommonIndexCountRootsData113
import OddPerfect.CommonIndexCountRootsData149

/-!
# Common index counts from roots of the special prime plus one

Setting: N = q^a m^2 odd perfect, J the Euler index, l an odd prime dividing e + 1 for
every ordinary exponent e. When l is the special prime the landed counting certificates
do not apply, because they start from l as an ordinary prime. Here the certificates start
from the odd prime divisors of q + 1. Each such root is in J, or its absence costs
2 (l - 1 - c) prime factors of J, with c its valuation in q + 1; in both cases the bound
of the table holds. Results: for l = q the bounds 64, 11, 77, 101, 107, 101, 118, 8 at
l = 61, 73, 89, 97, 101, 109, 113, 149, and the special exponent floors
65, 13, 77, 101, 105, 101, 117, 9; for l = 113 different from q the bound 115 (exact
weight of the landed certificate); for q = 5 the bound l + 2 at the fourteen primes with
a landed counting certificate; for every special prime the bounds 62, 11, 77, 98, 102,
101, 115 at l = 61, 73, 89, 97, 101, 109, 113 and the bound seven at 149. The smaller
values at 73, 89, 109, 149 are limits of the certificate search, not statements about
these primes. A common index prime is not known to exist for an odd perfect number;
the number of prime factors of J and the special exponent stay unbounded above and
the family is not excluded.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private lemma roots_special_count {N q a m l W K : ℕ}
    {pc : List (ℕ × ℕ × List ℕ)} {c : List (ℕ × ℕ × ℕ)}
    {T : Finset ℕ} {v : ℕ → ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hlq : l = q) (hl2 : l ≠ 2)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hpc : Pratt.check pc = true) (hs : EqCount.steps l pc (some l) [] false 1 c = true)
    (hw : EqCount.weightOf c = W) (hK : W + T.card = K)
    (hT : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r < l ∧ r ∣ l + 1 ∧
      ¬ r ^ (v r + 1) ∣ l + 1 ∧ K ≤ 2 * (l - 1 - v r)) :
    K ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  let S := (eulerIndex l a m).primeFactors.filter fun r => r % l = 1
  have hB : W ≤ S.card := by
    rw [← hw]
    exact
      weightOf_le_card_filter_eulerIndex_of_steps_of_special hpc hq hl2 hs h hq hN hqm rfl hdiv
  have hS : S ⊆ (eulerIndex l a m).primeFactors := by
    intro r hr
    exact (Finset.mem_filter.mp hr).1
  have hST : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro r hrS hrT
    obtain ⟨hrp, -, hrlt, -⟩ := hT r hrT
    have hrmod : r % l = 1 := (Finset.mem_filter.mp hrS).2
    rw [Nat.mod_eq_of_lt hrlt] at hrmod
    have := hrp.two_le
    omega
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization l) := hqa ▸ hao
  rw [← hK]
  refine add_card_le_card_primeFactors_eulerIndex_of_common_index_of_roots
    (l := l) (c := v) h hq hN hqm hS hB hST ?_
  intro r hr
  obtain ⟨hrp, hr2, -, hrd, hrv, hcost⟩ := hT r hr
  obtain ⟨hrN, hrl⟩ := mem_primeFactors_of_dvd_special_succ h hq hodd hrp hr2 hrd
  refine ⟨hrp, hr2, hrd, hrv, hdiv r hrN hrl, ?_⟩
  rwa [hK]

private lemma roots_special_exponent {N q a m l W : ℕ}
    {pc : List (ℕ × ℕ × List ℕ)} {c : List (ℕ × ℕ × ℕ)}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hlq : l = q) (hl2 : l ≠ 2)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hpc : Pratt.check pc = true) (hs : EqCount.steps l pc (some l) [] false 1 c = true)
    (hw : EqCount.weightOf c = W) : W ≤ a := by
  subst l
  rw [← hw]
  exact weightOf_le_special_exponent_of_steps_of_special hpc hq hl2 hs h hq hN hqm rfl hdiv

private lemma roots_index_mem_of_dvd {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hd : l ∣ eulerIndex q a m) :
    l ∈ (eulerIndex q a m).primeFactors := by
  obtain ⟨hm, -, -, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hJm := eulerIndex_dvd_sq h hq hN hqm
  have hJ0 : eulerIndex q a m ≠ 0 := fun h0 =>
    (pow_ne_zero 2 hm) (Nat.eq_zero_of_zero_dvd (h0 ▸ hJm))
  exact Nat.mem_primeFactors.mpr ⟨hl, hd, hJ0⟩

private lemma roots_index_insert {J l : ℕ} {S : Finset ℕ}
    (hS : S = J.primeFactors.filter fun r => r % l = 1) (hl : l ∈ J.primeFactors) :
    insert l S ⊆ J.primeFactors ∧ (insert l S).card = S.card + 1 := by
  subst S
  constructor
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hl
    · exact (Finset.mem_filter.mp hr).1
  · refine Finset.card_insert_of_notMem ?_
    intro hr
    have hrmod : l % l = 1 := (Finset.mem_filter.mp hr).2
    simp at hrmod

private lemma roots_main113_weight : EqCount.weightOf EqCount.main113 = 115 := by
  decide +kernel

/-- The table bounds the distinct prime factors of the Euler index when the common index
prime equals the special prime, for the listed primes from 61 through 149. The smaller
bounds at 73, 89, 109, and 149 reflect limits of the certificate search.

Restricted result; no published source was checked; novelty not verified. -/
theorem le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem {N q a m l K : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hmem : (l, K) ∈ [(61, 64), (73, 11), (89, 77), (97, 101), (101, 107), (109, 101),
      (113, 118), (149, 8)])
    (hlq : l = q) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    K ≤ (eulerIndex q a m).primeFactors.card := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine roots_special_count (T := {31}) (v := fun _ => 1) h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc61_ok EqCount.rootCert61_ok EqCount.rootCert61_weight (by decide) ?_
    intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine roots_special_count (T := {37}) (v := fun _ => 1) h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc73_ok EqCount.rootCert73_ok EqCount.rootCert73_weight (by decide) ?_
    intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine roots_special_count (T := {3, 5}) (v := fun r => if r = 3 then 2 else 1)
      h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc89_ok EqCount.rootCert89_ok EqCount.rootCert89_weight (by decide) ?_
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    all_goals exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine roots_special_count (T := {7}) (v := fun _ => 2) h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc97_ok EqCount.rootCert97_ok EqCount.rootCert97_weight (by decide) ?_
    intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine roots_special_count (T := {3, 17}) (v := fun _ => 1)
      h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc101_ok EqCount.rootCert101_ok EqCount.rootCert101_weight (by decide) ?_
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    all_goals exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine roots_special_count (T := {5, 11}) (v := fun _ => 1)
      h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc109_ok EqCount.rootCert109_ok EqCount.rootCert109_weight (by decide) ?_
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    all_goals exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine roots_special_count (T := {3, 19}) (v := fun _ => 1)
      h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc113_ok EqCount.rootCert113_ok EqCount.rootCert113_weight (by decide) ?_
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    all_goals exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine roots_special_count (T := {3, 5}) (v := fun r => if r = 5 then 2 else 1)
      h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc149_ok EqCount.rootCert149_ok EqCount.rootCert149_weight (by decide) ?_
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    all_goals exact ⟨by norm_num, by decide, by decide, by decide, by decide, by decide⟩

/-- The table bounds the special exponent when the common index prime equals the special
prime, for the listed primes from 61 through 149. The floors at 73, 89, 109, and 149
reflect limits of the certificate search.

Restricted result; no published source was checked; novelty not verified. -/
theorem le_special_exponent_of_common_index_of_special_of_mem {N q a m l A : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hmem : (l, A) ∈ [(61, 65), (73, 13), (89, 77), (97, 101), (101, 105), (109, 101),
      (113, 117), (149, 9)])
    (hlq : l = q) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    A ≤ a := by
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have ha : a % 4 = 1 := by
    rw [← hqa]
    exact (special_mod_four h hq (hqa ▸ hao)).2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := roots_special_exponent h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc61_ok EqCount.rootCert61_ok EqCount.rootCert61_weight
    omega
  · have := roots_special_exponent h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc73_ok EqCount.rootCert73_ok EqCount.rootCert73_weight
    omega
  · have := roots_special_exponent h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc89_ok EqCount.rootCert89_ok EqCount.rootCert89_weight
    omega
  · have := roots_special_exponent h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc97_ok EqCount.rootCert97_ok EqCount.rootCert97_weight
    omega
  · exact roots_special_exponent h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc101_ok EqCount.rootCert101_ok EqCount.rootCert101_weight
  · have := roots_special_exponent h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc109_ok EqCount.rootCert109_ok EqCount.rootCert109_weight
    omega
  · have := roots_special_exponent h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc113_ok EqCount.rootCert113_ok EqCount.rootCert113_weight
    omega
  · have := roots_special_exponent h hq hN hqm hlq (by decide) hdiv
      EqCount.rootPc149_ok EqCount.rootCert149_ok EqCount.rootCert149_weight
    omega

/-- The counting certificate has weight 115 for the common index prime 113, giving 115
distinct prime factors of the Euler index when the special prime differs from 113.

Restricted result; no published source was checked; novelty not verified. -/
theorem le_card_primeFactors_eulerIndex_of_common_index_113_of_ne {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hq113 : q ≠ 113)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 113 ∣ N.factorization p + 1) :
    115 ≤ (eulerIndex q a m).primeFactors.card := by
  let J := eulerIndex q a m
  let S := J.primeFactors.filter fun r => r % 113 = 1
  have hl : Nat.Prime 113 := by norm_num
  have hlq : 113 ≠ q := Ne.symm hq113
  have hlJ : 113 ∣ J := dvd_eulerIndex_of_common_index h hq hN hqm hl (by decide) hlq hdiv
  have hlmem : 113 ∈ J.primeFactors := roots_index_mem_of_dvd h hq hN hqm hl hlJ
  have hlN : 113 ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hl, ?_, h.ne_zero⟩
    rw [hN]
    exact (hlJ.trans (eulerIndex_dvd_sq h hq hN hqm)).mul_left _
  have hrun : EqCount.run 113 EqCount.pc113 none [] 1 0 EqCount.main113 = true :=
    EqCount.main113_ok
  have hctx : EqCount.Ctx q none [] := ⟨by simp, by simp⟩
  have hstep := EqCount.steps_of_run EqCount.main113 1 0 hrun
  have hcard : 115 ≤ S.card + 1 := by
    rw [← roots_main113_weight]
    exact EqCount.weightOf_le_card_filter_eulerIndex_add_one_of_steps
      EqCount.pc113_ok hl (by decide) h hq hN hqm hctx (fun _ => ⟨hlN, hlq⟩)
      (fun e _ => hdiv e.1) hstep
  obtain ⟨hsub, hsize⟩ := roots_index_insert (S := S) rfl hlmem
  calc
    115 ≤ S.card + 1 := hcard
    _ = (insert 113 S).card := hsize.symm
    _ ≤ J.primeFactors.card := Finset.card_le_card hsub

private lemma roots_count_special_five {N q a m l : ℕ}
    {pc : List (ℕ × ℕ × List ℕ)} {main : List (ℕ × ℕ × ℕ)}
    {cases : List (ℕ × List (ℕ × ℕ × ℕ))}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl61 : 61 ≤ l) (hq5 : q = 5)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hc : EqCount.checkCert l pc main cases = true) :
    l + 2 ≤ (eulerIndex q a m).primeFactors.card := by
  subst q
  let J := eulerIndex 5 a m
  let S := J.primeFactors.filter fun r => r % l = 1
  have hl5 : l ≠ 5 := by omega
  have hcard : l ≤ S.card :=
    EqCount.le_card_filter_eulerIndex_of_checkCert hc h hq hN hqm hdiv hl5
  have hlJ : l ∣ J := dvd_eulerIndex_of_common_index h hq hN hqm hl (by omega) hl5 hdiv
  have hlmem : l ∈ J.primeFactors := roots_index_mem_of_dvd h hq hN hqm hl hlJ
  obtain ⟨hsub, hsize⟩ := roots_index_insert (S := S) rfl hlmem
  have hB : l + 1 ≤ (insert l S).card := by
    rw [hsize]
    exact Nat.add_le_add_right hcard 1
  have hST : Disjoint (insert l S) ({3} : Finset ℕ) := by
    refine Finset.disjoint_left.mpr ?_
    intro r hrS hrT
    simp only [Finset.mem_singleton] at hrT
    subst r
    rcases Finset.mem_insert.mp hrS with heq | hr
    · omega
    · have hrmod : 3 % l = 1 := (Finset.mem_filter.mp hr).2
      have h3l : 3 < l := by omega
      rw [Nat.mod_eq_of_lt h3l] at hrmod
      omega
  obtain ⟨-, hqa, hao, -⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization 5) := hqa ▸ hao
  have hcount := add_card_le_card_primeFactors_eulerIndex_of_common_index_of_roots
    (l := l) (c := fun _ => 1) h hq hN hqm hsub hB hST (by
      intro r hr
      simp only [Finset.mem_singleton] at hr
      subst r
      have hrp : Nat.Prime 3 := by norm_num
      have hr2 : (3 : ℕ) ≠ 2 := by decide
      have hrd : (3 : ℕ) ∣ 5 + 1 := by decide
      obtain ⟨hrN, hr5⟩ := mem_primeFactors_of_dvd_special_succ h hq hodd hrp hr2 hrd
      refine ⟨hrp, hr2, hrd, by decide, hdiv 3 hrN hr5, ?_⟩
      rw [Finset.card_singleton]
      omega)
  rw [Finset.card_singleton] at hcount
  omega

/-- With special prime 5, each of the fourteen listed common index primes from 61 through
131 gives at least l + 2 distinct prime factors of the Euler index. The list reflects
the range of the available counting certificates.

Restricted result; no published source was checked; novelty not verified. -/
theorem add_two_le_card_primeFactors_eulerIndex_of_count_of_special_five
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m)
    (hl : l ∈ [61, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131])
    (hq5 : q = 5) (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    l + 2 ≤ (eulerIndex q a m).primeFactors.card := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check61
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check71
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check73
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check79
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check83
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check89
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check97
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check101
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check103
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check107
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check109
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check113
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check127
  · exact roots_count_special_five h hq hN hqm (by norm_num) (by decide) hq5 hdiv EqCount.check131

/-- The table bounds the distinct prime factors of the Euler index for the listed common
index primes from 61 through 113, for every special prime. The smaller bounds at 73,
89, and 109 reflect limits of the certificate search.

Restricted result; no published source was checked; novelty not verified. -/
theorem le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots {N q a m l K : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hmem : (l, K) ∈ [(61, 62), (73, 11), (89, 77), (97, 98), (101, 102), (109, 101),
      (113, 115)])
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    K ≤ (eulerIndex q a m).primeFactors.card := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  by_cases hlq : l = q
  · rcases hmem with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Nat.le_trans (by decide : 62 ≤ 64)
        (le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem
          h hq hN hqm (by decide) hlq hdiv)
    · exact le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem
        h hq hN hqm (by decide) hlq hdiv
    · exact le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem
        h hq hN hqm (by decide) hlq hdiv
    · exact Nat.le_trans (by decide : 98 ≤ 101)
        (le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem
          h hq hN hqm (by decide) hlq hdiv)
    · exact Nat.le_trans (by decide : 102 ≤ 107)
        (le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem
          h hq hN hqm (by decide) hlq hdiv)
    · exact le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem
        h hq hN hqm (by decide) hlq hdiv
    · exact Nat.le_trans (by decide : 115 ≤ 118)
        (le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem
          h hq hN hqm (by decide) hlq hdiv)
  · rcases hmem with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
        h hq hN hqm (by decide) hlq hdiv
    · exact Nat.le_trans (by decide : 11 ≤ 73 + 1)
        (succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
          h hq hN hqm (by decide) hlq hdiv)
    · exact Nat.le_trans (by decide : 77 ≤ 89 + 1)
        (succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
          h hq hN hqm (by decide) hlq hdiv)
    · exact succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
        h hq hN hqm (by decide) hlq hdiv
    · exact succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
        h hq hN hqm (by decide) hlq hdiv
    · exact Nat.le_trans (by decide : 101 ≤ 109 + 1)
        (succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne
          h hq hN hqm (by decide) hlq hdiv)
    · exact le_card_primeFactors_eulerIndex_of_common_index_113_of_ne
        h hq hN hqm (Ne.symm hlq) hdiv

/-- The Euler index has at least seven distinct prime factors for common index prime
149. The bound when the special prime differs from 149 reflects the available
certificate search.

Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_149 {N q a m : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → 149 ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hq149 : q = 149
  · exact Nat.le_trans (by decide : 7 ≤ 8)
      (le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem
        h hq hN hqm (by decide) hq149.symm hdiv)
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne
      h hq hN hqm (Ne.symm hq149) hdiv

/-- The Euler index has at least seven distinct prime factors for common index primes
from 29 through 331 other than 31. The endpoints and the exception reflect the range
of the certificates used here.

Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_31
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl29 : 29 ≤ l) (hl331 : l ≤ 331) (hl31 : l ≠ 31)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  by_cases hl149 : l = 149
  · subst l
    exact seven_le_card_primeFactors_eulerIndex_of_common_index_149 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_le_331
      h hq hN hqm hl hl29 hl331 hl31 (fun heq => (hl149 heq).elim) hdiv

/-- The Euler index has at least eight distinct prime factors for the common index primes
61, 101 and 109, for every special prime. With the landed list of
`eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_forced` this gives eight at 33
primes from 41 through 331. The lists reflect the range of the certificate searches.

Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hmem : l ∈ [61, 101, 109])
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact Nat.le_trans (by decide : 8 ≤ 62)
      (le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots
        (l := 61) h hq hN hqm (by decide) hdiv)
  · exact Nat.le_trans (by decide : 8 ≤ 102)
      (le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots
        (l := 101) h hq hN hqm (by decide) hdiv)
  · exact Nat.le_trans (by decide : 8 ≤ 101)
      (le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots
        (l := 109) h hq hN hqm (by decide) hdiv)

end OddPerfect

#print axioms OddPerfect.le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem
#print axioms OddPerfect.le_special_exponent_of_common_index_of_special_of_mem
#print axioms OddPerfect.le_card_primeFactors_eulerIndex_of_common_index_113_of_ne
#print axioms OddPerfect.add_two_le_card_primeFactors_eulerIndex_of_count_of_special_five
#print axioms OddPerfect.le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_149
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_31
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots
