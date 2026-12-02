import OddPerfect.CommonIndexSixAll
import OddPerfect.CommonIndexSixHeadData
import OddPerfect.CommonIndexSixRowData01
import OddPerfect.CommonIndexSixRowData02
import OddPerfect.CommonIndexSixRowData03
import OddPerfect.CommonIndexSixRowData04
import OddPerfect.CommonIndexSixRowData05
import OddPerfect.CommonIndexSixRowData06
import OddPerfect.CommonIndexSixRowData07
import OddPerfect.CommonIndexSixRowData08
import OddPerfect.CommonIndexSixRowData09
import OddPerfect.CommonIndexSixRowData10
import OddPerfect.CommonIndexSixRowData11
import OddPerfect.CommonIndexSixRowData12
import OddPerfect.CommonIndexSixRowData13
import OddPerfect.CommonIndexSixRowData14
import OddPerfect.CommonIndexSixRowData15
import OddPerfect.CommonIndexSixRowData16
import OddPerfect.CommonIndexSixRowData17
import OddPerfect.CommonIndexSixRowData18
import OddPerfect.CommonIndexSixRowData19
import OddPerfect.CommonIndexSixRowData20
import OddPerfect.CommonIndexSixRowData21
import OddPerfect.CommonIndexSixRowData22
import OddPerfect.CommonIndexSixRowData23
import OddPerfect.CommonIndexSixRowData24
import OddPerfect.CommonIndexSixRowData25
import OddPerfect.CommonIndexSixRowData26
import OddPerfect.CommonIndexSixRowData27
import OddPerfect.CommonIndexSixRowData28
import OddPerfect.CommonIndexSixRowData29
import OddPerfect.CommonIndexSixRowData30

/-! # Common index prime l ≥ 23: at least six prime factors in the Euler index

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

For every prime l ≥ 23, with no condition on the special prime q or on its exponent, J has at
least six prime factors. Primes up to 331: landed certificates. Primes from 24092: interval
search. Primes from 337 to 24091: 1830 head tests and 783 row tests in 40 chunks of the range,
each with its own cover test. Not covered: l below 23. The number of prime factors of J stays
unbounded above. -/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

private theorem six_chunk01
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 337 ≤ l) (hl2 : l < 509) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 337) (k := 172)
    (heads := SixData.headTable01) (tabs := [(10 ^ 8, SixData.rowTable01)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable01_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable01_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk02
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 509 ≤ l) (hl2 : l < 701) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 509) (k := 192)
    (heads := SixData.headTable02) (tabs := [(10 ^ 8, SixData.rowTable02)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable02_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable02_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk03
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 701 ≤ l) (hl2 : l < 907) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 701) (k := 206)
    (heads := SixData.headTable03) (tabs := [(2 ^ 50, SixData.rowTable03)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable03_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable03_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk04
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 907 ≤ l) (hl2 : l < 1093) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 907) (k := 186)
    (heads := SixData.headTable04) (tabs := [(2 ^ 50, SixData.rowTable04)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable04_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable04_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk05
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 1093 ≤ l) (hl2 : l < 1301) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 1093) (k := 208)
    (heads := SixData.headTable05) (tabs := [(2 ^ 50, SixData.rowTable05)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable05_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable05_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk06
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 1301 ≤ l) (hl2 : l < 1523) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 1301) (k := 222)
    (heads := SixData.headTable06) (tabs := [(2 ^ 50, SixData.rowTable06)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable06_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable06_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk07
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 1523 ≤ l) (hl2 : l < 1699) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 1523) (k := 176)
    (heads := SixData.headTable07) (tabs := [(2 ^ 50, SixData.rowTable07)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable07_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable07_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk08
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 1699 ≤ l) (hl2 : l < 1933) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 1699) (k := 234)
    (heads := SixData.headTable08) (tabs := [(2 ^ 50, SixData.rowTable08)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable08_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable08_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk09
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 1933 ≤ l) (hl2 : l < 2143) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 1933) (k := 210)
    (heads := SixData.headTable09) (tabs := [(2 ^ 50, SixData.rowTable09)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable09_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable09_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk10
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 2143 ≤ l) (hl2 : l < 2377) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 2143) (k := 234)
    (heads := SixData.headTable10) (tabs := [(2 ^ 50, SixData.rowTable10)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable10_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable10_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk11
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 2377 ≤ l) (hl2 : l < 2621) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 2377) (k := 244)
    (heads := SixData.headTable11) (tabs := [(2 ^ 50, SixData.rowTable11)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable11_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable11_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk12
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 2621 ≤ l) (hl2 : l < 2803) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 2621) (k := 182)
    (heads := SixData.headTable12) (tabs := [(2 ^ 50, SixData.rowTable12)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable12_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable12_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk13
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 2803 ≤ l) (hl2 : l < 3061) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 2803) (k := 258)
    (heads := SixData.headTable13) (tabs := [(2 ^ 50, SixData.rowTable13)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable13_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable13_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk14
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 3061 ≤ l) (hl2 : l < 3313) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 3061) (k := 252)
    (heads := SixData.headTable14) (tabs := [(2 ^ 50, SixData.rowTable14)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable14_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable14_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk15
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 3313 ≤ l) (hl2 : l < 3529) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 3313) (k := 216)
    (heads := SixData.headTable15) (tabs := [(2 ^ 50, SixData.rowTable15)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable15_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable15_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk16
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 3529 ≤ l) (hl2 : l < 3727) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 3529) (k := 198)
    (heads := SixData.headTable16) (tabs := [(2 ^ 50, SixData.rowTable16)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable16_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable16_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk17
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 3727 ≤ l) (hl2 : l < 3947) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 3727) (k := 220)
    (heads := SixData.headTable17) (tabs := [(2 ^ 50, SixData.rowTable17)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable17_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable17_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk18
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 3947 ≤ l) (hl2 : l < 4177) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 3947) (k := 230)
    (heads := SixData.headTable18) (tabs := [(2 ^ 50, SixData.rowTable18)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable18_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable18_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk19
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 4177 ≤ l) (hl2 : l < 4421) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 4177) (k := 244)
    (heads := SixData.headTable19) (tabs := [(2 ^ 50, SixData.rowTable19)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable19_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable19_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk20
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 4421 ≤ l) (hl2 : l < 4651) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 4421) (k := 230)
    (heads := SixData.headTable20) (tabs := [(2 ^ 50, SixData.rowTable20)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable20_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable20_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk21
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 4651 ≤ l) (hl2 : l < 4889) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 4651) (k := 238)
    (heads := SixData.headTable21) (tabs := [(2 ^ 50, SixData.rowTable21)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable21_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable21_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk22
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 4889 ≤ l) (hl2 : l < 5101) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 4889) (k := 212)
    (heads := SixData.headTable22) (tabs := [(2 ^ 50, SixData.rowTable22)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable22_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable22_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk23
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 5101 ≤ l) (hl2 : l < 5323) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 5101) (k := 222)
    (heads := SixData.headTable23) (tabs := [(2 ^ 50, SixData.rowTable23)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable23_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable23_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk24
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 5323 ≤ l) (hl2 : l < 5527) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 5323) (k := 204)
    (heads := SixData.headTable24) (tabs := [(2 ^ 50, SixData.rowTable24)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable24_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable24_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk25
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 5527 ≤ l) (hl2 : l < 5791) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 5527) (k := 264)
    (heads := SixData.headTable25) (tabs := [(2 ^ 50, SixData.rowTable25)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable25_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable25_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk26
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 5791 ≤ l) (hl2 : l < 5939) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 5791) (k := 148)
    (heads := SixData.headTable26) (tabs := [(2 ^ 50, SixData.rowTable26)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable26_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable26_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk27
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 5939 ≤ l) (hl2 : l < 6163) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 5939) (k := 224)
    (heads := SixData.headTable27) (tabs := [(2 ^ 50, SixData.rowTable27)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable27_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable27_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk28
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 6163 ≤ l) (hl2 : l < 9377) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 6163) (k := 3214)
    (heads := SixData.headTable28) (tabs := [(2 ^ 50, SixData.rowTable28)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable28_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable28_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk29
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 9377 ≤ l) (hl2 : l < 9643) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 9377) (k := 266)
    (heads := SixData.headTable29) (tabs := [(2 ^ 50, SixData.rowTable29)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable29_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable29_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk30
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 9643 ≤ l) (hl2 : l < 9678) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 9643) (k := 35)
    (heads := SixData.headTable30) (tabs := [(2 ^ 50, SixData.rowTable30)])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable30_ok
    (List.forall_mem_cons.2 ⟨SixData.rowTable30_ok, List.forall_mem_nil _⟩)
    (by decide +kernel)

private theorem six_chunk31
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 9678 ≤ l) (hl2 : l < 11093) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 9678) (k := 1415)
    (heads := SixData.headTable31) (tabs := [])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable31_ok
    (List.forall_mem_nil _)
    (by decide +kernel)

private theorem six_chunk32
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 11093 ≤ l) (hl2 : l < 12517) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 11093) (k := 1424)
    (heads := SixData.headTable32) (tabs := [])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable32_ok
    (List.forall_mem_nil _)
    (by decide +kernel)

private theorem six_chunk33
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 12517 ≤ l) (hl2 : l < 13913) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 12517) (k := 1396)
    (heads := SixData.headTable33) (tabs := [])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable33_ok
    (List.forall_mem_nil _)
    (by decide +kernel)

private theorem six_chunk34
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 13913 ≤ l) (hl2 : l < 15361) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 13913) (k := 1448)
    (heads := SixData.headTable34) (tabs := [])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable34_ok
    (List.forall_mem_nil _)
    (by decide +kernel)

private theorem six_chunk35
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 15361 ≤ l) (hl2 : l < 16871) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 15361) (k := 1510)
    (heads := SixData.headTable35) (tabs := [])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable35_ok
    (List.forall_mem_nil _)
    (by decide +kernel)

private theorem six_chunk36
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 16871 ≤ l) (hl2 : l < 18287) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 16871) (k := 1416)
    (heads := SixData.headTable36) (tabs := [])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable36_ok
    (List.forall_mem_nil _)
    (by decide +kernel)

private theorem six_chunk37
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 18287 ≤ l) (hl2 : l < 19843) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 18287) (k := 1556)
    (heads := SixData.headTable37) (tabs := [])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable37_ok
    (List.forall_mem_nil _)
    (by decide +kernel)

private theorem six_chunk38
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 19843 ≤ l) (hl2 : l < 21323) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 19843) (k := 1480)
    (heads := SixData.headTable38) (tabs := [])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable38_ok
    (List.forall_mem_nil _)
    (by decide +kernel)

private theorem six_chunk39
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 21323 ≤ l) (hl2 : l < 22777) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 21323) (k := 1454)
    (heads := SixData.headTable39) (tabs := [])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable39_ok
    (List.forall_mem_nil _)
    (by decide +kernel)

private theorem six_chunk40
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hl1 : 22777 ≤ l) (hl2 : l < 24092) : 6 ≤ (eulerIndex q a m).primeFactors.card :=
  six_le_card_primeFactors_eulerIndex_of_common_index_of_tables (lo := 22777) (k := 1315)
    (heads := SixData.headTable40) (tabs := [])
    h hq hN hqm hl (by norm_num) hl1 (by omega) hdiv SixData.headTable40_ok
    (List.forall_mem_nil _)
    (by decide +kernel)

/-- For a common index prime `l ≥ 23` the Euler index has at least six prime factors, for every
special prime and every special exponent. Not covered: `l < 23`.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_unrestricted
    {N q a m l : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl23 : 23 ≤ l)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  rcases Nat.lt_or_ge l 337 with hlt337 | h0
  · have hl331 : l ≤ 331 := by
      by_contra hgt
      have h332 : 332 ≤ l := by omega
      interval_cases l <;> norm_num at hl
    exact six_le_card_primeFactors_eulerIndex_of_common_index_of_small_of_ge_23
        h hq hN hqm hl hl23 (Or.inr hl331) hdiv
  rcases Nat.lt_or_ge l 509 with hlt | h1
  · exact six_chunk01 h hq hN hqm hl hdiv h0 hlt
  rcases Nat.lt_or_ge l 701 with hlt | h2
  · exact six_chunk02 h hq hN hqm hl hdiv h1 hlt
  rcases Nat.lt_or_ge l 907 with hlt | h3
  · exact six_chunk03 h hq hN hqm hl hdiv h2 hlt
  rcases Nat.lt_or_ge l 1093 with hlt | h4
  · exact six_chunk04 h hq hN hqm hl hdiv h3 hlt
  rcases Nat.lt_or_ge l 1301 with hlt | h5
  · exact six_chunk05 h hq hN hqm hl hdiv h4 hlt
  rcases Nat.lt_or_ge l 1523 with hlt | h6
  · exact six_chunk06 h hq hN hqm hl hdiv h5 hlt
  rcases Nat.lt_or_ge l 1699 with hlt | h7
  · exact six_chunk07 h hq hN hqm hl hdiv h6 hlt
  rcases Nat.lt_or_ge l 1933 with hlt | h8
  · exact six_chunk08 h hq hN hqm hl hdiv h7 hlt
  rcases Nat.lt_or_ge l 2143 with hlt | h9
  · exact six_chunk09 h hq hN hqm hl hdiv h8 hlt
  rcases Nat.lt_or_ge l 2377 with hlt | h10
  · exact six_chunk10 h hq hN hqm hl hdiv h9 hlt
  rcases Nat.lt_or_ge l 2621 with hlt | h11
  · exact six_chunk11 h hq hN hqm hl hdiv h10 hlt
  rcases Nat.lt_or_ge l 2803 with hlt | h12
  · exact six_chunk12 h hq hN hqm hl hdiv h11 hlt
  rcases Nat.lt_or_ge l 3061 with hlt | h13
  · exact six_chunk13 h hq hN hqm hl hdiv h12 hlt
  rcases Nat.lt_or_ge l 3313 with hlt | h14
  · exact six_chunk14 h hq hN hqm hl hdiv h13 hlt
  rcases Nat.lt_or_ge l 3529 with hlt | h15
  · exact six_chunk15 h hq hN hqm hl hdiv h14 hlt
  rcases Nat.lt_or_ge l 3727 with hlt | h16
  · exact six_chunk16 h hq hN hqm hl hdiv h15 hlt
  rcases Nat.lt_or_ge l 3947 with hlt | h17
  · exact six_chunk17 h hq hN hqm hl hdiv h16 hlt
  rcases Nat.lt_or_ge l 4177 with hlt | h18
  · exact six_chunk18 h hq hN hqm hl hdiv h17 hlt
  rcases Nat.lt_or_ge l 4421 with hlt | h19
  · exact six_chunk19 h hq hN hqm hl hdiv h18 hlt
  rcases Nat.lt_or_ge l 4651 with hlt | h20
  · exact six_chunk20 h hq hN hqm hl hdiv h19 hlt
  rcases Nat.lt_or_ge l 4889 with hlt | h21
  · exact six_chunk21 h hq hN hqm hl hdiv h20 hlt
  rcases Nat.lt_or_ge l 5101 with hlt | h22
  · exact six_chunk22 h hq hN hqm hl hdiv h21 hlt
  rcases Nat.lt_or_ge l 5323 with hlt | h23
  · exact six_chunk23 h hq hN hqm hl hdiv h22 hlt
  rcases Nat.lt_or_ge l 5527 with hlt | h24
  · exact six_chunk24 h hq hN hqm hl hdiv h23 hlt
  rcases Nat.lt_or_ge l 5791 with hlt | h25
  · exact six_chunk25 h hq hN hqm hl hdiv h24 hlt
  rcases Nat.lt_or_ge l 5939 with hlt | h26
  · exact six_chunk26 h hq hN hqm hl hdiv h25 hlt
  rcases Nat.lt_or_ge l 6163 with hlt | h27
  · exact six_chunk27 h hq hN hqm hl hdiv h26 hlt
  rcases Nat.lt_or_ge l 9377 with hlt | h28
  · exact six_chunk28 h hq hN hqm hl hdiv h27 hlt
  rcases Nat.lt_or_ge l 9643 with hlt | h29
  · exact six_chunk29 h hq hN hqm hl hdiv h28 hlt
  rcases Nat.lt_or_ge l 9678 with hlt | h30
  · exact six_chunk30 h hq hN hqm hl hdiv h29 hlt
  rcases Nat.lt_or_ge l 11093 with hlt | h31
  · exact six_chunk31 h hq hN hqm hl hdiv h30 hlt
  rcases Nat.lt_or_ge l 12517 with hlt | h32
  · exact six_chunk32 h hq hN hqm hl hdiv h31 hlt
  rcases Nat.lt_or_ge l 13913 with hlt | h33
  · exact six_chunk33 h hq hN hqm hl hdiv h32 hlt
  rcases Nat.lt_or_ge l 15361 with hlt | h34
  · exact six_chunk34 h hq hN hqm hl hdiv h33 hlt
  rcases Nat.lt_or_ge l 16871 with hlt | h35
  · exact six_chunk35 h hq hN hqm hl hdiv h34 hlt
  rcases Nat.lt_or_ge l 18287 with hlt | h36
  · exact six_chunk36 h hq hN hqm hl hdiv h35 hlt
  rcases Nat.lt_or_ge l 19843 with hlt | h37
  · exact six_chunk37 h hq hN hqm hl hdiv h36 hlt
  rcases Nat.lt_or_ge l 21323 with hlt | h38
  · exact six_chunk38 h hq hN hqm hl hdiv h37 hlt
  rcases Nat.lt_or_ge l 22777 with hlt | h39
  · exact six_chunk39 h hq hN hqm hl hdiv h38 hlt
  rcases Nat.lt_or_ge l 24092 with hlt | h40
  · exact six_chunk40 h hq hN hqm hl hdiv h39 hlt
  exact six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_24092
    h hq hN hqm hl h40 hdiv

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_unrestricted
