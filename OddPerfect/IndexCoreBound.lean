import OddPerfect.IndexCoreScanData00
import OddPerfect.IndexCoreScanData01
import OddPerfect.IndexCoreScanData02
import OddPerfect.IndexCoreScanData03
import OddPerfect.IndexCoreScanData04
import OddPerfect.IndexCoreScanData05
import OddPerfect.IndexCoreScanData06
import OddPerfect.IndexCoreScanData07
import OddPerfect.IndexCoreScanData08
import OddPerfect.IndexCoreScanData09
import OddPerfect.IndexCoreScanData10
import OddPerfect.IndexCoreScanData11
import OddPerfect.IndexCoreScanData12
import OddPerfect.IndexCoreScanData13
import OddPerfect.IndexCoreScanData14
import OddPerfect.IndexCoreScanData15
import OddPerfect.IndexCoreScanData16
import OddPerfect.IndexCoreScanData17
import OddPerfect.IndexCoreScanData18
import OddPerfect.IndexCoreScanData19

/-! # The index core of an odd perfect number exceeds 10^8

Setting: N = q^a m^2 odd perfect, D the index core: the product over the primes p of N other
than q of p^(t − 1), where t is the part of e_p + 1 prime to q. D is an odd square x^2. For
every odd x up to 9999 a row certificate, checked by evaluation in the kernel, shows that
D = x^2 is impossible: every prime q that passes the necessary conditions on a special prime
with index core x^2 is refuted by a prime p whose exponent in N has no admissible value.
Hence D > 10^8. A necessary condition on a hypothetical odd perfect number; nothing is
excluded, and no bound on N follows beyond the known ones. The search that found the
certificates is not part of the proof. No published source was checked; novelty not
verified. -/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- One block of 250 rows starting at `lo` covers the `x` of its parity below `lo + 500`. -/
private theorem icb_block {lo : ℕ} {rows : List CoreScan.Row}
    (hb : CoreScan.blockOK lo rows = true) (hlen : rows.length = 250) {x : ℕ}
    (hpar : x % 2 = lo % 2) (hlo : lo ≤ x) (hx : x < lo + 500)
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    indexCore N q ≠ x ^ 2 :=
  CoreScan.indexCore_ne_sq_of_blockOK hb hlo hpar (by omega) h hq hN hqm

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, the index core is
not the square of any odd `x ≤ 9999`.
No published source was checked; novelty not verified. -/
theorem indexCore_ne_sq_of_odd_of_le {N q a m x : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hodd : Odd x) (hx : x ≤ 9999) :
    indexCore N q ≠ x ^ 2 := by
  have h2 : x % 2 = 1 := Nat.odd_iff.mp hodd
  rcases Nat.lt_or_ge x 501 with c00 | c00
  · exact icb_block CoreScan.Data00.rows_ok CoreScan.Data00.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 1001 with c01 | c01
  · exact icb_block CoreScan.Data01.rows_ok CoreScan.Data01.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 1501 with c02 | c02
  · exact icb_block CoreScan.Data02.rows_ok CoreScan.Data02.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 2001 with c03 | c03
  · exact icb_block CoreScan.Data03.rows_ok CoreScan.Data03.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 2501 with c04 | c04
  · exact icb_block CoreScan.Data04.rows_ok CoreScan.Data04.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 3001 with c05 | c05
  · exact icb_block CoreScan.Data05.rows_ok CoreScan.Data05.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 3501 with c06 | c06
  · exact icb_block CoreScan.Data06.rows_ok CoreScan.Data06.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 4001 with c07 | c07
  · exact icb_block CoreScan.Data07.rows_ok CoreScan.Data07.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 4501 with c08 | c08
  · exact icb_block CoreScan.Data08.rows_ok CoreScan.Data08.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 5001 with c09 | c09
  · exact icb_block CoreScan.Data09.rows_ok CoreScan.Data09.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 5501 with c10 | c10
  · exact icb_block CoreScan.Data10.rows_ok CoreScan.Data10.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 6001 with c11 | c11
  · exact icb_block CoreScan.Data11.rows_ok CoreScan.Data11.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 6501 with c12 | c12
  · exact icb_block CoreScan.Data12.rows_ok CoreScan.Data12.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 7001 with c13 | c13
  · exact icb_block CoreScan.Data13.rows_ok CoreScan.Data13.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 7501 with c14 | c14
  · exact icb_block CoreScan.Data14.rows_ok CoreScan.Data14.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 8001 with c15 | c15
  · exact icb_block CoreScan.Data15.rows_ok CoreScan.Data15.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 8501 with c16 | c16
  · exact icb_block CoreScan.Data16.rows_ok CoreScan.Data16.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 9001 with c17 | c17
  · exact icb_block CoreScan.Data17.rows_ok CoreScan.Data17.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  rcases Nat.lt_or_ge x 9501 with c18 | c18
  · exact icb_block CoreScan.Data18.rows_ok CoreScan.Data18.rows_length
      (by omega) (by omega) (by omega) h hq hN hqm
  exact icb_block CoreScan.Data19.rows_ok CoreScan.Data19.rows_length
    (by omega) (by omega) (by omega) h hq hN hqm

/-- For an odd perfect number `N = q ^ a * m ^ 2` with special prime `q`, the index core
exceeds `10 ^ 8`.
No published source was checked; novelty not verified. -/
theorem ten_pow_eight_lt_indexCore {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) : 10 ^ 8 < indexCore N q := by
  obtain ⟨x, hodd, hD⟩ := exists_odd_sq_eq_indexCore h hq hN hqm
  by_contra hle
  have hle' : x ^ 2 ≤ 10 ^ 8 := hD ▸ not_lt.mp hle
  have hx : x < 10001 := by
    by_contra hc
    nlinarith
  have h2 : x % 2 = 1 := Nat.odd_iff.mp hodd
  exact indexCore_ne_sq_of_odd_of_le h hq hN hqm hodd (by omega) hD

end OddPerfect

#print axioms OddPerfect.indexCore_ne_sq_of_odd_of_le
#print axioms OddPerfect.ten_pow_eight_lt_indexCore
