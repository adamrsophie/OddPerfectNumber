import OddPerfect.CommonIndexSupportSeven
import OddPerfect.CommonIndexSpecialIndex
import OddPerfect.CommonIndexTailData23
import OddPerfect.CommonIndexTailData29
import OddPerfect.CommonIndexTailData31
import OddPerfect.CommonIndexTailData37
import OddPerfect.CommonIndexTailData41
import OddPerfect.CommonIndexTailData43
import OddPerfect.CommonIndexTailData47
import OddPerfect.CommonIndexTailData53
import OddPerfect.CommonIndexTailData59
import OddPerfect.CommonIndexTailData61
import OddPerfect.CommonIndexTailData67
import OddPerfect.CommonIndexTailData71
import OddPerfect.CommonIndexTailData73
import OddPerfect.CommonIndexTailData79
import OddPerfect.CommonIndexTailData83
import OddPerfect.CommonIndexTailData89
import OddPerfect.CommonIndexTailData97
import OddPerfect.CommonIndexTailData101
import OddPerfect.CommonIndexTailData103
import OddPerfect.CommonIndexTailData107
import OddPerfect.CommonIndexTailData109
import OddPerfect.CommonIndexTailData113
import OddPerfect.CommonIndexPrivateData127
import OddPerfect.CommonIndexPrivateData131
import OddPerfect.CommonIndexTailData137
import OddPerfect.CommonIndexPrivateData139
import OddPerfect.CommonIndexTailData149
import OddPerfect.CommonIndexTailData151
import OddPerfect.CommonIndexTailData157
import OddPerfect.CommonIndexPrivateData163
import OddPerfect.CommonIndexPrivateData167
import OddPerfect.CommonIndexTailData173
import OddPerfect.CommonIndexPrivateData179
import OddPerfect.CommonIndexTailData181
import OddPerfect.CommonIndexPrivateData191
import OddPerfect.CommonIndexTailData193
import OddPerfect.CommonIndexTailData197
import OddPerfect.CommonIndexPrivateData199
import OddPerfect.CommonIndexPrivateData223
import OddPerfect.CommonIndexPrivateData227
import OddPerfect.CommonIndexTailData229
import OddPerfect.CommonIndexTailData233
import OddPerfect.CommonIndexPrivateData239
import OddPerfect.CommonIndexTailData241
import OddPerfect.CommonIndexPrivateData251
import OddPerfect.CommonIndexTailData257
import OddPerfect.CommonIndexPrivateData263
import OddPerfect.CommonIndexTailData269
import OddPerfect.CommonIndexPrivateData271
import OddPerfect.CommonIndexTailData277
import OddPerfect.CommonIndexTailData281
import OddPerfect.CommonIndexPrivateData283
import OddPerfect.CommonIndexTailData293
import OddPerfect.CommonIndexTailData307
import OddPerfect.CommonIndexTailData311
import OddPerfect.CommonIndexTailData313
import OddPerfect.CommonIndexTailData317
import OddPerfect.CommonIndexTailData331

/-! # Euler index bounds for common index primes from 23 to 331

Let `N = q ^ a * m ^ 2` be odd perfect in Euler form with special prime `q` and `q ∤ m`.
A common index prime `l` divides `e + 1` for every ordinary exponent `e`. The bounds count
distinct prime factors of the Euler index `eulerIndex q a m`.

* Five factors for every prime `23 ≤ l ≤ 331`, with no exceptions.
* Six factors for primes `23 ≤ l ≤ 331` except `71, 149`. If `l ≠ q`, only `71` is excepted.
* Seven factors for primes `37 ≤ l ≤ 331` except `53, 61, 71, 97, 131, 149, 211, 293`.
  The same bound holds on this range with these exceptions when all ordinary exponents
  equal `l - 1`. If `l ≠ q`, the common index bound holds for primes `29 ≤ l ≤ 331` except
  `31, 61, 71, 131, 211`.
* Eight factors for `l` in
  `[67, 79, 151, 167, 173, 179, 191, 239, 251, 263, 271, 277, 281, 307, 311, 331]`.
  If `l ≠ q`, the bound also holds at `89, 109, 197, 233, 241, 269`.
  There are no exceptions within either list.

At the excepted primes the certificate search gave a smaller bound: a limit of the search,
not a statement about these primes. The family is not excluded: the number of prime factors
of the Euler index stays unbounded, and no odd perfect number is known to have a common
index prime. Here, unbounded means that these results give no upper bound.

Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect

set_option maxHeartbeats 2000000 in
private theorem mem_common_index_tail_primes {l : ℕ} (hl : l.Prime)
    (hl23 : 23 ≤ l) (hl331 : l ≤ 331) :
    l ∈ [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
      113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
      223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 331] := by
  interval_cases l <;> first | decide | norm_num at hl

/-- At least five distinct prime factors of the Euler index for every common
index prime `23 ≤ l ≤ 331`, with no exceptions.
Restricted result; no published source was checked; novelty not verified. -/
theorem five_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23 {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hl23 : 23 ≤ l) (hl331 : l ≤ 331)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    5 ≤ (eulerIndex q a m).primeFactors.card := by
  have hmem := mem_common_index_tail_primes hl hl23 hl331
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl
  · have h6 := six_le_card_primeFactors_eulerIndex_of_common_index_23 h hq hN hqm hdiv
    omega
  · have h6 := six_le_card_primeFactors_eulerIndex_of_common_index_29 h hq hN hqm hdiv
    omega
  · have h6 := six_le_card_primeFactors_eulerIndex_of_common_index_31 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_37 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_41 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_43 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_47 h hq hN hqm hdiv
    omega
  · have h6 := six_le_card_primeFactors_eulerIndex_of_common_index_53 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_59 h hq hN hqm hdiv
    omega
  · have h6 := six_le_card_primeFactors_eulerIndex_of_common_index_61 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_67 h hq hN hqm hdiv
    omega
  · exact five_le_card_primeFactors_eulerIndex_of_common_index_71 h hq hN hqm hdiv
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_73 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_79 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_83 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_89 h hq hN hqm hdiv
    omega
  · have h6 := six_le_card_primeFactors_eulerIndex_of_common_index_97 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_101 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_103 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_107 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_109 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_113 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_127 h hq hN hqm hdiv
    omega
  · have h6 := six_le_card_primeFactors_eulerIndex_of_common_index_131 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_137 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_139 h hq hN hqm hdiv
    omega
  · exact five_le_card_primeFactors_eulerIndex_of_common_index_149 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_151 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_157 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_163 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_167 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_173 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_179 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_181 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_191 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_193 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_197 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_199 h hq hN hqm hdiv
    omega
  · have h6 :=
      six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_127 (l := 211)
        h hq hN hqm hl (by decide) (by decide)
        (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num)) hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_223 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_227 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_229 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_233 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_239 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_241 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_251 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_257 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_263 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_269 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_271 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_277 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_281 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_283 h hq hN hqm hdiv
    omega
  · have h6 := six_le_card_primeFactors_eulerIndex_of_common_index_293 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_307 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_311 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_313 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_317 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_331 h hq hN hqm hdiv
    omega

/-- At least six distinct prime factors of the Euler index for common index
primes `23 ≤ l ≤ 331`, except `71` and `149`.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23 {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hl23 : 23 ≤ l) (hl331 : l ≤ 331) (hne : l ∉ [71, 149])
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  have hmem := mem_common_index_tail_primes hl hl23 hl331
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_23 h hq hN hqm hdiv
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_29 h hq hN hqm hdiv
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_31 h hq hN hqm hdiv
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_37 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_41 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_43 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_47 h hq hN hqm hdiv
    omega
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_53 h hq hN hqm hdiv
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_59 h hq hN hqm hdiv
    omega
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_61 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_67 h hq hN hqm hdiv
    omega
  · exact (hne (by decide)).elim
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_73 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_79 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_83 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_89 h hq hN hqm hdiv
    omega
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_97 h hq hN hqm hdiv
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_101 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_103 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_107 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_109 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_113 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_127 h hq hN hqm hdiv
    omega
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_131 h hq hN hqm hdiv
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_137 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_139 h hq hN hqm hdiv
    omega
  · exact (hne (by decide)).elim
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_151 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_157 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_163 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_167 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_173 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_179 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_181 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_191 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_193 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_197 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_199 h hq hN hqm hdiv
    omega
  · exact
      six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_127 (l := 211)
        h hq hN hqm hl (by decide) (by decide)
        (ne_special_of_mod_four_eq_three h hq hN hqm (by norm_num)) hdiv
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_223 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_227 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_229 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_233 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_239 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_241 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_251 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_257 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_263 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_269 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_271 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_277 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_281 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_283 h hq hN hqm hdiv
    omega
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_293 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_307 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_311 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_313 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_317 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_331 h hq hN hqm hdiv
    omega

/-- At least six distinct prime factors of the Euler index for common index
primes `23 ≤ l ≤ 331` with `l ≠ q`, except `71`.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_ne {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hl23 : 23 ≤ l) (hl331 : l ≤ 331) (hne : l ∉ [71]) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  have hmem := mem_common_index_tail_primes hl hl23 hl331
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_23 h hq hN hqm hdiv
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_ne h hq hN hqm hlq hdiv
    omega
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_31 h hq hN hqm hdiv
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_43 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_47 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_59 h hq hN hqm hdiv
    omega
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_61_of_ne h hq hN hqm hlq hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_67 h hq hN hqm hdiv
    omega
  · exact (hne (by decide)).elim
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_73_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_79 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_83 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_97_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_103 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_107 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_109_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_127 h hq hN hqm hdiv
    omega
  · exact six_le_card_primeFactors_eulerIndex_of_common_index_131 h hq hN hqm hdiv
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_139 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_151 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_157_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_163 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_167 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_179 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_181_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_191 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_193_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_197_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_199 h hq hN hqm hdiv
    omega
  · exact
      six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_127 (l := 211)
        h hq hN hqm hl (by decide) (by decide)
        hlq hdiv
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_223 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_227 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_239 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_241_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_251 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_257_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_263 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_269_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_271 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_277_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_283 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_307 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_311 h hq hN hqm hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_ne h hq hN hqm hlq hdiv
    omega
  · have h7 := seven_le_card_primeFactors_eulerIndex_of_common_index_317_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_331 h hq hN hqm hdiv
    omega

/-- At least seven distinct prime factors of the Euler index for common index
primes `37 ≤ l ≤ 331`, except `53, 61, 71, 97, 131, 149, 211, 293`.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37 {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hl37 : 37 ≤ l) (hl331 : l ≤ 331)
    (hne : l ∉ [53, 61, 71, 97, 131, 149, 211, 293])
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  have hl23 : 23 ≤ l := by omega
  have hmem := mem_common_index_tail_primes hl hl23 hl331
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl
  · omega
  · omega
  · omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_37 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_41 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_43 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_47 h hq hN hqm hdiv
  · exact (hne (by decide)).elim
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_59 h hq hN hqm hdiv
  · exact (hne (by decide)).elim
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_67 h hq hN hqm hdiv
    omega
  · exact (hne (by decide)).elim
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_73 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_79 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_83 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_89 h hq hN hqm hdiv
  · exact (hne (by decide)).elim
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_101 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_103 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_107 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_109 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_113 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_127 h hq hN hqm hdiv
  · exact (hne (by decide)).elim
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_137 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_139 h hq hN hqm hdiv
  · exact (hne (by decide)).elim
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_151 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_157 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_163 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_167 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_173 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_179 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_181 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_191 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_193 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_197 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_199 h hq hN hqm hdiv
  · exact (hne (by decide)).elim
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_223 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_227 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_229 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_233 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_239 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_241 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_251 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_257 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_263 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_269 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_271 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_277 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_281 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_283 h hq hN hqm hdiv
  · exact (hne (by decide)).elim
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_307 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_311 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_313 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_317 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_331 h hq hN hqm hdiv
    omega

/-- At least seven distinct prime factors of the Euler index for common index
primes `29 ≤ l ≤ 331` with `l ≠ q`, except `31, 61, 71, 131, 211`.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hl29 : 29 ≤ l) (hl331 : l ≤ 331) (hne : l ∉ [31, 61, 71, 131, 211]) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  have hl23 : 23 ≤ l := by omega
  have hmem := mem_common_index_tail_primes hl hl23 hl331
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl
  · omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_ne h hq hN hqm hlq hdiv
  · exact (hne (by decide)).elim
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_ne h hq hN hqm hlq hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne h hq hN hqm hlq hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_43 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_47 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne h hq hN hqm hlq hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_59 h hq hN hqm hdiv
  · exact (hne (by decide)).elim
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_67 h hq hN hqm hdiv
    omega
  · exact (hne (by decide)).elim
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_73_of_ne h hq hN hqm hlq hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_79 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_83 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_ne h hq hN hqm hlq hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_97_of_ne h hq hN hqm hlq hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_ne h hq hN hqm hlq hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_103 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_107 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_109_of_ne h hq hN hqm hlq hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_ne h hq hN hqm hlq hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_127 h hq hN hqm hdiv
  · exact (hne (by decide)).elim
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_ne h hq hN hqm hlq hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_139 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne h hq hN hqm hlq hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_151 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_157_of_ne h hq hN hqm hlq hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_163 h hq hN hqm hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_167 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_179 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_181_of_ne h hq hN hqm hlq hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_191 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_193_of_ne h hq hN hqm hlq hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_197_of_ne h hq hN hqm hlq hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_199 h hq hN hqm hdiv
  · exact (hne (by decide)).elim
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_223 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_227 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_ne h hq hN hqm hlq hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_239 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_241_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_251 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_257_of_ne h hq hN hqm hlq hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_263 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_269_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_271 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_277_of_ne h hq hN hqm hlq hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne h hq hN hqm hlq hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_283 h hq hN hqm hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne h hq hN hqm hlq hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_307 h hq hN hqm hdiv
    omega
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_311 h hq hN hqm hdiv
    omega
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_ne h hq hN hqm hlq hdiv
  · exact seven_le_card_primeFactors_eulerIndex_of_common_index_317_of_ne h hq hN hqm hlq hdiv
  · have h8 := eight_le_card_primeFactors_eulerIndex_of_common_index_331 h hq hN hqm hdiv
    omega

/-- At least eight distinct prime factors of the Euler index for common index primes in
`[67, 79, 151, 167, 173, 179, 191, 239, 251, 263, 271, 277, 281, 307, 311, 331]`,
with no exceptions within the list.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l ∈ [67, 79, 151, 167, 173, 179, 191, 239, 251, 263, 271, 277, 281, 307, 311, 331])
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_67 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_79 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_151 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_167 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_173 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_179 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_191 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_239 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_251 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_263 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_271 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_277 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_281 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_307 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_311 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_331 h hq hN hqm hdiv

/-- At least eight distinct prime factors of the Euler index for common index primes in
`[67, 79, 89, 109, 151, 167, 173, 179, 191, 197, 233, 239, 241, 251, 263, 269, 271,
277, 281, 307, 311, 331]` when `l ≠ q`, with no exceptions within the list.
Restricted result; no published source was checked; novelty not verified. -/
theorem eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail_of_ne {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l ∈ [67, 79, 89, 109, 151, 167, 173, 179, 191, 197, 233, 239,
      241, 251, 263, 269, 271, 277, 281, 307, 311, 331])
    (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    8 ≤ (eulerIndex q a m).primeFactors.card := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_67 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_79 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_ne h hq hN hqm hlq hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_109_of_ne h hq hN hqm hlq hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_151 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_167 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne h hq hN hqm hlq hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_179 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_191 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_197_of_ne h hq hN hqm hlq hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne h hq hN hqm hlq hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_239 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_241_of_ne h hq hN hqm hlq hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_251 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_263 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_269_of_ne h hq hN hqm hlq hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_271 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_277_of_ne h hq hN hqm hlq hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne h hq hN hqm hlq hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_307 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_311 h hq hN hqm hdiv
  · exact eight_le_card_primeFactors_eulerIndex_of_common_index_331 h hq hN hqm hdiv

/-- At least seven distinct prime factors of the Euler index when every ordinary
exponent equals `l - 1` for a prime `37 ≤ l ≤ 331`, except at
`53, 61, 71, 97, 131, 149, 211, 293`.
Restricted result; no published source was checked; novelty not verified. -/
theorem seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_ge_37 {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hl37 : 37 ≤ l) (hl331 : l ≤ 331)
    (hne : l ∉ [53, 61, 71, 97, 131, 149, 211, 293])
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = l - 1) :
    7 ≤ (eulerIndex q a m).primeFactors.card := by
  have hl1 : 1 ≤ l := by omega
  have hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1 := by
    intro p hp hpq
    simpa only [hexp p hp hpq, Nat.sub_add_cancel hl1] using (dvd_rfl : l ∣ l)
  exact seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37
    h hq hN hqm hl hl37 hl331 hne hdiv

end OddPerfect

#print axioms OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail
#print axioms OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail_of_ne
#print axioms OddPerfect.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_ge_37
