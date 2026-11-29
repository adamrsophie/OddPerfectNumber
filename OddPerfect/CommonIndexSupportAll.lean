import OddPerfect.CommonIndexSupport
import OddPerfect.EqualExponentSupportModFourData
import OddPerfect.EqualExponentSupportSplitData

/-!
# Six prime factors of the Euler index under a common index prime

Setting: `N = q ^ a * m ^ 2` is an odd perfect number with special prime `q`, `q ∤ m`, and `l`
is a prime that divides `e_p + 1` for every ordinary prime `p` (the exponents `e_p` may differ).
Write `J = eulerIndex q a m`.

Results:

* `six_le_card_primeFactors_eulerIndex_of_common_index`: for every prime `l` with
  `137 ≤ l ≤ 331`, other than 179, 223, 263, 271, and with `l ≠ q`, the Euler index has at
  least six prime factors.
* `six_le_card_primeFactors_eulerIndex_of_common_index_mod_four`: the same with `l % 4 = 3` in
  place of `l ≠ q`, since the special prime is `1` modulo `4`.

Proof idea: if `ω(J) ≤ 5`, the landed certificate for `l` (`fourCheckL` or `splitCheckL`),
accepted with target `7`, gives a contradiction by `supportCheckFour_sound_common` or
`splitCheck_sound_common`.

Scope. The case `q = l` is not covered. The four primes 179, 223, 263, 271 are excluded because
the certificate search outside Lean found no certificate for them; this is a limit of the
search, not a statement about these primes. Nothing is proved here for `l < 137` or `l > 331`.
No bound on the special prime or on the special exponent is assumed. The number of prime
factors of the Euler index stays unbounded and the family is not excluded. The odd perfect
number conjecture remains open.

Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect

open EqSupport

/-- Let `l` be a prime with `137 ≤ l ≤ 331`, other than 179, 223, 263, 271, that divides
`e_p + 1` for every ordinary prime `p` (exponents may differ), and differs from the special
prime `q`. Then the Euler index has at least six prime factors, for every special prime and
every special exponent. The case `q = l`, the four listed primes (a limit of the certificate
search, not a statement about them), every `l < 137` and every `l > 331` are not covered; the
number of prime factors of the Euler index stays unbounded and the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index {N q a m l : ℕ} (h : OddPerfect N)
    (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime)
    (hl137 : 137 ≤ l) (hl331 : l ≤ 331)
    (hne : l ≠ 179 ∧ l ≠ 223 ∧ l ≠ 263 ∧ l ≠ 271) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hlt
  have hk : (eulerIndex q a m).primeFactors.card ≤ 5 := by omega
  have hl2 : l ≠ 2 := by omega
  have hmem : l ∈ [139, 151, 163, 167, 191, 199, 211, 227, 229, 239, 251, 257, 277, 283, 307,
      311, 331]
      ∨ l ∈ [137, 149, 157, 173, 181, 193, 197, 233, 241, 269, 281, 293, 313, 317] := by
    interval_cases l <;> first
      | decide
      | (exfalso; omega)
      | (exfalso; norm_num at hl)
  rcases hmem with hm | hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck139
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck151
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck163
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck167
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck191
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck199
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck211
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck227
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck229
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck239
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck251
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck257
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck277
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck283
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck307
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck311
    · exact splitCheck_sound_common h hq hN hqm hl hl2 hlq hdiv hk splitCheck331
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck137
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck149
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck157
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck173
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck181
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck193
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck197
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck233
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck241
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck269
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck281
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck293
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck313
    · exact supportCheckFour_sound_common h hq hN hqm hl hl2 hlq hdiv hk fourCheck317

/-- The same for `l % 4 = 3`, with no hypothesis `l ≠ q`: the special prime is `1` modulo `4`
(`special_mod_four`), so it differs from `l`. Every `l < 137`, every `l > 331` and the primes
179, 223, 263, 271 (a limit of the certificate search) are not covered; the family is not excluded.
Restricted result; no published source was checked; novelty not verified. -/
theorem six_le_card_primeFactors_eulerIndex_of_common_index_mod_four {N q a m l : ℕ}
    (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m)
    (hl : l.Prime) (hl4 : l % 4 = 3) (hl137 : 137 ≤ l) (hl331 : l ≤ 331)
    (hne : l ≠ 179 ∧ l ≠ 223 ∧ l ≠ 263 ∧ l ≠ 271)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) :
    6 ≤ (eulerIndex q a m).primeFactors.card := by
  obtain ⟨-, hqa, hao, -⟩ := euler_frame h hq hN hqm
  have hq4 : q % 4 = 1 := (special_mod_four h hq (hqa ▸ hao)).1
  have hlq : l ≠ q := by rintro rfl; omega
  exact six_le_card_primeFactors_eulerIndex_of_common_index h hq hN hqm hl hl137 hl331 hne hlq
    hdiv

end OddPerfect

#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index
#print axioms OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_mod_four
