import OddPerfect.StrongSquareRow

/-!
# Blocks of levels for strong square rows, and the special prime 769

A block certifies a range of levels `a ≤ v ≤ b` for a prime `q ≠ 3`: no number `p` whose row
sum `p^2 + p + 1` has valuation `v` at `q` satisfies `p^A < (q^v)^B`. The checker computes a
root `r` of `X^2 + X + 1` modulo `q^a` by Newton steps and tests three things: `r` is a root
modulo `q^a`; `2^L` is at most the smaller of the two roots `r` and `q^a − 1 − r`; and
`q^b ≤ 2^(A L / B)`. Every `p` with `q^a` dividing `p^2 + p + 1` is one of the two roots
modulo `q^a`, so `p ≥ 2^L` and `p^A ≥ 2^(A L) ≥ (q^b)^B`. Only the three tests enter the
proof; the way the root is computed does not.

For the special prime 769 the list of blocks covers the levels 1 to 1174182. With the strong
square row of `StrongSquareRow` (3 does not divide `N`): if `m ≤ 769^a`, some prime `p` with
`p^2` exactly dividing `N` has `769^1174183` dividing `p^2 + p + 1`, and `a ≥ 1174183`.

Branch results: `m ≤ 769^a` is a hypothesis and `769^a < m` is not proved. Statements about a
hypothetical odd perfect number; nothing is excluded. No published source was checked;
novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect
namespace RowBlocks

/-- One Newton step for `X^2 + X + 1` modulo `M`, for `M` that is 1 modulo 3. -/
def newtonStep (M r : ℕ) : ℕ :=
  (r + (r * r + r + 1) * ((2 * r + 1) * ((2 * M + 1) / 3))) % M

/-- A candidate root modulo `q ^ a`: `r` is a candidate modulo `q ^ j`. -/
def rootAux (q a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r % q ^ a
  | fuel + 1, j, r =>
    if a ≤ j then r % q ^ a else rootAux q a fuel (2 * j) (newtonStep (q ^ (2 * j)) r)

/-- The least `z < q` with `q ∣ z^2 + z + 1`, or 0. -/
def baseRoot (q : ℕ) : ℕ :=
  ((List.range q).find? (fun z => (z * z + z + 1) % q == 0)).getD 0

/-- A candidate root of `X^2 + X + 1` modulo `q ^ a`. -/
def root (q a : ℕ) : ℕ := rootAux q a a 1 (baseRoot q)

/-- The three checks of a block for a given modulus `M` and candidate root `r`. -/
def blockTest (A B M b L q r : ℕ) : Bool :=
  ((r * r + r + 1) % M == 0) && Nat.ble (2 ^ L) (min r (M - 1 - r)) &&
    Nat.ble (q ^ b) (2 ^ (A * L / B))

/-- `blockOK q A B a b L`: the root of level `a` certifies the levels `a` to `b`. -/
def blockOK (q A B a b L : ℕ) : Bool := blockTest A B (q ^ a) b L q (root q a)

/-- Consecutive blocks from level `a`; an entry is `(b, L)`. -/
def blocksOK (q A B : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | a, e :: bs => Nat.ble a e.1 && blockOK q A B a e.1 e.2 && blocksOK q A B (e.1 + 1) bs

/-- The last level covered by consecutive blocks from level `a`. -/
def blocksEnd : ℕ → List (ℕ × ℕ) → ℕ
  | a, [] => a - 1
  | _, e :: bs => blocksEnd (e.1 + 1) bs

private lemma srb_min_le_of_root_dvd {q a p r : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (ha : 1 ≤ a) (hp : q ^ a ∣ p ^ 2 + p + 1) (hr : q ^ a ∣ r ^ 2 + r + 1) :
    min r (q ^ a - 1 - r) ≤ p := by
  by_contra hle
  have hlt := lt_of_not_ge hle
  have hpr := hlt.trans_le (min_le_left _ _)
  have hps := hlt.trans_le (min_le_right _ _)
  let d := r - p
  have hre : r = d + p := (Nat.sub_add_cancel hpr.le).symm
  have hprod : q ^ a ∣ d * (p + r + 1) := by
    apply (Nat.dvd_add_right hp).mp
    have he : p ^ 2 + p + 1 + d * (p + r + 1) = r ^ 2 + r + 1 := by
      rw [hre]
      ring
    rwa [he]
  by_cases hd : q ∣ d
  · have hnot : ¬ q ∣ p + r + 1 := by
      intro hs
      have hlin : q ∣ 2 * r + 1 := by
        have hadd := (Nat.dvd_add_right hd).mpr hs
        rwa [show d + (p + r + 1) = 2 * r + 1 by omega] at hadd
      have hsquare : q ∣ (2 * r + 1) ^ 2 := by
        rw [pow_two]
        exact dvd_mul_of_dvd_left hlin _
      have hqpow : q ^ 1 ∣ q ^ a := pow_dvd_pow q ha
      rw [pow_one] at hqpow
      have hf := dvd_mul_of_dvd_right (hqpow.trans hr) 4
      rw [show 4 * (r ^ 2 + r + 1) = (2 * r + 1) ^ 2 + 3 by ring] at hf
      exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
        ((Nat.dvd_add_right hsquare).mp hf))
    have hc := (hq.coprime_iff_not_dvd.mpr hnot).pow_left a
    have hdvd : q ^ a ∣ d := hc.dvd_of_dvd_mul_left (by rwa [mul_comm (p + r + 1) d])
    have hbound := Nat.le_of_dvd (show 0 < d by dsimp only [d]; omega) hdvd
    omega
  · have hc := (hq.coprime_iff_not_dvd.mpr hd).pow_left a
    have hdvd := hc.dvd_of_dvd_mul_left hprod
    have hbound := Nat.le_of_dvd (show 0 < p + r + 1 by omega) hdvd
    omega

/-- A checked block bounds the power of the row's prime contribution by the power of its
base at every valuation in the block.
No published source was checked; novelty not verified. -/
theorem pow_pow_le_of_blockOK {q A B a b L : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) (ha : 1 ≤ a)
    (hok : blockOK q A B a b L = true) {p v : ℕ}
    (hv : (p ^ 2 + p + 1).factorization q = v) (hav : a ≤ v) (hvb : v ≤ b) :
    (q ^ v) ^ B ≤ p ^ A := by
  unfold blockOK at hok
  generalize root q a = r at hok
  simp only [blockTest, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hok
  obtain ⟨⟨hmod, hsmall⟩, hbig⟩ := hok
  have hr : q ^ a ∣ r ^ 2 + r + 1 := by
    rw [pow_two]
    exact Nat.dvd_of_mod_eq_zero hmod
  have hp : q ^ a ∣ p ^ 2 + p + 1 :=
    (hq.pow_dvd_iff_le_factorization (by omega : p ^ 2 + p + 1 ≠ 0)).mpr (hv.symm ▸ hav)
  have hs := srb_min_le_of_root_dvd hq hq3 ha hp hr
  calc
    (q ^ v) ^ B ≤ (q ^ b) ^ B := Nat.pow_le_pow_left (Nat.pow_le_pow_right hq.pos hvb) B
    _ ≤ (2 ^ (A * L / B)) ^ B := Nat.pow_le_pow_left hbig B
    _ = 2 ^ (A * L / B * B) := by rw [pow_mul]
    _ ≤ 2 ^ (A * L) := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
    _ = (2 ^ L) ^ A := by rw [← pow_mul, Nat.mul_comm L A]
    _ ≤ p ^ A := Nat.pow_le_pow_left (hsmall.trans hs) A

/-- Consecutive checked blocks give the power bound at every valuation from their first
level through their last level.
No published source was checked; novelty not verified. -/
theorem pow_pow_le_of_blocksOK {q A B : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) {a : ℕ}
    {bs : List (ℕ × ℕ)} (ha : 1 ≤ a) (hok : blocksOK q A B a bs = true) {p v : ℕ}
    (hv : (p ^ 2 + p + 1).factorization q = v) (hav : a ≤ v) (hvb : v ≤ blocksEnd a bs) :
    (q ^ v) ^ B ≤ p ^ A := by
  induction bs generalizing a with
  | nil =>
    change v ≤ a - 1 at hvb
    omega
  | cons e bs ih =>
    simp only [blocksOK, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨_, hblock⟩, hrest⟩ := hok
    by_cases hb : v ≤ e.1
    · exact pow_pow_le_of_blockOK hq hq3 ha hblock hv hav hb
    · change v ≤ blocksEnd (e.1 + 1) bs at hvb
      exact ih (a := e.1 + 1) (by omega) hrest (by omega) hvb

/-- The blocks for the special prime 769 with `A = 3068` and `B = 2302`, from level 1; an
entry is `(b, L)`. -/
def sevenSixtyNineBlocks : List (ℕ × ℕ) :=
  [(1, 8), (2, 18), (3, 27), (4, 31), (6, 46), (8, 64), (11, 82), (15, 113), (20, 151), (27, 199),
   (36, 262), (49, 353), (66, 476), (88, 640), (118, 851), (158, 1139), (211, 1522), (282, 2030),
   (376, 2711), (502, 3613), (669, 4820), (892, 6421), (1189, 8559), (1585, 11406), (2113, 15201),
   (2817, 20265), (3755, 27013), (5005, 36004), (6671, 47990), (8891, 63961), (11850, 85244),
   (15793, 113610), (21048, 151406), (28052, 201791), (37387, 268937), (49828, 358429),
   (66409, 477700), (88507, 636660), (117959, 848510), (157211, 1130861), (209524, 1507165),
   (279244, 2008681), (372164, 2677074), (496003, 3567882), (661051, 4755109), (881019, 6337397),
   (1174182, 8446195)]

/-- The checker accepts the consecutive blocks for 769 from level 1 with exponents 3068
and 2302.
No published source was checked; novelty not verified. -/
theorem blocksOK_sevenSixtyNine :
    blocksOK 769 3068 2302 1 sevenSixtyNineBlocks = true := by decide +kernel

/-- The last level of the blocks for 769 starting at level 1 is 1174182.
No published source was checked; novelty not verified. -/
theorem blocksEnd_sevenSixtyNine : blocksEnd 1 sevenSixtyNineBlocks = 1174182 := by decide +kernel

end RowBlocks

/-- If 769 is the special prime and the ordinary square root is at most the special prime
power, some exact square row at a prime two modulo three has row sum divisible by
`769 ^ 1174183`.
No published source was checked; novelty not verified. -/
theorem exists_row_sevensixtynine_pow_1174183_dvd_of_le_special_pow {N a m : ℕ}
    (h : OddPerfect N) (hN : N = 769 ^ a * m ^ 2) (hm : ¬ 769 ∣ m) (hle : m ≤ 769 ^ a) :
    ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ p % 3 = 2 ∧
      769 ^ 1174183 ∣ p ^ 2 + p + 1 := by
  obtain ⟨p, hp, he, hp3, hstrict⟩ :=
    exists_strong_square_row_sevensixtynine_of_le_special_pow h hN hm hle
  have hq : Nat.Prime 769 := by norm_num
  let v := (p ^ 2 + p + 1).factorization 769
  change p ^ 3068 < (769 ^ v) ^ 2302 at hstrict
  have hlarge : 1174183 ≤ v := by
    by_contra hlt
    have hv : 1 ≤ v := by
      by_contra hv
      have hz : v = 0 := by omega
      rw [hz, pow_zero, one_pow] at hstrict
      have hp_pow : 1 ≤ p ^ 3068 := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      exact (not_lt_of_ge hp_pow) hstrict
    have hvb : v ≤ RowBlocks.blocksEnd 1 RowBlocks.sevenSixtyNineBlocks := by
      rw [RowBlocks.blocksEnd_sevenSixtyNine]
      omega
    have hbound : (769 ^ v) ^ 2302 ≤ p ^ 3068 :=
      RowBlocks.pow_pow_le_of_blocksOK (a := 1) hq (by decide) (by decide)
        RowBlocks.blocksOK_sevenSixtyNine rfl hv hvb
    exact (not_lt_of_ge hbound) hstrict
  exact ⟨p, hp, he, hp3,
    (hq.pow_dvd_iff_le_factorization (by omega : p ^ 2 + p + 1 ≠ 0)).mpr hlarge⟩

/-- If 769 is the special prime and the ordinary square root is at most the special prime
power, the special exponent is at least 1174183.
No published source was checked; novelty not verified. -/
theorem le_special_exponent_sevensixtynine_of_le_special_pow {N a m : ℕ}
    (h : OddPerfect N) (hN : N = 769 ^ a * m ^ 2) (hm : ¬ 769 ∣ m) (hle : m ≤ 769 ^ a) :
    1174183 ≤ a := by
  obtain ⟨p, hp, he, _, hd⟩ :=
    exists_row_sevensixtynine_pow_1174183_dvd_of_le_special_pow h hN hm hle
  exact SquareRowTable.succ_le_special_exponent_of_square_row (q := 769) (V := 1174182) h
    (by norm_num) hN hm (Nat.prime_of_mem_primeFactors hp) he hd

end OddPerfect

#print axioms OddPerfect.RowBlocks.pow_pow_le_of_blockOK
#print axioms OddPerfect.RowBlocks.pow_pow_le_of_blocksOK
#print axioms OddPerfect.RowBlocks.blocksOK_sevenSixtyNine
#print axioms OddPerfect.RowBlocks.blocksEnd_sevenSixtyNine
#print axioms OddPerfect.exists_row_sevensixtynine_pow_1174183_dvd_of_le_special_pow
#print axioms OddPerfect.le_special_exponent_sevensixtynine_of_le_special_pow
