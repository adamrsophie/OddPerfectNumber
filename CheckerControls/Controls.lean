import OddPerfect.Pratt
import OddPerfect.Certificate
import OddPerfect.LowerBound
import OddPerfect.LargestPrimeFactor
import OddPerfect.EqualExponentChain
import OddPerfect.CommonPrimeChain
import OddPerfect.CommonFamily
import OddPerfect.CommonFiveSeven
import OddPerfect.OmegaSix
import OddPerfect.OmegaSevenEngine
import OddPerfect.ThreeFreeThreeChecker
import OddPerfect.ForcingClosedBound
import OddPerfect.ReciprocalSumTwo
import OddPerfect.CommonFastChecks
import OddPerfect.RestrainedSevenCheck
import OddPerfect.LargestPrimeFactorTwo
import OddPerfect.SecondLargestPrimeFast
import OddPerfect.MixedIndexData
import OddPerfect.MixedIndexThreePrimes
import OddPerfect.TwoExcEngineCode
import OddPerfect.DefectTreeCode
import OddPerfect.CommonIndexPrivateParts
import OddPerfect.EqualExponentFreeSupport
import OddPerfect.AbundancyAllowedData
import OddPerfect.EqualExponentSupport
import OddPerfect.EqualExponentSupportModFour
import OddPerfect.CommonIndexSupportSix
import OddPerfect.CommonIndexForcedHigh
import OddPerfect.CommonIndexCountSteps
import OddPerfect.CommonIndexSixTables
import OddPerfect.CommonIndexSevenGapData
import OddPerfect.IntervalSearchAll
import OddPerfect.IndexCoreScan
import OddPerfect.SquareRowTable
import OddPerfect.StrongRowBlocks
import OddPerfect.RowSupportSevenSixtyNine

/-!
# Checker controls

Regression controls for the Boolean certificate checkers of the library, not part of the
library: nothing imports this file and the library build never compiles it. Run it with
`sh CheckerControls/run.sh`.

Every control is an `example` fixing the value of a checker on a tiny hand made input: `true`
on a well formed input, `false` on an input with exactly one malformation. Some controls pin a
documented raw behavior, where the checker accepts an input whose side conditions are false;
the soundness theorem named in the comment carries the hypothesis that excludes it.
-/

namespace CheckerControls

open OddPerfect

/-! ## Pratt certificates (`OddPerfect.Pratt`) -/

-- Well formed: `2` has order `12` modulo `13` and `12 = 2 * 2 * 3`.
example : Pratt.check [(13, 2, [2, 2, 3])] = true := by decide +kernel
-- Well formed: the entry checker certifies the listed prime `13`.
example : Pratt.checkPrime 13 [(13, 2, [2, 2, 3])] = true := by decide +kernel
-- Wrong target: `17` is not the prime of any entry.
example : Pratt.checkPrime 17 [(13, 2, [2, 2, 3])] = false := by decide +kernel
-- Wrong witness: `3 ^ 6 ≡ 1 (mod 13)`, so `3` does not have order `12`.
example : Pratt.check [(13, 3, [2, 2, 3])] = false := by decide +kernel
-- Composite factor: `6` is listed as a prime factor of `12` without its own entry.
example : Pratt.check [(13, 2, [2, 6])] = false := by decide +kernel
-- Composite factor with its own entry: the entry for `6` is itself rejected.
example : Pratt.check [(6, 5, [5]), (13, 2, [2, 6])] = false := by decide +kernel
-- Incomplete factorization: `2 * 3 ≠ 12`.
example : Pratt.check [(13, 2, [2, 3])] = false := by decide +kernel
-- Composite entry: `15` has no element of order `14`.
example : Pratt.check [(15, 2, [2, 7])] = false := by decide +kernel
-- A later entry that is wrong rejects the whole certificate.
example : Pratt.check [(13, 2, [2, 2, 3]), (13, 3, [2, 2, 3])] = false := by decide +kernel

/-! ## Trial division primality tests -/

-- `Pratt.trialPrime`: primes accepted.
example : [2, 3, 5, 97].all Pratt.trialPrime = true := by decide +kernel
-- `Pratt.trialPrime`: `0`, `1`, a composite and a prime square rejected.
example : [0, 1, 91, 49].any Pratt.trialPrime = false := by decide +kernel
-- `LowerBound.tdPrime`: primes accepted.
example : [2, 3, 5, 97, 9973].all LowerBound.tdPrime = true := by decide +kernel
-- `LowerBound.tdPrime`: `0`, `1`, composites and prime squares rejected.
example : [0, 1, 4, 9, 91, 49, 9409].any LowerBound.tdPrime = false := by decide +kernel
-- `FamInst.sqPrime`: primes accepted, including the special case `2`.
example : [2, 3, 5, 97, 9973].all FamInst.sqPrime = true := by decide +kernel
-- `FamInst.sqPrime`: `0`, `1`, even and odd composites and prime squares rejected.
example : [0, 1, 4, 9, 25, 91, 49, 9409].any FamInst.sqPrime = false := by decide +kernel
-- `Cert.isPrimeB`: primes accepted.
example : [2, 3, 5, 97].all Cert.isPrimeB = true := by decide +kernel
-- `Cert.isPrimeB`: `0`, `1`, a composite and a prime square rejected.
example : [0, 1, 91, 49].any Cert.isPrimeB = false := by decide +kernel
-- `LPF.isPrimeF`: primes accepted.
example : [2, 3, 5, 97, 9973].all LPF.isPrimeF = true := by decide +kernel
-- `LPF.isPrimeF`: `0`, `1`, a composite and prime squares rejected.
example : [0, 1, 91, 49, 9409].any LPF.isPrimeF = false := by decide +kernel
-- `OmegaSixSearch.isPrimeQ` (a filter that must keep every prime): primes kept.
example : [2, 3, 5, 97, 9973].all OmegaSixSearch.isPrimeQ = true := by decide +kernel
-- `OmegaSixSearch.isPrimeQ`: `0`, `1`, a composite and prime squares dropped.
example : [0, 1, 91, 49, 9409].any OmegaSixSearch.isPrimeQ = false := by decide +kernel

/-! ## Small sieve (`ForcingClosedBound.smallSieveB`) -/

-- The least prime passes.
example : ForcingClosedBound.smallSieveB 2 = true := by decide +kernel
-- The least composite is rejected.
example : ForcingClosedBound.smallSieveB 4 = false := by decide +kernel
-- Documented raw behavior: `0` passes although it is not prime (`q ≤ d` holds for every `d`).
-- The filter is used only on lists that start at `3`, and soundness uses only
-- `smallSieveB_of_prime`.
example : ForcingClosedBound.smallSieveB 0 = true := by decide +kernel
-- Documented raw behavior: `1` passes although it is not prime, for the same reason.
example : ForcingClosedBound.smallSieveB 1 = true := by decide +kernel

/-! ## Consecutive primes (`LowerBound.consec`) -/

-- Well formed: the consecutive primes from `3`.
example : LowerBound.consec 3 [3, 5, 7, 11] = true := by decide +kernel
-- Skipped prime: `5` lies between `3` and `7`.
example : LowerBound.consec 3 [3, 7] = false := by decide +kernel
-- Entry below the bound: `3 < 5`.
example : LowerBound.consec 5 [3] = false := by decide +kernel
-- Documented raw behavior: entries need not be prime. `prod_consec_le_prod` only uses the
-- entries as lower bounds for the consecutive primes, so this is sound.
example : LowerBound.consec 8 [8] = true := by decide +kernel

/-! ## The lower bound proof tree runner (`LowerBound.run`) -/

-- No instructions and no open states: accepted (`run_sound` then says nothing).
example : LowerBound.run 0 .leaf [] [] = true := by decide +kernel
-- An open state left on the stack is never accepted.
example : LowerBound.run 0 .leaf [] [[.nd 3]] = false := by decide +kernel
-- Well formed leaf: `3 ∣ N` against `¬ 3 ∣ N`.
example : LowerBound.run 0 .leaf [.ndc 3] [[.pw 3 1, .nd 3]] = true := by decide +kernel
-- Leaf without its contradiction: the state does not record `¬ 3 ∣ N`.
example : LowerBound.run 0 .leaf [.ndc 3] [[.pw 3 1]] = false := by decide +kernel
-- Instructions left over after the stack is empty.
example : LowerBound.run 0 .leaf [.ndc 3, .ndc 3] [[.pw 3 1, .nd 3]] = false := by decide +kernel

/-! ## Prime factor outside a modulus (`LPF.bigF`) -/

-- `15` has the prime factors `3, 5`, which do not divide `2`.
example : LPF.bigF 2 15 = true := by decide +kernel
-- After stripping the factor `2` (99 rounds) the cofactor `3` is coprime to `2`.
example : LPF.bigF 2 (3 * 2 ^ 99) = true := by decide +kernel
-- Every prime factor of `45` divides `15`.
example : LPF.bigF 15 45 = false := by decide +kernel
-- `1` has no prime factor.
example : LPF.bigF 2 1 = false := by decide +kernel
-- Documented one sided behavior: the stripping stops after 100 rounds, so `false` is
-- inconclusive here although `3` divides the argument and not `2`.
example : LPF.bigF 2 (3 * 2 ^ 101) = false := by decide +kernel

/-! ## Equal exponent chains (`OddPerfect.EqChain`) -/

-- Well formed overflow for `l = 5`: `5 ∣ σ(p ^ 4)` for five known primes, `5 > 4`.
example : EqChain.run 5 [] ⟨[11831, 1361, 211, 71, 11, 5], [], none, 2⟩
    (.overflow 5 [(11831, 1), (1361, 1), (211, 1), (71, 1), (11, 1)] 0 0) = true := by
  decide +kernel
-- Duplicated node: `11` is listed twice in the ledger.
example : EqChain.run 5 [] ⟨[11831, 1361, 211, 71, 11, 5], [], none, 2⟩
    (.overflow 5 [(11831, 1), (1361, 1), (211, 1), (11, 1), (11, 1)] 0 0) = false := by
  decide +kernel
-- Ledger entry that is not a divisor: `5 ∤ σ(13 ^ 4)`.
example : EqChain.run 5 [] ⟨[11831, 1361, 211, 71, 13, 5], [], none, 2⟩
    (.overflow 5 [(11831, 1), (1361, 1), (211, 1), (71, 1), (13, 1)] 0 0) = false := by
  decide +kernel
-- Valuation claimed too large: `25 ∤ σ(11 ^ 4)`.
example : EqChain.run 5 [] ⟨[1361, 211, 71, 11, 5], [], none, 2⟩
    (.overflow 5 [(1361, 1), (211, 1), (71, 1), (11, 2)] 0 0) = false := by
  decide +kernel
-- Count too small: four contributions do not exceed `l - 1 = 4`.
example : EqChain.run 5 [] ⟨[1361, 211, 71, 11, 5], [], none, 2⟩
    (.overflow 5 [(1361, 1), (211, 1), (71, 1), (11, 1)] 0 0) = false := by
  decide +kernel
-- Unknown prime: `11831` is used without being forced first.
example : EqChain.run 5 [] ⟨[1361, 211, 71, 11, 5], [], none, 2⟩
    (.overflow 5 [(11831, 1), (1361, 1), (211, 1), (71, 1), (11, 1)] 0 0) = false := by
  decide +kernel
-- Well formed forcing step: `11 ∣ σ(5 ^ 4) = 781`, then the special prime `3` closes.
example : EqChain.run 5 [] ⟨[5], [5], some 3, 2⟩ (.ord 5 11 .mod4) = true := by decide +kernel
-- Forcing step with a non divisor: `13 ∤ σ(5 ^ 4)`.
example : EqChain.run 5 [] ⟨[5], [5], some 3, 2⟩ (.ord 5 13 .mod4) = false := by decide +kernel
-- Forcing step from a prime that is not known: `7` is not in `known`.
example : EqChain.run 5 [] ⟨[5], [5], some 3, 2⟩ (.ord 7 11 .mod4) = false := by decide +kernel
-- Well formed closing: the known special prime `3` is not `1 (mod 4)`.
example : EqChain.run 5 [] ⟨[], [], some 3, 2⟩ .mod4 = true := by decide +kernel
-- Closing with `13 ≡ 1 (mod 4)` is rejected.
example : EqChain.run 5 [] ⟨[], [], some 13, 2⟩ .mod4 = false := by decide +kernel
-- Closing without a known special prime is rejected.
example : EqChain.run 5 [] ⟨[], [], none, 2⟩ .mod4 = false := by decide +kernel

/-! ## Common prime chains (`OddPerfect.CommonChain.check`) -/

-- Well formed: `σ(5 ^ 4) = 781 = 11 · 71`, both `≡ 1 (mod 5)`, count `2`.
example : CommonChain.check 5 [11, 71] [[1, 2]] 2 2 = true := by decide +kernel
-- Duplicated node.
example : CommonChain.check 5 [11, 71, 71] [[1, 2]] 2 2 = false := by decide +kernel
-- Row entry that is not a divisor: `71 ∤ Φ_5(11) = 16105`.
example : CommonChain.check 5 [11, 71] [[1, 2], [2]] 2 2 = false := by decide +kernel
-- Robust count too large.
example : CommonChain.check 5 [11, 71] [[1, 2]] 2 3 = false := by decide +kernel
-- Node not `≡ 1 (mod 5)`: `13`.
example : CommonChain.check 5 [11, 71, 13] [[1, 2]] 2 2 = false := by decide +kernel
-- No passes: nothing is reached.
example : CommonChain.check 5 [11, 71] [[1, 2]] 0 2 = false := by decide +kernel

/-! ## Common families (`OddPerfect.CommonFam`, `OddPerfect.FamInst`) -/

-- `tcheck`, well formed: from the seed `5` the row reaches `11, 71`; no node is `≡ 1 (mod 12)`.
example : CommonFam.tcheck 5 12 1 [5, 11, 71] 1 [[1, 2]] [1, 2] 1 = true := by decide +kernel
-- `tcheck`: the seed `5 ≡ 1 (mod 4)` may be the special prime, and then nothing is reached.
example : CommonFam.tcheck 5 4 1 [5, 11, 71] 1 [[1, 2]] [1, 2] 1 = false := by decide +kernel
-- `tcheck`: target not reached.
example : CommonFam.tcheck 5 12 1 [5, 11, 71] 1 [[1]] [1, 2] 1 = false := by decide +kernel
-- `tcheck`: row entry that is not a divisor: `71 ∤ Φ_5(11)`.
example : CommonFam.tcheck 5 12 1 [5, 11, 71] 1 [[1, 2], [2]] [1, 2] 1 = false := by
  decide +kernel
-- `tcheck`: a node equal to `2`.
example : CommonFam.tcheck 5 12 1 [5, 11, 71, 2] 1 [[1, 2]] [1, 2] 1 = false := by
  decide +kernel
-- `FamInst.reach`, well formed: the target mask `6` (nodes `11, 71`) is reached.
example : FamInst.reach [5, 11, 71] [[1, 2]] 1 6 1 0 = true := by decide +kernel
-- `FamInst.reach`: the blocked source `5` reaches nothing.
example : FamInst.reach [5, 11, 71] [[1, 2]] 1 6 1 5 = false := by decide +kernel
-- `FamInst.reach`: zero passes reach nothing.
example : FamInst.reach [5, 11, 71] [[1, 2]] 1 6 0 0 = false := by decide +kernel
-- `FamInst.rowChk`: a receiver that does not divide `Φ_5(11)`.
example : FamInst.rowChk 5 [5, 11, 71] (11, [2]) = false := by decide +kernel
-- `FamInst.ndM`: duplicates rejected.
example : FamInst.ndM [3, 5, 3] 0 = false := by decide +kernel
-- `abOK`, well formed: `3 ^ 4 5 ^ 4 11 ^ 4` is abundant, no element `≡ 1 (mod 12)`.
example : CommonFam.abOK [3, 5, 11] 12 1 = true := by decide +kernel
-- `abOK`: abundance product not above `2`: `σ(3 ^ 4) / 3 ^ 4 = 121 / 81`.
example : CommonFam.abOK [3] 12 1 = false := by decide +kernel
-- `abOK`: with `5` as a candidate special prime, `3 ^ 4 5 11 ^ 4` is not abundant.
example : CommonFam.abOK [3, 5, 11] 4 1 = false := by decide +kernel
-- `abOK`, documented raw behavior: duplicate components are not rejected by the predicate;
-- `abOK_sound` assumes `S.Nodup`.
example : CommonFam.abOK [3, 3] 12 1 = true := by decide +kernel
-- `abOK2`, well formed: `P` and `G` are the products for `[3, 5, 11]`.
example : FamInst.abOK2 [3, 5, 11] (fun b => b % 12 == 1) (81 * 625 * 14641)
    (121 * 781 * 16105) = true := by decide +kernel
-- `abOK2`: abundance product not above `2`.
example : FamInst.abOK2 [3] (fun b => b % 12 == 1) 81 121 = false := by decide +kernel
-- `abOK2`: with `5` as a candidate special prime the product is not above `2`.
example : FamInst.abOK2 [3, 5, 11] (fun b => b % 4 == 1) (81 * 625 * 14641)
    (121 * 781 * 16105) = false := by decide +kernel
-- `abOK2`, documented raw behavior: duplicates are not rejected; `FamInst.abOK2_sound`
-- assumes `S.Nodup`.
example : FamInst.abOK2 [3, 3] (fun b => b % 12 == 1) (81 * 81) (121 * 121) = true := by
  decide +kernel
-- `abOK2`, documented raw behavior: `P` and `G` are not tied to `S`; `FamInst.abOK2_sound`
-- assumes `pPow (expL S 0) = P` and `pSig (expL S 0) = G`.
example : FamInst.abOK2 [3] (fun b => b % 12 == 1) 1 3 = true := by decide +kernel

/-! ## The six prime search (`OmegaSixSearch.solve`) -/

-- Zero fuel: unresolved, never accepted.
example : OmegaSixSearch.solve 0 [⟨3, 4, true⟩, ⟨5, 2, true⟩, ⟨11, 2, true⟩] 0 11 = false := by
  decide +kernel
-- Exact exponents with abundancy above `2`: closed.
example : OmegaSixSearch.solve 5 [⟨3, 4, true⟩, ⟨5, 2, true⟩, ⟨11, 2, true⟩] 0 11 = true := by
  decide +kernel
-- The same state with minimal exponents: also closed (the abundancy test uses the lower bound).
example : OmegaSixSearch.solve 5 [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨11, 2, false⟩] 0 11 = true := by
  decide +kernel
-- Exact `2 ^ 2 7`, abundancy exactly `2` (the perfect number `28`): not closed.
example : OmegaSixSearch.solve 5 [⟨2, 2, true⟩, ⟨7, 1, true⟩] 0 7 = false := by decide +kernel
-- The same with minimal exponents: not closed, since its exact branch is the state above.
example : OmegaSixSearch.solve 5 [⟨2, 2, false⟩, ⟨7, 1, false⟩] 0 7 = false := by decide +kernel
-- Exact `3 ^ 2` alone is deficient: closed.
example : OmegaSixSearch.solve 5 [⟨3, 2, true⟩] 0 3 = true := by decide +kernel

/-! ## The seven prime engine (`OmegaSevenEngine.run`) -/

-- Zero fuel: unresolved, never accepted.
example : OmegaSevenEngine.run 0 [⟨3, 4, true⟩, ⟨5, 2, true⟩, ⟨11, 2, true⟩] 0 11 = false := by
  decide +kernel
-- Exact exponents with abundancy above `2`: closed.
example : OmegaSevenEngine.run 5 [⟨3, 4, true⟩, ⟨5, 2, true⟩, ⟨11, 2, true⟩] 0 11 = true := by
  decide +kernel
-- The same state with minimal exponents: also closed.
example : OmegaSevenEngine.run 5 [⟨3, 4, false⟩, ⟨5, 2, false⟩, ⟨11, 2, false⟩] 0 11 = true := by
  decide +kernel
-- Exact `2 ^ 2 7` (the perfect number `28`): not closed.
example : OmegaSevenEngine.run 5 [⟨2, 2, true⟩, ⟨7, 1, true⟩] 0 7 = false := by decide +kernel
-- The same with minimal exponents: not closed.
example : OmegaSevenEngine.run 5 [⟨2, 2, false⟩, ⟨7, 1, false⟩] 0 7 = false := by decide +kernel
-- Exact `3 ^ 2` alone is deficient: closed.
example : OmegaSevenEngine.run 5 [⟨3, 2, true⟩] 0 3 = true := by decide +kernel

/-! ## Three exceptional primes (`OddPerfect.ThreeFreeThree.leafOK`, `treeOK`) -/

-- Well formed: leaf 388 of the certificate, the leaf with the largest bound (about 1.99653).
example : ThreeFreeThree.leafOK (.c7, .c19, .big) ⟨.free .q 13 [], .pin 7, .pin 19, .pin 109⟩
    ⟨(109, 393), (223, 590), (209, 911), (25, 261)⟩ = true := by decide +kernel
-- Weight `w₃ = 25/262` is not admissible: `262 ^ 2 > 25 ^ 2 * 109`.
example : ThreeFreeThree.leafOK (.c7, .c19, .big) ⟨.free .q 13 [], .pin 7, .pin 19, .pin 109⟩
    ⟨(109, 393), (223, 590), (209, 911), (25, 262)⟩ = false := by decide +kernel
-- Weight `w₀ = 111/393` is admissible but too large: the bound is about `2.0038`.
example : ThreeFreeThree.leafOK (.c7, .c19, .big) ⟨.free .q 13 [], .pin 7, .pin 19, .pin 109⟩
    ⟨(111, 393), (223, 590), (209, 911), (25, 261)⟩ = false := by decide +kernel
-- `r₃` pinned to `127` instead of `109`: with the same weights the bound is about `2.0127`.
example : ThreeFreeThree.leafOK (.c7, .c19, .big) ⟨.free .q 13 [], .pin 7, .pin 19, .pin 127⟩
    ⟨(109, 393), (223, 590), (209, 911), (25, 261)⟩ = false := by decide +kernel
-- Well formed tree (hand made): split `q` at `13`. The pinned child is closed with
-- `w₀ = 109/393`; in the other child `13` is excluded, the least value of `q` is `25` and the
-- weight `w₀ = 1/5` is admissible.
example : ThreeFreeThree.treeOK (.c5, .n2, .n2) (ThreeFreeThree.rootNode (.c5, .n2, .n2))
    (.split 0 13 (.leaf ⟨(109, 393), (0, 1), (0, 1), (0, 1)⟩)
      (.leaf ⟨(1, 5), (0, 1), (0, 1), (0, 1)⟩)) = true := by decide +kernel
-- The same tree with the pinned child removed: `13` is no longer excluded, and `1/5` is not
-- admissible for the least value `13`.
example : ThreeFreeThree.treeOK (.c5, .n2, .n2) (ThreeFreeThree.rootNode (.c5, .n2, .n2))
    (.leaf ⟨(1, 5), (0, 1), (0, 1), (0, 1)⟩) = false := by decide +kernel
-- The other child alone, from its explicit constraints: accepted with `13` excluded.
example : ThreeFreeThree.treeOK (.c5, .n2, .n2) ⟨.free .q 13 [13], .pin 5, .free .n2 11 [],
    .free .n2 11 []⟩ (.leaf ⟨(1, 5), (0, 1), (0, 1), (0, 1)⟩) = true := by decide +kernel
-- The same with the excluded value `13` dropped: rejected.
example : ThreeFreeThree.treeOK (.c5, .n2, .n2) ⟨.free .q 13 [], .pin 5, .free .n2 11 [],
    .free .n2 11 []⟩ (.leaf ⟨(1, 5), (0, 1), (0, 1), (0, 1)⟩) = false := by decide +kernel
-- A split of a pinned slot (`r₁ = 5`) is rejected whatever its children are.
example : ThreeFreeThree.treeOK (.c5, .n2, .n2) (ThreeFreeThree.rootNode (.c5, .n2, .n2))
    (.split 1 5 (.leaf ⟨(109, 393), (0, 1), (0, 1), (0, 1)⟩)
      (.leaf ⟨(109, 393), (0, 1), (0, 1), (0, 1)⟩)) = false := by decide +kernel
-- The closing test `finalOK m C X` accepts when `ρ(m) ∏ s/(s - 1) (178802/178801) / (1 - X)`
-- is at most `2`, where `ρ(m) = ∏ mᵢ/(mᵢ - 1)` and `X = X.1/X.2`. Its earlier form used
-- `(s ^ 2 + s + 1)/s ^ 2` for each small prime `s` of `C` and no tail factor `178802/178801`.
-- The three controls below separate the two forms; all values are exact.
-- Small prime factor: `m = (7, 11, 13, 17)`, `C = [5]`, `X = 1/12`. The current value is
-- `19757621/9808512 ≈ 2.01433 > 2` (already `1547/768 ≈ 2.01432` without the tail factor), the
-- earlier one `47957/24000 ≈ 1.99821 ≤ 2` (and `612486251/306516000 ≈ 1.99822` with the tail).
example : ThreeFreeThree.finalOK (7, 11, 13, 17) [5] (1, 12) = false := by decide +kernel
-- Tail factor alone: `m = (5, 7, 11, 13)`, `C = []`, `X = 151/1152`. Without the tail factor
-- the value is exactly `2`, which the earlier form accepts; with it, `357604/178801 > 2`.
example : ThreeFreeThree.finalOK (5, 7, 11, 13) [] (151, 1152) = false := by decide +kernel
-- Accepted at the boundary: `m = (7, 11, 13, 17)`, `C = [5]`, `X = 18070457/235404288`. The
-- current value is exactly `2`; the earlier one is `22171324/11175125 ≈ 1.98399`.
example : ThreeFreeThree.finalOK (7, 11, 13, 17) [5] (18070457, 235404288) = true := by
  decide +kernel

/-! ## Correction weights (`OddPerfect.corrBound`) -/

-- `OddPerfect/ReciprocalSumThree.lean` checks each table weight `w` by `corrBound p ≤ w / 10 ^ 15`.
-- The table weight of the prime 3 passes; the same weight less one fails, so the table holds
-- the least admissible value and the comparison is not vacuous.
example : corrBound 3 ≤ (72132645667761 : ℚ) / 1000000000000000 := by decide +kernel
example : ¬ (corrBound 3 ≤ (72132645667760 : ℚ) / 1000000000000000) := by decide +kernel

/-! ## Common fast checks (`OddPerfect.FamInst.fastPrime`, `rowChkP`, `reachS`) -/

-- `incr`, ordering premise of `fastPrime_sound`: a strictly increasing list is accepted.
example : FamInst.incr [3, 5, 7] = true := by decide +kernel
-- `incr`: the descending step `7, 5` is rejected (`Nat.blt 7 5`).
example : FamInst.incr [7, 5] = false := by decide +kernel
-- `incr`: equal neighbors are rejected (the order is strict).
example : FamInst.incr [3, 3, 5] = false := by decide +kernel
-- Raw behavior on a list that is not increasing: `tdl` stops at the first element `7` since
-- `25 < 7 * 7`, before it reaches the divisor `5`; `fastPrime_sound` assumes `incr L`.
example : FamInst.tdl 25 [7, 5] = true := by decide +kernel
-- `cover`, coverage premise: `[3, 5, 7]` holds every odd prime up to `7`; fuel `6` is exactly
-- enough (the values `3, ..., 7` and the final empty list).
example : FamInst.cover 6 3 [3, 5, 7] = true := by decide +kernel
-- `cover`: fuel `5` is exhausted before the empty list is reached (the clause `0 => false`).
example : FamInst.cover 5 3 [3, 5, 7] = false := by decide +kernel
-- `cover`: the prime `5` is omitted; `5 ≠ 7` and `hasDiv 5` fails.
example : FamInst.cover 10 3 [3, 7] = false := by decide +kernel
-- Contract boundary, part 1: the raw trial division Boolean with a trial list that omits `3`
-- classifies `9` as a candidate prime, since `9 < 5 * 5` at the first element.
example : FamInst.fastPrime [5, 7] 9 = true := by decide +kernel
-- Contract boundary, part 2: the coverage premise `cover f 3 L` of `fastPrime_sound` rejects
-- that list: `3 ≠ 5` and `hasDiv 3` fails.
example : FamInst.cover 10 3 [5, 7] = false := by decide +kernel
-- `cover`, raw behavior: a listed composite (`4`) is accepted; it is harmless, since the
-- soundness only needs every prime to be listed.
example : FamInst.cover 10 3 [3, 4, 5, 7] = true := by decide +kernel
-- `tdl`: no element of `[3, 5, 7]` divides `47`, and the walk stops at `7` (`47 < 49`).
example : FamInst.tdl 47 [3, 5, 7] = true := by decide +kernel
-- `tdl`: `7` divides `49` (and `49 < 7 * 7` fails).
example : FamInst.tdl 49 [3, 5, 7] = false := by decide +kernel
-- `tdl`, exhausted list: no element divides `53`, but `53 ≥ 7 * 7`, so the walk reaches the
-- clause `[] => false`.
example : FamInst.tdl 53 [3, 5, 7] = false := by decide +kernel
-- `fastPrime oddP`: odd primes accepted, including the last listed prime `4201`.
example : [3, 97, 9973, 4201].all (FamInst.fastPrime FamInst.oddP) = true := by decide +kernel
-- `fastPrime oddP`: `1` (not above `2`), `2` (even: the test is for odd numbers only) and the
-- prime square `97 * 97` (divisor `97`) are rejected.
example : [1, 2, 9409].any (FamInst.fastPrime FamInst.oddP) = false := by decide +kernel
-- `fastPrime oddP`, one sided above `4201 ^ 2 = 17648401`: the prime `17648461` is rejected,
-- because the walk exhausts `oddP` without meeting `q < p * p`.
example : FamInst.fastPrime FamInst.oddP 17648461 = false := by decide +kernel
-- `lensOK`, chunk shape: parts of length `2`, the last one shorter.
example : FamInst.lensOK 2 [[5, 11], [71]] = true := by decide +kernel
-- `lensOK`: a part other than the last is short.
example : FamInst.lensOK 2 [[5], [11, 71]] = false := by decide +kernel
-- `lensOK`: the last part is longer than `2`.
example : FamInst.lensOK 2 [[5, 11], [71, 3, 7]] = false := by decide +kernel
-- `ptD`, chunk boundaries: index `2` reads entry `0` of part `1`; index `3` is past the end.
example : [0, 1, 2, 3].map (FamInst.ptD 2 [[5, 11], [71]]) = [5, 11, 71, 0] := by
  decide +kernel
-- `rowChkP`, well formed: `11 * 71 = 781 = 1 + 5 + 5 ^ 2 + 5 ^ 3 + 5 ^ 4`.
example : FamInst.rowChkP 2 [[5, 11], [71]] 5 (5, [1, 2]) = true := by decide +kernel
-- `rowChkP`, altered row: `71` does not divide `1 + 11 + ... + 11 ^ 4 = 16105`.
example : FamInst.rowChkP 2 [[5, 11], [71]] 5 (11, [2]) = false := by decide +kernel
-- `rowChkP`: index `3` is past the end and reads `0`, which divides nothing here.
example : FamInst.rowChkP 2 [[5, 11], [71]] 5 (5, [1, 3]) = false := by decide +kernel
-- Raw behavior on misshaped parts: index `4` is read as entry `0` of part `2`, the node `11`,
-- so the row passes; `rowChk_of_rowChkP` assumes `lensOK`, which rejects these parts, and on
-- the flattened list `[5, 7, 3, 11]` index `4` is past the end and `rowChk` rejects the row.
example : FamInst.rowChkP 2 [[5, 7], [3], [11]] 5 (5, [4]) = true := by decide +kernel
example : FamInst.lensOK 2 [[5, 7], [3], [11]] = false := by decide +kernel
example : FamInst.rowChk 5 [5, 7, 3, 11] (5, [4]) = false := by decide +kernel
-- `reachS`, well formed: with nothing blocked the seed `5` reaches the target mask `6`.
example : FamInst.reachS [5, 11, 71] [[1, 2]] 1 6 1 (fun _ => false) = true := by
  decide +kernel
-- `reachS`, blocked seed: the blocked set `x ≡ 1 (mod 4)` contains `5`, so its row is skipped.
example : FamInst.reachS [5, 11, 71] [[1, 2]] 1 6 1 (fun x => x % 4 == 1) = false := by
  decide +kernel
-- `reachS`, fuel: zero passes leave the seed mask `1`.
example : FamInst.reachS [5, 11, 71] [[1, 2]] 1 6 0 (fun _ => false) = false := by
  decide +kernel
-- `reachS`, row order: bit `3` is set by row `1`, whose own bit is set only by the later row
-- `2`; one pass is not enough, two passes are.
example : FamInst.reachS [5, 7, 11, 13] [[2], [3], [1]] 1 8 1 (fun _ => false) = false := by
  decide +kernel
example : FamInst.reachS [5, 7, 11, 13] [[2], [3], [1]] 1 8 2 (fun _ => false) = true := by
  decide +kernel
-- `reachS`, target semantics: bits of the seed mask count as reached, so `ns = 3` meets the
-- target `6` with zero passes and every source blocked; sound because `dvd_of_reach` assumes
-- that the first `ns` nodes divide `N`.
example : FamInst.reachS [5, 11, 71] [[1, 2]] 3 6 0 (fun _ => true) = true := by decide +kernel
-- Coverage premise of `hcand_of_groups`: the candidate seed `5` lies in no blocked set.
example : ([5, 11, 71].take 1).all
    (fun b => !(b % 4 == 1) || [fun x : ℕ => x == 13].any fun f => f b) = false := by
  decide +kernel

/-! ## The restrained exclusion tree checker (`OddPerfect.RestrainedSeven.chk`, `rowsOK`) -/

-- `oddPrime`: odd primes accepted, up to the largest prime below `1000000`.
example : [3, 5, 97, 999983].all RestrainedSeven.oddPrime = true := by decide +kernel
-- `oddPrime`: `0`, `1`, `2` (below `3`) and odd composites rejected.
example : [0, 1, 2, 9, 25, 91].any RestrainedSeven.oddPrime = false := by decide +kernel
-- `tdiv`, fuel: three steps reach `7` with `47 < 7 * 7`; two steps run out (`0 => false`).
example : RestrainedSeven.tdiv 47 3 3 = true ∧ RestrainedSeven.tdiv 47 2 3 = false := by
  decide +kernel
-- `isPr`, a Pratt certificate above `1000000`: `2` has order `1000428 = 2 ^ 2 3 11 ^ 2 13 53`.
example : RestrainedSeven.isPr [(1000429, 2, [2, 2, 3, 11, 11, 13, 53])] 1000429 = true := by
  decide +kernel
-- `isPr`, bad Pratt certificate: `3` does not have order `1000428` modulo `1000429`.
example : RestrainedSeven.isPr [(1000429, 3, [2, 2, 3, 11, 11, 13, 53])] 1000429 = false := by
  decide +kernel
-- `isPr`, one sided: above `1000000` a prime without a certificate is rejected.
example : RestrainedSeven.isPr [] 1000429 = false := by decide +kernel
-- `isPr`: a valid certificate of another prime does not certify `1000777`.
example : RestrainedSeven.isPr [(1000429, 2, [2, 2, 3, 11, 11, 13, 53])] 1000777 = false := by
  decide +kernel
-- `chkRoot`, accepted: `σ(5 ^ 2) = 31` is closed by the prime `31` of the mask.
example : RestrainedSeven.chkRoot (2 ^ 31) 5 .skip (.kill 31) = true := by decide +kernel
-- Wrong kill prime: `7` does not divide `31` (`src % t == 0`).
example : RestrainedSeven.chkRoot (2 ^ 7) 5 .skip (.kill 7) = false := by decide +kernel
-- Kill prime not yet excluded: bit `31` is not set in the mask (`M.testBit t`).
example : RestrainedSeven.chkRoot 0 5 .skip (.kill 31) = false := by decide +kernel
-- Composite kill value: `57 = 3 * 19` divides `σ(7 ^ 2) = 57` and its bit is set, but
-- `oddPrime 57` fails.
example : RestrainedSeven.chkRoot (2 ^ 57) 7 .skip (.kill 57) = false := by decide +kernel
-- Accepted node: `σ(31 ^ 2) = 993 = 3 * 331`; at the prime `331 ≢ 1 (mod 12)` the source
-- `σ(331 ^ 2) = 109893` is divisible by `3`.
example : RestrainedSeven.chkRoot (2 ^ 3) 31 .skip (.node 331 [] .skip (.kill 3)) = true := by
  decide +kernel
-- A node at `3` is rejected (`t != 3`), although `3 ∣ 993` and its subtree closes `13`.
example : RestrainedSeven.chkRoot (2 ^ 3 ||| 2 ^ 13) 31 .skip (.node 3 [] .skip (.kill 13)) =
    false := by decide +kernel
-- Even and excluded row primes: `p % 2 == 1` rejects `4`, `p != 3` rejects `3`.
example : RestrainedSeven.chkRoot (2 ^ 7) 4 .skip (.kill 7) = false := by decide +kernel
example : RestrainedSeven.chkRoot (2 ^ 13) 3 .skip (.kill 13) = false := by decide +kernel
-- Raw behavior: no primality test of the row value; `9 ^ 2 + 9 + 1 = 91 = 7 * 13` is closed by
-- `7`. A row is only used when its value is prime, and the soundness reads only the prime bits
-- of the mask, so the bit `9` set by such a row carries no claim.
example : RestrainedSeven.chkRoot (2 ^ 7) 9 .skip (.kill 7) = true := by decide +kernel
-- Root `13 ≡ 1 (mod 12)`: the branch `13 = q` closes `14` by `7`, the branch of exponent `2`
-- closes `183 = 3 * 61` by `61`.
example : RestrainedSeven.chkRoot (2 ^ 7 ||| 2 ^ 61) 13 (.kill 7) (.kill 61) = true := by
  decide +kernel
-- The same root without the branch `13 = q` (`skip` is never accepted).
example : RestrainedSeven.chkRoot (2 ^ 7 ||| 2 ^ 61) 13 .skip (.kill 61) = false := by
  decide +kernel
-- Forced prime that may be the special prime: `σ(29 ^ 2) = 871 = 13 * 67`, and the node `13`
-- needs both branches while `q` is not fixed.
example : RestrainedSeven.chkRoot (2 ^ 7 ||| 2 ^ 61) 29 .skip
    (.node 13 [] (.kill 7) (.kill 61)) = true := by decide +kernel
example : RestrainedSeven.chkRoot (2 ^ 7 ||| 2 ^ 61) 29 .skip
    (.node 13 [] .skip (.kill 61)) = false := by decide +kernel
-- Once `q = 13` is fixed, a node at `13` is rejected (`t != qv`); with `qv = 0` it is accepted.
example : RestrainedSeven.chk (2 ^ 7 ||| 2 ^ 61) 13 91 (.node 13 [] (.kill 7) (.kill 61)) =
    false := by decide +kernel
example : RestrainedSeven.chk (2 ^ 7 ||| 2 ^ 61) 0 91 (.node 13 [] (.kill 7) (.kill 61)) =
    true := by decide +kernel
-- `rowsOK`, order of exclusions: the row of `31` kills by `3` and sets bit `31`; the row of `5`
-- then kills `31`.
example : RestrainedSeven.rowsOK 8 [(31, .skip, .kill 3), (5, .skip, .kill 31)]
    (8 ||| 2 ^ 31 ||| 2 ^ 5) = true := by decide +kernel
-- `rowsOK`: in the reverse order the row of `5` uses bit `31` before it is set.
example : RestrainedSeven.rowsOK 8 [(5, .skip, .kill 31), (31, .skip, .kill 3)]
    (8 ||| 2 ^ 31 ||| 2 ^ 5) = false := by decide +kernel
-- `rowsOK`: the final mask must be the mask after the rows (`M == M'`).
example : RestrainedSeven.rowsOK 8 [(31, .skip, .kill 3)] 8 = false := by decide +kernel
-- `cover`: `5` and `7` by bits, `6`, `8`, `9` by the divisors `2`, `3`.
example : RestrainedSeven.cover (2 ^ 5 ||| 2 ^ 7) [2, 3] 5 5 = true := by decide +kernel
-- `cover`, gap between segments: `[5, 7)` and `[8, 10)` pass, but they are not adjacent, and
-- the range `[5, 10)` fails at the prime `7`, whose bit is not set.
example : RestrainedSeven.cover (2 ^ 5) [2, 3] 5 2 = true ∧
    RestrainedSeven.cover (2 ^ 5) [2, 3] 8 2 = true := by decide +kernel
example : RestrainedSeven.cover (2 ^ 5) [2, 3] 5 5 = false := by decide +kernel
-- `cover`: a divisor must be proper (`d < m`) and at least `2`.
example : RestrainedSeven.cover 0 [5] 5 1 = false ∧ RestrainedSeven.cover 0 [1] 7 1 = false := by
  decide +kernel

/-! ## Certified rows of the largest prime factor search (`OddPerfect.LPF2.rowOK`) -/

-- Bound `B = 11`: `P = [3, 5, 7, 11]`, `M = 2 * 3 * 5 * 7 * 11 = 2310`, `D = 2 * 4 * 6 * 10`.
-- `killP`, accepted: `σ(3 ^ 2) = 13`; neither `3` nor `2 * 3 + 1 = 7` divides it.
example : LPF2.killP 11 3 3 1 = true := by decide +kernel
-- `killP`, bad residue: `σ(3 ^ 4) = 121` is divisible by `2 * 5 + 1 = 11 ≤ B` (`candOK`).
example : LPF2.killP 11 3 5 1 = false := by decide +kernel
-- `killP`, target semantics: for `B = 9` the candidate `11` is above the bound and is not
-- tested, which is right: `11 > 9` is a prime factor above the bound.
example : LPF2.killP 9 3 5 1 = true := by decide +kernel
-- `killP`: `r = 3` divides the quotient `σ(7 ^ 2) = 57` (`gs / S % r`); dividing by `S = 3`
-- first leaves `19`, which passes.
example : LPF2.killP 11 7 3 1 = false ∧ LPF2.killP 11 7 3 3 = true := by decide +kernel
-- `killP`: the divisor `S = 13` leaves the quotient `1` (`Nat.blt 1`).
example : LPF2.killP 11 3 3 13 = false := by decide +kernel
-- `primeOK`, prime coverage: with `X = [5]` every prime `r ≤ 5` is listed or killed; without
-- it the prime `5` is neither listed nor killed (`killP 11 3 5 1` fails).
example : LPF2.primeOK 11 3 5 [5] [3, 5, 7, 11] [] = true ∧
    LPF2.primeOK 11 3 5 [] [3, 5, 7, 11] [] = false := by decide +kernel
-- `listOK`: the exponents `e ≤ 4` with `e + 1 ∣ 10 ^ 20` are `4, 3, 1`; omitting `3` fails.
example : LPF2.listOK (10 ^ 20) 4 [4, 3, 1] = true ∧ LPF2.listOK (10 ^ 20) 4 [4, 1] = false := by
  decide +kernel
-- `rowOK`, accepted: the row `[4]` of `3` (`σ(3 ^ 4) = 11 ^ 2`, so `4` is admissible).
example : LPF2.rowOK 11 2310 (10 ^ 20) [3, 5, 7, 11] [4, 3, 1] (3, [4], [5], [], []) = true := by
  decide +kernel
-- `rowOK`, omitted row entry: `4` passes the parity test, is not in the row, `5 ∣ xpow [5]`,
-- and no further kill applies (`L.all`).
example : LPF2.rowOK 11 2310 (10 ^ 20) [3, 5, 7, 11] [4, 3, 1] (3, [], [5], [], []) = false := by
  decide +kernel
-- `rowOK`: `XU = 10 ^ 19` is not a multiple of `xpow [5] = 10 ^ 20`.
example : LPF2.rowOK 11 2310 (10 ^ 19) [3, 5, 7, 11] [4, 3, 1] (3, [4], [5], [], []) = false := by
  decide +kernel
-- `rowOK`: the further kill `(5, 1)` fails `killOK`, since `gcd(121, 2310) = 11`.
example : LPF2.rowOK 11 2310 (10 ^ 20) [3, 5, 7, 11] [4, 3, 1]
    (3, [], [5], [], [(5, 1)]) = false := by decide +kernel
-- Wrong modulus product: with `M = 210`, which omits `11`, the same kill passes `killOK`; the
-- premise `2 * P.prod = M` of `exists_primeFactor_gt_of_cert` rejects `210`.
example : LPF2.killOK 210 3 5 1 = true := by decide +kernel
example : 2 * [3, 5, 7, 11].prod ≠ 210 := by decide +kernel
-- Prime coverage of `primesUpTo_eq_filter`: `primeBy` with the trial list `[2, 5]`, which omits
-- `3`, accepts `9`; the premise needs every prime up to `K` in the list, and `[2, 3]` rejects it.
example : LPF2.primeBy [2, 5] 9 = true ∧ LPF2.primeBy [2, 3] 9 = false := by decide +kernel
example : LPF.primesUpTo 11 = [3, 5, 7, 11] := by decide +kernel
-- `LPF.search` for `B = 11`: fuel `3` closes every branch; fuel `2` is exhausted (`0 => false`).
example : LPF.search 11 [3, 5, 7, 11] 2310 480 [] 3 [] [] [] = true := by decide +kernel
example : LPF.search 11 [3, 5, 7, 11] 2310 480 [] 2 [] [] [] = false := by decide +kernel

/-! ## The fast search step for two large primes (`OddPerfect.SLP.expandF`, `runF`) -/

-- Equality of search states is decided through a long product type; the default instance search
-- size is too small for it.
set_option synthInstance.maxSize 2048

-- Tiny states for `B = 5`, `M = 30`. A closed state: the exact entries `3 ^ 2 5 ^ 2 7 ^ 2`
-- give the lower abundancy `22971 / 11025 ≥ 2`.
example : SLP.expandF 5 30 10 ([(3, 3, 2), (5, 3, 2), (7, 3, 2)], 0, 0, 0, 0, 0, false) =
    some [] := by decide +kernel
example : SLP.expandF 5 30 10 ([(3, 3, 2), (5, 3, 2), (7, 3, 2)], 0, 0, 0, 0, 0, false) =
    SLP.expand 5 30 10 ([(3, 3, 2), (5, 3, 2), (7, 3, 2)], 0, 0, 0, 0, 0, false) := by
  decide +kernel
-- A failing state with entry code `4` (treated as dividing, but never picked): no undecided
-- entry, no pinned prime, no entry of code `2`, so the step is stuck (`none`).
example : SLP.expandF 5 30 10 ([(3, 4, 0), (5, 4, 0), (7, 4, 0)], 0, 0, 0, 0, 0, false) =
    none := by decide +kernel
example : SLP.expandF 5 30 10 ([(3, 4, 0), (5, 4, 0), (7, 4, 0)], 0, 0, 0, 0, 0, false) =
    SLP.expand 5 30 10 ([(3, 4, 0), (5, 4, 0), (7, 4, 0)], 0, 0, 0, 0, 0, false) := by
  decide +kernel
-- The same entries with code `2` are picked by `pickBest`; the two steps still agree.
example : SLP.expandF 5 30 10 ([(3, 2, 0), (5, 2, 0), (7, 2, 0)], 0, 0, 0, 0, 0, false) =
    SLP.expand 5 30 10 ([(3, 2, 0), (5, 2, 0), (7, 2, 0)], 0, 0, 0, 0, 0, false) := by
  decide +kernel
-- Child order at an undecided entry (window `W = 0`): first `3` divides with the least exponent
-- `2`, then `3` is excluded; the bounds become `lo = 1`, `hi = 3`.
example : SLP.expandF 5 30 0 ([(3, 0, 0)], 0, 0, 0, 0, 0, false) =
    some [([(3, 2, 2)], 0, 1, 3, 0, 0, false), ([(3, 1, 0)], 0, 1, 3, 0, 0, false)] := by
  decide +kernel
example : SLP.expandF 5 30 0 ([(3, 0, 0)], 0, 0, 0, 0, 0, false) =
    SLP.expand 5 30 0 ([(3, 0, 0)], 0, 0, 0, 0, 0, false) := by decide +kernel
-- `runF`: zero fuel returns the stack unchanged; a stuck state gives `none`; three steps agree
-- with `run`.
example : SLP.runF 5 30 0 0 [([(3, 0, 0)], 0, 0, 0, 0, 0, false)] =
    some [([(3, 0, 0)], 0, 0, 0, 0, 0, false)] := by decide +kernel
example : SLP.runF 5 30 10 2 [([(3, 4, 0), (5, 4, 0), (7, 4, 0)], 0, 0, 0, 0, 0, false)] =
    none := by decide +kernel
example : SLP.runF 5 30 0 3 [([(3, 0, 0)], 0, 0, 0, 0, 0, false)] =
    SLP.run 5 30 0 3 [([(3, 0, 0)], 0, 0, 0, 0, 0, false)] := by decide +kernel

/-! ## The mixed index tree checker (`OddPerfect.MixedIndex.chk`) -/

-- Accepted tiny tree: `3 ^ 2 5 11 ^ 2 13 ^ 2` is abundant.
example : MixedIndex.chk [] [11, 13] [] 0 0 (.abund [(11, 2), (13, 2)]) = true := by
  decide +kernel
-- `11` is not a known prime factor (`entOK`: `K.contains`).
example : MixedIndex.chk [] [13] [] 0 0 (.abund [(11, 2), (13, 2)]) = false := by
  decide +kernel
-- Capacity of an entry: exponent `4` needs a recorded index divisor `k ≥ 5` (`entOK`).
example : MixedIndex.chk [] [11, 13] [] 0 0 (.abund [(11, 4), (13, 2)]) = false := by
  decide +kernel
-- Accepted node at `11`: index `3` is shut by `7 ∣ 133`; index `5` records `(11, 5)`, which
-- allows the exponent `4`; index `7` forces the certified prime `43 ∣ 1948717`.
example : MixedIndex.chk [43] [11, 13] [] 0 0 (.node 11 (.shut 11 3)
    (.force 11 5 [] (.abund [(11, 4), (13, 2)]))
    (.force 11 7 [43] (.abund [(11, 2), (13, 2)]))) = true := by decide +kernel
-- The same tree with `43` missing from the certified primes (`P.contains r`).
example : MixedIndex.chk [] [11, 13] [] 0 0 (.node 11 (.shut 11 3)
    (.force 11 5 [] (.abund [(11, 4), (13, 2)]))
    (.force 11 7 [43] (.abund [(11, 2), (13, 2)]))) = false := by decide +kernel
-- Wrong prime: `47` is certified but does not divide `1948717` (`geomS p (k - 1) % r == 0`).
example : MixedIndex.chk [47] [11, 13] [] 0 0 (.node 11 (.shut 11 3)
    (.force 11 5 [] (.abund [(11, 4), (13, 2)]))
    (.force 11 7 [47] (.abund [(11, 2), (13, 2)]))) = false := by decide +kernel
-- Branches out of order: the branch for index `3` is a rule for index `5` (`isAt p 3 c3`).
example : MixedIndex.chk [43] [11, 13] [] 0 0 (.node 11
    (.force 11 5 [] (.abund [(11, 4), (13, 2)])) (.shut 11 3)
    (.force 11 7 [43] (.abund [(11, 2), (13, 2)]))) = false := by decide +kernel
-- Capacity rule for `3`: `3 ∣ 183 = σ(13 ^ 2)` shuts only with another known sender of `3`:
-- rejected with no sender, accepted with the sender `11`, rejected with the sender `13` itself.
example : MixedIndex.chk [] [13] [] 0 0 (.shut 13 3) = false := by decide +kernel
example : MixedIndex.chk [] [13] [] 11 0 (.shut 13 3) = true := by decide +kernel
example : MixedIndex.chk [] [13] [] 13 0 (.shut 13 3) = false := by decide +kernel
-- `force` at a second sender of `3`: accepted while no sender is known, rejected once the
-- sender `11` is known (`geomS p (k - 1) % 3 != 0 || a3 == 0`).
example : MixedIndex.chk [61] [11, 13] [] 0 0 (.force 13 3 [61] (.abund [(11, 2), (13, 2)])) =
    true := by decide +kernel
example : MixedIndex.chk [61] [11, 13] [] 11 0 (.force 13 3 [61] (.abund [(11, 2), (13, 2)])) =
    false := by decide +kernel
-- Raw behavior: `chk` trusts `P`; with the composite `183` listed it is forced. `chk_sound`
-- assumes that every element of `P` is prime.
example : MixedIndex.chk [183] [11, 13] [] 0 0
    (.force 13 3 [183] (.abund [(11, 2), (13, 2)])) = true := by decide +kernel
-- Raw behavior: a root rule is not tied to `K`; `chk_sound` assumes that every root rule
-- `isAt p k` has `p ∈ K` and `k ∣ v_p(N) + 1`, and the final tree has a `node` root.
example : MixedIndex.chk [] [] [] 0 0 (.shut 11 3) = true := by decide +kernel
-- Certified primes of the data module (`MixedIndex.primeB`): `101` has a Pratt entry; `91`
-- fails trial division; `183` has no entry. A bad Pratt entry: `5` has order `25` modulo `101`.
example : MixedIndex.primeB 101 = true := by decide +kernel
example : [91, 183].any MixedIndex.primeB = false := by decide +kernel
example : Pratt.check [(101, 5, [2, 2, 5, 5])] = false := by decide +kernel

/-! ## The mixed index tree checker with cuts (`OddPerfect.MixedIndexThree.chk3`) -/

-- Accepted tree with a cut. Fixed part `3 ^ 2 5`; index `3` of `11` is shut by `7 ∣ 133`;
-- index `5` records `(11, 5)` and makes `11` the sender of `5`, as `5 ∣ 16105`, then cuts; the
-- cut state `([11, 13], [(11, 5)], [], 11)` is in `Acc`; index `7` forces `43 ∣ 1948717`.
example : MixedIndexThree.chk3 [43] [(3, 2), (5, 1)] 0 false [([11, 13], [(11, 5)], [], 11)]
    [11, 13] [] [] 0 (.node 11 (.shut 11 3) (.force 11 5 [] .cut)
      (.force 11 7 [43] (.abund [(11, 2), (13, 2)]))) = true := by decide +kernel
-- The same tree with `Acc` empty: the cut has no excluded state to match (`Acc.contains`).
example : MixedIndexThree.chk3 [43] [(3, 2), (5, 1)] 0 false []
    [11, 13] [] [] 0 (.node 11 (.shut 11 3) (.force 11 5 [] .cut)
      (.force 11 7 [43] (.abund [(11, 2), (13, 2)]))) = false := by decide +kernel
-- Stated cut state does not match the state reached: the sender of `5` is given as `0`.
example : MixedIndexThree.chk3 [43] [(3, 2), (5, 1)] 0 false [([11, 13], [(11, 5)], [], 0)]
    [11, 13] [] [] 0 (.node 11 (.shut 11 3) (.force 11 5 [] .cut)
      (.force 11 7 [43] (.abund [(11, 2), (13, 2)]))) = false := by decide +kernel
-- Cut state that drops the known prime `13`.
example : MixedIndexThree.chk3 [43] [(3, 2), (5, 1)] 0 false [([11], [(11, 5)], [], 11)]
    [11, 13] [] [] 0 (.node 11 (.shut 11 3) (.force 11 5 [] .cut)
      (.force 11 7 [43] (.abund [(11, 2), (13, 2)]))) = false := by decide +kernel
-- A chunk is checked from its own state: `11 ^ 4` is allowed from the state reached after
-- the index `5` of `11`, and rejected from a start state that does not record that index
-- (`entOK`).
example : MixedIndexThree.chk3 [] [(3, 2), (5, 1)] 0 false []
    [11, 13] [(11, 5)] [] 11 (.abund [(11, 4), (13, 2)]) = true := by decide +kernel
example : MixedIndexThree.chk3 [] [(3, 2), (5, 1)] 0 false []
    [11, 13] [] [] 11 (.abund [(11, 4), (13, 2)]) = false := by decide +kernel
-- Abundancy bound on the wrong side: `σ(3 ^ 2 5 11 ^ 2) = 10374 < 2 3 ^ 2 5 11 ^ 2 = 10890`.
example : MixedIndexThree.chk3 [] [(3, 2), (5, 1)] 0 false []
    [11, 13] [] [] 0 (.abund [(11, 2)]) = false := by decide +kernel
-- Branch list that omits the index `7`: the third branch repeats the rule for index `5`
-- (`isAt p 7 t7`).
example : MixedIndexThree.chk3 [43] [(3, 2), (5, 1)] 0 false [([11, 13], [(11, 5)], [], 11)]
    [11, 13] [] [] 0 (.node 11 (.shut 11 3) (.force 11 5 [] .cut)
      (.force 11 5 [] .cut)) = false := by decide +kernel
-- Forced prime missing from the certified primes (`P.contains r`).
example : MixedIndexThree.chk3 [] [(3, 2), (5, 1)] 0 false [([11, 13], [(11, 5)], [], 11)]
    [11, 13] [] [] 0 (.node 11 (.shut 11 3) (.force 11 5 [] .cut)
      (.force 11 7 [43] (.abund [(11, 2), (13, 2)]))) = false := by decide +kernel
-- Cap at `3`: `3 ∣ 183 = σ(13 ^ 2)`. With the sender `11` known, `13` and the special component
-- give `3` senders, so the cap `2` shuts; the cap `3` does not, nor the cap `0` (off).
example : MixedIndexThree.chk3 [] [] 2 false [] [13] [] [11] 0 (.shut 13 3) = true := by
  decide +kernel
example : MixedIndexThree.chk3 [] [] 3 false [] [13] [] [11] 0 (.shut 13 3) = false := by
  decide +kernel
example : MixedIndexThree.chk3 [] [] 0 false [] [13] [] [11] 0 (.shut 13 3) = false := by
  decide +kernel
-- Cap at `3` with `13` itself listed as the known sender: it is not counted twice (`nd`).
example : MixedIndexThree.chk3 [] [] 2 false [] [13] [] [13] 0 (.shut 13 3) = false := by
  decide +kernel
-- Raw behavior: `chk3` trusts `P`; with the composite `183` listed it is forced.
-- `chk3_sound` assumes that every element of `P` is prime.
example : MixedIndexThree.chk3 [183] [(3, 2), (5, 1)] 0 false [] [11, 13] [] [] 0
    (.force 13 3 [183] (.abund [(11, 2), (13, 2)])) = true := by decide +kernel
-- Certified primes of the data modules (`MixedIndexThree.primeB`): `1017061` has a Pratt entry;
-- `1891 = 31 61` fails trial division; `1000001 = 101 9901` is above `10 ^ 6` and has no entry.
example : MixedIndexThree.primeB 1017061 = true := by decide +kernel
example : [1891, 1000001].any MixedIndexThree.primeB = false := by decide +kernel
-- Pratt entries: the entry of `1017061` is accepted; the composite `1017147 = 3 339049`, with
-- `1017146 = 2 13 19 29 71` factored correctly, fails `18 ^ 1017146 ≡ 1`.
example : Pratt.checkAux [] [(1017061, 18, [2, 2, 3, 5, 11, 23, 67])] = true := by
  decide +kernel
example : Pratt.checkAux [] [(1017147, 18, [2, 13, 19, 29, 71])] = false := by decide +kernel

end CheckerControls

/-! ## The two exception checker engine (`OddPerfect.TwoExcEngine.go`, `check`, `checkV`) -/

namespace CheckerControls.Engine

open OddPerfect.TwoExcEngine

/-- Exponent 2 at 3, two exceptions, landed facts off. -/
def pA : Params := { E := 2, MHIT := 0, KCAP := 64, landed := false }
/-- As `pA` with the landed facts on. -/
def pL : Params := { pA with landed := true }
/-- No exception allowed. -/
def p0 : Params := { pA with E := 0 }
/-- Exponent 4 at 3, every other exception of exponent 4 (the family S2a). -/
def p4e : Params := { E := 3, MHIT := 0, KCAP := 64, landed := false, V3 := 4, e4 := true }
/-- The parameters of the published certificate of the family S1 (exponent 6 at 3). -/
def pS1 : Params :=
  { E := 2, MHIT := 1000000000000000000000000000000, KCAP := 64, landed := false, V3 := 6,
    e4 := true }
/-- A recognizer that accepts every state. It does not satisfy the hypothesis `hdone` of
`check_sound` and `checkV_sound`: the controls that use it isolate a Boolean guard and are not
sound certificates. -/
def doneAll : List Key → ℕ → Bool := fun _ _ => true
/-- A record without items that hands its state to `done`. -/
def stub : Cert := .apply [] (.closed .ext)
/-- A key list with the special prime `5` (not exact) and the squares `3, 7, 11, 17`. -/
def ksS : List Key :=
  [⟨3, .sq, []⟩, ⟨5, .fr true 2 false 1 false, []⟩, ⟨7, .sq, []⟩, ⟨11, .sq, []⟩,
    ⟨17, .sq, []⟩]
/-- A square key. -/
def sqKey (p : ℕ) : Key := ⟨p, .sq, []⟩
/-- The odd primes from `3` through `997` (167 numbers). -/
def oddPrimesTo997 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
    193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
    293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
    409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
    521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
    641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
    757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
    881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]
/-- The state of the deficient leaf of record 342 of
`scripts/ExcessFour/cert_ex_S1_100000_nojump_nolanded.jsonl`, as the Python mirror of the
checker computes it (the record stores no state). -/
def ksS1 : List Key :=
  [⟨3, .fr false 7 false 6 true, [(1093, 1), (5, 1)]⟩,
    ⟨5, .fr true 2 false 1 false, [(398581, 1)]⟩,
    ⟨1093, .sq, [(3, 1)]⟩, ⟨398581, .fr false 5 true 4 true, [(1093, 1)]⟩]
/-- The leaf data of that record, as `scripts/TwoExceptionTwo/engine.py` (`defdata_trivial`)
translates it. -/
def ddS1 : DefData :=
  { k := 24, B := 1000000, rs := [], rx := 1000001, mL := (1, 1), mM := (1, 10000000000000),
    comps := [] }

-- `paramsOK`: the exponent of 3 is 2 or an even number at least 4.
example : [2, 4, 6, 36].all (fun v => paramsOK { pA with V3 := v }) = true := by decide +kernel
example : [0, 1, 3, 5, 7, 35].any (fun v => paramsOK { pA with V3 := v }) = false := by
  decide +kernel
-- `Params.lan`: the landed facts are used only when asked for and with exponent 2 at 3.
example : pL.lan = true := by decide +kernel
example : [pA, { pL with V3 := 4 }, { pL with V3 := 6 }].any Params.lan = false := by
  decide +kernel
-- The root role of 3: a square for `V3 = 2`, an exact exception of exponent `V3` otherwise.
example : root3 pA = .sq ∧ rootKeysV pA = rootKeys := by decide +kernel
example : root3 pS1 = .fr false 7 false 6 true ∧
    rootKeysV p4e = [⟨3, .fr false 5 false 4 true, []⟩] := by decide +kernel
-- `budget3`: 2 for a square, `kmin` for an exact exception; none for a free prime that is not
-- exact or is the special prime.
example : budget3 .sq = some 2 ∧ budget3 (root3 pS1) = some 6 := by decide +kernel
example : [Role.fr false 7 false 6 false, .fr true 2 false 1 true, .fr true 6 false 5 false].all
    (fun r => (budget3 r).isNone) = true := by decide +kernel
-- 3 consumes exception budget exactly when `V3 ≠ 2`: with `E = 1` and `V3 = 6` no exception role
-- is left for `7`; with `V3 = 2` both classes of `7 ≡ 1 (mod 3)` are offered.
example : nexc (rootKeysV pS1) = 1 ∧ nexc (rootKeysV pA) = 0 := by decide +kernel
example : rolesOf { pA with E := 1, V3 := 6 } (rootKeysV { pA with E := 1, V3 := 6 }) 7 =
    [.sq] := by decide +kernel
example : rolesOf { pA with E := 1 } (rootKeysV { pA with E := 1 }) 7 =
    [.sq, .fr false 1 true 4 false, .fr false 3 false 8 false] := by decide +kernel
-- Ordinary and special roles: `13 ≡ 1 (mod 4)` and `≡ 1 (mod 3)` gets both special classes and
-- both exception classes; `5 ≡ 2 (mod 3)` one of each.
example : rolesOf pA rootKeys 13 = [.sq, .fr true 2 true 1 false, .fr true 6 false 5 false,
    .fr false 1 true 4 false, .fr false 3 false 8 false] := by decide +kernel
example : rolesOf pA rootKeys 5 = [.sq, .fr true 2 false 1 false, .fr false 1 false 4 false] := by
  decide +kernel
-- With the landed facts, `5` and `17 ≡ 8 (mod 9)` cannot be special, and the special class of
-- `29 ≡ 2 (mod 3)` gets `no3`.
example : rolesOf pL rootKeys 5 = [.sq, .fr false 1 false 4 false] ∧
    rolesOf pL rootKeys 17 = [.sq, .fr false 1 false 4 false] := by decide +kernel
example : rolesOf pL rootKeys 29 = [.sq, .fr true 2 true 1 false, .fr false 1 false 4 false] := by
  decide +kernel
-- The landed shortcut is off for `V3 ≠ 2` even when `landed`: `5` may be special again.
example : rolesOf { pL with V3 := 4 } (rootKeysV { pL with V3 := 4 }) 5 =
    [.sq, .fr true 2 false 1 false, .fr false 1 false 4 false] := by decide +kernel
-- Once the special prime is a key, no special role is offered.
example : rolesOf pA [⟨3, .sq, []⟩, ⟨5, .fr true 2 false 1 false, []⟩] 13 =
    [.sq, .fr false 1 true 4 false, .fr false 3 false 8 false] := by decide +kernel
-- `e4`: an exception other than 3 has the single role of exponent exactly 4; 3 keeps the general
-- class.
example : rolesOf p4e (rootKeysV p4e) 13 = [.sq, .fr true 2 true 1 false, .fr true 6 false 5 false,
    .fr false 5 true 4 true] := by decide +kernel
example : rolesOf p4e [] 7 = [.sq, .fr false 5 true 4 true] ∧
    rolesOf p4e [] 3 = [.sq, .fr false 1 false 4 false] := by decide +kernel
-- The guards of `check` and `checkV` (with `doneAll`, see its docstring): `check` only for
-- `V3 = 2` without `e4`; `checkV` for every admissible `V3`.
example : check pA primeB doneAll stub = true := by decide +kernel
example : [{ pA with V3 := 4 }, { pA with e4 := true }, p4e, pS1].any
    (fun P => check P primeB doneAll stub) = false := by decide +kernel
example : [pA, { pA with e4 := true }, p4e, pS1].all
    (fun P => checkV P primeB doneAll stub) = true := by decide +kernel
example : [{ pA with V3 := 0 }, { pA with V3 := 3 }, { p4e with V3 := 5 }].any
    (fun P => checkV P primeB doneAll stub) = false := by decide +kernel
-- Old `check` versus `checkV` on the same term: both start from `rootKeys` at `x = 5` when
-- `V3 = 2`; for `V3 = 6`, `checkV` starts from `rootKeysV pS1` and not from `rootKeys`. Like
-- `doneAll`, these recognizers do not satisfy `hdone`: they isolate the root state only.
example : check pA primeB (fun ks x => ks == rootKeys && x == 5) stub = true ∧
    checkV pA primeB (fun ks x => ks == rootKeys && x == 5) stub = true := by decide +kernel
example : checkV pS1 primeB (fun ks x => ks == rootKeys && x == 5) stub = false ∧
    checkV pS1 primeB (fun ks x => ks == rootKeysV pS1 && x == 5) stub = true := by
  decide +kernel
-- Malformed first constructors: the root must be a record.
example : [Cert.leaf, .ext, .closed .ext, .apply [] .ext, .force .nil, .abundant].any
    (checkV pA primeB doneAll) = false := by decide +kernel
example : [Cert.leaf, .ext, .closed .ext, .apply [] .ext, .force .nil, .abundant].any
    (check pA primeB doneAll) = false := by decide +kernel
-- Contributions of the root record (component 3, `σ(3 ^ 2) = 13`): `13 ^ 1` is accepted and
-- left pending, and it is no contradiction (the outcome `.nil` fails).
example : go pA primeB doneAll (.apply rootKeys 5 [] 3) (.apply [(13, 1)] (.closed .ext)) = true :=
  by decide +kernel
example : go pA primeB doneAll (.apply rootKeys 5 [] 3) (.apply [(13, 1)] .nil) = false := by
  decide +kernel
-- An excessive contribution `13 ^ 2 ∤ 13`, a duplicated one (merged to `13 ^ 2`), a zero weight.
example : go pA primeB doneAll (.apply rootKeys 5 [] 3) (.apply [(13, 2)] (.closed .ext)) = false :=
  by decide +kernel
example : go pA primeB doneAll (.apply rootKeys 5 [] 3)
    (.apply [(13, 1), (13, 1)] (.closed .ext)) = false := by decide +kernel
example : go pA primeB doneAll (.apply rootKeys 5 [] 3) (.apply [(13, 0)] (.closed .ext)) = false :=
  by decide +kernel
-- A prime below `x` that is not a key is a contradiction, if the oracle certifies it.
example : go pA primeB doneAll (.apply rootKeys 17 [] 3) (.apply [(13, 1)] .nil) = true := by
  decide +kernel
example : go pA (fun _ => false) doneAll (.apply rootKeys 17 [] 3)
    (.apply [(13, 1)] (.closed .ext)) = false := by decide +kernel
-- A square key over its budget 2 is a contradiction. The earlier contribution `(5, 2)` is made
-- up: this isolates the budget guard.
example : go pA primeB doneAll (.apply [⟨3, .sq, []⟩, ⟨13, .sq, [(5, 2)]⟩] 5 [] 3)
    (.apply [(13, 1)] .nil) = true := by decide +kernel
example : go pA primeB doneAll (.apply [⟨3, .sq, []⟩, ⟨13, .sq, [(5, 1)]⟩] 5 [] 3)
    (.apply [(13, 1)] .nil) = false := by decide +kernel
-- Role lists: with `E = 0` the forced prime `13` has three roles (square and two special
-- classes); exactly three children are accepted, two or four are not.
example : go p0 primeB doneAll (.apply rootKeys 5 [] 3)
    (.apply [(13, 1)] (.force (.cons stub (.cons stub (.cons stub .nil))))) = true := by
  decide +kernel
example : go p0 primeB doneAll (.apply rootKeys 5 [] 3)
    (.apply [(13, 1)] (.force (.cons stub (.cons stub .nil)))) = false := by decide +kernel
example : go p0 primeB doneAll (.apply rootKeys 5 [] 3)
    (.apply [(13, 1)] (.force (.cons stub (.cons stub (.cons stub (.cons stub .nil)))))) = false :=
  by decide +kernel
-- Nothing pending: no prime to force.
example : go p0 primeB doneAll (.apply rootKeys 5 [] 3) (.apply [] (.force (.cons stub .nil))) =
    false := by decide +kernel
-- Senders. `5` has order 16 modulo 17 and is special (`D = 2`), so `4 ∣ lcm 2 16` and it
-- cannot send to 17.
example : go p0 primeB doneAll (.out ksS 19 []) (.receipt 17 (.cons (.inf 5 16) .nil)) = true := by
  decide +kernel
-- `5` has order 5 modulo 11; `lcm 2 5 = 10` is admissible, so it is not infeasible, and the
-- feasible sender branch is accepted (with `doneAll`), but not with a wrong order.
example : go p0 primeB doneAll (.out ksS 19 []) (.receipt 11 (.cons (.inf 5 5) .nil)) = false := by
  decide +kernel
example : go p0 primeB doneAll (.out ksS 19 []) (.receipt 11 (.cons (.snd 5 5 stub) .nil)) = true :=
  by decide +kernel
example : go p0 primeB doneAll (.out ksS 19 []) (.receipt 11 (.cons (.snd 5 4 stub) .nil)) =
    false := by decide +kernel
-- A truncated sender list, a sender that is not the next free key.
example : go p0 primeB doneAll (.out ksS 19 []) (.receipt 11 .nil) = false := by decide +kernel
example : go p0 primeB doneAll (.out ksS 19 []) (.receipt 11 (.cons (.snd 3 5 stub) .nil)) =
    false := by decide +kernel
-- The receiver must be `≡ 2 (mod 3)` (`5` has order 6 modulo 7 and could send), and the
-- exceptions must be complete (`nexc ksS = 0 < 2`).
example : go p0 primeB doneAll (.out ksS 19 []) (.receipt 7 (.cons (.snd 5 6 stub) .nil)) =
    false := by decide +kernel
example : go pA primeB doneAll (.out ksS 19 []) (.receipt 17 (.cons (.inf 5 16) .nil)) = false := by
  decide +kernel
-- Splits of the free prime `5` (`D = 2`, `kmin = 1`): exact exponent 1, or the next admissible
-- exponent `5` (`6 ≡ 2 (mod 4)`). The recognizers read the new role only and do not satisfy
-- `hdone`.
example : go p0 primeB (fun ks _ => (findKey 5 ks).any fun k =>
    k.role == .fr true 2 false 1 true || k.role == .fr true 2 false 5 false) (.step ksS 19)
    (.split 5 stub stub) = true := by decide +kernel
example : go p0 primeB (fun ks _ => (findKey 5 ks).any fun k => k.role == .fr true 2 false 1 false)
    (.step ksS 19) (.split 5 stub stub) = false := by decide +kernel
-- Invalid splits: at a square key, at a prime that is not a key, at an exact key.
example : [11, 13].any (fun p => go p0 primeB doneAll (.step ksS 19) (.split p stub stub)) =
    false := by decide +kernel
example : go pS1 primeB doneAll (.step (rootKeysV pS1) 5) (.split 3 stub stub) = false := by
  decide +kernel
-- The scan: from `5` past the keys `5, 7, 11` to `13`.
example : scanNext ksS 5 = some 13 := by decide +kernel
-- The scan fuel: `scanNext` is the scan with exactly 1000 positions (pinned by definition).
example (ks : List Key) (x : ℕ) : scanNext ks x = scanAux ks 1000 x := rfl
-- With a key at every odd prime through 997, the scan from `3` (positions 3 to 1002) finds
-- nothing, and it finds `997` once its key is removed. Each costs about 4 s of kernel time.
example : scanNext (oddPrimesTo997.map sqKey) 3 = none := by decide +kernel
example : scanNext ((oddPrimesTo997.erase 997).map sqKey) 3 = some 997 := by decide +kernel
-- A real deficient leaf (record 342 of the S1 certificate, `x = 251`), directly and through the
-- step that scans from `242` to `251`.
example : deficientB pS1 ksS1 251 ddS1 = true := by decide +kernel
example : go pS1 primeB (fun _ _ => false) (.step ksS1 242) (.check ddS1) = true := by
  decide +kernel
-- The same leaf with one damaged witness. A zero denominator (this also makes `Sd = 0`, so the
-- tests `Sn < Sd` and `Sn < 3 * Sd` of both paths fail as well; the guards cannot be
-- separated).
example : [{ ddS1 with mL := (1, 0) }, { ddS1 with mM := (1, 0) }].any
    (deficientB pS1 ksS1 251) = false := by decide +kernel
-- Underestimated tail witnesses: `m_M = 10 ^ -14` and `m_L = 10 ^ -3` are too small.
example : [{ ddS1 with mM := (1, 100000000000000) }, { ddS1 with mL := (1, 1000) }].any
    (deficientB pS1 ksS1 251) = false := by decide +kernel
-- Wrong Rankin exponents: `k = 0` fails only `3 ≤ k`; `k = 6` fails only the bound on `m_M`.
example : [{ ddS1 with k := 0 }, { ddS1 with k := 6 }].any (deficientB pS1 ksS1 251) = false := by
  decide +kernel
-- `r_x = B` violates `B < r_x`.
example : deficientB pS1 ksS1 251 { ddS1 with rx := 1000000 } = false := by decide +kernel
-- The leaf needs the key 3 with a budget.
example : deficientB pS1 ksS1.tail 251 ddS1 = false := by decide +kernel
-- The Padé path of the final test. With `m_M = 2/9753` the same leaf has
-- `S = 252^2 * 2/(251^2 * 9753) ≈ 2.06702 * 10^-4` and `U0 ≈ 1.99959` (`u = 0`, `c + d = 16`, no
-- hits). The old path fails: `U0/(1 - S) ≥ 2`, as the literal test below shows. The Padé path
-- accepts: `U0 (S^2 + 4 S + 6)/(6 - 2 S) < 2`. Only the Padé path accepts for `S` from about
-- `2.06683 * 10^-4` (the old path fails from there on) to about `2.06705 * 10^-4` (exact
-- rational arithmetic).
example : (decide (252 ^ 2 * 2 < 251 * 251 * 9753) &&
    decide ((hiProd pS1 ksS1).1 * (251 * 251 + 251 + 1) ^ 16 * (251 * 251 * 9753) <
      2 * ((hiProd pS1 ksS1).2 * 251 ^ 32 * (251 * 251 * 9753 - 252 ^ 2 * 2)))) = false := by
  decide +kernel
example : deficientB pS1 ksS1 251 { ddS1 with mM := (2, 9753) } = true := by decide +kernel
example : go pS1 primeB (fun _ _ => false) (.step ksS1 242) (.check { ddS1 with mM := (2, 9753) }) =
    true := by decide +kernel
-- Both paths reject: `m_M = 1/2` (`S ≈ 0.504`, both product tests fail), `m_M = 3/2`
-- (`1 ≤ S ≈ 1.512 < 3`: only the Padé path is tried, and its product test fails), `m_M = 3`
-- (`S ≈ 3.024 ≥ 3`, both guards on `S` fail).
example : [{ ddS1 with mM := (1, 2) }, { ddS1 with mM := (3, 2) }, { ddS1 with mM := (3, 1) }].any
    (deficientB pS1 ksS1 251) = false := by decide +kernel

end CheckerControls.Engine

namespace CheckerControls.DefectTreeControls

open OddPerfect OddPerfect.DefectTree

/-! ## The defect tree checker (`OddPerfect.DefectTree.check`, `tabOK`, `leafB`) -/

-- The table: every fact `(r, k)` of a row needs `r` an odd prime, `k ≥ 1`, `r ^ k ∣ row`, and
-- distinct primes in one entry. `σ(3 ^ 2) = 13`, `σ(7 ^ 2) = 57 = 3 * 19`, `σ(3 ^ 6) = 1093`.
example : tabOK [] [(3, 2, [(13, 1)])] = true := by decide +kernel
example : tabOK [] [(3, 2, [(13, 2)])] = false := by decide +kernel
example : tabOK [] [(3, 2, [(7, 1)])] = false := by decide +kernel
example : tabOK [] [(7, 2, [(57, 1)])] = false := by decide +kernel
example : tabOK [] [(7, 2, [(3, 1), (3, 1)])] = false := by decide +kernel
example : tabOK [] [(7, 2, [(3, 0)])] = false := by decide +kernel
example : tabOK [] [(3, 1, [(2, 1)])] = false := by decide +kernel
-- A prime from 200 on needs an entry of the Pratt certificate.
example : tabOK [] [(3, 6, [(1093, 1)])] = false := by decide +kernel
example : tabOK [(1093, 5, [2, 2, 3, 7, 13])] [(3, 6, [(1093, 1)])] = true := by decide +kernel

/-- A tiny table for the tree controls: `σ(3 ^ 2) = 13`, `13 + 1 = 2 * 7`,
`σ(13 ^ 2) = 3 * 61`. -/
def tabT : Tab := [(3, 2, [(13, 1)]), (13, 1, [(7, 1)]), (13, 2, [(3, 1), (61, 1)])]

/-- Parameters of a tiny tree: no prime factor below 14, total excess 0. -/
def pT : Params := { K := 0, w := 0, u := 14, root := 3, cap := some 0 }

/-- The tiny tree: exponent 2 at the root 3 forces 13, which is below 14; a larger exponent
exceeds the cap. -/
def certT : Cert := .br 3 .nil (.ord (.leaf (.small 13)) (.high (.leaf .budget)))

example : check pT [] tabT certT = true := by decide +kernel
-- The forced prime 13 is not below `u = 13`.
example : check { pT with u := 13 } [] tabT certT = false := by decide +kernel
-- The branch at the root must be on the root prime.
example : check { pT with root := 5 } [] tabT certT = false := by decide +kernel
-- The budget leaf needs a cap, and the cap must be exceeded.
example : check { pT with cap := none } [] tabT certT = false := by decide +kernel
example : check { pT with cap := some 1 } [] tabT certT = false := by decide +kernel
-- A chain must end with the child for all larger exponents, and that child starts at 4.
example : check pT [] tabT (.br 3 .nil (.ord (.leaf (.small 13)) .nil)) = false := by
  decide +kernel
example : check pT [] tabT (.br 3 .nil (.high (.leaf .budget))) = false := by decide +kernel
-- A leaf is not allowed at the root, and a forced prime needs its row in the table.
example : check pT [] tabT (.leaf .budget) = false := by decide +kernel
example : check pT [] [] certT = false := by decide +kernel

/-- Parameters of a tree with a branch on 13, which is 1 modulo 4. -/
def pS : Params := { K := 0, w := 0, u := 8, root := 3, cap := some 0 }

/-- The child of the special case `q = 13` closes by `7 ∣ 13 + 1`, the child of exponent 2 by
`3 ∣ σ(13 ^ 2)`. -/
def certS (sp : Cert) (r : ℕ) : Cert :=
  .br 3 .nil (.ord (.br r sp (.ord (.leaf (.small 3)) (.high (.leaf .budget))))
    (.high (.leaf .budget)))

example : check pS [] tabT (certS (.leaf (.small 7)) 13) = true := by decide +kernel
-- The special case of a prime that is 1 modulo 4 cannot be left out.
example : check pS [] tabT (certS .nil 13) = false := by decide +kernel
-- A branch needs a forced prime that is not assigned: 61 is not forced yet, 3 is assigned.
example : check pS [] tabT (certS (.leaf (.small 7)) 61) = false := by decide +kernel
example : check pS [] tabT (certS (.leaf (.small 7)) 3) = false := by decide +kernel

-- Capacity: `53 + 1 = 2 * 27` gives weight 3 at the prime 3, above the exact exponent 2. It
-- fails for the exponent 4 and for an entry that is only a lower bound.
example : leafB pS [(53, 1, [(3, 3)])] ⟨[(3, 2, true)], 53⟩ (.cap 3) = true := by decide +kernel
example : leafB pS [(53, 1, [(3, 3)])] ⟨[(3, 4, true)], 53⟩ (.cap 3) = false := by decide +kernel
example : leafB pS [(53, 1, [(3, 3)])] ⟨[(3, 4, false)], 53⟩ (.cap 3) = false := by
  decide +kernel

-- Abundancy: `σ(3 ^ 2) σ(5 ^ 2) σ(7 ^ 2) = 22971 > 2 * 11025`. It fails for an exponent above
-- the known one, for a repeated prime and for a divisor that is not abundant.
example : leafB pS [] ⟨[(3, 2, true), (5, 2, true), (7, 2, true)], 0⟩
    (.abund [(3, 2), (5, 2), (7, 2)]) = true := by decide +kernel
example : leafB pS [] ⟨[(3, 2, true), (5, 2, true), (7, 2, true)], 0⟩
    (.abund [(3, 4), (5, 2), (7, 2)]) = false := by decide +kernel
example : leafB pS [] ⟨[(3, 2, true), (5, 2, true), (7, 2, true)], 0⟩
    (.abund [(3, 2), (3, 2), (5, 2), (7, 2)]) = false := by decide +kernel
example : leafB pS [] ⟨[(3, 2, true), (5, 2, true), (7, 2, true)], 0⟩
    (.abund [(3, 2), (5, 2)]) = false := by decide +kernel

/-- Parameters for the ledger controls: weight 1 on the number of prime factors. -/
def pL : Params := { K := 0, w := 1, u := 3, root := 3, cap := none }

-- Ledger: one known prime exceeds `K = 0`. It fails for a repeated prime, for a prime that is
-- not known and for `K = 1`. With `u = 5` the prime 3 does not divide, which adds 4.
example : leafB pL [] ⟨[(3, 2, true)], 0⟩ (.ledger [3]) = true := by decide +kernel
example : leafB pL [] ⟨[(3, 2, true)], 0⟩ (.ledger [3, 3]) = false := by decide +kernel
example : leafB pL [] ⟨[(3, 2, true)], 0⟩ (.ledger [5]) = false := by decide +kernel
example : leafB { pL with K := 1 } [] ⟨[(3, 2, true)], 0⟩ (.ledger [3]) = false := by
  decide +kernel
example : leafB { pL with K := 4, u := 5 } [] ⟨[(5, 2, true)], 0⟩ (.ledger [5]) = true := by
  decide +kernel
example : leafB { pL with K := 5, u := 5 } [] ⟨[(5, 2, true)], 0⟩ (.ledger [5]) = false := by
  decide +kernel

end CheckerControls.DefectTreeControls

namespace CheckerControls.PrivatePartsControls

open OddPerfect OddPerfect.PrivParts

/-! ## The private parts checker (`OddPerfect.PrivParts.walk`, `coverOK`, `capOK`) -/

-- Rows of length 3: `1 + 3 + 9 = 13`, `1 + 5 + 25 = 31`, `1 + 7 + 49 = 57 = 3 * 19` (the factor
-- 3 is removed since 7 is 1 modulo 3), `1 + 11 + 121 = 133 = 7 * 19`, `1 + 23 + 529 = 7 * 79`.
-- A well formed walk, without and with a shared part (the shared part 7 may repeat).
example : walk 3 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0)] = true := by decide +kernel
example : walk 3 1 1 [(3, 1, 0), (11, 7, 0), (23, 7, 0)] = true := by decide +kernel
-- Malformed: a repeated row; a unit private part; a shared part 0; a shared part that does
-- not divide the row; a shared part divisible by the length; two private parts with the
-- common factor 19; a shared part 19 that is also a private part.
example : walk 3 1 1 [(3, 1, 0), (3, 1, 0)] = false := by decide +kernel
example : walk 3 1 1 [(11, 133, 0)] = false := by decide +kernel
example : walk 3 1 1 [(3, 0, 0)] = false := by decide +kernel
example : walk 3 1 1 [(3, 2, 0)] = false := by decide +kernel
example : walk 3 1 1 [(7, 3, 0)] = false := by decide +kernel
example : walk 3 1 1 [(7, 1, 0), (11, 1, 0)] = false := by decide +kernel
example : walk 3 1 1 [(7, 1, 0), (11, 19, 0)] = false := by decide +kernel
-- Witnesses. `1 + 29 + 841 = 871 = 13 * 67` has two prime factors and the witness 2 passes;
-- the prime 13 admits no witness; a witness must be below the private part. The test is
-- sufficient only: 133 = 7 * 19 has two prime factors, and the witnesses 2 and 3 fail.
example : walk 3 1 1 [(29, 1, 2)] = true := by decide +kernel
example : walk 3 1 1 [(29, 1, 0)] = true := by decide +kernel
example : walk 3 1 1 [(3, 1, 2)] = false := by decide +kernel
example : walk 3 1 1 [(3, 1, 3)] = false := by decide +kernel
example : walk 3 1 1 [(29, 1, 871)] = false := by decide +kernel
example : walk 3 1 1 [(11, 1, 2)] = false := by decide +kernel
example : walk 3 1 1 [(11, 1, 3)] = false := by decide +kernel
-- A composite private part is not enough for weight 2: `1 + 3 + 9 + 27 + 81 = 121 = 11 ^ 2`
-- is a prime power, and no witness passes; without a witness the row counts once.
example : walk 5 1 1 [(3, 1, 0)] = true := by decide +kernel
example : walk 5 1 1 [(3, 1, 2)] = false := by decide +kernel
example : walk 5 1 1 [(3, 1, 3)] = false := by decide +kernel
example : walk 5 1 1 [(3, 1, 12)] = false := by decide +kernel
-- The final test fails when the start values are not coprime to the parts.
example : walk 3 13 1 [(5, 1, 0)] = true := by decide +kernel
example : walk 3 1 31 [(5, 1, 0)] = false := by decide +kernel
example : walk 3 13 1 [(3, 1, 0)] = false := by decide +kernel

-- The cover test: every odd prime from 3 to the bound is listed, in increasing order.
-- Malformed: an omitted prime; a repeated entry; a bound above the list.
example : coverOK 12 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] = true := by decide +kernel
example : coverOK 12 [(3, 1, 0), (5, 1, 0), (11, 7, 0)] = false := by decide +kernel
example : coverOK 12 [(3, 1, 0), (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] = false := by
  decide +kernel
example : coverOK 12 [(5, 1, 0), (3, 1, 0), (7, 1, 0), (11, 7, 0)] = false := by decide +kernel
example : coverOK 13 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] = false := by decide +kernel
example : coverOK 10 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] = true := by decide +kernel

-- The table bound: the largest product of `p / (p - 1)` over rows of total weight at most
-- the budget; a row with a shared part above 1 needs the shared slot (one more unit, paid
-- once; the last argument says that it is already paid).
example : dpBound [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] 1 false = (3 / 2 : ℚ) := by
  decide +kernel
example : dpBound [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] 1 true = (3 / 2 : ℚ) := by
  decide +kernel
example : dpBound [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] 2 false = (15 / 8 : ℚ) := by
  decide +kernel
example : dpBound [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] 2 true = (15 / 8 : ℚ) := by
  decide +kernel
example : dpBound [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] 0 false = (1 : ℚ) := by
  decide +kernel
example : dpBound [(11, 7, 0)] 1 false = (1 : ℚ) := by decide +kernel
example : dpBound [(11, 7, 0)] 2 false = (11 / 10 : ℚ) := by decide +kernel
example : dpBound [(11, 7, 0)] 1 true = (11 / 10 : ℚ) := by decide +kernel
example : dpBound [(3, 1, 2)] 1 false = (1 : ℚ) := by decide +kernel
example : dpBound [(3, 1, 2)] 2 false = (3 / 2 : ℚ) := by decide +kernel
example : dpBound [(11, 7, 0), (23, 7, 0)] 3 false = (23 / 20 : ℚ) := by decide +kernel

-- The cap test compares the bound on the special prime, the mandatory rows, the table bound
-- and the tail factor with 2. Bound 12, rows of 3, 5, 7, 11: budget 1 passes (11 / 6) and
-- budget 2 fails; a bound 5 / 4 on the special prime with the mandatory row 3 fails; the
-- test is vacuous when the mandatory rows exceed the budget (documented raw behavior: the
-- soundness theorem `false_of_private_parts` then gets its contradiction from
-- `wsum_add_shared_le`); a mandatory row with a shared part uses the shared slot.
example : capOK 12 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) = true := by
  decide +kernel
example : capOK 12 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) = false := by
  decide +kernel
example : capOK 12 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [3] (1) = true := by
  decide +kernel
example : capOK 12 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [3] (5 / 4) = false := by
  decide +kernel
example : capOK 12 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [3, 5] (5 / 4) = true := by
  decide +kernel
example : capOK 12 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [11] (1) = true := by
  decide +kernel
example : capOK 12 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [11] (1) = true := by
  decide +kernel
example : capOK 12 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [11] (1) = false := by
  decide +kernel
example : capOK 12 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (13 / 12) = true := by
  decide +kernel
example : capOK 12 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (12 / 11) = true := by
  decide +kernel
example : capOK 12 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (11 / 10) = false := by
  decide +kernel

end CheckerControls.PrivatePartsControls

namespace CheckerControls.FreeSupportControls

open OddPerfect OddPerfect.FreeSupport

/-! ## The free support checker (`OddPerfect.FreeSupport.stepOK`, `freeCheck`, `satCheck`) -/

-- Rows of length 3: 13 (source 3), 31 (5), 57 = 3 * 19 (7), 133 = 7 * 19 (11), 183 = 3 * 61
-- (13), 307 (17), 871 = 13 * 67 (29). A piece `(s, M, w)`: `M` divides the row of `s`.
-- One step: well formed; then a unit piece, a zero piece, a piece above the bound (the bound
-- stands for the bound on the special prime), a piece divisible by the length, a piece that
-- does not divide the row of its source (an invented source), and a piece that meets the
-- product of the earlier pieces.
example : stepOK 3 1000 1 3 13 0 = true := by decide +kernel
example : stepOK 3 1000 1 3 1 0 = false := by decide +kernel
example : stepOK 3 1000 1 3 0 0 = false := by decide +kernel
example : stepOK 3 12 1 3 13 0 = false := by decide +kernel
example : stepOK 3 1000 1 7 57 0 = false := by decide +kernel
example : stepOK 3 1000 1 5 13 0 = false := by decide +kernel
example : stepOK 3 1000 13 3 13 0 = false := by decide +kernel
example : stepOK 3 1000 19 11 133 0 = false := by decide +kernel
example : stepOK 3 1000 19 11 7 0 = true := by decide +kernel
-- Witnesses: 871 = 13 * 67 passes with the witness 2 and counts twice; the prime 13 admits no
-- witness; a composite piece is not enough: 121 = 11 ^ 2 divides the row of 3 of length 5,
-- and 49 = 7 ^ 2 divides the row 343 of 18, and no witness passes for a prime power.
example : stepOK 3 1000 1 29 871 2 = true := by decide +kernel
example : stepOK 3 1000 1 3 13 2 = false := by decide +kernel
example : stepOK 5 1000 1 3 121 2 = false := by decide +kernel
example : stepOK 5 1000 1 3 121 3 = false := by decide +kernel
example : stepOK 5 1000 1 3 121 0 = true := by decide +kernel
example : stepOK 3 1000 1 18 49 2 = false := by decide +kernel
example : stepOK 3 1000 1 18 49 3 = false := by decide +kernel
-- The certificate test needs a total count of at least 5. Five pieces of weight 1 pass; so
-- do four pieces when one carries a witness. Malformed: four pieces of weight 1 (the count
-- is short); a repeated piece; a fake witness; a bound below one piece.
example : freeCheck 3 1000 [(3, 13, 0), (5, 31, 0), (7, 19, 0), (13, 61, 0), (17, 307, 0)] = true :=
    by
  decide +kernel
example : freeCheck 3 1000 [(29, 871, 2), (5, 31, 0), (7, 19, 0), (17, 307, 0)] = true := by
  decide +kernel
example : freeCheck 3 1000 [(3, 13, 0), (5, 31, 0), (7, 19, 0), (13, 61, 0)] = false := by
  decide +kernel
example : freeCheck 3 1000 [(3, 13, 0), (5, 31, 0), (7, 19, 0), (13, 61, 0), (3, 13, 0)] = false :=
    by
  decide +kernel
example : freeCheck 3 1000 [(3, 13, 2), (5, 31, 0), (7, 19, 0), (13, 61, 0)] = false := by
  decide +kernel
example : freeCheck 3 300 [(3, 13, 0), (5, 31, 0), (7, 19, 0), (13, 61, 0), (17, 307, 0)] = false :=
    by
  decide +kernel
example : freeCheck 3 870 [(29, 871, 2), (5, 31, 0), (7, 19, 0), (17, 307, 0)] = false := by
  decide +kernel
example : freeWalk 3 1000 1 0 [(29, 871, 2), (5, 31, 0)] = some (27001, 3) := by decide +kernel
example : freeWalk 3 1000 1 0 [(29, 871, 2), (29, 871, 2)] = none := by decide +kernel
-- Saturation: the prefix reaches the count 4 and every `n` below the limit is the source, the
-- length, has a small divisor, or has a piece coprime to the prefix. With the source 5 the
-- limit 17 passes. Malformed: the limit 18 (17 is in the prefix and is not the source); the
-- source 7 (then 5 fails); a prefix of count 3 (the score does not fill the support); a bound
-- below a piece of the prefix; a bound below the piece 183 / 3 = 61 of the candidate 13.
example : satCheck 3 5 1000 17 [(29, 871, 2), (5, 31, 0), (17, 307, 0)] = true := by decide +kernel
example : satCheck 3 5 1000 18 [(29, 871, 2), (5, 31, 0), (17, 307, 0)] = false := by decide +kernel
example : satCheck 3 7 1000 17 [(29, 871, 2), (5, 31, 0), (17, 307, 0)] = false := by decide +kernel
example : satCheck 3 5 1000 17 [(5, 31, 0), (17, 307, 0), (3, 13, 0)] = false := by decide +kernel
example : satCheck 3 5 800 17 [(29, 871, 2), (5, 31, 0), (17, 307, 0)] = false := by decide +kernel
example : satCheck 3 5 1000 13 [(29, 871, 2), (5, 31, 0), (17, 307, 0)] = true := by decide +kernel
example : satCheck 3 5 1000 7 [(29, 871, 2), (5, 31, 0), (7, 19, 0)] = true := by decide +kernel
example : satCheck 3 5 1000 8 [(29, 871, 2), (5, 31, 0), (7, 19, 0)] = false := by decide +kernel
example : satOK 3 5 60 27001 13 = false := by decide +kernel
example : satOK 3 5 61 27001 13 = true := by decide +kernel
example : satOK 3 5 1000 403 29 = false := by decide +kernel

end CheckerControls.FreeSupportControls

namespace CheckerControls.AllowedListControls

open OddPerfect

/-! ## The allowed prime list checker (`OddPerfect.allowedB`, `chainOK`, `gapOK`) -/

-- Index prime 3: allowed are the numbers other than 3 and 7 that are 3 modulo 4 or 1 modulo
-- 12. The list must hold every allowed prime up to the bound, in increasing order.
-- Malformed: an omitted prime (13); a repeated entry; a wrong order; a bound below the last
-- entry; a bound that reaches the next allowed prime 23 (omitted in the last gap).
example : allowedB 3 20 [11, 13, 19] = true := by decide +kernel
example : allowedB 3 22 [11, 13, 19] = true := by decide +kernel
example : allowedB 3 20 [11, 19] = false := by decide +kernel
example : allowedB 3 20 [11, 11, 13, 19] = false := by decide +kernel
example : allowedB 3 20 [13, 11, 19] = false := by decide +kernel
example : allowedB 3 18 [11, 13, 19] = false := by decide +kernel
example : allowedB 3 23 [11, 13, 19] = false := by decide +kernel
example : allowedB 3 23 [11, 13, 19, 23] = true := by decide +kernel
example : allowedB 3 10 [] = true := by decide +kernel
example : allowedB 3 11 [] = false := by decide +kernel
-- Residues: 3 and 7 are not allowed; 13 is allowed as 1 modulo 12; 5 and 17 are not.
example : okAllowedB 3 3 = false := by decide +kernel
example : okAllowedB 3 7 = false := by decide +kernel
example : okAllowedB 3 11 = true := by decide +kernel
example : okAllowedB 3 13 = true := by decide +kernel
example : okAllowedB 3 5 = false := by decide +kernel
example : okAllowedB 3 17 = false := by decide +kernel
example : okAllowedB 3 23 = true := by decide +kernel
-- The rational inequality: with the factor 100 / 99 the product of `p / (p - 1)` over the
-- list stays below 2. The 57 allowed primes up to 419 pass; with the next allowed prime 421
-- the list is complete and the product reaches 2, so the test fails by the inequality alone.

/-- The allowed primes for the index prime 3 up to 419. -/
def allowed419 : List ℕ := [
  11, 13, 19, 23, 31, 37, 43, 47, 59, 61, 67, 71, 73, 79, 83, 97, 103, 107, 109, 127, 131, 139,
  151, 157, 163, 167, 179, 181, 191, 193, 199, 211, 223, 227, 229, 239, 241, 251, 263, 271, 277,
  283, 307, 311, 313, 331, 337, 347, 349, 359, 367, 373, 379, 383, 397, 409, 419]

example : allowed419.length = 57 := by decide +kernel
example : allowedB 3 420 allowed419 = true := by decide +kernel
example : chainOK 3 421 1 (allowed419 ++ [421]) = true := by decide +kernel
example : allowedB 3 421 (allowed419 ++ [421]) = false := by decide +kernel

end CheckerControls.AllowedListControls

namespace CheckerControls.SupportControls

open OddPerfect OddPerfect.EqSupport

/-! ## The support checker (`OddPerfect.EqSupport.supportCheck`, `srcsOK`, `piecesOK`) -/

-- Rows of length 3: 13 (source 3), 183 = 3 * 61 (13), 3783 = 3 * 13 * 97 (61). A source
-- `(s, p)` is an odd prime `s` up to the bound that divides the row of an earlier source `p`
-- (the length 3 is the first source); a piece `(s, M, w)` has `M` dividing the row of the
-- source `s`.
example : supportCheck 3 100 3 [(13, 3), (61, 13)]
    [(3, 13, 0), (13, 61, 0), (61, 97, 0)] = true := by decide +kernel
-- Sources. Malformed: a source that refers to a later source (a future parent); an initial
-- source with an unjustified parent; a source that does not divide the row of its parent; a
-- composite source (39 = 3 * 13 divides the row of 61); a source above the bound; a bound
-- below the length.
example : supportCheck 3 100 3 [(61, 13), (13, 3)]
    [(3, 13, 0), (13, 61, 0), (61, 97, 0)] = false := by decide +kernel
example : supportCheck 3 100 1 [(31, 5)] [(3, 13, 0)] = false := by decide +kernel
example : supportCheck 3 100 1 [(31, 3)] [(3, 13, 0)] = false := by decide +kernel
example : supportCheck 3 100 3 [(13, 3), (61, 13), (39, 61)]
    [(3, 13, 0), (13, 61, 0), (61, 97, 0)] = false := by decide +kernel
example : supportCheck 3 60 3 [(13, 3), (61, 13)]
    [(3, 13, 0), (13, 61, 0), (61, 97, 0)] = false := by decide +kernel
example : supportCheck 3 61 3 [(13, 3), (61, 13)]
    [(3, 13, 0), (13, 61, 0), (61, 97, 0)] = true := by decide +kernel
example : supportCheck 3 2 1 [] [(3, 13, 0)] = false := by decide +kernel
example : supportCheck 3 3 1 [] [(3, 13, 0)] = true := by decide +kernel
-- Pieces. Malformed: a repeated piece; a unit piece; a piece that does not divide the row; a
-- piece whose source is not listed; two pieces with the common factor 13; a count short of
-- the target.
example : supportCheck 3 100 3 [(13, 3), (61, 13)]
    [(3, 13, 0), (3, 13, 0), (13, 61, 0)] = false := by decide +kernel
example : supportCheck 3 100 1 [(13, 3), (61, 13)] [(3, 1, 0)] = false := by decide +kernel
example : supportCheck 3 100 1 [(13, 3), (61, 13)] [(3, 7, 0)] = false := by decide +kernel
example : supportCheck 3 100 1 [(13, 3), (61, 13)] [(5, 31, 0)] = false := by decide +kernel
example : supportCheck 3 100 2 [(13, 3), (61, 13)] [(3, 13, 0), (61, 1261, 0)] = false := by
  decide +kernel
example : supportCheck 3 100 4 [(13, 3), (61, 13)]
    [(3, 13, 0), (13, 61, 0), (61, 97, 0)] = false := by decide +kernel
-- Witnesses, length 5: the row of 5 is 781 = 11 * 71 and the row of 71 is
-- 5 * 11 * 211 * 2221. The piece 468631 = 211 * 2221 passes with the witness 2 and counts
-- twice. Malformed: a forged witness on the prime 211 and on the prime 13 (length 3); a
-- witness that is not below the piece; a count short of the target. The test is sufficient
-- only: 781 and 1261 = 13 * 97 have two prime factors, and the witness 2 fails.
example : supportCheck 5 100 2 [(71, 5)] [(71, 468631, 2)] = true := by decide +kernel
example : supportCheck 5 100 1 [(71, 5)] [(71, 468631, 0)] = true := by decide +kernel
example : supportCheck 5 100 2 [(71, 5)] [(71, 468631, 0)] = false := by decide +kernel
example : supportCheck 5 100 3 [(71, 5)] [(71, 468631, 2)] = false := by decide +kernel
example : supportCheck 5 100 1 [(71, 5)] [(71, 211, 2)] = false := by decide +kernel
example : supportCheck 5 100 1 [(71, 5)] [(71, 468631, 468631)] = false := by decide +kernel
example : supportCheck 5 100 1 [(71, 5)] [(5, 781, 2)] = false := by decide +kernel
example : supportCheck 3 100 1 [(13, 3), (61, 13)] [(3, 13, 2)] = false := by decide +kernel
example : supportCheck 3 100 1 [(13, 3), (61, 13)] [(61, 1261, 2)] = false := by decide +kernel
example : supportCheck 3 100 1 [(13, 3), (61, 13)] [(61, 1261, 0)] = true := by decide +kernel
-- A composite piece is not enough for weight 2: 121 = 11 ^ 2 divides the row of 3 of length
-- 5, and no witness passes for a prime power (source list given directly).
example : piecesOK 5 1 [3] 1 0 [(3, 121, 0)] = true := by decide +kernel
example : piecesOK 5 1 [3] 1 0 [(3, 121, 2)] = false := by decide +kernel
example : piecesOK 5 1 [3] 1 0 [(3, 121, 3)] = false := by decide +kernel
example : piecesOK 5 2 [3] 1 0 [(3, 121, 0)] = false := by decide +kernel
-- The primality test of the sources.
example : sPrime 0 = false := by decide +kernel
example : sPrime 1 = false := by decide +kernel
example : sPrime 2 = true := by decide +kernel
example : sPrime 3 = true := by decide +kernel
example : sPrime 9 = false := by decide +kernel
example : sPrime 13 = true := by decide +kernel
example : sPrime 39 = false := by decide +kernel
example : sPrime 61 = true := by decide +kernel
example : sPrime 91 = false := by decide +kernel
example : sPrime 97 = true := by decide +kernel

end CheckerControls.SupportControls

namespace CheckerControls.TailCapControls

open OddPerfect OddPerfect.PrivParts

/-! ## The cap test with a tail parameter (`OddPerfect.PrivParts.capOKT`) -/

-- The tail factor is `1 / (1 - w t / (B - 1))`. Bound 12, rows of 3, 5, 7, 11, budget 1: the
-- head bound is 3 / 2, so the test passes for the tail parameter 1 (33 / 20) and 2 (11 / 6)
-- and fails for 3 (33 / 16). A bound 13 / 12 on the special prime passes for the parameter 1
-- and 2; 6 / 5 passes for 1 only.
example : capOKT 12 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) = true := by
  decide +kernel
example : capOKT 12 1 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) = true := by
  decide +kernel
example : capOKT 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) = false := by
  decide +kernel
example : capOKT 12 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (13 / 12) = true := by
  decide +kernel
example : capOKT 12 1 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (13 / 12) = true := by
  decide +kernel
example : capOKT 12 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (6 / 5) = true := by
  decide +kernel
example : capOKT 12 1 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (6 / 5) = false := by
  decide +kernel
-- With the parameter 2 the test is the landed cap test.
example : capOKT 12 1 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) =
    capOK 12 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) := by decide +kernel
example : capOKT 12 2 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) =
    capOK 12 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) := by decide +kernel
example : capOKT 12 1 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [3] (5 / 4) =
    capOK 12 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [3] (5 / 4) := by decide +kernel
example : capOKT 12 3 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [11] (1) =
    capOK 12 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [11] (1) := by decide +kernel
-- Mandatory rows: the row of 3 is charged first; the test is vacuous when the mandatory rows
-- exceed the budget (the soundness theorem then gets its contradiction from the count).
example : capOKT 12 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [3] (1) = true := by
  decide +kernel
example : capOKT 12 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [3] (5 / 4) = false := by
  decide +kernel
example : capOKT 12 2 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [3] (1) = false := by
  decide +kernel
example : capOKT 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [3, 5] (5 / 4) = true := by
  decide +kernel
-- Documented raw behavior: the test does not check `w t < B - 1`. When `w t = B - 1` the
-- tail factor is `1 / 0 = 0`, and when `w t > B - 1` it is negative, so the test passes; the
-- soundness theorem `false_of_private_parts_of_tail` has the hypothesis `w * t < B - 1`.
example : capOKT 12 1 10 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) = false := by
  decide +kernel
example : capOKT 12 1 11 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) = true := by
  decide +kernel
example : capOKT 12 1 12 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) = true := by
  decide +kernel
example : capOKT 12 3 4 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) = true := by
  decide +kernel
example : capOKT 12 3 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) = false := by
  decide +kernel

end CheckerControls.TailCapControls

namespace CheckerControls.SupportFourControls

open OddPerfect OddPerfect.EqSupport

/-! ## The support checker with sources 3 modulo 4 (`OddPerfect.EqSupport.supportCheckFour`) -/

-- Rows of length 5: 781 = 11 * 71 (source 5), 16105 = 5 * 3221 (source 11),
-- 5 * 11 * 211 * 2221 (source 71). A source `(s, p)` is a prime `s` that is 3 modulo 4 and
-- divides the row of an earlier source `p`; there is no bound on the sources.
example : supportCheckFour 5 2 [(11, 5), (71, 5), (211, 71)]
    [(5, 781, 0), (71, 2221, 0)] = true := by decide +kernel
example : supportCheckFour 5 3 [(11, 5), (71, 5), (211, 71)]
    [(5, 781, 0), (71, 468631, 2)] = true := by decide +kernel
-- Sources. Malformed: a source that is 1 modulo 4 (3221 divides the row of 11, 2221 the row
-- of 71); a source that refers to a later source; a source that does not divide the row of
-- its parent; a composite source (24431 = 11 * 2221 is 3 modulo 4 and divides the row of 71);
-- an unjustified first source.
example : supportCheckFour 5 1 [(11, 5), (3221, 11)] [(5, 781, 0)] = false := by decide +kernel
example : supportCheckFour 5 1 [(71, 5), (2221, 71)] [(5, 781, 0)] = false := by decide +kernel
example : supportCheckFour 5 1 [(211, 71), (71, 5)] [(5, 781, 0)] = false := by decide +kernel
example : supportCheckFour 5 1 [(11, 5), (211, 11)] [(5, 781, 0)] = false := by decide +kernel
example : supportCheckFour 5 1 [(71, 5), (24431, 71)] [(5, 781, 0)] = false := by decide +kernel
example : supportCheckFour 5 1 [(211, 71)] [(5, 781, 0)] = false := by decide +kernel
example : supportCheckFour 5 1 [] [(5, 781, 0)] = true := by decide +kernel
-- Pieces. Malformed: a piece whose source is not listed; a repeated piece; a unit piece; a
-- piece that does not divide the row; two pieces with the common factor 2221; a forged
-- witness on the prime 2221; a count short of the target.
example : supportCheckFour 5 1 [(11, 5)] [(71, 2221, 0)] = false := by decide +kernel
example : supportCheckFour 5 2 [(11, 5), (71, 5), (211, 71)]
    [(5, 781, 0), (5, 781, 0)] = false := by decide +kernel
example : supportCheckFour 5 1 [(11, 5), (71, 5), (211, 71)] [(5, 1, 0)] = false := by
  decide +kernel
example : supportCheckFour 5 1 [(11, 5), (71, 5), (211, 71)] [(5, 2221, 0)] = false := by
  decide +kernel
example : supportCheckFour 5 2 [(11, 5), (71, 5), (211, 71)]
    [(71, 2221, 0), (71, 468631, 2)] = false := by decide +kernel
example : supportCheckFour 5 1 [(11, 5), (71, 5), (211, 71)] [(71, 2221, 2)] = false := by
  decide +kernel
example : supportCheckFour 5 3 [(11, 5), (71, 5), (211, 71)]
    [(5, 781, 0), (71, 2221, 0)] = false := by decide +kernel
example : supportCheckFour 5 4 [(11, 5), (71, 5), (211, 71)]
    [(5, 781, 0), (71, 468631, 2)] = false := by decide +kernel
-- The source test alone.
example : srcsOKFour 5 [5] [(11, 5), (71, 5), (211, 71)] = true := by decide +kernel
example : srcsOKFour 5 [5] [(71, 5), (11, 5)] = true := by decide +kernel
example : srcsOKFour 5 [5] [(11, 71)] = false := by decide +kernel
example : srcsOKFour 5 [5, 71] [(11, 71)] = true := by decide +kernel
example : srcsOKFour 5 [5] [(11, 5), (11, 5)] = true := by decide +kernel
-- (A repeated source is accepted: it adds nothing to the list of sources.)

end CheckerControls.SupportFourControls

namespace CheckerControls.ExcludedCapControls

open OddPerfect OddPerfect.PrivParts

/-! ## The cap test with excluded primes (`OddPerfect.PrivParts.capOKTX`) -/

-- Bound 12, rows of 3, 5, 7, 11, budget 1, tail parameter 3 (tail factor 11 / 8). Without
-- exclusion the head is 3 / 2 and the test fails (33 / 16). With 3 excluded the head is 5 / 4
-- and it passes (55 / 32). With the bound 3 / 2 on the special prime it fails with 3, or 3
-- and 5, excluded; the bound 6 / 5 passes with 3 and 5 excluded (77 / 40).
example : capOKTX 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [] (1) = false := by decide +kernel
example : capOKTX 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [3] (1) = true := by decide +kernel
example : capOKTX 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [3] (3 / 2) = false := by decide +kernel
example : capOKTX 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [3, 5] (3 / 2) = false := by decide +kernel
example : capOKTX 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [3, 5] (6 / 5) = true := by decide +kernel
example : capOKTX 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [3, 5, 7, 11] (13 / 9) = true := by decide +kernel
example : capOKTX 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [3, 5, 7, 11] (3 / 2) = false := by decide +kernel
-- Budget 2, tail parameter 1 (tail factor 11 / 9): 3 and 5 give 55 / 24; without 3 the best
-- pair is 5 and 7 (385 / 216).
example : capOKTX 12 2 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [] (1) = false := by decide +kernel
example : capOKTX 12 2 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [3] (1) = true := by decide +kernel
example : capOKTX 12 2 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [5] (1) = false := by decide +kernel
-- An empty list of excluded primes gives the test without exclusion.
example : capOKTX 12 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] [] (1) =
    capOKT 12 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) := by decide +kernel
example : capOKTX 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] [] (1) =
    capOKT 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [] (1) := by decide +kernel
example : capOKTX 12 2 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [3] [] (5 / 4) =
    capOKT 12 2 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [3] (5 / 4) := by decide +kernel
example : capOKTX 12 3 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [11] [] (1) =
    capOKT 12 3 2 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)] [11] (1) := by decide +kernel
-- An excluded prime with no row changes nothing.
example : capOKTX 12 1 3 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [13] (1) = false := by decide +kernel
example : capOKTX 12 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [13] (1) = true := by decide +kernel
-- Documented raw behavior: a prime that is both mandatory and excluded is still charged as
-- mandatory (the exclusion acts on the optional table only); the soundness theorem then has
-- contradictory hypotheses. The test checks neither `w t < B - 1` nor the absence of the
-- excluded primes: both are hypotheses of `false_of_private_parts_of_tail_of_excluded`.
example : capOKTX 12 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [3] [3] (1) = true := by decide +kernel
example : capOKTX 12 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [3] [3] (5 / 4) = false := by decide +kernel
example : capOKTX 12 1 1 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [3] [] (5 / 4) = false := by decide +kernel
example : capOKTX 12 1 11 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [3] (1) = true := by decide +kernel
example : capOKTX 12 1 10 [(3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 7, 0)]
    [] [3] (1) = false := by decide +kernel

end CheckerControls.ExcludedCapControls

namespace CheckerControls.SurvivorCapControls

open OddPerfect OddPerfect.PrivParts

/-! ## The landed rows of 71 and 149 without exclusion (`OddPerfect.PrivParts.capOKTX`) -/

-- The row list of 71 in the role q = 5 (budget 4, mandatory 3 and 71, bound 5 / 4 on the
-- special prime): with no excluded prime the cap test is false. The landed theorem excludes 17.
example : capOKTX 600 (5 - 1) 2 rows71 [3, 71] [] (5 / 4) = false := by decide +kernel
example : capOKT 600 (5 - 1) 2 rows71 [3, 71] (5 / 4) = false := by decide +kernel
-- The row list of 149 in the role q = 149 (budget 5, mandatory 3 and 5): with no excluded
-- prime the cap test is false. The landed theorem excludes 7.
example : capOKTX 1200 5 2 rows149 [3, 5] []
    (((149 : ℕ) : ℚ) / (((149 : ℕ) : ℚ) - 1)) = false := by decide +kernel
example : capOKT 1200 5 2 rows149 [3, 5]
    (((149 : ℕ) : ℚ) / (((149 : ℕ) : ℚ) - 1)) = false := by decide +kernel

end CheckerControls.SurvivorCapControls

namespace CheckerControls.ForcedControls

open OddPerfect OddPerfect.PrivParts

/-! ## Forced mandatory primes (`OddPerfect.PrivParts.forcedOK`) -/

-- Index prime 3. The row of 3 is 13, the row of 13 is 3 * 61, the row of 61 is 3 * 13 * 97,
-- the row of 11 is 7 * 19, the row of 7 is 3 * 19.
example : forcedOK 3 [3] [] = true := by decide +kernel
example : forcedOK 3 [3] [(3, 13)] = true := by decide +kernel
example : forcedOK 3 [3] [(3, 13), (13, 61), (61, 97)] = true := by decide +kernel
example : forcedOK 3 [11] [(11, 7), (11, 19)] = true := by decide +kernel
example : forcedList [3] [(3, 13), (13, 61)] = [3, 13, 61] := by decide +kernel
-- A child that does not divide the row of its parent (3 ^ 3 is 27 modulo 31).
example : forcedOK 3 [3] [(3, 31)] = false := by decide +kernel
-- A parent that is not known.
example : forcedOK 3 [3] [(13, 61)] = false := by decide +kernel
-- A parent used before the edge that makes it known.
example : forcedOK 3 [3] [(13, 61), (3, 13)] = false := by decide +kernel
-- A composite child: 133 = 7 * 19 is the row of 11 and is 1 modulo 3. Index prime 5: 121 is
-- the row of 3 and is 1 modulo 5.
example : forcedOK 3 [11] [(11, 133)] = false := by decide +kernel
example : forcedOK 5 [3] [(3, 121)] = false := by decide +kernel
example : forcedOK 5 [3] [(3, 11)] = true := by decide +kernel
-- Primality of a child is tested by trial division: children above the bounds of the landed
-- row lists are evaluated too (the row of 7 at index 5 is 2801; the row of 11 is 5 * 3221).
example : forcedOK 5 [7] [(7, 2801)] = true := by decide +kernel
example : forcedOK 5 [3] [(3, 11), (11, 3221)] = true := by decide +kernel
-- The index prime as a child: 3 divides the row of 7, but it is not 1 modulo 3.
example : forcedOK 3 [7] [(7, 3)] = false := by decide +kernel
-- A child that divides p - 1: 7 divides 29 ^ 3 - 1 through 29 - 1, not through the row.
example : forcedOK 3 [29] [(29, 7)] = false := by decide +kernel
-- Documented raw behavior: a repeated child is accepted; the closure theorems ask separately
-- that the forced list has no duplicate, that its entries are at most the bound, and, when the
-- special prime is 1 modulo the index prime, that every child is 3 modulo 4 (13 is not).
example : forcedOK 3 [3] [(3, 13), (3, 13)] = true := by decide +kernel
example : (forcedList [3] [(3, 13), (3, 13)]).Nodup = False := by decide +kernel
example : (∀ e ∈ [((11 : ℕ), (7 : ℕ)), (3, 13)], e.2 % 4 = 3) = False := by decide +kernel

end CheckerControls.ForcedControls

namespace CheckerControls.ForcedCapControls

open OddPerfect OddPerfect.PrivParts

/-! ## The rows of 211 and 293 without forcing or exclusion (`OddPerfect.PrivParts.capOKTX`) -/

-- The row list of 293 when the special prime is 1 modulo 293 (budget 8): with the mandatory
-- list 293 alone the cap test is false; the landed theorem adds the forced prime 587. With 587
-- and budget 9 it is false.
example : capOKTX 600 8 2 rows293 [293] []
    (((2 * 293 + 1 : ℕ) : ℚ) / ((2 * 293 : ℕ) : ℚ)) = false := by decide +kernel
example : capOKTX 600 9 2 rows293 (forcedList [293] [(293, 587)]) []
    (((2 * 293 + 1 : ℕ) : ℚ) / ((2 * 293 : ℕ) : ℚ)) = false := by decide +kernel
-- The row list of 211 in the role q = 5 (budget 5, mandatory 3 and 211): with no excluded
-- prime the cap test is false. The landed theorem excludes 7.
example : capOKTX 600 (6 - 1) 1 rows211 [3, 211] [] (5 / 4) = false := by decide +kernel

end CheckerControls.ForcedCapControls

namespace CheckerControls.CountStepsControls

open OddPerfect OddPerfect.EqCount

/-! ## Steps of a counting certificate (`OddPerfect.EqCount.steps`) and the root constant -/

-- Index prime 3 on toy data. The row of 7 is 3 * 19, the row of 3 is 13, the row of 5 is 31,
-- the row of 19 is 3 * 127, the row of 29 is 13 * 67.
-- An accepted step: parent 7 divides 13 + 1, piece 19 of the row of 7.
example : steps 3 [] (some 13) [] false 1 [(7, 19, 0)] = true := by
  decide +kernel
-- The parent shortcut p = l is refused with the flag off.
example : steps 3 [] (some 13) [] false 1 [(3, 13, 0)] = false := by
  decide +kernel
-- The same step is accepted with the flag on.
example : steps 3 [] (some 13) [] true 1 [(3, 13, 0)] = true := by
  decide +kernel
-- A parent that divides neither q + 1 nor an earlier piece is refused.
example : steps 3 [] (some 13) [] false 1 [(5, 31, 0)] = false := by
  decide +kernel
-- The special prime is refused as a parent.
example : steps 3 [] (some 7) [] false 1 [(7, 19, 0)] = false := by
  decide +kernel
-- A repeated piece is refused (not coprime to the earlier product).
example : steps 3 [] (some 13) [] false 1 [(7, 19, 0), (7, 19, 0)] = false := by
  decide +kernel
-- A piece divisible by l is refused.
example : steps 3 [] (some 13) [] false 1 [(7, 57, 0)] = false := by
  decide +kernel
-- A false weight witness is refused (19 is prime).
example : steps 3 [] (some 13) [] false 1 [(7, 19, 2)] = false := by
  decide +kernel
-- A piece with a valid weight witness: 871 = 13 * 67 in the row of 29.
example : steps 3 [] (some 57) [] false 1 [(29, 871, 2)] = true := by
  decide +kernel
-- A parent from an earlier piece: 19 after the piece 19.
example : steps 3 [] (some 13) [] false 1 [(7, 19, 0), (19, 127, 0)] = true := by
  decide +kernel
-- A parent from an earlier piece is refused before that piece.
example : steps 3 [] (some 13) [] false 1 [(19, 127, 0), (7, 19, 0)] = false := by
  decide +kernel
-- The weight of a certificate is the sum of the step weights.
example : weightOf [(7, 19, 0), (29, 871, 2)] = 3 := by decide +kernel
-- The valuation constant of the root 3 at q = 17 is 2, not 1: for a = 1 the number
-- (1 + 17) / 2 = 9 holds the whole even power of 3 at no cost.
example : 3 ^ 2 ∣ 17 + 1 ∧ ¬ 3 ^ 3 ∣ 17 + 1 := by decide

end CheckerControls.CountStepsControls

namespace CheckerControls.SixTablesControls

open OddPerfect OddPerfect.IntervalSearch OddPerfect.RowEngine

/-! ## Interval search, head test, row test and cover test of the bound six -/

-- The interval search finds the set {3, 5, 17}: its product 255/128 lies in (19/10, 2].
example : search 19 10 2 1 100 0 200 true 3 3 1 1 = false := by decide +kernel
-- No two odd numbers have a product in (19/10, 2].
example : search 19 10 2 1 100 0 50 true 2 3 1 1 = true := by decide +kernel
-- Without fuel the search refuses.
example : search 19 10 2 1 100 0 3 true 2 3 1 1 = false := by decide +kernel
-- The gap near 2: with the lower end moved down to 2 - 2 ^ (-30) the search finds the set
-- {3, 5, 17, 257, 65537}, whose product is 2 - 2 ^ (-31), and refuses.
example : search 2147483647 1073741824 (2 * 2 ^ 540) ((2 ^ 90 - 1) ^ 6) (3 ^ 22) 0 5000 true
    5 3 1 1 = false := by decide +kernel
-- The skipped number and proper multiples of 3 are not admissible; the composite 121 is.
example : adm 3 3 = false := by decide
example : adm 0 9 = false := by decide
example : adm 0 121 = true := by decide
-- Head test: accepted at 6203; refused with a shell parameter that is too small, with a
-- cutoff that is too large for the head count, and at 337 (a prime of the row tables).
example : headCheck 6203 110 11 (2 ^ 50) = true := by decide +kernel
example : headCheck 6203 109 11 (2 ^ 50) = false := by decide +kernel
example : headCheck 6203 110 12 (2 ^ 50) = false := by decide +kernel
example : headCheck 337 25 2 (10 ^ 8) = false := by decide +kernel
-- Trial division: a prime near 10 ^ 8, a composite neighbor, a square of a prime, the prime 2
-- (refused: the test is for odd numbers), and a prime with too little fuel.
example : primeOK 94228129 = true := by decide +kernel
example : primeOK 94228131 = false := by decide +kernel
example : primeOK 9409 = false := by decide +kernel
example : primeOK 2 = false := by decide +kernel
example : noOddDiv 1000003 10 3 = false := by decide +kernel
-- Edges at l = 439: 4391 divides the row of 13; 4393 does not; a forced prime must lie below
-- the bound for the special prime; a forced prime is never l itself.
example : edgeOK 439 (10 ^ 8) (13, 4391) = true := by decide +kernel
example : edgeOK 439 (10 ^ 8) (13, 4393) = false := by decide +kernel
example : edgeOK 439 4391 (13, 4391) = false := by decide +kernel
example : edgeOK 4391 (10 ^ 8) (13, 4391) = false := by decide +kernel
-- Cost: weights of the selected rows plus one for a shared part; children join the closure
-- only through a selected parent.
example : cost [(3, 1, 0), (5, 7, 2)] [5] = 3 := by decide
example : cost [(3, 1, 0), (5, 7, 2)] [3] = 1 := by decide
example : closure [(3, 7)] [3] = [3, 7] := by decide
example : closure [(3, 7)] [5] = [5] := by decide
-- Row test: empty data are refused.
example : rowCheck3 101 (2 ^ 50) [] [] = false := by decide +kernel
-- Row test at l = 439 with the witness of the row of 3 removed (weight 1 instead of 2): the
-- set test finds a set of cost at most five and refuses. The accepted data are in
-- `OddPerfect.SixData.rowTable01`.
example : rowTableCheck (10 ^ 8)
    [(439,
      [
      (3, 1, 0), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 4391, 0), (17, 13171, 0),
      (19, 508363, 0), (23, 4391, 0), (29, 357347, 0), (31, 1, 0), (37, 4391, 0), (41, 4391, 0),
      (43, 341543, 0), (47, 18439, 0), (53, 1, 0), (59, 1, 0), (61, 158071609, 0), (67, 1, 0),
      (71, 1, 0), (73, 28097, 0), (79, 13171, 0), (83, 1, 0), (89, 1, 0), (97, 545239, 0),
      (439, 1, 0), (4391, 35999, 0), (13171, 1, 0), (18439, 1, 0), (28097, 1, 0), (341543, 1, 0),
      (357347, 1, 0), (508363, 4391, 0), (545239, 1, 0)],
      [
      (13, 4391), (17, 13171), (19, 508363), (23, 4391), (29, 357347), (37, 4391), (41, 4391),
      (43, 341543), (47, 18439), (61, 4391), (73, 28097), (79, 13171),
      (97, 545239)])] = false := by decide +kernel
-- The fast variants: windowed modular power (with enough and with too little fuel), the
-- witness test on 35 = 5 * 7 and on the prime power 49, edges and rows with a single
-- remainder, a repeated row (private parts not coprime), and empty data.
example : powModW 1000 3 7 1234 1 = 849 := by decide +kernel
example : powModW 1000 2 7 1234 1 = 249 := by decide +kernel
example : witnessOKF 35 2 = true := by decide +kernel
example : witnessOKF 49 2 = false := by decide +kernel
example : edgeOKF 439 (10 ^ 8) (13, 4391) = true := by decide +kernel
example : edgeOKF 439 (10 ^ 8) (13, 4393) = false := by decide +kernel
example : edgeOKF 439 (10 ^ 8) (1, 4391) = false := by decide +kernel
example : walkF 5 1 1 [(3, 1, 0)] = true := by decide +kernel
example : walkF 5 1 1 [(3, 7, 0)] = false := by decide +kernel
example : walkF 5 1 1 [(3, 1, 2)] = false := by decide +kernel
example : walkF 5 1 1 [(3, 1, 0), (3, 1, 0)] = false := by decide +kernel
example : rowCheck3F 101 (2 ^ 50) [] [] = false := by decide +kernel
-- Cover test: composites pass, an unlisted prime is refused, a listed prime passes from
-- either list.
example : cover2 3 8 [] [] = true := by decide
example : cover2 4 8 [] [] = false := by decide
example : cover2 4 8 [11] [] = true := by decide
example : cover2 4 8 [] [11] = true := by decide
-- Limit of the trial bound 156: 24649 = 157 ^ 2 is refused (a completeness limit; the cover
-- test is used up to 24091 only).
example : cover2 1 24649 [] [] = false := by decide +kernel
example : cover2 1 24025 [] [] = true := by decide +kernel

-- The landed cover test of `OddPerfect.PrivParts` uses the trial bound 40: with every odd
-- prime listed it accepts the cap 1680 and refuses the cap 1681 = 41 ^ 2 (a completeness
-- limit; the caps in use are at most 1200). The cover test above uses the trial bound 156.
private def oddPrimesTo1680 : List ℕ :=
  [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
    193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
    293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
    409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
    521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
    641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
    757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
    881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
    1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
    1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217,
    1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307,
    1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447,
    1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549,
    1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637,
    1657, 1663, 1667, 1669]

example : OddPerfect.PrivParts.coverOK 1680 (oddPrimesTo1680.map fun p => (p, 1, 0)) = true := by
  decide +kernel
example : OddPerfect.PrivParts.coverOK 1681 (oddPrimesTo1680.map fun p => (p, 1, 0)) = false := by
  decide +kernel

end CheckerControls.SixTablesControls

namespace CheckerControls.SevenGapControls

open OddPerfect.IntervalSearch OddPerfect.SevenData

/-! ## Range scan, last slot and mixed gaps of the bound seven -/

-- A scan over an empty range accepts; without fuel it refuses.
example : scanTo 19 10 2 1 100 0 0 3 3 1 1 1 3 = true := by decide +kernel
example : scanTo 19 10 2 1 100 0 0 3 3 1 1 0 3 = false := by decide +kernel
-- Least element 3: the set {3, 5, 17} has product 255/128 in (19/10, 2]. The scan refuses
-- with three slots and accepts with two.
example : scanTo 19 10 2 1 100 0 200 3 5 1 1 5 3 = false := by decide +kernel
example : scanTo 19 10 2 1 100 0 200 2 5 1 1 5 3 = true := by decide +kernel
-- Least element from 5 to 99: no set of three; with too little fuel the scan refuses.
example : scanTo 19 10 2 1 100 0 200 3 101 1 1 60 5 = true := by decide +kernel
example : scanTo 19 10 2 1 100 0 200 3 101 1 1 40 5 = false := by decide +kernel
-- The last slot after 3, 5, 17, 257, 65537: accepted in the window of the bound seven. With
-- the lower end moved down to 2 - 2 ^ (-62) the search finds 2 ^ 32 + 1 (the product of the
-- six factors is 2 - 2 ^ (-63)) and refuses.
example : search gLn gLd gHn gHd gB 0 50 true 1 65539 4294967295 2147483648 = true := by
  decide +kernel
example : search (2 ^ 63 - 1) (2 ^ 62) gHn gHd gB 0 50 true 1 65539 4294967295 2147483648 =
    false := by
  decide +kernel
-- Mixed gap, four receivers, special prime 5: accepted. With the lower end of five receivers
-- (1094 in place of 1095) the set {3, 17} fits at the special exponent 5 and the test refuses.
example : mixedOK (2 * 1095) 1099 1100 2 5 = true := by decide +kernel
example : mixedOK (2 * 1094) 1099 1100 2 5 = false := by decide +kernel
-- Mixed gap, at most three receivers, special prime 5: three head primes pass, four do not.
example : mixedOK (2 * (3 ^ 14 - 4)) (3 ^ 14 - 1) (3 ^ 14) 3 5 = true := by decide +kernel
example : mixedOK (2 * (3 ^ 14 - 4)) (3 ^ 14 - 1) (3 ^ 14) 4 5 = false := by decide +kernel
-- The special prime is not admissible as a head prime.
example : adm 5 5 = false := by decide

end CheckerControls.SevenGapControls

namespace CheckerControls.IndexCoreControls

/-! ## Boundary values: terminal primes, the cut at 29, mixed indices, the index core -/

-- Special prime 13 and L = 471 = 3 * 157. The row of level 3 is the prime 157.
example : (13 ^ 3 + 1) / (13 + 1) = 157 := by decide +kernel
-- Its valuation in H = (13 ^ 942 - 1) / 24 is 2: the first prime of the chain is not terminal.
example : (13 ^ 942 - 1) / 24 % 157 ^ 2 = 0 := by decide +kernel
example : (13 ^ 942 - 1) / 24 % 157 ^ 3 ≠ 0 := by decide +kernel
-- The next prime of the chain is 1571: order 2 * 157 and valuation 1 in H.
example : 13 ^ 157 % 1571 = 1570 := by decide +kernel
example : (13 ^ 942 - 1) / 24 % 1571 = 0 := by decide +kernel
example : (13 ^ 942 - 1) / 24 % 1571 ^ 2 ≠ 0 := by decide +kernel
-- Special prime 5, level 3: the row is 21 = 3 * 7. The level prime 3 divides its own row,
-- so the prime of a level has to be taken different from the level prime.
example : (5 ^ 3 + 1) / (5 + 1) = 3 * 7 := by decide +kernel
-- Cut at 29: the abundancy comparisons 23/15 < 403/225, 29/21 < 13/9 and 29/25 < 31/25.
example : 23 * 225 < 15 * 403 := by decide +kernel
example : 29 * 9 < 21 * 13 := by decide +kernel
example : 29 * 25 < 25 * 31 := by decide +kernel
-- At the special component 17 the residual t = 13 is met by U = 9 (9 σ(9) = 13 * 9): this
-- residual survives, so the residual argument used at 29 cannot be reused there unchanged.
example : 9 * (1 + 3 + 9) = 13 * 9 := by decide +kernel
-- Two rows of different index can share a prime: 31 is the row of 5 at index 3 and divides
-- the row of 47 at index 5. The classes are formed by the pair of index and receiver.
example : (5 ^ 3 - 1) / (5 - 1) = 31 := by decide +kernel
example : (47 ^ 5 - 1) / (47 - 1) % 31 = 0 := by decide +kernel
-- The bound on one used index for two indices and six receivers.
example : 16 * 6 ^ 2 * 4 ^ (2 * 6) = 9663676416 := by decide +kernel
-- The comparison (2q + 1) ^ (q - 1) > 2 q ^ 15 holds at 13 and fails at 5.
example : 2 * 13 ^ 15 < 27 ^ 12 := by decide +kernel
example : 11 ^ 4 < 2 * 5 ^ 15 := by decide +kernel

end CheckerControls.IndexCoreControls

namespace CheckerControls.IndexCoreRelayControls

/-! ## Boundary values: relay primes, the core above q (q + 1), even orders, short rows -/

-- Special prime 13, L = 7, level prime 7 (7 divides 13 + 1): the row (13 ^ 7 + 1) / 14.
example : (13 ^ 7 + 1) / (13 + 1) = 7 * 29 * 22079 := by decide +kernel
-- The row is 1 modulo 13 and 7 divides it once, so another prime has a residue different
-- from 1 modulo 13: here 29.
example : (13 ^ 7 + 1) / (13 + 1) % 13 = 1 := by decide +kernel
example : 29 % 13 = 3 := by decide +kernel
-- The relay prime 29: the order of 13 modulo 29 is 14 = 2 * 7.
example : 13 ^ 7 % 29 = 28 := by decide +kernel
example : 13 ^ 2 % 29 ≠ 1 := by decide +kernel
-- The pair of core 9 and special prime 13: σ(9) = 13 and 9 is below 13 * 14, so 9 is not
-- the index core of an odd perfect number with special prime 13.
example : 1 + 3 + 9 = 13 := by decide +kernel
example : 9 < 13 * 14 := by decide +kernel
-- The same pair has no prime of even order: 13 has order 1 modulo 3.
example : 13 % 3 = 1 := by decide +kernel
-- Decimal exponent: 46 is the largest k with 42 k ≤ 13 * 150.
example : 42 * 46 ≤ 13 * 150 := by decide +kernel
example : ¬ 42 * 47 ≤ 13 * 150 := by decide +kernel
-- Short row: σ(3 ^ 2) = 13, the index 3 is the order of 3 modulo 13 and 3 ^ 2 < 13 ^ 2.
-- The hypothesis on the order cannot be dropped. Here 4 * 3 divides 13 minus 1.
example : 3 ^ 3 % 13 = 1 := by decide +kernel
example : 3 ^ 2 < 13 ^ 2 := by decide +kernel
example : 4 * 3 ∣ 13 - 1 := by decide +kernel
-- The row σ(3 ^ 8) = 13 * 757 has index 9, not the order 3, and 13 ^ 2 < 3 ^ 8.
example : (3 ^ 9 - 1) / 2 = 13 * 757 := by decide +kernel
example : 13 ^ 2 < 3 ^ 8 := by decide +kernel
-- σ(5 ^ 2) = 31 and 31 is 3 modulo 4: 4 * 3 does not divide 30. The factor 4 comes from the
-- special prime being 1 modulo 4.
example : ¬ 4 * 3 ∣ 31 - 1 := by decide +kernel

end CheckerControls.IndexCoreRelayControls

namespace CheckerControls.IndexCoreLevelsControls

/-! ## Boundary values: level primes, the core at 5, search without a cutoff, height bounds -/

open OddPerfect.IntervalSearch

-- Special prime 13, L = 3, r = 3 (3 divides 13 ^ 6 − 1, level 1): the row
-- (13 ^ 6 − 1) / (13 ^ 2 − 1).
example : (13 ^ 6 - 1) / (13 ^ 2 - 1) = 3 * 61 * 157 := by decide +kernel
-- 157 is 1 modulo 13, so it is not a level prime of the statement; 61 is: the order of 13
-- modulo 61 is 3, and 2 * 3 + 1 ≤ 61.
example : 157 % 13 = 1 := by decide +kernel
example : 61 % 13 = 9 := by decide +kernel
example : 13 ^ 3 % 61 = 1 := by decide +kernel
example : 13 % 61 ≠ 1 := by decide +kernel
-- The hypothesis r % q ≠ 1 excludes for example r = 53 at q = 13.
example : 53 % 13 = 1 := by decide +kernel
-- Special prime 5: the rows used by the statements on the index core.
example : (11 ^ 5 - 1) / 10 = 5 * 3221 := by decide +kernel
example : 13 ^ 2 + 13 + 1 = 3 * 61 := by decide +kernel
example : (61 ^ 5 - 1) / 60 = 5 * 131 * 21491 := by decide +kernel
-- 5 ^ 5 * 3 ^ 4 * 11 ^ 2 is abundant (σ is 3906 * 121 * 133); with 5 ^ 1 it is not, so the
-- step to the exponent 5 is needed.
example : 2 * (5 ^ 5 * 3 ^ 4 * 11 ^ 2) < 3906 * 121 * 133 := by decide +kernel
example : 6 * 121 * 133 < 2 * (5 * 3 ^ 4 * 11 ^ 2) := by decide +kernel
-- 5 ^ 5 * 3 ^ 2 * 13 ^ 2 * 61 ^ 2 * 131 ^ 2 is abundant, with excess 869838204456.
example : 3906 * 13 * 183 * 3783 * 17293 =
    2 * (5 ^ 5 * 3 ^ 2 * 13 ^ 2 * 61 ^ 2 * 131 ^ 2) + 869838204456 := by decide +kernel
-- Search without a cutoff: small accepted and rejected runs. With two slots nothing lies in
-- (19/10, 2] or in (15/8, 2]; with three slots 3, 5, 17 has product 255/128 in (15/8, 2].
example : searchAll 19 10 2 1 0 50 true 2 3 1 1 = true := by decide +kernel
example : searchAll 15 8 2 1 0 200 true 2 3 1 1 = true := by decide +kernel
example : searchAll 15 8 2 1 0 200 true 3 3 1 1 = false := by decide +kernel
-- Out of fuel is a rejection.
example : searchAll 15 8 2 1 0 3 true 2 3 1 1 = false := by decide +kernel
-- The five slot run needs fuel 136.
example : searchAll (2 ^ 32 - 1) (2 ^ 31) (2 * 2 ^ 540) ((2 ^ 90 - 1) ^ 6) 0 136 true 5 3 1 1 =
    true := by decide +kernel
example : searchAll (2 ^ 32 - 1) (2 ^ 31) (2 * 2 ^ 540) ((2 ^ 90 - 1) ^ 6) 0 135 true 5 3 1 1 =
    false := by decide +kernel
-- A lower end below 2 − 2 ^ (−31) is rejected: 3, 5, 17, 257, 65537 lies in the interval.
example : searchAll (2 ^ 41 - 2 ^ 9 - 1) (2 ^ 40) (2 * 2 ^ 540) ((2 ^ 90 - 1) ^ 6) 0 300 true 5 3
    1 1 = false := by decide +kernel
-- The height bound: for k = 1 the least height is 26 and the bound 4 * 26 + 2 = 106 is below
-- the bound 1024 of the receiver squeeze. For k = 4, 5, 6 the landed bound seven from
-- l = 8000 is stronger (for k = 1, 2, 3 the height bounds are 106, 914, 4322). For k = 7 the
-- least height is 2183 and the bound 427870 is below 67108864.
example : 16 * 1 * (12 * (1 + 2)) ^ (2 ^ (1 + 2) - 1) < 3 ^ 26 - 1 := by decide +kernel
example : ¬ 16 * 1 * (12 * (1 + 2)) ^ (2 ^ (1 + 2) - 1) < 3 ^ 25 - 1 := by decide +kernel
example : 4 * 1 ^ 2 * 26 + 2 < 16 * (1 + 1) ^ 2 * 4 ^ (1 + 1) := by decide +kernel
example : 16 * 7 * (12 * (7 + 2)) ^ (2 ^ (7 + 2) - 1) < 3 ^ 2183 - 1 := by decide +kernel
example : ¬ 16 * 7 * (12 * (7 + 2)) ^ (2 ^ (7 + 2) - 1) < 3 ^ 2182 - 1 := by decide +kernel
example : 4 * 7 ^ 2 * 2183 + 2 = 427870 := by decide +kernel
example : 427870 < 16 * (7 + 1) ^ 2 * 4 ^ (7 + 1) := by decide +kernel
example : 16 * (7 + 1) ^ 2 * 4 ^ (7 + 1) = 67108864 := by decide +kernel
-- Mixed indices with two indices and b = 2 (so W = 4): the least height is 250 and the
-- bound 4 * 2 ^ 2 * 250 + 2 = 4002 is below the bound 16 * 2 ^ 2 * 4 ^ 4 = 16384 of the
-- mixed receiver squeeze.
example : 16 * 4 * (12 * (4 + 2)) ^ (2 ^ (4 + 2) - 1) < 3 ^ 250 - 1 := by decide +kernel
example : ¬ 16 * 4 * (12 * (4 + 2)) ^ (2 ^ (4 + 2) - 1) < 3 ^ 249 - 1 := by decide +kernel
example : 4 * 2 ^ 2 * 250 + 2 < 16 * 2 ^ 2 * 4 ^ (2 * 2) := by decide +kernel

end CheckerControls.IndexCoreLevelsControls

namespace CheckerControls.IndexCoreSendersControls

/-! ## Boundary values: the senders of the special prime 13 -/

-- The residues 3 and 9 have order 3 modulo 13; they are the roots of x ^ 2 + x + 1.
example : 3 ^ 3 % 13 = 1 := by decide +kernel
example : 9 ^ 3 % 13 = 1 := by decide +kernel
example : (3 ^ 2 + 3 + 1) % 13 = 0 := by decide +kernel
example : (9 ^ 2 + 9 + 1) % 13 = 0 := by decide +kernel
-- No other residue from 2 to 12 is a root, so no other class sends.
example : ∀ x ∈ Finset.range 13, (x ^ 2 + x + 1) % 13 = 0 → x = 3 ∨ x = 9 := by decide +kernel
-- A sender of weight 1 and one of weight 2: 3 and 191 (191 is 9 modulo 13).
example : 3 ^ 2 + 3 + 1 = 13 := by decide +kernel
example : 191 % 13 = 9 := by decide +kernel
example : 191 ^ 2 + 191 + 1 = 13 ^ 2 * 7 * 31 := by decide +kernel
-- The weight of one sender is not bounded by its class: both classes lift modulo 13 ^ 3.
example : (1036 ^ 2 + 1036 + 1) % 13 ^ 3 = 0 := by decide +kernel
example : (1160 ^ 2 + 1160 + 1) % 13 ^ 3 = 0 := by decide +kernel
example : 1036 % 13 = 9 := by decide +kernel
example : 1160 % 13 = 3 := by decide +kernel
-- A prime that is 1 modulo 13 sends nothing through its reduced row: 53 has t = 3 for the
-- exponent 2, and 53 ^ 2 + 53 + 1 = 2863 is 3 modulo 13.
example : 53 % 13 = 1 := by decide +kernel
example : (53 ^ 2 + 53 + 1) % 13 = 3 := by decide +kernel
-- The index must be divisible by 3: for the exponent 4 the row of 3 is 121, prime to 13.
example : (3 ^ 5 - 1) / 2 = 121 := by decide +kernel
example : 121 % 13 = 4 := by decide +kernel

end CheckerControls.IndexCoreSendersControls

namespace CheckerControls.PeelBudgetControls

/-! ## Boundary values: the peel at several primes -/

-- X = 7 ^ 2 * 11 ^ 4 with the primes 5, 3: σ(X) = 57 * 16105 = 3 * 19 * 5 * 3221, so each of
-- 5 and 3 divides σ(X) once. The peel at 5 removes 11 ^ 4 (the index 5 becomes 1), the peel
-- at 3 removes 7 ^ 2, and the two charges are (2 * 5 + 1) ^ 4 and (2 * 3 + 1) ^ 2: equality.
example : (7 ^ 3 - 1) / 6 * ((11 ^ 5 - 1) / 10) = 3 * 19 * 5 * 3221 := by decide +kernel
example : 1 * ((2 * 5 + 1) ^ ((5 - 1) * 1) * (2 * 3 + 1) ^ ((3 - 1) * 1)) = 7 ^ 2 * 11 ^ 4 := by
  decide +kernel
-- The order of the primes matters: X = 9 has σ(X) = 13, and 3 divides 13 − 1. With the primes
-- 3, 13 in this order the peel at 3 gives 1, the drop at 13 is 1, and the charge
-- (2 * 13 + 1) ^ 12 exceeds 9.
example : (3 ^ 3 - 1) / 2 = 13 := by decide +kernel
example : 3 ∣ 13 - 1 := by decide +kernel
example : 9 < 1 * (2 * 13 + 1) ^ ((13 - 1) * 1) := by decide +kernel
-- In the order 13, 3 the statement applies (13 does not divide 3 − 1) and both drops are 0.
example : ¬ 13 ∣ 3 - 1 := by decide +kernel

end CheckerControls.PeelBudgetControls

namespace CheckerControls.IndexCoreMenuControls

/-! ## Boundary values: the possible exponents of a prime -/

-- D = 9, C = σ(9) = 13, 2D − C = 5: the prime 5 passes every condition on a special prime
-- with index core 9 (5 < 9, 5 does not divide 9 or 2 * 1 + 1, 13 ≡ 18 modulo 5); 13 fails q < D.
example : 13 < 2 * 9 := by decide +kernel
example : 2 * 9 - 13 = 5 := by decide +kernel
example : 13 % 5 = 2 * 9 % 5 := by decide +kernel
example : ¬ 13 < 9 := by decide +kernel
-- The menu at D = 9, q = 5, p = 3 does not reject: 5 is −1 modulo 3, 3 divides 5 ^ 2 − 1
-- once, 3 does not divide C, and 3 divides 13 − 1, so the exponent 0 + 1 + 1 = 2 with
-- 2 + 1 = 3 * 5 ^ 0 stays possible.
example : 5 % 3 = 3 - 1 := by decide +kernel
example : (5 ^ (3 - 1) - 1) % 3 = 0 ∧ (5 ^ (3 - 1) - 1) % 3 ^ 2 ≠ 0 := by decide +kernel
example : (13 - 1) % 3 = 0 ∧ (13 - 1) % 3 ^ 2 ≠ 0 := by decide +kernel
-- The menu at p = 13 rejects: 5 is not ±1 modulo 13, the exponent 1 of 13 in C is odd,
-- 13 divides 5 ^ 12 − 1 once, 13 divides neither 3 − 1 nor 13 − 1, and the exponent
-- 1 + 1 + 0 = 2 would need 3 = 1 * 5 ^ j.
example : 5 % 13 ≠ 1 ∧ 5 % 13 ≠ 13 - 1 := by decide +kernel
example : (5 ^ (13 - 1) - 1) % 13 = 0 ∧ (5 ^ (13 - 1) - 1) % 13 ^ 2 ≠ 0 := by decide +kernel
example : (3 - 1) % 13 ≠ 0 ∧ (13 - 1) % 13 ≠ 0 := by decide +kernel
example : ∀ j < 4, 2 + 1 ≠ 1 * 5 ^ j := by decide +kernel

end CheckerControls.IndexCoreMenuControls

namespace CheckerControls.IndexCoreScanControls

/-! ## Boundary values: the checker for index cores -/

open OddPerfect.CoreScan

-- x = 1: C = 1 and 2D − C = 1 have no prime factor, so no special prime is possible.
-- x = 3: C = 13, 2D − C = 5, the candidate q = 5 is refuted at p = 13 (f = 1, W = 0).
example : rowOK 1
    ([], [], [], [], []) = true := by
  decide +kernel
example : rowOK 3
    ([(3, 1)], [(13, 1)], [(5, 1)], [], [(5, 13, 1, 0)]) = true := by
  decide +kernel
-- A missing entry for the candidate 5, a rejection prime that does not reject (p = 3), a
-- wrong valuation f, and an incomplete factorization of 2D − C are refused.
example : rowOK 3
    ([(3, 1)], [(13, 1)], [(5, 1)], [], []) = false := by
  decide +kernel
example : rowOK 3
    ([(3, 1)], [(13, 1)], [(5, 1)], [], [(5, 3, 1, 1)]) = false := by
  decide +kernel
example : rowOK 3
    ([(3, 1)], [(13, 1)], [(5, 1)], [], [(5, 13, 2, 0)]) = false := by
  decide +kernel
example : rowOK 3
    ([(3, 1)], [(13, 1)], [], [], [(5, 13, 1, 0)]) = false := by
  decide +kernel
-- A row is tied to its x: the row of 3 is refused at x = 5.
example : rowOK 5
    ([(3, 1)], [(13, 1)], [(5, 1)], [], [(5, 13, 1, 0)]) = false := by
  decide +kernel
-- x = 945: σ(x ^ 2) exceeds 2 x ^ 2, so the factorization of x alone is accepted.
example : rowOK 945
    ([(3, 3), (5, 1), (7, 1)], [], [], [], []) = true := by
  decide +kernel
-- A composite entry in a factorization is refused: 105 = 3 * 35.
example : rowOK 105
    ([(3, 1), (35, 1)], [], [], [], []) = false := by
  decide +kernel
-- x = 1747 has one candidate, 3050261. The full row is accepted; without its rejection
-- entry, without the factor of 2D − C, or without the last Pratt entry it is refused.
example : rowOK 1747
    ([(1747, 1)], [(3, 1), (7, 1), (145417, 1)], [(3050261, 1)], [(1747, 2, [2, 3, 3, 97]),
      (145417, 5, [2, 2, 2, 3, 73, 83]), (349, 2, [2, 2, 3, 29]), (3050261, 2, [2, 2, 5, 19, 23,
      349])], [(3050261, 3, 2, 2)]) = true := by
  decide +kernel
example : rowOK 1747
    ([(1747, 1)], [(3, 1), (7, 1), (145417, 1)], [(3050261, 1)], [(1747, 2, [2, 3, 3, 97]),
      (145417, 5, [2, 2, 2, 3, 73, 83]), (349, 2, [2, 2, 3, 29]), (3050261, 2, [2, 2, 5, 19, 23,
      349])], []) = false := by
  decide +kernel
example : rowOK 1747
    ([(1747, 1)], [(3, 1), (7, 1), (145417, 1)], [], [(1747, 2, [2, 3, 3, 97]), (145417, 5, [2, 2,
      2, 3, 73, 83]), (349, 2, [2, 2, 3, 29]), (3050261, 2, [2, 2, 5, 19, 23, 349])], [(3050261, 3,
      2, 2)]) = false := by
  decide +kernel
example : rowOK 1747
    ([(1747, 1)], [(3, 1), (7, 1), (145417, 1)], [(3050261, 1)], [(1747, 2, [2, 3, 3, 97]),
      (145417, 5, [2, 2, 2, 3, 73, 83]), (349, 2, [2, 2, 3, 29])], [(3050261, 3, 2, 2)])
      = false := by
  decide +kernel
-- A block is read from its first x in steps of 2: the rows of 1 and 3 pass from 1 and
-- fail from 3.
example : blockOK 1 [([], [], [], [], []),
    ([(3, 1)], [(13, 1)], [(5, 1)], [], [(5, 13, 1, 0)])] = true := by decide +kernel
example : blockOK 3 [([], [], [], [], []),
    ([(3, 1)], [(13, 1)], [(5, 1)], [], [(5, 13, 1, 0)])] = false := by decide +kernel

end CheckerControls.IndexCoreScanControls

namespace CheckerControls.CoreRowControls

/-! ## Boundary values: row costs, short rows, packing and concentration -/

-- Cost nine of a row whose index is not the order: 3 has order 4 modulo 5, its row at the
-- exponent 2 is 13, prime to 5, and 9 * 5 ^ (2 * 0) ≤ 3 ^ 2 holds with equality.
example : 3 ^ 4 % 5 = 1 := by decide +kernel
example : 3 ^ 2 % 5 = 4 := by decide +kernel
example : 1 + 3 + 3 ^ 2 = 13 := by decide +kernel
example : 9 * 5 ^ (2 * 0) = 3 ^ 2 := by decide +kernel
-- The order condition is needed: 3 has order 3 modulo 13, its row is 13, and the cost fails.
example : 3 ^ 3 % 13 = 1 := by decide +kernel
example : ¬ 9 * 13 ^ (2 * 1) ≤ 3 ^ 2 := by decide +kernel
-- The totient bound e ≤ 2 φ(e + 1) of a short full row holds at the index 15 and fails at
-- the indices 105, 165, 195 and 315.
example : 14 ≤ 2 * Nat.totient 15 := by decide +kernel
example : ¬ 104 ≤ 2 * Nat.totient 105 := by decide +kernel
example : ¬ 164 ≤ 2 * Nat.totient 165 := by decide +kernel
example : ¬ 194 ≤ 2 * Nat.totient 195 := by decide +kernel
example : ¬ 314 ≤ 2 * Nat.totient 315 := by decide +kernel
-- Concentration: the row of 3 ^ 2 has cofactor 1 at 13 (the index is the order) and
-- cofactor 13 at 5 (it is not), and 13 ^ 3 is not below 9 ^ 2.
example : 1 ^ 3 < (3 ^ 2) ^ 2 := by decide +kernel
example : ¬ 13 ^ 3 < (3 ^ 2) ^ 2 := by decide +kernel
-- Packing at the exponent 2: two short primes can have the same valuation. At 61 the rows
-- of 13 and 47 are 3 * 61 and 37 * 61, and both squares are below 61 ^ 2.
example : 13 ^ 2 + 13 + 1 = 3 * 61 := by decide +kernel
example : 47 ^ 2 + 47 + 1 = 37 * 61 := by decide +kernel
example : 47 ^ 2 < 61 ^ 2 := by decide +kernel

end CheckerControls.CoreRowControls

namespace CheckerControls.CoreWindowControls

/-! ## Boundary values: the support penalty, the exponent window, the root exponent -/

-- The penalty of a prime outside the core uses 3 ^ ((q - 1) / 2) > q, true from q = 5 on
-- and false at 3, and (2 q + 1) ^ 2 > 9 q.
example : 5 < 3 ^ ((5 - 1) / 2) := by decide +kernel
example : ¬ 3 < 3 ^ ((3 - 1) / 2) := by decide +kernel
example : 9 * 5 < (2 * 5 + 1) ^ 2 := by decide +kernel
-- The divisor of the window is 13 up to q = 16 and q - 3 from 17 on.
example : max (13 - 3) 13 = 13 := by decide +kernel
example : max (17 - 3) 13 = 14 := by decide +kernel
-- The root exponent of 7 at the special prime 13: 11 when 7 divides neither the core nor
-- its divisor sum, 155 when the divisor sum has valuation 12 at 7.
example : Nat.clog 13 2 = 1 := by decide +kernel
example : (0 + 1) * 13 ^ Nat.clog 13 ((1 + 0 + 0 + 1) / (0 + 1)) - (1 + 0 + 1) = 11 := by
  decide +kernel
example : Nat.clog 13 14 = 2 := by decide +kernel
example : (0 + 1) * 13 ^ Nat.clog 13 ((1 + 12 + 0 + 1) / (0 + 1)) - (1 + 12 + 1) = 155 := by
  decide +kernel
-- Lifting at the root 7 of 13 + 1: the valuation of 13 ^ 2 - 1 is 1, that of 13 ^ 14 - 1 is 2.
example : (13 ^ 2 - 1) % 7 = 0 := by decide +kernel
example : (13 ^ 2 - 1) % 7 ^ 2 ≠ 0 := by decide +kernel
example : (13 ^ 14 - 1) % 7 ^ 2 = 0 := by decide +kernel
example : (13 ^ 14 - 1) % 7 ^ 3 ≠ 0 := by decide +kernel

end CheckerControls.CoreWindowControls

namespace CheckerControls.ProductGapControls

/-! ## Boundary values: gaps around 2 of products of t / (t - 1) -/

-- The gap 1 / 2 ^ (2 ^ n - 1) is attained by 3, 5, 17: the product is 255 / 128.
example : 2 * (2 * 4 * 16) - 3 * 5 * 17 = 1 := by decide +kernel
example : 2 * 4 * 16 = 2 ^ (2 ^ 3 - 1) := by decide +kernel
-- Odd members are needed: 3 / 2 * (4 / 3) = 2.
example : 3 * 4 = 2 * (2 * 3) := by decide +kernel
-- With the special ratio the special prime must divide no member: at 7 with exponent 1 the
-- ratio is 8 / 7 and 8 / 7 * (3 / 2) * (7 / 6) = 2.
example : 1 + 7 = 8 := by decide +kernel
example : 8 * (3 * 7) = 2 * (7 * (2 * 6)) := by decide +kernel
-- The bound 4 k ^ 2 (2 ^ (k + 2) + k + 4) + 2 on a common index prime: 54, 354, 1406, 4610
-- for k = 1, 2, 3, 4 (the height bounds landed before give 106, 914, 4322 for k = 1, 2, 3)
-- and 102510 for k = 7 (before: 427870).
example : 4 * 1 ^ 2 * (2 ^ (1 + 2) + 1 + 4) + 2 = 54 := by decide +kernel
example : 4 * 2 ^ 2 * (2 ^ (2 + 2) + 2 + 4) + 2 = 354 := by decide +kernel
example : 4 * 3 ^ 2 * (2 ^ (3 + 2) + 3 + 4) + 2 = 1406 := by decide +kernel
example : 4 * 4 ^ 2 * (2 ^ (4 + 2) + 4 + 4) + 2 = 4610 := by decide +kernel
example : 4 * 7 ^ 2 * (2 ^ (7 + 2) + 7 + 4) + 2 = 102510 := by decide +kernel
-- The height condition at k = 1: 8 * 2 ^ 8 < 3 ^ 13 - 1.
example : 8 * 1 * 2 ^ 2 ^ (1 + 2) < 3 ^ (2 ^ (1 + 2) + 1 + 4) - 1 := by decide +kernel

end CheckerControls.ProductGapControls

namespace CheckerControls.CoreLevelControls

/-! ## Boundary values: root levels and the full row budget -/

-- The level product dominates 4 ^ t r ^ (t (t + 1)): at r = 3 for t = 1 and t = 2.
example : 4 ^ 1 * 3 ^ (1 * (1 + 1)) ≤ (2 * 3 ^ 1 + 1) ^ 2 := by decide +kernel
example : 4 ^ 2 * 3 ^ (2 * (2 + 1)) ≤ ((2 * 3 ^ 1 + 1) * (2 * 3 ^ 2 + 1)) ^ 2 := by
  decide +kernel
-- Root exponent 11 at the root 7 of 13 + 1: 4 ^ 11 * 7 ^ 132 < 4 D ^ 3 fails at D = 10 ^ 39
-- and holds at D = 10 ^ 40.
example : ¬ 4 ^ 11 * 7 ^ (11 * (11 + 1)) < 4 * (10 ^ 39) ^ 3 := by decide +kernel
example : 4 ^ 11 * 7 ^ (11 * (11 + 1)) < 4 * (10 ^ 40) ^ 3 := by decide +kernel
-- The full row budget with the single beneficial row 3 ^ 2 at 13: one further ordinary
-- prime fits, two do not.
example : 9 ^ 1 * 3 ^ 2 < 13 ^ (2 * 1) := by decide +kernel
example : ¬ 9 ^ 2 * 3 ^ 2 < 13 ^ (2 * 1) := by decide +kernel

end CheckerControls.CoreLevelControls

namespace CheckerControls.ExceptionIndexControls

/-! ## Boundary values: the index bound from exceptions and receivers -/

-- The explicit exponent rests on 12 n ≤ 3 ^ (n + 1), true from n = 2 and false at n = 1.
example : 12 * 2 ≤ 3 ^ (2 + 1) := by decide +kernel
example : ¬ 12 * 1 ≤ 3 ^ (1 + 1) := by decide +kernel
-- At n = 3 and w = 1 the exponent (n + 1) 2 ^ n meets the gap condition and n 2 ^ n does not.
example : 16 * 1 * (12 * 3) ^ (2 ^ 3 - 1) < 3 ^ ((3 + 1) * 2 ^ 3) - 1 := by decide +kernel
example : ¬ 16 * 1 * (12 * 3) ^ (2 ^ 3 - 1) < 3 ^ (3 * 2 ^ 3) - 1 := by decide +kernel
-- The explicit bounds 4 w ^ 2 (2 E + w + 3) 2 ^ (2 E + w + 2) + 2 for (E, w) = (0, 1), (1, 1)
-- and (0, 2).
example : 4 * 1 ^ 2 * ((2 * 0 + 1 + 3) * 2 ^ (2 * 0 + 1 + 2)) + 2 = 130 := by decide +kernel
example : 4 * 1 ^ 2 * ((2 * 1 + 1 + 3) * 2 ^ (2 * 1 + 1 + 2)) + 2 = 770 := by decide +kernel
example : 4 * 2 ^ 2 * ((2 * 0 + 2 + 3) * 2 ^ (2 * 0 + 2 + 2)) + 2 = 1282 := by decide +kernel
-- An exact component splits into two factors of the list: 13 / 9 = (3 / 2) (26 / 27).
example : 13 * (2 * 27) = 9 * (3 * 26) := by decide +kernel
-- Numerators: the divisor sum of 3 ^ 2 is odd, and the divisor sum of 5 is 2 modulo 4.
example : (1 + 3 + 3 ^ 2) % 2 = 1 := by decide +kernel
example : (1 + 5) % 4 = 2 := by decide +kernel
-- The product over all components of a perfect number is 2, as for 28 = 4 * 7 with the
-- quotients 7 / 4 and 8 / 7: a covered prime outside the exact part is needed.
example : 7 * 8 = 2 * (4 * 7) := by decide +kernel

end CheckerControls.ExceptionIndexControls

namespace CheckerControls.FermatSenderControls

/-! ## Boundary values: senders at a Fermat special prime -/

-- The rows used at the special prime 5: the divisor sum of 3 ^ 4 is 11 ^ 2, and the divisor
-- sum of 11 ^ 4 is 5 * 3221.
example : 1 + 3 + 3 ^ 2 + 3 ^ 3 + 3 ^ 4 = 11 ^ 2 := by decide +kernel
example : 1 + 11 + 11 ^ 2 + 11 ^ 3 + 11 ^ 4 = 5 * 3221 := by decide +kernel
example : 11 % 5 = 1 ∧ 3221 % 5 = 1 := by decide +kernel
-- The divisor 5 ^ 5 * 3 ^ 4 * 11 ^ 2 is abundant (divisor sum 3906 * 121 * 133), and with 5 in
-- place of 5 ^ 5 it is not (divisor sum 6 * 121 * 133): the exponent 1 is not excluded.
example : 2 * (5 ^ 5 * 3 ^ 4 * 11 ^ 2) < 3906 * 121 * 133 := by decide +kernel
example : ¬ 2 * (5 * 3 ^ 4 * 11 ^ 2) < 6 * 121 * 133 := by decide +kernel
-- The condition on q is needed for the description of the active primes: 13 - 1 is not a
-- power of two, and 3 ^ 3 is 1 modulo 13 while 3 is not.
example : 3 ^ 3 % 13 = 1 ∧ 3 % 13 ≠ 1 := by decide +kernel
example : 5 - 1 = 2 ^ 2 ∧ 17 - 1 = 2 ^ 4 ∧ 257 - 1 = 2 ^ 8 ∧ 65537 - 1 = 2 ^ 16 := by
  decide +kernel
-- The bound at d = 0 and w = 1 is 130: below 257 and 65537, above 5 and 17.
example : 4 * 1 ^ 2 * ((2 * 0 + 1 + 3) * 2 ^ (2 * 0 + 1 + 2)) + 2 = 130 := by decide +kernel
example : 17 < 130 ∧ 130 < 257 := by decide +kernel

end CheckerControls.FermatSenderControls

namespace CheckerControls.SpecialThirteenControls

/-! ## Boundary values: a row at the special prime 13 -/

-- The four roots left by the table, at the levels 1, 20, 31 and 44: the power of 13 divides
-- x ^ 2 + x + 1 and the next power does not.
example : 13 ∣ 3 ^ 2 + 3 + 1 ∧ ¬ 13 ^ 2 ∣ 3 ^ 2 + 3 + 1 := by decide +kernel
example : 13 ^ 20 ∣ 14600137274456049185171 ^ 2 + 14600137274456049185171 + 1 ∧
    ¬ 13 ^ 21 ∣ 14600137274456049185171 ^ 2 + 14600137274456049185171 + 1 := by decide +kernel
example : 13 ^ 31 ∣ 22384066606615859143319242320402727 ^ 2 +
      22384066606615859143319242320402727 + 1 ∧
    ¬ 13 ^ 32 ∣ 22384066606615859143319242320402727 ^ 2 +
      22384066606615859143319242320402727 + 1 := by decide +kernel
example : 13 ^ 44 ∣ 6779605828531585362945329435261372873457736192243 ^ 2 +
      6779605828531585362945329435261372873457736192243 + 1 ∧
    ¬ 13 ^ 45 ∣ 6779605828531585362945329435261372873457736192243 ^ 2 +
      6779605828531585362945329435261372873457736192243 + 1 := by decide +kernel
-- The weights 19, 2, 3, 3 of these rows hold and none can be lowered by one.
example : 13 ^ 2 ≤ 19 * 3 ^ 2 ∧ ¬ 13 ^ 2 ≤ 18 * 3 ^ 2 := by decide +kernel
example : 13 ^ 40 ≤ 2 * 14600137274456049185171 ^ 2 ∧
    ¬ 13 ^ 40 ≤ 1 * 14600137274456049185171 ^ 2 := by decide +kernel
example : 13 ^ 62 ≤ 3 * 22384066606615859143319242320402727 ^ 2 ∧
    ¬ 13 ^ 62 ≤ 2 * 22384066606615859143319242320402727 ^ 2 := by decide +kernel
example : 13 ^ 88 ≤ 3 * 6779605828531585362945329435261372873457736192243 ^ 2 ∧
    ¬ 13 ^ 88 ≤ 2 * 6779605828531585362945329435261372873457736192243 ^ 2 := by
  decide +kernel
-- The product of the weights is below the cost 7 ^ 4 of the row of 7, and above the cost
-- 7 ^ 2 of that row alone: the row of 19 = (1 + 7 + 7 ^ 2) / 3 is needed at exponent 2.
example : 19 * 2 * 3 * 3 < 7 ^ 4 ∧ 7 ^ 2 < 19 * 2 * 3 * 3 ∧ 1 + 7 + 7 ^ 2 = 3 * 19 := by
  decide +kernel
-- The rows of 7 and 19 send no 13: both have order 12 modulo 13, and their cubes are not 1.
example : 7 ^ 3 % 13 = 5 ∧ 19 ^ 3 % 13 = 8 ∧ 7 ^ 12 % 13 = 1 ∧ 19 ^ 12 % 13 = 1 := by
  decide +kernel
-- The two roots at level 2 are 22 and 146; both are even.
example : 13 ^ 2 ∣ 22 ^ 2 + 22 + 1 ∧ 13 ^ 2 ∣ 146 ^ 2 + 146 + 1 ∧ 22 + 146 + 1 = 13 ^ 2 := by
  decide +kernel

end CheckerControls.SpecialThirteenControls

namespace CheckerControls.SpecialSquareControls

/-! ## Boundary values: square rows when q minus 1 is three times a power of two -/

-- Special primes of this shape: 13, 97, 193, 769. The prime 29 is not of this shape.
example : 13 - 1 = 2 ^ 2 * 3 ∧ 97 - 1 = 2 ^ 5 * 3 ∧ 193 - 1 = 2 ^ 6 * 3 ∧
    769 - 1 = 2 ^ 8 * 3 := by decide +kernel
example : (29 - 1) % 3 ≠ 0 := by decide +kernel
-- The two roots of x ^ 2 + x + 1 modulo 97 below 97 are 35 and 61, and 35 + 61 + 1 = 97.
example : 97 ∣ 35 ^ 2 + 35 + 1 ∧ 97 ∣ 61 ^ 2 + 61 + 1 ∧ 35 + 61 + 1 = 97 := by decide +kernel
example : ((List.range 97).filter (fun x => (x ^ 2 + x + 1) % 97 = 0)).length = 2 := by
  decide +kernel
-- A prime power modulus is needed: modulo 91 = 7 * 13 the roots 9 and 16 are different and
-- 9 + 16 + 1 is not 91.
example : 91 ∣ 9 ^ 2 + 9 + 1 ∧ 91 ∣ 16 ^ 2 + 16 + 1 ∧ 9 + 16 + 1 ≠ 91 := by decide +kernel
-- The square row 3 at the special prime 13: 3 is below 13, the exact power of 13 in
-- 3 ^ 2 + 3 + 1.
example : 3 ^ 2 + 3 + 1 = 13 ∧ 3 < 13 := by decide +kernel

end CheckerControls.SpecialSquareControls

namespace CheckerControls.SquareRowTableControls

open OddPerfect.SquareRowTable

/-! ## Boundary values: the checker for square row tables -/

/-- The table of the levels 1 to 20 at the special prime 13. -/
def t20 : List (ℕ × ℕ × ℕ) :=
  [(3, 0, 3), (11, 2, 2), (6, 2, 2), (9, 11, 29), (7, 2, 2), (2, 2, 2), (4, 2, 2), (4, 2, 2),
   (8, 2, 2), (8, 2, 2), (1, 3, 3), (5, 2, 2), (2, 2, 2), (10, 2, 2), (6, 2, 2), (4, 2, 2),
   (10, 2, 2), (10, 2, 1), (12, 2, 2), (9, 0, 4)]

/-- The same table with a wrong digit at level 6. -/
def t20digit : List (ℕ × ℕ × ℕ) :=
  [(3, 0, 3), (11, 2, 2), (6, 2, 2), (9, 11, 29), (7, 2, 2), (3, 2, 2), (4, 2, 2), (4, 2, 2),
   (8, 2, 2), (8, 2, 2), (1, 3, 3), (5, 2, 2), (2, 2, 2), (10, 2, 2), (6, 2, 2), (4, 2, 2),
   (10, 2, 2), (10, 2, 1), (12, 2, 2), (9, 0, 4)]

/-- The same table with the kept root of level 20 marked as a Fermat witness. -/
def t20fermat : List (ℕ × ℕ × ℕ) :=
  [(3, 0, 3), (11, 2, 2), (6, 2, 2), (9, 11, 29), (7, 2, 2), (2, 2, 2), (4, 2, 2), (4, 2, 2),
   (8, 2, 2), (8, 2, 2), (1, 3, 3), (5, 2, 2), (2, 2, 2), (10, 2, 2), (6, 2, 2), (4, 2, 2),
   (10, 2, 2), (10, 2, 1), (12, 2, 2), (9, 4, 4)]

/-- The kept root of level 20. -/
def x20 : ℕ := 14600137274456049185171

-- The checker accepts the table and keeps the root 3 of level 1 and one root of level 20.
example : blockOK 13 [] t20 = true := by decide +kernel
example : keptRoots 13 [] t20 = [(1, 3), (20, x20)] := by decide +kernel
-- A wrong digit is refused.
example : blockOK 13 [] t20digit = false := by decide +kernel
-- The kept root of level 20 passes the Fermat test with base 2, so the mark 4 is refused.
example : blockOK 13 [] t20fermat = false := by decide +kernel
-- The other marks are refused for this root as well: even, divisor 7, root at level 21.
example : certOK 13 (13 ^ 20) x20 2 = false ∧ certOK 13 (13 ^ 20) x20 7 = false ∧
    certOK 13 (13 ^ 20) x20 1 = false := by decide +kernel
-- The marks 2, 3, 4 and 1 are refused for the root 3 of level 1 (3 is not a proper divisor
-- of itself).
example : certOK 13 13 3 2 = false ∧ certOK 13 13 3 3 = false ∧ certOK 13 13 3 4 = false ∧
    certOK 13 13 3 1 = false := by decide +kernel
-- The other root of level 1 is 9 = 13 - 1 - 3, removed by the divisor 3.
example : rootAt 13 [3] 1 false = 3 ∧ rootAt 13 [3] 1 true = 9 ∧ certOK 13 13 9 3 = true := by
  decide +kernel
-- The marks 2 and 4 are refused for the number 2, and the mark 4 for the number 3.
example : certOK 7 7 2 2 = false ∧ certOK 7 7 2 4 = false ∧ certOK 13 13 3 4 = false := by
  decide +kernel
-- Forced prime: accepted at level 20 with nothing stripped; refused at level 1, where the
-- cofactor of 13 in 3 ^ 2 + 3 + 1 is 1; refused when the stripped part is not a divisor.
example : forcedOK 13 1000 (13 ^ 20) x20 1 = true ∧ forcedOK 13 1000 13 3 1 = false ∧
    forcedOK 13 1000 (13 ^ 20) x20 2 = false := by decide +kernel
-- The weight 2 of the root of level 20 cannot be lowered to 1.
example : 13 ^ 40 ≤ 2 * x20 ^ 2 ∧ ¬ 13 ^ 40 ≤ x20 ^ 2 := by decide +kernel
-- Weights: a listed prime gets its weight, every other number the weight 1.
example : weightOf [(5, 3)] 5 = 3 ∧ weightOf [(5, 3)] 7 = 1 ∧ weightOf [] 5 = 1 := by
  decide +kernel
-- Special prime 13: the weights 19 and 3 of the two kept roots without a forced prime give
-- 57, above 7 ^ 2 and below 7 ^ 4 and 19 ^ 2; this is why the row of 19 is used when the
-- exponent of 7 is 2.
example : 19 * 3 = 57 ∧ 7 ^ 2 < 57 ∧ 57 < 7 ^ 4 ∧ 57 < 19 ^ 2 ∧ 7 ^ 2 + 7 + 1 = 19 * 3 := by
  decide +kernel
-- The cubes of 7 and 19 are not 1 modulo 13, and the cube of 7 is not 1 modulo 97.
example : 7 ^ 3 % 13 ≠ 1 ∧ 19 ^ 3 % 13 ≠ 1 ∧ 7 ^ 3 % 97 ≠ 1 := by decide +kernel

end CheckerControls.SquareRowTableControls

namespace CheckerControls.RowBlocksControls

open OddPerfect.RowBlocks

/-! ## Boundary values: the block checker for strong square rows -/

-- The least root of X^2 + X + 1 modulo 769 is 360; the candidate roots of the levels 1 and 2
-- are 360 and 286428, and 286428 is a root modulo 769^2.
example : baseRoot 769 = 360 ∧ root 769 1 = 360 ∧ root 769 2 = 286428 ∧
    (286428 ^ 2 + 286428 + 1) % 769 ^ 2 = 0 := by decide +kernel
-- The first three blocks for 769 with the exponents 3068 and 2302 are accepted and end at
-- level 3. An empty list from level 5 ends at level 4.
example : blocksOK 769 3068 2302 1 [(1, 8), (2, 18), (3, 27)] = true ∧
    blocksEnd 1 [(1, 8), (2, 18), (3, 27)] = 3 ∧ blocksEnd 5 [] = 4 := by decide +kernel
-- The block from level 5 with L = 46 is accepted with the end 6 and refused with the end 7.
example : blockOK 769 3068 2302 5 6 46 = true ∧ blockOK 769 3068 2302 5 7 46 = false := by
  decide +kernel
-- The same block is refused with L = 47.
example : blockOK 769 3068 2302 5 6 47 = false := by decide +kernel
-- Modulus 769, end 1, L = 8: the number 361 is not a root and is refused; the two roots 360
-- and 408 are accepted.
example : blockTest 3068 2302 769 1 8 769 361 = false ∧
    blockTest 3068 2302 769 1 8 769 360 = true ∧
    blockTest 3068 2302 769 1 8 769 408 = true := by decide +kernel
-- With the root 360: L = 9 is refused (2^9 = 512 exceeds 360), and the end 2 with L = 8 is
-- refused (769^2 exceeds 2^10, where 10 = 3068 * 8 / 2302).
example : blockTest 3068 2302 769 1 9 769 360 = false ∧
    blockTest 3068 2302 769 2 8 769 360 = false ∧ 3068 * 8 / 2302 = 10 ∧ 360 < 2 ^ 9 ∧
    2 ^ 10 < 769 ^ 2 := by decide +kernel
-- A list with a gap is refused (the block from level 2 is refused with L = 27), and so is a
-- block whose end is below its first level.
example : blocksOK 769 3068 2302 1 [(1, 8), (3, 27)] = false ∧
    blocksOK 769 3068 2302 2 [(1, 8)] = false := by decide +kernel
-- Special prime 13 with the exponents 44 and 34: level 1 is refused for every L from 0 to 4.
-- The candidate root is 3, and 3^2 + 3 + 1 = 13 with 3^44 < 13^34.
example : (List.range 5).all (fun L => blockOK 13 44 34 1 1 L == false) = true ∧
    root 13 1 = 3 ∧ 3 ^ 2 + 3 + 1 = 13 ∧ 3 ^ 44 < 13 ^ 34 := by decide +kernel
-- The exponents used for 769 are 4 * 769 - 8 and 3 * 769 - 5.
example : 4 * 769 - 8 = 3068 ∧ 3 * 769 - 5 = 2302 := by decide

end CheckerControls.RowBlocksControls

namespace CheckerControls.RowSieveControls

open OddPerfect.RowSieve OddPerfect.RowSieve.SevenSixtyNine

/-! ## Boundary values: the staged sieve for rows in the Eisenstein integers -/

-- Residue pairs: ω * ω = -1 - ω is (6, 6) modulo 7; ω ^ 3 = 1 modulo 13; the exponent 0
-- gives 1; the integer pair (-1, -8) reduces to (6, 6) modulo 7.
example : emul 7 (0, 1) (0, 1) = (6, 6) ∧ epow 13 (0, 1) 3 = (1, 0) ∧
    epow 5 (2, 3) 0 = (1, 0) ∧ red 7 (-1, -8) = (6, 6) := by decide
-- The test accepts 2 - ω = (2, -1), whose coefficient of ω is -1, and refuses 3 + ω modulo 7.
example : test 7 (1, 0) [(2, -1)] [1] = true ∧ test 7 (1, 0) [(3, 1)] [1] = false := by
  decide
-- Start classes: an axis that admits the exponent zero has the classes 0 and its least
-- exponent; an axis that does not has only its least exponent.
example : initClasses [true, false] [1, 2] = [[0, 2], [1, 2]] := by decide
-- Periods: the powers of 3 + ω modulo 7 repeat with period 6 from the exponent 1, not with
-- period 5.
example : validStages [(3, 1)] [1] 1 [(6, 7, [])] = true ∧
    validStages [(3, 1)] [1] 1 [(5, 7, [])] = false := by decide
-- The nine stages for 769 end at the period 2304.
example : stagePeriod 1 stages769 = 2304 := by decide
-- A real solution is kept: 360 ^ 2 + 360 + 1 = 13 ^ 2 * 769, and modulo 1000 the product
-- (4 + ω) ^ 2 * (17 - 15 ω) has the residues (360, 999) of 360 - ω. With the least exponent 1
-- at 769 (instead of 2) the frame with head 1 and the conjugate at 769 keeps the class
-- [0, 2, 0, 1].
example : 360 ^ 2 + 360 + 1 = 13 ^ 2 * 769 ∧
    emul 1000 (epow 1000 (4, 1) 2) (red 1000 (17, -15)) = (360, 999) ∧
    [0, 2, 0, 1] ∈ finalClasses (1, 0) (frameEls769 [false, false, false, true]) 1 stages769
      (initClasses [true, true, true, false] [1, 1, 1, 1]) := by
  decide +kernel

end CheckerControls.RowSieveControls
