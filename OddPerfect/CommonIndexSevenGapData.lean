import OddPerfect.IntervalSearchRange

/-!
# Gap data for the bound seven

Generated data. No product of `t / (t - 1)` over at most six distinct odd integers `t`
from 3 to `3 ^ 43`, none of them a proper multiple of 3, 5 or 7, lies in the interval from
`2 (1 - 6 / (3 ^ 43 - 1)) (1 - 10 ^ (-20))` (excluded) to `2 / (1 - 2 ^ (-90)) ^ 6` (included).
The search of `OddPerfect.IntervalSearch` is evaluated in 57 pieces by the kernel; the
pieces are joined by the lemmas of `OddPerfect.IntervalSearchRange`. No odd perfect number
appears in this module.
-/

namespace OddPerfect.SevenData

open OddPerfect.IntervalSearch

/-- Numerator of the lower end of the interval. -/
def gLn : ℕ := 2 * (3 ^ 43 - 7) * (10 ^ 20 - 1)

/-- Denominator of the lower end of the interval. -/
def gLd : ℕ := (3 ^ 43 - 1) * 10 ^ 20

/-- Numerator of the upper end of the interval. -/
def gHn : ℕ := 2 * 2 ^ 540

/-- Denominator of the upper end of the interval. -/
def gHd : ℕ := (2 ^ 90 - 1) ^ 6

/-- The cutoff. -/
def gB : ℕ := 3 ^ 43

private theorem hLd : 0 < gLd := by decide +kernel

private theorem hHd : 0 < gHd := by decide +kernel

private theorem piece1 :
    scanTo gLn gLd gHn gHd gB 0 5 4 17 15 8 8 7 = true := by
  decide +kernel

private theorem piece2 :
    scanTo gLn gLd gHn gHd gB 0 5 3 257 255 128 122 19 = true := by
  decide +kernel

private theorem piece3 :
    scanTo gLn gLd gHn gHd gB 0 5 2 6259 65535 32768 3003 259 = true := by
  decide +kernel

private theorem piece4 :
    scanTo gLn gLd gHn gHd gB 0 5 2 12259 65535 32768 3003 6259 = true := by
  decide +kernel

private theorem piece5 :
    scanTo gLn gLd gHn gHd gB 0 5 2 18259 65535 32768 3003 12259 = true := by
  decide +kernel

private theorem piece6 :
    scanTo gLn gLd gHn gHd gB 0 5 2 24259 65535 32768 3003 18259 = true := by
  decide +kernel

private theorem piece7 :
    scanTo gLn gLd gHn gHd gB 0 5 2 30259 65535 32768 3003 24259 = true := by
  decide +kernel

private theorem piece8 :
    scanTo gLn gLd gHn gHd gB 0 5 2 36259 65535 32768 3003 30259 = true := by
  decide +kernel

private theorem piece9 :
    scanTo gLn gLd gHn gHd gB 0 5 2 42259 65535 32768 3003 36259 = true := by
  decide +kernel

private theorem piece10 :
    scanTo gLn gLd gHn gHd gB 0 5 2 48259 65535 32768 3003 42259 = true := by
  decide +kernel

private theorem piece11 :
    scanTo gLn gLd gHn gHd gB 0 5 2 54259 65535 32768 3003 48259 = true := by
  decide +kernel

private theorem piece12 :
    scanTo gLn gLd gHn gHd gB 0 5 2 60259 65535 32768 3003 54259 = true := by
  decide +kernel

private theorem piece13 :
    scanTo gLn gLd gHn gHd gB 0 7 2 66259 65535 32768 3003 60259 = true := by
  decide +kernel

private theorem piece14 :
    scanTo gLn gLd gHn gHd gB 0 7 2 72259 65535 32768 3003 66259 = true := by
  decide +kernel

private theorem piece15 :
    scanTo gLn gLd gHn gHd gB 0 7 2 78259 65535 32768 3003 72259 = true := by
  decide +kernel

private theorem piece16 :
    scanTo gLn gLd gHn gHd gB 0 7 2 84259 65535 32768 3003 78259 = true := by
  decide +kernel

private theorem piece17 :
    scanTo gLn gLd gHn gHd gB 0 7 2 90259 65535 32768 3003 84259 = true := by
  decide +kernel

private theorem piece18 :
    scanTo gLn gLd gHn gHd gB 0 7 2 96259 65535 32768 3003 90259 = true := by
  decide +kernel

private theorem piece19 :
    scanTo gLn gLd gHn gHd gB 0 7 2 102259 65535 32768 3003 96259 = true := by
  decide +kernel

private theorem piece20 :
    scanTo gLn gLd gHn gHd gB 0 7 2 108259 65535 32768 3003 102259 = true := by
  decide +kernel

private theorem piece21 :
    scanTo gLn gLd gHn gHd gB 0 7 2 114259 65535 32768 3003 108259 = true := by
  decide +kernel

private theorem piece22 :
    scanTo gLn gLd gHn gHd gB 0 7 2 120259 65535 32768 3003 114259 = true := by
  decide +kernel

private theorem piece23 :
    scanTo gLn gLd gHn gHd gB 0 7 2 126259 65535 32768 3003 120259 = true := by
  decide +kernel

private theorem piece24 :
    scanTo gLn gLd gHn gHd gB 0 7 2 131073 65535 32768 2410 126259 = true := by
  decide +kernel

private theorem piece25 :
    search gLn gLd gHn gHd gB 0 7 true 2 131073 65535 32768 = true := by
  decide +kernel

private theorem piece26 :
    scanTo gLn gLd gHn gHd gB 0 5 3 263 255 128 5 259 = true := by
  decide +kernel

private theorem piece27 :
    scanTo gLn gLd gHn gHd gB 0 5 2 6265 67065 33536 3003 265 = true := by
  decide +kernel

private theorem piece28 :
    scanTo gLn gLd gHn gHd gB 0 7 2 12265 67065 33536 3003 6265 = true := by
  decide +kernel

private theorem piece29 :
    scanTo gLn gLd gHn gHd gB 0 7 2 18265 67065 33536 3003 12265 = true := by
  decide +kernel

private theorem piece30 :
    scanTo gLn gLd gHn gHd gB 0 7 2 19163 67065 33536 452 18265 = true := by
  decide +kernel

private theorem piece31 :
    search gLn gLd gHn gHd gB 0 7 true 2 19163 67065 33536 = true := by
  decide +kernel

private theorem piece32 :
    scanTo gLn gLd gHn gHd gB 0 5059 3 271 255 128 6 265 = true := by
  decide +kernel

private theorem piece33 :
    scanTo gLn gLd gHn gHd gB 0 4415 3 281 255 128 8 271 = true := by
  decide +kernel

private theorem piece34 :
    scanTo gLn gLd gHn gHd gB 0 2752 3 293 255 128 9 281 = true := by
  decide +kernel

private theorem piece35 :
    scanTo gLn gLd gHn gHd gB 0 1943 3 317 255 128 15 293 = true := by
  decide +kernel

private theorem piece36 :
    scanTo gLn gLd gHn gHd gB 0 1276 3 349 255 128 19 317 = true := by
  decide +kernel

private theorem piece37 :
    scanTo gLn gLd gHn gHd gB 0 924 3 389 255 128 23 349 = true := by
  decide +kernel

private theorem piece38 :
    scanTo gLn gLd gHn gHd gB 0 723 3 439 255 128 28 389 = true := by
  decide +kernel

private theorem piece39 :
    scanTo gLn gLd gHn gHd gB 0 593 3 499 255 128 33 439 = true := by
  decide +kernel

private theorem piece40 :
    scanTo gLn gLd gHn gHd gB 0 509 3 587 255 128 47 499 = true := by
  decide +kernel

private theorem piece41 :
    scanTo gLn gLd gHn gHd gB 0 312 3 767 255 128 93 587 = true := by
  decide +kernel

private theorem piece42 :
    search gLn gLd gHn gHd gB 0 7 true 3 767 255 128 = true := by
  decide +kernel

private theorem piece43 :
    scanTo gLn gLd gHn gHd gB 0 5 3 97 285 144 41 21 = true := by
  decide +kernel

private theorem piece44 :
    scanTo gLn gLd gHn gHd gB 0 5 2 6099 27645 13824 3003 99 = true := by
  decide +kernel

private theorem piece45 :
    scanTo gLn gLd gHn gHd gB 0 7 2 12099 27645 13824 3003 6099 = true := by
  decide +kernel

private theorem piece46 :
    scanTo gLn gLd gHn gHd gB 0 7 2 18099 27645 13824 3003 12099 = true := by
  decide +kernel

private theorem piece47 :
    scanTo gLn gLd gHn gHd gB 0 7 2 18433 27645 13824 170 18099 = true := by
  decide +kernel

private theorem piece48 :
    search gLn gLd gHn gHd gB 0 7 true 2 18433 27645 13824 = true := by
  decide +kernel

private theorem piece49 :
    scanTo gLn gLd gHn gHd gB 0 1845 3 151 285 144 29 99 = true := by
  decide +kernel

private theorem piece50 :
    scanTo gLn gLd gHn gHd gB 0 258 3 287 285 144 71 151 = true := by
  decide +kernel

private theorem piece51 :
    search gLn gLd gHn gHd gB 0 7 true 3 287 285 144 = true := by
  decide +kernel

private theorem piece52 :
    scanTo gLn gLd gHn gHd gB 0 3108 4 63 15 8 24 21 = true := by
  decide +kernel

private theorem piece53 :
    search gLn gLd gHn gHd gB 0 7 true 4 63 15 8 = true := by
  decide +kernel

private theorem piece54 :
    scanTo gLn gLd gHn gHd gB 0 1554 5 19 3 2 9 7 = true := by
  decide +kernel

private theorem piece55 :
    search gLn gLd gHn gHd gB 0 7 true 5 19 3 2 = true := by
  decide +kernel

private theorem piece56 :
    scanTo gLn gLd gHn gHd gB 0 24 6 11 1 1 6 5 = true := by
  decide +kernel

private theorem piece57 :
    search gLn gLd gHn gHd gB 0 7 true 6 11 1 1 = true := by
  decide +kernel

private theorem node1 : Excl gLn gLd gHn gHd gB 0 2 259 65535 32768 :=
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece3) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece4) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece5) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece6) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece7) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece8) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece9) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece10) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece11) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece12) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece13) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece14) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece15) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece16) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece17) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece18) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece19) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece20) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece21) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece22) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece23) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece24) <|
  excl_of_search hLd hHd (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    piece25

private theorem node2 : Excl gLn gLd gHn gHd gB 0 2 265 67065 33536 :=
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece27) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece28) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece29) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece30) <|
  excl_of_search hLd hHd (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    piece31

private theorem node3 : Excl gLn gLd gHn gHd gB 0 3 19 255 128 :=
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece2) <|
  excl_of_exclMin
      (exclMin_of_peel (slots := 3) (start := 257) (n := 255) (d := 128) hHd (by decide) (by
        decide) (by decide) (by decide) node1) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece26) <|
  excl_of_exclMin
      (exclMin_of_peel (slots := 3) (start := 263) (n := 255) (d := 128) hHd (by decide) (by
        decide) (by decide) (by decide) node2) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece32) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece33) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece34) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece35) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece36) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece37) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece38) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece39) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece40) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece41) <|
  excl_of_search hLd hHd (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    piece42

private theorem node4 : Excl gLn gLd gHn gHd gB 0 2 99 27645 13824 :=
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece44) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece45) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece46) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece47) <|
  excl_of_search hLd hHd (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    piece48

private theorem node5 : Excl gLn gLd gHn gHd gB 0 3 21 285 144 :=
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece43) <|
  excl_of_exclMin
      (exclMin_of_peel (slots := 3) (start := 97) (n := 285) (d := 144) hHd (by decide) (by
        decide) (by decide) (by decide) node4) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece49) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece50) <|
  excl_of_search hLd hHd (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    piece51

private theorem node6 : Excl gLn gLd gHn gHd gB 0 4 7 15 8 :=
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece1) <|
  excl_of_exclMin
      (exclMin_of_peel (slots := 4) (start := 17) (n := 15) (d := 8) hHd (by decide) (by decide)
        (by decide) (by decide) node3) <|
  excl_of_exclMin
      (exclMin_of_peel (slots := 4) (start := 19) (n := 15) (d := 8) hHd (by decide) (by decide)
        (by decide) (by decide) node5) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece52) <|
  excl_of_search hLd hHd (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    piece53

private theorem node7 : Excl gLn gLd gHn gHd gB 0 5 5 3 2 :=
  excl_of_exclMin
      (exclMin_of_peel (slots := 5) (start := 5) (n := 3) (d := 2) hHd (by decide) (by decide)
        (by decide) (by decide) node6) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece54) <|
  excl_of_search hLd hHd (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    piece55

private theorem node8 : Excl gLn gLd gHn gHd gB 0 6 3 1 1 :=
  excl_of_exclMin
      (exclMin_of_peel (slots := 6) (start := 3) (n := 1) (d := 1) hHd (by decide) (by decide)
        (by decide) (by decide) node7) <|
  excl_of_exclMin
      (exclMin_of_scanTo hLd hHd (by decide) (by decide) (by decide) (by decide) piece56) <|
  excl_of_search hLd hHd (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    piece57

/-- The six slot gap. Tool for generated data; no published source was checked; novelty not
verified. -/
theorem excl_six_slots :
    Excl (2 * (3 ^ 43 - 7) * (10 ^ 20 - 1)) ((3 ^ 43 - 1) * 10 ^ 20) (2 * 2 ^ 540)
      ((2 ^ 90 - 1) ^ 6) (3 ^ 43) 0 6 3 1 1 :=
  node8

/-- The searches for a special prime `q` with special exponent 1, 5 and at least 9: the first
factor of the product is `(q + 1) / q`, `(q ^ 6 - 1) / (q ^ 5 (q - 1))` and `q / (q - 1)`; in the
third case the upper end is divided by `1 - q ^ (-10)`. Each search comes with the test that
its first factor is at most the upper end. -/
def mixedOK (Ln Ld B slots q : ℕ) : Bool :=
  decide ((q + 1) * (2 ^ 90 - 1) ^ 6 ≤ 2 * 2 ^ 540 * q) &&
    search Ln Ld (2 * 2 ^ 540) ((2 ^ 90 - 1) ^ 6) B q 40 true slots 3 (q + 1) q &&
    decide ((q ^ 6 - 1) * (2 ^ 90 - 1) ^ 6 ≤ 2 * 2 ^ 540 * (q ^ 5 * (q - 1))) &&
    search Ln Ld (2 * 2 ^ 540) ((2 ^ 90 - 1) ^ 6) B q 40 true slots 3 (q ^ 6 - 1)
      (q ^ 5 * (q - 1)) &&
    decide (q * ((2 ^ 90 - 1) ^ 6 * (q ^ 10 - 1)) ≤ 2 * 2 ^ 540 * q ^ 10 * (q - 1)) &&
    search Ln Ld (2 * 2 ^ 540 * q ^ 10) ((2 ^ 90 - 1) ^ 6 * (q ^ 10 - 1)) B q 40 true slots 3 q
      (q - 1)

/-- Three slots, cutoff `3 ^ 14`, lower end `2 (1 - 3 / (3 ^ 14 - 1))`: every `q` below 257 that
is 1 modulo 4. Tool for generated data; no published source was checked; novelty not verified. -/
theorem mixedOK_three : ∀ q < 257, 5 ≤ q → q % 4 = 1 →
    mixedOK (2 * (3 ^ 14 - 4)) (3 ^ 14 - 1) (3 ^ 14) 3 q = true := by
  decide +kernel

/-- Three slots, no special factor, lower end multiplied by `256 / 257`. Tool for generated data;
no published source was checked; novelty not verified. -/
theorem search_three_large : search (2 * (3 ^ 14 - 4) * 256) ((3 ^ 14 - 1) * 257) (2 * 2 ^ 540)
    ((2 ^ 90 - 1) ^ 6) (3 ^ 14) 0 40 true 3 3 1 1 = true := by
  decide +kernel

/-- Two slots, cutoff 1100, lower end `2 (1 - 4 / 1099)`: every `q` below 17 that is 1 modulo 4.
Tool for generated data; no published source was checked; novelty not verified. -/
theorem mixedOK_two : ∀ q < 17, 5 ≤ q → q % 4 = 1 →
    mixedOK (2 * 1095) 1099 1100 2 q = true := by
  decide +kernel

/-- Two slots, no special factor, lower end multiplied by `16 / 17`. Tool for generated data; no
published source was checked; novelty not verified. -/
theorem search_two_large : search (2 * 1095 * 16) (1099 * 17) (2 * 2 ^ 540)
    ((2 ^ 90 - 1) ^ 6) 1100 0 40 true 2 3 1 1 = true := by
  decide +kernel

end OddPerfect.SevenData

#print axioms OddPerfect.SevenData.excl_six_slots
#print axioms OddPerfect.SevenData.mixedOK_three
#print axioms OddPerfect.SevenData.search_three_large
#print axioms OddPerfect.SevenData.mixedOK_two
#print axioms OddPerfect.SevenData.search_two_large
