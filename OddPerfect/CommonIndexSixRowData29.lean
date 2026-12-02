import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 9377 to 9631 (23 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 9377`. -/
def rowEntry9377 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9377,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 56263, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 4220681471, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 56263, 0), (73, 75017, 0),
    (79, 75017, 0), (83, 1, 0), (89, 468851, 0), (97, 1, 0), (9377, 26378963813, 0),
    (56263, 1, 0)],
    [
    (9377, 56263)])

/-- The entry at `l = 9377` passes the row test (kernel evaluation). -/
theorem rowEntry9377_ok : rowTableCheck (2 ^ 50) [rowEntry9377] = true := by decide +kernel

/-- Rows and edges at `l = 9391`. -/
def rowEntry9391 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9391,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 262949, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 262949, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (9391, 1014229, 0), (1014229, 262949, 0)],
    [
    (9391, 1014229)])

/-- The entry at `l = 9391` passes the row test (kernel evaluation). -/
theorem rowEntry9391_ok : rowTableCheck (2 ^ 50) [rowEntry9391] = true := by decide +kernel

/-- Rows and edges at `l = 9397`. -/
def rowEntry9397 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9397,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 56383, 0), (13, 1, 0), (17, 1, 0), (19, 2119380587, 0),
    (23, 19073974219, 0), (29, 37589, 0), (31, 1, 0), (37, 1, 0), (41, 19073974219, 0),
    (43, 1, 0), (47, 19073974219, 0), (53, 1, 0), (59, 5298366893, 0), (61, 1, 0), (67, 1, 0),
    (71, 1, 0), (73, 1, 0), (79, 2119380587, 0), (83, 1, 0), (89, 1, 0), (97, 3532275919, 0),
    (9397, 3532275919, 0), (37589, 1, 0)],
    [
    (9397, 37589)])

/-- The entry at `l = 9397` passes the row test (kernel evaluation). -/
theorem rowEntry9397_ok : rowTableCheck (2 ^ 50) [rowEntry9397] = true := by decide +kernel

/-- Rows and edges at `l = 9403`. -/
def rowEntry9403 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9403,
    [
    (3, 658211, 0), (5, 1, 0), (7, 282091, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 282091, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (9403, 1, 0), (658211, 1, 0)],
    [
    (3, 658211)])

/-- The entry at `l = 9403` passes the row test (kernel evaluation). -/
theorem rowEntry9403_ok : rowTableCheck (2 ^ 50) [rowEntry9403] = true := by decide +kernel

/-- Rows and edges at `l = 9413`. -/
def rowEntry9413 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9413,
    [
    (3, 2259121, 0), (5, 188261, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 29771718791, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 38277908023, 0),
    (47, 1, 0), (53, 1, 0), (59, 188261, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 527129, 0),
    (79, 1, 0), (83, 1, 0), (89, 677737, 0), (97, 38277908023, 0), (9413, 1, 0), (2259121, 1, 0)],
    [
    (3, 2259121)])

/-- The entry at `l = 9413` passes the row test (kernel evaluation). -/
theorem rowEntry9413_ok : rowTableCheck (2 ^ 50) [rowEntry9413] = true := by decide +kernel

/-- Rows and edges at `l = 9419`. -/
def rowEntry9419 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9419,
    [
    (3, 18839, 0), (5, 18839, 0), (7, 1, 0), (11, 18839, 0), (13, 1, 0), (17, 75353, 0),
    (19, 18839, 0), (23, 1, 0), (29, 1, 0), (31, 18839, 0), (37, 1, 0), (41, 5323355069, 0),
    (43, 1419575167, 0), (47, 18839, 0), (53, 18839, 0), (59, 18839, 0), (61, 1, 0),
    (67, 5323355069, 0), (71, 1, 0), (73, 1, 0), (79, 18839, 0), (83, 1, 0), (89, 1, 0),
    (97, 1, 0), (9419, 75353, 0), (18839, 1, 0)],
    [
    (3, 18839)])

/-- The entry at `l = 9419` passes the row test (kernel evaluation). -/
theorem rowEntry9419_ok : rowTableCheck (2 ^ 50) [rowEntry9419] = true := by decide +kernel

/-- Rows and edges at `l = 9421`. -/
def rowEntry9421 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9421,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 56527, 0),
    (23, 1, 0), (29, 56527, 0), (31, 376841, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 56527, 0), (59, 1, 0), (61, 56527, 0), (67, 376841, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 3259667, 0), (89, 3259667, 0), (97, 1, 0), (9421, 56527, 0), (56527, 1, 0)],
    [
    (9421, 56527)])

/-- The entry at `l = 9421` passes the row test (kernel evaluation). -/
theorem rowEntry9421_ok : rowTableCheck (2 ^ 50) [rowEntry9421] = true := by decide +kernel

/-- Rows and edges at `l = 9431`. -/
def rowEntry9431 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9431,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 339517, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (9431, 339517, 0), (339517, 1, 0)],
    [
    (9431, 339517)])

/-- The entry at `l = 9431` passes the row test (kernel evaluation). -/
theorem rowEntry9431_ok : rowTableCheck (2 ^ 50) [rowEntry9431] = true := by decide +kernel

/-- Rows and edges at `l = 9433`. -/
def rowEntry9433 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9433,
    [
    (3, 94331, 0), (5, 94331, 0), (7, 1, 0), (11, 94331, 0), (13, 56599, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 56599, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 56599, 0), (53, 1, 0), (59, 56599, 0), (61, 56599, 0), (67, 1, 0), (71, 150929, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 94331, 0), (97, 1, 0), (9433, 8542430471, 0),
    (56599, 150929, 0)],
    [
    (9433, 56599)])

/-- The entry at `l = 9433` passes the row test (kernel evaluation). -/
theorem rowEntry9433_ok : rowTableCheck (2 ^ 50) [rowEntry9433] = true := by decide +kernel

/-- Rows and edges at `l = 9437`. -/
def rowEntry9437 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9437,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (9437, 24592823, 0), (24592823, 1, 0)],
    [
    (9437, 24592823)])

/-- The entry at `l = 9437` passes the row test (kernel evaluation). -/
theorem rowEntry9437_ok : rowTableCheck (2 ^ 50) [rowEntry9437] = true := by decide +kernel

/-- Rows and edges at `l = 9439`. -/
def rowEntry9439 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9439,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1019413, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 453073, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1019413, 0), (89, 1, 0), (97, 1, 0), (9439, 171062694953, 0), (377561, 1, 0)],
    [
    (9439, 377561)])

/-- The entry at `l = 9439` passes the row test (kernel evaluation). -/
theorem rowEntry9439_ok : rowTableCheck (2 ^ 50) [rowEntry9439] = true := by decide +kernel

/-- Rows and edges at `l = 9461`. -/
def rowEntry9461 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9461,
    [
    (3, 1, 0), (5, 73701191, 0), (7, 170299, 0), (11, 1, 0), (13, 56767, 0), (17, 1, 0),
    (19, 32224411987, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 56767, 0), (53, 283831, 0), (59, 1, 0), (61, 170299, 0), (67, 1, 0), (71, 283831, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (9461, 1, 0), (56767, 1, 0),
    (170299, 567661, 0), (73701191, 1, 0)],
    [
    (5, 73701191), (7, 170299), (13, 56767)])

/-- The entry at `l = 9461` passes the row test (kernel evaluation). -/
theorem rowEntry9461_ok : rowTableCheck (2 ^ 50) [rowEntry9461] = true := by decide +kernel

/-- Rows and edges at `l = 9463`. -/
def rowEntry9463 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9463,
    [
    (3, 1, 0), (5, 56779, 0), (7, 1, 0), (11, 1, 0), (13, 37853, 0), (17, 56779, 0),
    (19, 37853, 0), (23, 1, 0), (29, 1, 0), (31, 37853, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 37853, 0), (53, 1, 0), (59, 1, 0), (61, 56779, 0), (67, 56779, 0), (71, 851671, 0),
    (73, 1, 0), (79, 56779, 0), (83, 1, 0), (89, 1, 0), (97, 851671, 0), (9463, 37853, 0),
    (37853, 1, 0)],
    [
    (9463, 37853)])

/-- The entry at `l = 9463` passes the row test (kernel evaluation). -/
theorem rowEntry9463_ok : rowTableCheck (2 ^ 50) [rowEntry9463] = true := by decide +kernel

/-- Rows and edges at `l = 9467`. -/
def rowEntry9467 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9467,
    [
    (3, 1, 2), (5, 38473889, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 55457687, 0),
    (19, 1, 0), (23, 1, 0), (29, 473351, 0), (31, 454417, 0), (37, 6494363, 0), (41, 1, 0),
    (43, 64924687, 0), (47, 2972639, 0), (53, 1, 0), (59, 34308409, 0), (61, 1, 0), (67, 1, 0),
    (71, 1306447, 0), (73, 1, 0), (79, 1, 0), (83, 52882663, 0), (89, 1, 0), (97, 1, 0),
    (9467, 1, 0), (454417, 1, 0), (473351, 1, 0), (1306447, 1, 0), (2972639, 1, 0),
    (6494363, 1, 0), (34308409, 1, 0), (38473889, 1, 0), (52882663, 1, 0), (55457687, 1, 0),
    (64924687, 1, 0)],
    [
    (5, 38473889), (17, 55457687), (29, 473351), (31, 454417), (37, 6494363), (43, 64924687),
    (47, 2972639), (59, 34308409), (71, 1306447), (83, 52882663)])

/-- The entry at `l = 9467` passes the row test (kernel evaluation). -/
theorem rowEntry9467_ok : rowTableCheck (2 ^ 50) [rowEntry9467] = true := by decide +kernel

/-- Rows and edges at `l = 9473`. -/
def rowEntry9473 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9473,
    [
    (3, 18947, 0), (5, 1, 0), (7, 18947, 0), (11, 1, 0), (13, 2178791, 0), (17, 18947, 0),
    (19, 284191, 0), (23, 1, 0), (29, 284191, 0), (31, 18947, 0), (37, 18947, 0),
    (41, 5384566877, 0), (43, 18947, 0), (47, 1, 0), (53, 1, 0), (59, 41281553077, 0),
    (61, 1, 0), (67, 18947, 0), (71, 18947, 0), (73, 1, 0), (79, 18947, 0), (83, 1, 0),
    (89, 18947, 0), (97, 18947, 0), (9473, 5384566877, 0), (18947, 1, 0)],
    [
    (3, 18947)])

/-- The entry at `l = 9473` passes the row test (kernel evaluation). -/
theorem rowEntry9473_ok : rowTableCheck (2 ^ 50) [rowEntry9473] = true := by decide +kernel

/-- Rows and edges at `l = 9479`. -/
def rowEntry9479 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9479,
    [
    (3, 2515992013, 0), (5, 18959, 0), (7, 18959, 0), (11, 2156567291, 0), (13, 132707, 0),
    (17, 1437717847, 0), (19, 75833, 0), (23, 18959, 0), (29, 18959, 0), (31, 1, 0), (37, 1, 0),
    (41, 1, 0), (43, 18959, 0), (47, 132707, 0), (53, 1437717847, 0), (59, 1, 0),
    (61, 2156567291, 0), (67, 7052377, 0), (71, 1, 0), (73, 1, 0), (79, 18959, 0),
    (83, 133706015543, 0), (89, 18959, 0), (97, 18959, 0), (9479, 75833, 0), (18959, 132707, 0)],
    [
    (3, 18959)])

/-- The entry at `l = 9479` passes the row test (kernel evaluation). -/
theorem rowEntry9479_ok : rowTableCheck (2 ^ 50) [rowEntry9479] = true := by decide +kernel

/-- Rows and edges at `l = 9587`. -/
def rowEntry9587 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9587,
    [
    (3, 345133, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 345133, 0), (47, 1, 0),
    (53, 76697, 0), (59, 1, 0), (61, 76697, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (9587, 1, 0), (345133, 1, 0)],
    [
    (3, 345133)])

/-- The entry at `l = 9587` passes the row test (kernel evaluation). -/
theorem rowEntry9587_ok : rowTableCheck (2 ^ 50) [rowEntry9587] = true := by decide +kernel

/-- Rows and edges at `l = 9601`. -/
def rowEntry9601 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9601,
    [
    (3, 345637, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 441647, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 441647, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (9601, 441647, 0), (345637, 1, 0)],
    [
    (3, 345637)])

/-- The entry at `l = 9601` passes the row test (kernel evaluation). -/
theorem rowEntry9601_ok : rowTableCheck (2 ^ 50) [rowEntry9601] = true := by decide +kernel

/-- Rows and edges at `l = 9613`. -/
def rowEntry9613 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9613,
    [
    (3, 1, 0), (5, 57679, 0), (7, 1, 0), (11, 1, 0), (13, 38453, 0), (17, 38453, 0),
    (19, 38453, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 2217930587, 0),
    (43, 1, 0), (47, 38453, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 2217930587, 0), (79, 1, 0), (83, 1, 0), (89, 38453, 0), (97, 1, 0), (9613, 38453, 0),
    (38453, 1, 0)],
    [
    (9613, 38453)])

/-- The entry at `l = 9613` passes the row test (kernel evaluation). -/
theorem rowEntry9613_ok : rowTableCheck (2 ^ 50) [rowEntry9613] = true := by decide +kernel

/-- Rows and edges at `l = 9619`. -/
def rowEntry9619 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9619,
    [
    (3, 1731421, 0), (5, 115429, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 115429, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (9619, 1, 0), (1731421, 1, 0)],
    [
    (3, 1731421)])

/-- The entry at `l = 9619` passes the row test (kernel evaluation). -/
theorem rowEntry9619_ok : rowTableCheck (2 ^ 50) [rowEntry9619] = true := by decide +kernel

/-- Rows and edges at `l = 9623`. -/
def rowEntry9623 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9623,
    [
    (3, 2906147, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (9623, 1, 0), (2906147, 1, 0)],
    [
    (3, 2906147)])

/-- The entry at `l = 9623` passes the row test (kernel evaluation). -/
theorem rowEntry9623_ok : rowTableCheck (2 ^ 50) [rowEntry9623] = true := by decide +kernel

/-- Rows and edges at `l = 9629`. -/
def rowEntry9629 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9629,
    [
    (3, 2596248013, 0), (5, 19259, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 19259, 0),
    (19, 19259, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 134807, 0), (41, 1, 0), (43, 1, 0),
    (47, 134807, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 19259, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 19259, 0), (9629, 19259, 0), (19259, 1, 0)],
    [
    (3, 19259)])

/-- The entry at `l = 9629` passes the row test (kernel evaluation). -/
theorem rowEntry9629_ok : rowTableCheck (2 ^ 50) [rowEntry9629] = true := by decide +kernel

/-- Rows and edges at `l = 9631`. -/
def rowEntry9631 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9631,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 154097, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 57787, 0), (29, 154097, 0), (31, 1, 0), (37, 1, 0), (41, 57787, 0), (43, 1, 0),
    (47, 1, 0), (53, 57787, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (9631, 154097, 0), (154097, 1, 0)],
    [
    (9631, 154097)])

/-- The entry at `l = 9631` passes the row test (kernel evaluation). -/
theorem rowEntry9631_ok : rowTableCheck (2 ^ 50) [rowEntry9631] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable29 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry9377, rowEntry9391, rowEntry9397, rowEntry9403, rowEntry9413, rowEntry9419,
    rowEntry9421, rowEntry9431, rowEntry9433, rowEntry9437, rowEntry9439, rowEntry9461,
    rowEntry9463, rowEntry9467, rowEntry9473, rowEntry9479, rowEntry9587, rowEntry9601,
    rowEntry9613, rowEntry9619, rowEntry9623, rowEntry9629, rowEntry9631]

/-- Every entry of `rowTable29` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable29_ok : rowTableCheck (2 ^ 50) rowTable29 = true :=
  rowTableCheck_cons_of rowEntry9377_ok
    (rowTableCheck_cons_of rowEntry9391_ok
    (rowTableCheck_cons_of rowEntry9397_ok
    (rowTableCheck_cons_of rowEntry9403_ok
    (rowTableCheck_cons_of rowEntry9413_ok
    (rowTableCheck_cons_of rowEntry9419_ok
    (rowTableCheck_cons_of rowEntry9421_ok
    (rowTableCheck_cons_of rowEntry9431_ok
    (rowTableCheck_cons_of rowEntry9433_ok
    (rowTableCheck_cons_of rowEntry9437_ok
    (rowTableCheck_cons_of rowEntry9439_ok
    (rowTableCheck_cons_of rowEntry9461_ok
    (rowTableCheck_cons_of rowEntry9463_ok
    (rowTableCheck_cons_of rowEntry9467_ok
    (rowTableCheck_cons_of rowEntry9473_ok
    (rowTableCheck_cons_of rowEntry9479_ok
    (rowTableCheck_cons_of rowEntry9587_ok
    (rowTableCheck_cons_of rowEntry9601_ok
    (rowTableCheck_cons_of rowEntry9613_ok
    (rowTableCheck_cons_of rowEntry9619_ok
    (rowTableCheck_cons_of rowEntry9623_ok
    (rowTableCheck_cons_of rowEntry9629_ok
    (rowTableCheck_cons_of rowEntry9631_ok
    (rowTableCheck_nil _)))))))))))))))))))))))

end OddPerfect.SixData
