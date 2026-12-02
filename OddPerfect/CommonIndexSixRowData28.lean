import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 6163 to 9371 (21 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 6163`. -/
def rowEntry6163 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6163,
    [
    (3, 1, 2), (5, 61631, 0), (7, 1, 2), (11, 11648071, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 61631, 0), (29, 1, 0), (31, 36979, 0), (37, 36979, 0), (41, 17638507, 0),
    (43, 61631, 0), (47, 1, 0), (53, 1, 0), (59, 1614707, 0), (61, 36979, 0), (67, 1, 0),
    (71, 258847, 0), (73, 1, 0), (79, 1, 0), (83, 591649, 0), (89, 468389, 0), (97, 36979, 0),
    (6163, 1, 0), (36979, 1, 0), (61631, 1, 0), (258847, 1, 0), (468389, 1, 0), (591649, 1, 0),
    (1614707, 1, 0), (11648071, 1, 0), (17638507, 1, 0)],
    [
    (5, 61631), (11, 11648071), (23, 61631), (31, 36979), (37, 36979), (41, 17638507),
    (43, 61631), (59, 1614707), (61, 36979), (71, 258847), (83, 591649), (89, 468389),
    (97, 36979)])

/-- The entry at `l = 6163` passes the row test (kernel evaluation). -/
theorem rowEntry6163_ok : rowTableCheck (2 ^ 50) [rowEntry6163] = true := by decide +kernel

/-- Rows and edges at `l = 6173`. -/
def rowEntry6173 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6173,
    [
    (3, 12347, 0), (5, 37039, 0), (7, 12347, 0), (11, 2743738003, 0), (13, 914628719, 0),
    (17, 1, 0), (19, 1, 0), (23, 12347, 0), (29, 26066578949, 0), (31, 74077, 0),
    (37, 26066578949, 0), (41, 2743738003, 0), (43, 1, 0), (47, 12347, 0), (53, 1, 0),
    (59, 1, 0), (61, 12347, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (6173, 12347, 0), (12347, 1, 0)],
    [
    (3, 12347)])

/-- The entry at `l = 6173` passes the row test (kernel evaluation). -/
theorem rowEntry6173_ok : rowTableCheck (2 ^ 50) [rowEntry6173] = true := by decide +kernel

/-- Rows and edges at `l = 6197`. -/
def rowEntry6197 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6197,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 483367, 0), (17, 2280497, 0), (19, 1, 0),
    (23, 11613179, 0), (29, 1, 0), (31, 1, 0), (37, 123941, 0), (41, 3693413, 0),
    (43, 37851277, 0), (47, 607307, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0),
    (71, 309851, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 4362689, 0), (97, 309851, 0),
    (6197, 1, 0), (123941, 1, 0), (309851, 1, 0), (483367, 1, 0), (607307, 1, 0),
    (2280497, 1, 0), (3693413, 1, 0), (4362689, 1, 0), (11613179, 1, 0), (37851277, 1, 0)],
    [
    (13, 483367), (17, 2280497), (23, 11613179), (37, 123941), (41, 3693413), (43, 37851277),
    (47, 607307), (71, 309851), (89, 4362689), (97, 309851)])

/-- The entry at `l = 6197` passes the row test (kernel evaluation). -/
theorem rowEntry6197_ok : rowTableCheck (2 ^ 50) [rowEntry6197] = true := by decide +kernel

/-- Rows and edges at `l = 6199`. -/
def rowEntry6199 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6199,
    [
    (3, 1, 2), (5, 61991, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 4785629, 0),
    (23, 1, 0), (29, 371941, 0), (31, 1, 0), (37, 1512557, 0), (41, 64457203, 0),
    (43, 136379, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 61991, 0), (67, 743881, 0),
    (71, 66763231, 0), (73, 632299, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0),
    (6199, 1, 0), (61991, 136379, 0), (136379, 1, 0), (371941, 743881, 0), (632299, 1, 0),
    (743881, 1, 0), (1512557, 61991, 0), (4785629, 1, 0), (64457203, 1, 0), (66763231, 1, 0)],
    [
    (5, 61991), (19, 4785629), (29, 371941), (37, 1512557), (41, 64457203), (43, 136379),
    (61, 61991), (67, 743881), (71, 66763231), (73, 632299)])

/-- The entry at `l = 6199` passes the row test (kernel evaluation). -/
theorem rowEntry6199_ok : rowTableCheck (2 ^ 50) [rowEntry6199] = true := by decide +kernel

/-- Rows and edges at `l = 9221`. -/
def rowEntry9221 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9221,
    [
    (3, 18443, 0), (5, 1, 0), (7, 18443, 0), (11, 18443, 0), (13, 18443, 0), (17, 18443, 0),
    (19, 18443, 0), (23, 18443, 0), (29, 18443, 0), (31, 18443, 0), (37, 1, 0), (41, 331957, 0),
    (43, 18443, 0), (47, 18443, 0), (53, 18443, 0), (59, 1, 0), (61, 1, 0), (67, 6122282951, 0),
    (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 18443, 0), (97, 1, 0), (9221, 18443, 0),
    (18443, 1, 0)],
    [
    (3, 18443)])

/-- The entry at `l = 9221` passes the row test (kernel evaluation). -/
theorem rowEntry9221_ok : rowTableCheck (2 ^ 50) [rowEntry9221] = true := by decide +kernel

/-- Rows and edges at `l = 9227`. -/
def rowEntry9227 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9227,
    [
    (3, 1, 2), (5, 1, 2), (7, 1513229, 0), (11, 1, 0), (13, 5111759, 0), (17, 1, 0), (19, 1, 0),
    (23, 405989, 0), (29, 63241859, 0), (31, 1457867, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 21646543, 0),
    (79, 1, 0), (83, 71767607, 0), (89, 1, 0), (97, 1, 0), (9227, 1, 0), (405989, 1, 0),
    (1457867, 1, 0), (1513229, 1, 0), (5111759, 1, 0), (21646543, 1, 0), (63241859, 1, 0),
    (71767607, 1, 0)],
    [
    (7, 1513229), (13, 5111759), (23, 405989), (29, 63241859), (31, 1457867), (73, 21646543),
    (83, 71767607)])

/-- The entry at `l = 9227` passes the row test (kernel evaluation). -/
theorem rowEntry9227_ok : rowTableCheck (2 ^ 50) [rowEntry9227] = true := by decide +kernel

/-- Rows and edges at `l = 9239`. -/
def rowEntry9239 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9239,
    [
    (3, 129347, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 129347, 0), (17, 1, 0),
    (19, 129347, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 739121, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 739121, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (9239, 1, 0), (129347, 1, 0)],
    [
    (3, 129347)])

/-- The entry at `l = 9239` passes the row test (kernel evaluation). -/
theorem rowEntry9239_ok : rowTableCheck (2 ^ 50) [rowEntry9239] = true := by decide +kernel

/-- Rows and edges at `l = 9241`. -/
def rowEntry9241 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9241,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (9241, 6154507, 0), (6154507, 1, 0)],
    [
    (9241, 6154507)])

/-- The entry at `l = 9241` passes the row test (kernel evaluation). -/
theorem rowEntry9241_ok : rowTableCheck (2 ^ 50) [rowEntry9241] = true := by decide +kernel

/-- Rows and edges at `l = 9257`. -/
def rowEntry9257 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9257,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 12496951, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 12496951, 0), (9257, 333253, 0), (333253, 1, 0)],
    [
    (9257, 333253)])

/-- The entry at `l = 9257` passes the row test (kernel evaluation). -/
theorem rowEntry9257_ok : rowTableCheck (2 ^ 50) [rowEntry9257] = true := by decide +kernel

/-- Rows and edges at `l = 9277`. -/
def rowEntry9277 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9277,
    [
    (3, 1, 0), (5, 1, 0), (7, 723607, 0), (11, 1, 0), (13, 55663, 0), (17, 1, 0),
    (19, 166987, 0), (23, 166987, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 723607, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 55663, 0), (79, 55663, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (9277, 55663, 0),
    (55663, 1, 0)],
    [
    (9277, 55663)])

/-- The entry at `l = 9277` passes the row test (kernel evaluation). -/
theorem rowEntry9277_ok : rowTableCheck (2 ^ 50) [rowEntry9277] = true := by decide +kernel

/-- Rows and edges at `l = 9281`. -/
def rowEntry9281 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9281,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 111373, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 111373, 0), (71, 111373, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (9281, 111373, 0), (111373, 1, 0)],
    [
    (9281, 111373)])

/-- The entry at `l = 9281` passes the row test (kernel evaluation). -/
theorem rowEntry9281_ok : rowTableCheck (2 ^ 50) [rowEntry9281] = true := by decide +kernel

/-- Rows and edges at `l = 9283`. -/
def rowEntry9283 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9283,
    [
    (3, 1, 0), (5, 92831, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 31023099059, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 612679, 0), (59, 1, 0), (61, 1, 0), (67, 612679, 0), (71, 1, 0), (73, 92831, 0),
    (79, 92831, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (9283, 334189, 0), (334189, 1, 0)],
    [
    (9283, 334189)])

/-- The entry at `l = 9283` passes the row test (kernel evaluation). -/
theorem rowEntry9283_ok : rowTableCheck (2 ^ 50) [rowEntry9283] = true := by decide +kernel

/-- Rows and edges at `l = 9293`. -/
def rowEntry9293 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9293,
    [
    (3, 18587, 0), (5, 1, 0), (7, 1, 0), (11, 18587, 0), (13, 18587, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 520409, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 18587, 0),
    (53, 18587, 0), (59, 5527346299, 0), (61, 1, 0), (67, 18587, 0), (71, 5527346299, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 520409, 0), (9293, 18587, 0),
    (18587, 1, 0)],
    [
    (3, 18587)])

/-- The entry at `l = 9293` passes the row test (kernel evaluation). -/
theorem rowEntry9293_ok : rowTableCheck (2 ^ 50) [rowEntry9293] = true := by decide +kernel

/-- Rows and edges at `l = 9311`. -/
def rowEntry9311 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9311,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 2309129, 0), (13, 74489, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 111733, 0), (41, 111733, 0), (43, 74489, 0),
    (47, 1, 0), (53, 111733, 0), (59, 111733, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (9311, 1290020316269, 0), (558661, 1, 0)],
    [
    (9311, 558661)])

/-- The entry at `l = 9311` passes the row test (kernel evaluation). -/
theorem rowEntry9311_ok : rowTableCheck (2 ^ 50) [rowEntry9311] = true := by decide +kernel

/-- Rows and edges at `l = 9319`. -/
def rowEntry9319 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9319,
    [
    (3, 1, 0), (5, 391399, 0), (7, 37277, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 316847, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 37277, 0),
    (53, 1, 0), (59, 37277, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 316847, 0), (79, 1, 0),
    (83, 391399, 0), (89, 1, 0), (97, 1, 0), (9319, 37277, 0), (37277, 1, 0)],
    [
    (9319, 37277)])

/-- The entry at `l = 9319` passes the row test (kernel evaluation). -/
theorem rowEntry9319_ok : rowTableCheck (2 ^ 50) [rowEntry9319] = true := by decide +kernel

/-- Rows and edges at `l = 9323`. -/
def rowEntry9323 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9323,
    [
    (3, 160626433151, 0), (5, 1, 0), (7, 1, 0), (11, 1230637, 0), (13, 130523, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1230637, 0), (53, 1, 0), (59, 223753, 0), (61, 223753, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (9323, 1, 0), (130523, 1, 0)],
    [
    (3, 130523)])

/-- The entry at `l = 9323` passes the row test (kernel evaluation). -/
theorem rowEntry9323_ok : rowTableCheck (2 ^ 50) [rowEntry9323] = true := by decide +kernel

/-- Rows and edges at `l = 9337`. -/
def rowEntry9337 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9337,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 515122291, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 93371, 0), (59, 1, 0), (61, 1, 0), (67, 515122291, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (9337, 93371, 0), (93371, 1, 0)],
    [
    (9337, 93371)])

/-- The entry at `l = 9337` passes the row test (kernel evaluation). -/
theorem rowEntry9337_ok : rowTableCheck (2 ^ 50) [rowEntry9337] = true := by decide +kernel

/-- Rows and edges at `l = 9341`. -/
def rowEntry9341 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9341,
    [
    (3, 1, 0), (5, 1, 0), (7, 1363787, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 74729, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 74729, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1363787, 0), (97, 1, 0), (9341, 10331147, 0), (10331147, 1, 0)],
    [
    (9341, 10331147)])

/-- The entry at `l = 9341` passes the row test (kernel evaluation). -/
theorem rowEntry9341_ok : rowTableCheck (2 ^ 50) [rowEntry9341] = true := by decide +kernel

/-- Rows and edges at `l = 9343`. -/
def rowEntry9343 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9343,
    [
    (3, 1, 0), (5, 1177219, 0), (7, 149489, 0), (11, 224233, 0), (13, 1, 0), (17, 1, 0),
    (19, 149489, 0), (23, 1, 0), (29, 1, 0), (31, 149489, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 149489, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 224233, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (9343, 1, 0), (149489, 1, 0),
    (224233, 1, 0), (1177219, 1, 0)],
    [
    (5, 1177219), (7, 149489), (11, 224233)])

/-- The entry at `l = 9343` passes the row test (kernel evaluation). -/
theorem rowEntry9343_ok : rowTableCheck (2 ^ 50) [rowEntry9343] = true := by decide +kernel

/-- Rows and edges at `l = 9349`. -/
def rowEntry9349 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9349,
    [
    (3, 1, 0), (5, 1, 0), (7, 93491, 0), (11, 1, 0), (13, 1, 0), (17, 93491, 0), (19, 37397, 0),
    (23, 93491, 0), (29, 93491, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 37397, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (9349, 3496282927, 0), (37397, 1, 0)],
    [
    (9349, 37397)])

/-- The entry at `l = 9349` passes the row test (kernel evaluation). -/
theorem rowEntry9349_ok : rowTableCheck (2 ^ 50) [rowEntry9349] = true := by decide +kernel

/-- Rows and edges at `l = 9371`. -/
def rowEntry9371 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9371,
    [
    (3, 18743, 0), (5, 1, 0), (7, 1, 0), (11, 18743, 0), (13, 18743, 0), (17, 18743, 0),
    (19, 1, 0), (23, 18743, 0), (29, 18743, 0), (31, 1, 0), (37, 18743, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 18743, 0), (61, 18743, 0), (67, 18743, 0),
    (71, 18743, 0), (73, 18743, 0), (79, 1, 0), (83, 1, 0), (89, 18743, 0), (97, 18743, 0),
    (9371, 1, 0), (18743, 1, 0)],
    [
    (3, 18743)])

/-- The entry at `l = 9371` passes the row test (kernel evaluation). -/
theorem rowEntry9371_ok : rowTableCheck (2 ^ 50) [rowEntry9371] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable28 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry6163, rowEntry6173, rowEntry6197, rowEntry6199, rowEntry9221, rowEntry9227,
    rowEntry9239, rowEntry9241, rowEntry9257, rowEntry9277, rowEntry9281, rowEntry9283,
    rowEntry9293, rowEntry9311, rowEntry9319, rowEntry9323, rowEntry9337, rowEntry9341,
    rowEntry9343, rowEntry9349, rowEntry9371]

/-- Every entry of `rowTable28` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable28_ok : rowTableCheck (2 ^ 50) rowTable28 = true :=
  rowTableCheck_cons_of rowEntry6163_ok
    (rowTableCheck_cons_of rowEntry6173_ok
    (rowTableCheck_cons_of rowEntry6197_ok
    (rowTableCheck_cons_of rowEntry6199_ok
    (rowTableCheck_cons_of rowEntry9221_ok
    (rowTableCheck_cons_of rowEntry9227_ok
    (rowTableCheck_cons_of rowEntry9239_ok
    (rowTableCheck_cons_of rowEntry9241_ok
    (rowTableCheck_cons_of rowEntry9257_ok
    (rowTableCheck_cons_of rowEntry9277_ok
    (rowTableCheck_cons_of rowEntry9281_ok
    (rowTableCheck_cons_of rowEntry9283_ok
    (rowTableCheck_cons_of rowEntry9293_ok
    (rowTableCheck_cons_of rowEntry9311_ok
    (rowTableCheck_cons_of rowEntry9319_ok
    (rowTableCheck_cons_of rowEntry9323_ok
    (rowTableCheck_cons_of rowEntry9337_ok
    (rowTableCheck_cons_of rowEntry9341_ok
    (rowTableCheck_cons_of rowEntry9343_ok
    (rowTableCheck_cons_of rowEntry9349_ok
    (rowTableCheck_cons_of rowEntry9371_ok
    (rowTableCheck_nil _)))))))))))))))))))))

end OddPerfect.SixData
