import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 5323 to 5521 (26 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 5323`. -/
def rowEntry5323 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5323,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 53231, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 53231, 0), (61, 1, 0), (67, 1, 0), (71, 7079591, 0), (73, 2959589, 0),
    (79, 1628839, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5323, 1, 0), (53231, 1, 0),
    (1628839, 1, 0), (2959589, 1, 0), (7079591, 1, 0)],
    [
    (17, 53231), (59, 53231), (71, 7079591), (73, 2959589), (79, 1628839)])

/-- The entry at `l = 5323` passes the row test (kernel evaluation). -/
theorem rowEntry5323_ok : rowTableCheck (2 ^ 50) [rowEntry5323] = true := by decide +kernel

/-- Rows and edges at `l = 5333`. -/
def rowEntry5333 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5333,
    [
    (3, 10667, 0), (5, 1, 0), (7, 10667, 0), (11, 10667, 0), (13, 1, 0), (17, 682655999, 0),
    (19, 10667, 0), (23, 1, 0), (29, 682655999, 0), (31, 10667, 0), (37, 10667, 0), (41, 1, 0),
    (43, 10667, 0), (47, 10667, 0), (53, 1, 0), (59, 10667, 0), (61, 1, 0), (67, 1, 0),
    (71, 10667, 0), (73, 682655999, 0), (79, 1, 0), (83, 10667, 0), (89, 1, 0), (97, 10667, 0),
    (5333, 10667, 0), (10667, 63997, 0)],
    [
    (3, 10667)])

/-- The entry at `l = 5333` passes the row test (kernel evaluation). -/
theorem rowEntry5333_ok : rowTableCheck (2 ^ 50) [rowEntry5333] = true := by decide +kernel

/-- Rows and edges at `l = 5347`. -/
def rowEntry5347 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5347,
    [
    (3, 3774983, 0), (5, 1, 0), (7, 1, 0), (11, 32083, 0), (13, 32083, 0), (17, 32083, 0),
    (19, 1, 0), (23, 32083, 0), (29, 32083, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 32083, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5347, 1, 0), (3774983, 1, 0)],
    [
    (3, 3774983)])

/-- The entry at `l = 5347` passes the row test (kernel evaluation). -/
theorem rowEntry5347_ok : rowTableCheck (2 ^ 50) [rowEntry5347] = true := by decide +kernel

/-- Rows and edges at `l = 5351`. -/
def rowEntry5351 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5351,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 224743, 0), (17, 1, 0), (19, 1, 0),
    (23, 224743, 0), (29, 1, 0), (31, 171233, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 13484521, 0), (59, 171233, 0), (61, 1, 0), (67, 1, 0), (71, 2450759, 0),
    (73, 620717, 0), (79, 267551, 0), (83, 1, 0), (89, 224743, 0), (97, 1, 0), (5351, 1, 0),
    (171233, 267551, 0), (224743, 1, 0), (267551, 1, 0), (620717, 1, 0), (2450759, 1, 0),
    (13484521, 1, 0)],
    [
    (13, 224743), (23, 224743), (31, 171233), (53, 13484521), (59, 171233), (71, 2450759),
    (73, 620717), (79, 267551), (89, 224743)])

/-- The entry at `l = 5351` passes the row test (kernel evaluation). -/
theorem rowEntry5351_ok : rowTableCheck (2 ^ 50) [rowEntry5351] = true := by decide +kernel

/-- Rows and edges at `l = 5381`. -/
def rowEntry5381 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5381,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 43049, 0), (43, 43049, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 43049, 0), (71, 1, 0), (73, 1, 0), (79, 43049, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (5381, 43049, 0), (43049, 1, 0)],
    [
    (5381, 43049)])

/-- The entry at `l = 5381` passes the row test (kernel evaluation). -/
theorem rowEntry5381_ok : rowTableCheck (2 ^ 50) [rowEntry5381] = true := by decide +kernel

/-- Rows and edges at `l = 5387`. -/
def rowEntry5387 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5387,
    [
    (3, 1, 0), (5, 1, 0), (7, 269351, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 129289, 0), (43, 32323, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 32323, 0), (97, 1, 0), (5387, 129289, 0), (129289, 269351, 0)],
    [
    (5387, 129289)])

/-- The entry at `l = 5387` passes the row test (kernel evaluation). -/
theorem rowEntry5387_ok : rowTableCheck (2 ^ 50) [rowEntry5387] = true := by decide +kernel

/-- Rows and edges at `l = 5393`. -/
def rowEntry5393 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5393,
    [
    (3, 75503, 0), (5, 32359, 0), (7, 1, 0), (11, 32359, 0), (13, 1, 0), (17, 1, 0),
    (19, 32359, 0), (23, 2094177403, 0), (29, 1, 0), (31, 64717, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 32359, 0), (53, 32359, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0),
    (71, 64717, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5393, 1, 0),
    (75503, 1, 0)],
    [
    (3, 75503)])

/-- The entry at `l = 5393` passes the row test (kernel evaluation). -/
theorem rowEntry5393_ok : rowTableCheck (2 ^ 50) [rowEntry5393] = true := by decide +kernel

/-- Rows and edges at `l = 5399`. -/
def rowEntry5399 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5399,
    [
    (3, 10799, 0), (5, 10799, 0), (7, 10799, 0), (11, 10799, 0), (13, 10799, 0), (17, 10799, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 10799, 0), (37, 1, 0), (41, 10799, 0), (43, 1, 0),
    (47, 1, 0), (53, 10799, 0), (59, 10799, 0), (61, 1, 0), (67, 10799, 0), (71, 10799, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 10799, 0), (5399, 1, 0), (10799, 1, 0)],
    [
    (3, 10799)])

/-- The entry at `l = 5399` passes the row test (kernel evaluation). -/
theorem rowEntry5399_ok : rowTableCheck (2 ^ 50) [rowEntry5399] = true := by decide +kernel

/-- Rows and edges at `l = 5407`. -/
def rowEntry5407 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5407,
    [
    (3, 12133309, 0), (5, 1, 0), (7, 32443, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 97327, 0), (29, 1, 0), (31, 32443, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 32443, 0), (59, 32443, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 32443, 0), (83, 32443, 0), (89, 32443, 0), (97, 97327, 0), (5407, 1, 0),
    (12133309, 1, 0)],
    [
    (3, 12133309)])

/-- The entry at `l = 5407` passes the row test (kernel evaluation). -/
theorem rowEntry5407_ok : rowTableCheck (2 ^ 50) [rowEntry5407] = true := by decide +kernel

/-- Rows and edges at `l = 5413`. -/
def rowEntry5413 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5413,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 32479, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 32479, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 194869, 0), (71, 1, 0), (73, 10548562099, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 324781, 0), (5413, 194869, 0), (194869, 1, 0)],
    [
    (5413, 194869)])

/-- The entry at `l = 5413` passes the row test (kernel evaluation). -/
theorem rowEntry5413_ok : rowTableCheck (2 ^ 50) [rowEntry5413] = true := by decide +kernel

/-- Rows and edges at `l = 5417`. -/
def rowEntry5417 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5417,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 790883, 0), (37, 1, 0), (41, 1, 0), (43, 790883, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 790883, 0), (83, 32503, 0),
    (89, 28875307667, 0), (97, 1, 0), (5417, 32503, 0), (32503, 888389, 0)],
    [
    (5417, 32503)])

/-- The entry at `l = 5417` passes the row test (kernel evaluation). -/
theorem rowEntry5417_ok : rowTableCheck (2 ^ 50) [rowEntry5417] = true := by decide +kernel

/-- Rows and edges at `l = 5419`. -/
def rowEntry5419 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5419,
    [
    (3, 65029, 0), (5, 216761, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 216761, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5419, 1, 0), (65029, 1, 0)],
    [
    (3, 65029)])

/-- The entry at `l = 5419` passes the row test (kernel evaluation). -/
theorem rowEntry5419_ok : rowTableCheck (2 ^ 50) [rowEntry5419] = true := by decide +kernel

/-- Rows and edges at `l = 5431`. -/
def rowEntry5431 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5431,
    [
    (3, 1, 0), (5, 217241, 0), (7, 1, 0), (11, 1, 0), (13, 54311, 0), (17, 11798575951, 0),
    (19, 32587, 0), (23, 1, 0), (29, 32587, 0), (31, 32587, 0), (37, 2123792551, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1769832557, 0),
    (73, 65173, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5431, 65173, 0),
    (65173, 1, 0)],
    [
    (5431, 65173)])

/-- The entry at `l = 5431` passes the row test (kernel evaluation). -/
theorem rowEntry5431_ok : rowTableCheck (2 ^ 50) [rowEntry5431] = true := by decide +kernel

/-- Rows and edges at `l = 5437`. -/
def rowEntry5437 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5437,
    [
    (3, 1, 0), (5, 54371, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 86993, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 184859, 0), (41, 25541057807, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 86993, 0), (61, 1, 0), (67, 54371, 0), (71, 1, 0), (73, 1, 0),
    (79, 293599, 0), (83, 184859, 0), (89, 54371, 0), (97, 1, 0), (5437, 1388692854024397, 0),
    (54371, 1, 0)],
    [
    (5437, 54371)])

/-- The entry at `l = 5437` passes the row test (kernel evaluation). -/
theorem rowEntry5437_ok : rowTableCheck (2 ^ 50) [rowEntry5437] = true := by decide +kernel

/-- Rows and edges at `l = 5441`. -/
def rowEntry5441 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5441,
    [
    (3, 10883, 0), (5, 108821, 0), (7, 10883, 0), (11, 32647, 0), (13, 32647, 0), (17, 1, 0),
    (19, 10883, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 10883, 0), (43, 1, 0),
    (47, 38663807592121, 0), (53, 1, 0), (59, 1, 0), (61, 10883, 0), (67, 32647, 0), (71, 1, 0),
    (73, 10883, 0), (79, 10883, 0), (83, 1, 0), (89, 10883, 0), (97, 1, 0), (5441, 10883, 0),
    (10883, 1, 0)],
    [
    (3, 10883)])

/-- The entry at `l = 5441` passes the row test (kernel evaluation). -/
theorem rowEntry5441_ok : rowTableCheck (2 ^ 50) [rowEntry5441] = true := by decide +kernel

/-- Rows and edges at `l = 5443`. -/
def rowEntry5443 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5443,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 21773, 0), (13, 1, 0), (17, 119747, 0), (19, 1, 0),
    (23, 1, 0), (29, 119747, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 21773, 0),
    (53, 21773, 0), (59, 1, 0), (61, 21773, 0), (67, 1, 0), (71, 1, 0), (73, 119747, 0),
    (79, 1, 0), (83, 21773, 0), (89, 1, 0), (97, 1, 0), (5443, 21773, 0), (21773, 1, 0)],
    [
    (5443, 21773)])

/-- The entry at `l = 5443` passes the row test (kernel evaluation). -/
theorem rowEntry5443_ok : rowTableCheck (2 ^ 50) [rowEntry5443] = true := by decide +kernel

/-- Rows and edges at `l = 5449`. -/
def rowEntry5449 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5449,
    [
    (3, 1, 0), (5, 326941, 0), (7, 53127751, 0), (11, 588493, 0), (13, 1, 0), (17, 588493, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 326941, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5449, 1, 0), (326941, 1, 0), (588493, 1, 0),
    (53127751, 1, 0)],
    [
    (5, 326941), (7, 53127751), (11, 588493)])

/-- The entry at `l = 5449` passes the row test (kernel evaluation). -/
theorem rowEntry5449_ok : rowTableCheck (2 ^ 50) [rowEntry5449] = true := by decide +kernel

/-- Rows and edges at `l = 5471`. -/
def rowEntry5471 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5471,
    [
    (3, 11303087, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5471, 1, 0), (11303087, 1, 0)],
    [
    (3, 11303087)])

/-- The entry at `l = 5471` passes the row test (kernel evaluation). -/
theorem rowEntry5471_ok : rowTableCheck (2 ^ 50) [rowEntry5471] = true := by decide +kernel

/-- Rows and edges at `l = 5477`. -/
def rowEntry5477 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5477,
    [
    (3, 1, 0), (5, 328621, 0), (7, 1, 0), (11, 109541, 0), (13, 15598967023, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 131449, 0), (37, 1, 0), (41, 1, 0), (43, 328621, 0),
    (47, 131449, 0), (53, 1, 0), (59, 76679, 0), (61, 1, 0), (67, 142403, 0), (71, 1, 0),
    (73, 109541, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5477, 76679, 0),
    (76679, 328621, 0)],
    [
    (5477, 76679)])

/-- The entry at `l = 5477` passes the row test (kernel evaluation). -/
theorem rowEntry5477_ok : rowTableCheck (2 ^ 50) [rowEntry5477] = true := by decide +kernel

/-- Rows and edges at `l = 5479`. -/
def rowEntry5479 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5479,
    [
    (3, 35887451, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5479, 1, 0), (35887451, 1, 0)],
    [
    (3, 35887451)])

/-- The entry at `l = 5479` passes the row test (kernel evaluation). -/
theorem rowEntry5479_ok : rowTableCheck (2 ^ 50) [rowEntry5479] = true := by decide +kernel

/-- Rows and edges at `l = 5483`. -/
def rowEntry5483 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5483,
    [
    (3, 1, 2), (5, 471539, 0), (7, 1, 0), (11, 1886153, 0), (13, 241253, 0), (17, 15604619, 0),
    (19, 1, 0), (23, 20966993, 0), (29, 328981, 0), (31, 1, 0), (37, 1, 0), (41, 241253, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5483, 1, 0), (241253, 1, 0),
    (328981, 241253, 0), (471539, 1, 0), (1886153, 1, 0), (15604619, 1, 0), (20966993, 1, 0)],
    [
    (5, 471539), (11, 1886153), (13, 241253), (17, 15604619), (23, 20966993), (29, 328981)])

/-- The entry at `l = 5483` passes the row test (kernel evaluation). -/
theorem rowEntry5483_ok : rowTableCheck (2 ^ 50) [rowEntry5483] = true := by decide +kernel

/-- Rows and edges at `l = 5501`. -/
def rowEntry5501 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5501,
    [
    (3, 11003, 0), (5, 1, 0), (7, 3631661183, 0), (11, 1, 0), (13, 1, 0), (17, 11003, 0),
    (19, 11003, 0), (23, 1, 0), (29, 1, 0), (31, 2300056117, 0), (37, 209039, 0), (41, 1, 0),
    (43, 1, 0), (47, 3631661183, 0), (53, 1, 0), (59, 1, 0), (61, 528097, 0), (67, 1, 0),
    (71, 11003, 0), (73, 1, 0), (79, 1, 0), (83, 5810651291, 0), (89, 1, 0), (97, 1, 0),
    (5501, 11003, 0), (11003, 1, 0)],
    [
    (3, 11003)])

/-- The entry at `l = 5501` passes the row test (kernel evaluation). -/
theorem rowEntry5501_ok : rowTableCheck (2 ^ 50) [rowEntry5501] = true := by decide +kernel

/-- Rows and edges at `l = 5503`. -/
def rowEntry5503 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5503,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 22013, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 22013, 0), (43, 22013, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 22013, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5503, 22013, 0), (22013, 1, 0)],
    [
    (5503, 22013)])

/-- The entry at `l = 5503` passes the row test (kernel evaluation). -/
theorem rowEntry5503_ok : rowTableCheck (2 ^ 50) [rowEntry5503] = true := by decide +kernel

/-- Rows and edges at `l = 5507`. -/
def rowEntry5507 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5507,
    [
    (3, 1, 0), (5, 132169, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 132169, 0), (97, 1, 0), (5507, 132169, 0), (132169, 1, 0)],
    [
    (5507, 132169)])

/-- The entry at `l = 5507` passes the row test (kernel evaluation). -/
theorem rowEntry5507_ok : rowTableCheck (2 ^ 50) [rowEntry5507] = true := by decide +kernel

/-- Rows and edges at `l = 5519`. -/
def rowEntry5519 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5519,
    [
    (3, 540863, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 496711, 0), (67, 1, 0), (71, 1, 0), (73, 496711, 0), (79, 1, 0),
    (83, 1, 0), (89, 596053, 0), (97, 1, 0), (5519, 596053, 0), (540863, 1, 0)],
    [
    (3, 540863)])

/-- The entry at `l = 5519` passes the row test (kernel evaluation). -/
theorem rowEntry5519_ok : rowTableCheck (2 ^ 50) [rowEntry5519] = true := by decide +kernel

/-- Rows and edges at `l = 5521`. -/
def rowEntry5521 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5521,
    [
    (3, 23188201, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 154589, 0), (29, 1, 0), (31, 1, 0), (37, 154589, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 88337, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5521, 1, 0), (23188201, 88337, 0)],
    [
    (3, 23188201)])

/-- The entry at `l = 5521` passes the row test (kernel evaluation). -/
theorem rowEntry5521_ok : rowTableCheck (2 ^ 50) [rowEntry5521] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable24 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry5323, rowEntry5333, rowEntry5347, rowEntry5351, rowEntry5381, rowEntry5387,
    rowEntry5393, rowEntry5399, rowEntry5407, rowEntry5413, rowEntry5417, rowEntry5419,
    rowEntry5431, rowEntry5437, rowEntry5441, rowEntry5443, rowEntry5449, rowEntry5471,
    rowEntry5477, rowEntry5479, rowEntry5483, rowEntry5501, rowEntry5503, rowEntry5507,
    rowEntry5519, rowEntry5521]

/-- Every entry of `rowTable24` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable24_ok : rowTableCheck (2 ^ 50) rowTable24 = true :=
  rowTableCheck_cons_of rowEntry5323_ok
    (rowTableCheck_cons_of rowEntry5333_ok
    (rowTableCheck_cons_of rowEntry5347_ok
    (rowTableCheck_cons_of rowEntry5351_ok
    (rowTableCheck_cons_of rowEntry5381_ok
    (rowTableCheck_cons_of rowEntry5387_ok
    (rowTableCheck_cons_of rowEntry5393_ok
    (rowTableCheck_cons_of rowEntry5399_ok
    (rowTableCheck_cons_of rowEntry5407_ok
    (rowTableCheck_cons_of rowEntry5413_ok
    (rowTableCheck_cons_of rowEntry5417_ok
    (rowTableCheck_cons_of rowEntry5419_ok
    (rowTableCheck_cons_of rowEntry5431_ok
    (rowTableCheck_cons_of rowEntry5437_ok
    (rowTableCheck_cons_of rowEntry5441_ok
    (rowTableCheck_cons_of rowEntry5443_ok
    (rowTableCheck_cons_of rowEntry5449_ok
    (rowTableCheck_cons_of rowEntry5471_ok
    (rowTableCheck_cons_of rowEntry5477_ok
    (rowTableCheck_cons_of rowEntry5479_ok
    (rowTableCheck_cons_of rowEntry5483_ok
    (rowTableCheck_cons_of rowEntry5501_ok
    (rowTableCheck_cons_of rowEntry5503_ok
    (rowTableCheck_cons_of rowEntry5507_ok
    (rowTableCheck_cons_of rowEntry5519_ok
    (rowTableCheck_cons_of rowEntry5521_ok
    (rowTableCheck_nil _))))))))))))))))))))))))))

end OddPerfect.SixData
