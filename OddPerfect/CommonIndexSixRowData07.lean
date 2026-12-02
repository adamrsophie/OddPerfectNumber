import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 1523 to 1697 (25 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 1523`. -/
def rowEntry1523 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1523,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (1523, 91381, 0), (91381, 1, 0)],
    [
    (1523, 91381)])

/-- The entry at `l = 1523` passes the row test (kernel evaluation). -/
theorem rowEntry1523_ok : rowTableCheck (2 ^ 50) [rowEntry1523] = true := by decide +kernel

/-- Rows and edges at `l = 1531`. -/
def rowEntry1531 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1531,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 9187, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 9187, 0), (41, 1, 0), (43, 1, 0), (47, 9187, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 9187, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1531, 422557, 0), (422557, 9187, 0)],
    [
    (1531, 422557)])

/-- The entry at `l = 1531` passes the row test (kernel evaluation). -/
theorem rowEntry1531_ok : rowTableCheck (2 ^ 50) [rowEntry1531] = true := by decide +kernel

/-- Rows and edges at `l = 1543`. -/
def rowEntry1543 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1543,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 6173, 0), (29, 6173, 0), (31, 6173, 0), (37, 1, 0), (41, 6173, 0), (43, 6173, 0),
    (47, 6173, 0), (53, 1, 0), (59, 1, 0), (61, 6173, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 6173, 0), (83, 1, 0), (89, 6173, 0), (97, 1, 0), (1543, 6173, 0), (6173, 1, 0)],
    [
    (1543, 6173)])

/-- The entry at `l = 1543` passes the row test (kernel evaluation). -/
theorem rowEntry1543_ok : rowTableCheck (2 ^ 50) [rowEntry1543] = true := by decide +kernel

/-- Rows and edges at `l = 1549`. -/
def rowEntry1549 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1549,
    [
    (3, 74353, 0), (5, 1, 0), (7, 6197, 0), (11, 6197, 0), (13, 1, 0), (17, 6197, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 6197, 0), (37, 650581, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 6197, 0), (67, 6197, 0), (71, 74353, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 650581, 0), (97, 1, 0), (1549, 6197, 0), (6197, 1, 0)],
    [
    (1549, 6197)])

/-- The entry at `l = 1549` passes the row test (kernel evaluation). -/
theorem rowEntry1549_ok : rowTableCheck (2 ^ 50) [rowEntry1549] = true := by decide +kernel

/-- Rows and edges at `l = 1553`. -/
def rowEntry1553 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1553,
    [
    (3, 18637, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1910273863, 0), (41, 1, 0), (43, 1, 0),
    (47, 9319, 0), (53, 1, 0), (59, 1, 0), (61, 9319, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1553, 9319, 0), (9319, 102499, 0)],
    [
    (1553, 9319)])

/-- The entry at `l = 1553` passes the row test (kernel evaluation). -/
theorem rowEntry1553_ok : rowTableCheck (2 ^ 50) [rowEntry1553] = true := by decide +kernel

/-- Rows and edges at `l = 1559`. -/
def rowEntry1559 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1559,
    [
    (3, 3119, 0), (5, 3119, 0), (7, 1, 0), (11, 213954043, 0), (13, 3119, 0), (17, 3119, 0),
    (19, 3119, 0), (23, 3119, 0), (29, 3119, 0), (31, 1, 0), (37, 3119, 0), (41, 12473, 0),
    (43, 59243, 0), (47, 12473, 0), (53, 68597, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0),
    (71, 3119, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 3119, 0), (97, 1, 0),
    (1559, 12473, 0), (3119, 59243, 0)],
    [
    (3, 3119)])

/-- The entry at `l = 1559` passes the row test (kernel evaluation). -/
theorem rowEntry1559_ok : rowTableCheck (2 ^ 50) [rowEntry1559] = true := by decide +kernel

/-- Rows and edges at `l = 1567`. -/
def rowEntry1567 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1567,
    [
    (3, 15671, 0), (5, 6269, 0), (7, 15671, 0), (11, 1, 0), (13, 6269, 0), (17, 235761419, 0),
    (19, 15671, 0), (23, 569770603, 0), (29, 9403, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 6269, 0), (53, 6269, 0), (59, 6269, 0), (61, 569770603, 0), (67, 1, 0),
    (71, 235761419, 0), (73, 15671, 0), (79, 1, 0), (83, 1, 0), (89, 90887, 0), (97, 6269, 0),
    (1567, 157182637, 0), (6269, 1, 0)],
    [
    (1567, 6269)])

/-- The entry at `l = 1567` passes the row test (kernel evaluation). -/
theorem rowEntry1567_ok : rowTableCheck (2 ^ 50) [rowEntry1567] = true := by decide +kernel

/-- Rows and edges at `l = 1571`. -/
def rowEntry1571 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1571,
    [
    (3, 1, 0), (5, 1, 0), (7, 355438751, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 12569, 0), (41, 1, 0), (43, 12569, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 28279, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 12569, 0), (89, 12569, 0), (97, 1, 0), (1571, 12569, 0), (12569, 28279, 0)],
    [
    (1571, 12569)])

/-- The entry at `l = 1571` passes the row test (kernel evaluation). -/
theorem rowEntry1571_ok : rowTableCheck (2 ^ 50) [rowEntry1571] = true := by decide +kernel

/-- Rows and edges at `l = 1579`. -/
def rowEntry1579 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1579,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 6317, 0), (13, 1, 0), (17, 1, 0), (19, 6317, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 6317, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 6317, 0), (61, 1, 0), (67, 6317, 0), (71, 1, 0), (73, 1, 0), (79, 6317, 0),
    (83, 1, 0), (89, 6317, 0), (97, 1, 0), (1579, 6317, 0), (6317, 1, 0)],
    [
    (1579, 6317)])

/-- The entry at `l = 1579` passes the row test (kernel evaluation). -/
theorem rowEntry1579_ok : rowTableCheck (2 ^ 50) [rowEntry1579] = true := by decide +kernel

/-- Rows and edges at `l = 1583`. -/
def rowEntry1583 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1583,
    [
    (3, 3167, 0), (5, 1, 0), (7, 3167, 0), (11, 3167, 0), (13, 1, 0), (17, 1, 0), (19, 3167, 0),
    (23, 1, 0), (29, 3167, 0), (31, 1, 0), (37, 1, 0), (41, 701873707, 0), (43, 3167, 0),
    (47, 1, 0), (53, 3167, 0), (59, 3167, 0), (61, 3167, 0), (67, 3167, 0), (71, 1, 0),
    (73, 1, 0), (79, 3167, 0), (83, 3167, 0), (89, 1, 0), (97, 1, 0), (1583, 221621, 0),
    (3167, 1, 0)],
    [
    (3, 3167)])

/-- The entry at `l = 1583` passes the row test (kernel evaluation). -/
theorem rowEntry1583_ok : rowTableCheck (2 ^ 50) [rowEntry1583] = true := by decide +kernel

/-- Rows and edges at `l = 1597`. -/
def rowEntry1597 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1597,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 102038719, 0), (13, 1, 0), (17, 57493, 0),
    (19, 6389, 0), (23, 367322777, 0), (29, 6389, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 15971, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 6389, 0), (79, 1, 0), (83, 6389, 0), (89, 1, 0), (97, 1, 0), (1597, 6389, 0),
    (6389, 1, 0)],
    [
    (1597, 6389)])

/-- The entry at `l = 1597` passes the row test (kernel evaluation). -/
theorem rowEntry1597_ok : rowTableCheck (2 ^ 50) [rowEntry1597] = true := by decide +kernel

/-- Rows and edges at `l = 1601`. -/
def rowEntry1601 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1601,
    [
    (3, 3203, 0), (5, 1, 0), (7, 1, 0), (11, 41027227, 0), (13, 1, 0), (17, 12809, 0),
    (19, 1, 0), (23, 1, 0), (29, 41027227, 0), (31, 1, 0), (37, 3203, 0), (41, 3203, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 12809, 0), (67, 1, 0), (71, 1, 0),
    (73, 3203, 0), (79, 3203, 0), (83, 1, 0), (89, 3203, 0), (97, 3203, 0), (1601, 3203, 0),
    (3203, 1, 0)],
    [
    (3, 3203)])

/-- The entry at `l = 1601` passes the row test (kernel evaluation). -/
theorem rowEntry1601_ok : rowTableCheck (2 ^ 50) [rowEntry1601] = true := by decide +kernel

/-- Rows and edges at `l = 1607`. -/
def rowEntry1607 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1607,
    [
    (3, 38569, 0), (5, 38569, 0), (7, 1, 0), (11, 9643, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 9643, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 9643, 0), (89, 1, 0), (97, 1, 0), (1607, 1, 0), (38569, 1, 0)],
    [
    (3, 38569)])

/-- The entry at `l = 1607` passes the row test (kernel evaluation). -/
theorem rowEntry1607_ok : rowTableCheck (2 ^ 50) [rowEntry1607] = true := by decide +kernel

/-- Rows and edges at `l = 1609`. -/
def rowEntry1609 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1609,
    [
    (3, 93323, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 16091, 0), (19, 1, 0),
    (23, 16091, 0), (29, 93323, 0), (31, 1, 0), (37, 16091, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1609, 1, 0), (93323, 1, 0)],
    [
    (3, 93323)])

/-- The entry at `l = 1609` passes the row test (kernel evaluation). -/
theorem rowEntry1609_ok : rowTableCheck (2 ^ 50) [rowEntry1609] = true := by decide +kernel

/-- Rows and edges at `l = 1613`. -/
def rowEntry1613 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1613,
    [
    (3, 38713, 0), (5, 1, 0), (7, 1, 0), (11, 9679, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 9679, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 9679, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1613, 374703127, 0), (9679, 38713, 0)],
    [
    (1613, 9679)])

/-- The entry at `l = 1613` passes the row test (kernel evaluation). -/
theorem rowEntry1613_ok : rowTableCheck (2 ^ 50) [rowEntry1613] = true := by decide +kernel

/-- Rows and edges at `l = 1619`. -/
def rowEntry1619 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1619,
    [
    (3, 100379, 0), (5, 32381, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 12953, 0), (47, 12953, 0),
    (53, 1, 0), (59, 32381, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 12953, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1619, 1, 0), (100379, 1, 0)],
    [
    (3, 100379)])

/-- The entry at `l = 1619` passes the row test (kernel evaluation). -/
theorem rowEntry1619_ok : rowTableCheck (2 ^ 50) [rowEntry1619] = true := by decide +kernel

/-- Rows and edges at `l = 1621`. -/
def rowEntry1621 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1621,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (1621, 29179, 0), (29179, 1, 0)],
    [
    (1621, 29179)])

/-- The entry at `l = 1621` passes the row test (kernel evaluation). -/
theorem rowEntry1621_ok : rowTableCheck (2 ^ 50) [rowEntry1621] = true := by decide +kernel

/-- Rows and edges at `l = 1627`. -/
def rowEntry1627 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1627,
    [
    (3, 1, 0), (5, 1, 2), (7, 1, 2), (11, 1519619, 0), (13, 1, 2), (17, 1, 2), (19, 1083583, 0),
    (23, 1, 2), (29, 74843, 0), (31, 1, 2), (37, 468577, 0), (41, 1, 2), (43, 1, 2),
    (47, 195241, 0), (53, 1, 2), (59, 29287, 0), (61, 1230013, 0), (67, 1, 2), (71, 1, 2),
    (73, 1, 2), (79, 1, 2), (83, 1, 2), (89, 1, 2), (97, 22654349, 0), (1627, 1, 0),
    (29287, 1, 0), (74843, 1, 0), (195241, 1, 0), (468577, 1, 0), (1083583, 1, 0),
    (1230013, 1, 0), (1519619, 1, 0), (22654349, 1, 0)],
    [
    (11, 1519619), (19, 1083583), (29, 74843), (37, 468577), (47, 195241), (59, 29287),
    (61, 1230013), (97, 22654349)])

/-- The entry at `l = 1627` passes the row test (kernel evaluation). -/
theorem rowEntry1627_ok : rowTableCheck (2 ^ 50) [rowEntry1627] = true := by decide +kernel

/-- Rows and edges at `l = 1637`. -/
def rowEntry1637 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1637,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 176797, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 62207, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 62207, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 176797, 0), (89, 1, 0), (97, 1, 0), (1637, 2897491, 0), (2897491, 1, 0)],
    [
    (1637, 2897491)])

/-- The entry at `l = 1637` passes the row test (kernel evaluation). -/
theorem rowEntry1637_ok : rowTableCheck (2 ^ 50) [rowEntry1637] = true := by decide +kernel

/-- Rows and edges at `l = 1657`. -/
def rowEntry1657 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1657,
    [
    (3, 1, 2), (5, 1, 2), (7, 39769, 0), (11, 1, 0), (13, 1, 0), (17, 6926261, 0),
    (19, 75509491, 0), (23, 4235293, 0), (29, 1, 0), (31, 225353, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 15923771, 0), (53, 1, 0), (59, 79537, 0), (61, 165701, 0), (67, 1, 0),
    (71, 26513, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 49711, 0), (1657, 1, 0),
    (26513, 1, 0), (39769, 1, 0), (49711, 1, 0), (79537, 1, 0), (165701, 1, 0),
    (225353, 26513, 0), (4235293, 1, 0), (6926261, 1, 0), (15923771, 1, 0), (75509491, 1, 0)],
    [
    (7, 39769), (17, 6926261), (19, 75509491), (23, 4235293), (31, 225353), (47, 15923771),
    (59, 79537), (61, 165701), (71, 26513), (97, 49711)])

/-- The entry at `l = 1657` passes the row test (kernel evaluation). -/
theorem rowEntry1657_ok : rowTableCheck (2 ^ 50) [rowEntry1657] = true := by decide +kernel

/-- Rows and edges at `l = 1663`. -/
def rowEntry1663 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1663,
    [
    (3, 1, 0), (5, 49891, 0), (7, 219517, 0), (11, 5520241731313, 0), (13, 219517, 0),
    (17, 1, 0), (19, 1, 0), (23, 243413311, 0), (29, 1, 0), (31, 829737221, 0), (37, 6653, 0),
    (41, 1, 0), (43, 4380817619, 0), (47, 1, 0), (53, 1, 0), (59, 6653, 0), (61, 1, 0),
    (67, 1, 0), (71, 110646043, 0), (73, 1, 0), (79, 119737, 0), (83, 1, 0), (89, 6653, 0),
    (97, 1, 0), (1663, 6653, 0), (6653, 1, 0)],
    [
    (1663, 6653)])

/-- The entry at `l = 1663` passes the row test (kernel evaluation). -/
theorem rowEntry1663_ok : rowTableCheck (2 ^ 50) [rowEntry1663] = true := by decide +kernel

/-- Rows and edges at `l = 1667`. -/
def rowEntry1667 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1667,
    [
    (3, 1, 0), (5, 90019, 0), (7, 1, 0), (11, 13337, 0), (13, 23339, 0), (17, 90019, 0),
    (19, 1, 0), (23, 63347, 0), (29, 23339, 0), (31, 1, 0), (37, 1, 0), (41, 23339, 0),
    (43, 63347, 0), (47, 63347, 0), (53, 1, 0), (59, 311272243, 0), (61, 1, 0), (67, 13337, 0),
    (71, 1, 0), (73, 1, 0), (79, 844858939, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0),
    (1667, 1180237, 0), (1180237, 1, 0)],
    [
    (1667, 1180237)])

/-- The entry at `l = 1667` passes the row test (kernel evaluation). -/
theorem rowEntry1667_ok : rowTableCheck (2 ^ 50) [rowEntry1667] = true := by decide +kernel

/-- Rows and edges at `l = 1669`. -/
def rowEntry1669 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1669,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 16691, 0), (31, 1, 0), (37, 1, 0), (41, 334304039, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 20029, 0), (79, 1, 0),
    (83, 20029, 0), (89, 1, 0), (97, 1, 0), (1669, 20029, 0), (20029, 1, 0)],
    [
    (1669, 20029)])

/-- The entry at `l = 1669` passes the row test (kernel evaluation). -/
theorem rowEntry1669_ok : rowTableCheck (2 ^ 50) [rowEntry1669] = true := by decide +kernel

/-- Rows and edges at `l = 1693`. -/
def rowEntry1693 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1693,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 10159, 0), (13, 1, 0), (17, 365689, 0), (19, 16931, 0),
    (23, 6680579, 0), (29, 172002029, 0), (31, 19676047, 0), (37, 1, 0), (41, 16931, 0),
    (43, 193003, 0), (47, 38810333, 0), (53, 10159, 0), (59, 63548449, 0), (61, 1, 0),
    (67, 2729117, 0), (71, 1, 0), (73, 10159, 0), (79, 10159, 0), (83, 1, 0), (89, 1, 0),
    (97, 1, 0), (1693, 1, 0), (10159, 1, 0), (16931, 1, 0), (193003, 1, 0), (365689, 1, 0),
    (2729117, 1, 0), (6680579, 1, 0), (19676047, 1, 0), (38810333, 16931, 0), (63548449, 1, 0)],
    [
    (11, 10159), (17, 365689), (19, 16931), (23, 6680579), (29, 10159), (31, 19676047),
    (41, 16931), (43, 193003), (47, 38810333), (53, 10159), (59, 63548449), (67, 2729117),
    (73, 10159), (79, 10159)])

/-- The entry at `l = 1693` passes the row test (kernel evaluation). -/
theorem rowEntry1693_ok : rowTableCheck (2 ^ 50) [rowEntry1693] = true := by decide +kernel

/-- Rows and edges at `l = 1697`. -/
def rowEntry1697 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1697,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 33941, 0), (19, 13577, 0),
    (23, 1, 0), (29, 13577, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 13577, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 81457, 0),
    (83, 33941, 0), (89, 1, 0), (97, 1, 0), (1697, 81457, 0), (81457, 1, 0)],
    [
    (1697, 81457)])

/-- The entry at `l = 1697` passes the row test (kernel evaluation). -/
theorem rowEntry1697_ok : rowTableCheck (2 ^ 50) [rowEntry1697] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable07 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry1523, rowEntry1531, rowEntry1543, rowEntry1549, rowEntry1553, rowEntry1559,
    rowEntry1567, rowEntry1571, rowEntry1579, rowEntry1583, rowEntry1597, rowEntry1601,
    rowEntry1607, rowEntry1609, rowEntry1613, rowEntry1619, rowEntry1621, rowEntry1627,
    rowEntry1637, rowEntry1657, rowEntry1663, rowEntry1667, rowEntry1669, rowEntry1693,
    rowEntry1697]

/-- Every entry of `rowTable07` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable07_ok : rowTableCheck (2 ^ 50) rowTable07 = true :=
  rowTableCheck_cons_of rowEntry1523_ok
    (rowTableCheck_cons_of rowEntry1531_ok
    (rowTableCheck_cons_of rowEntry1543_ok
    (rowTableCheck_cons_of rowEntry1549_ok
    (rowTableCheck_cons_of rowEntry1553_ok
    (rowTableCheck_cons_of rowEntry1559_ok
    (rowTableCheck_cons_of rowEntry1567_ok
    (rowTableCheck_cons_of rowEntry1571_ok
    (rowTableCheck_cons_of rowEntry1579_ok
    (rowTableCheck_cons_of rowEntry1583_ok
    (rowTableCheck_cons_of rowEntry1597_ok
    (rowTableCheck_cons_of rowEntry1601_ok
    (rowTableCheck_cons_of rowEntry1607_ok
    (rowTableCheck_cons_of rowEntry1609_ok
    (rowTableCheck_cons_of rowEntry1613_ok
    (rowTableCheck_cons_of rowEntry1619_ok
    (rowTableCheck_cons_of rowEntry1621_ok
    (rowTableCheck_cons_of rowEntry1627_ok
    (rowTableCheck_cons_of rowEntry1637_ok
    (rowTableCheck_cons_of rowEntry1657_ok
    (rowTableCheck_cons_of rowEntry1663_ok
    (rowTableCheck_cons_of rowEntry1667_ok
    (rowTableCheck_cons_of rowEntry1669_ok
    (rowTableCheck_cons_of rowEntry1693_ok
    (rowTableCheck_cons_of rowEntry1697_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))

end OddPerfect.SixData
