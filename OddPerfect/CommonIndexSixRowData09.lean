import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 1933 to 2141 (29 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 1933`. -/
def rowEntry1933 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1933,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 88919, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 761603, 0),
    (53, 88919, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1933, 761603, 0), (761603, 1, 0)],
    [
    (1933, 761603)])

/-- The entry at `l = 1933` passes the row test (kernel evaluation). -/
theorem rowEntry1933_ok : rowTableCheck (2 ^ 50) [rowEntry1933] = true := by decide +kernel

/-- Rows and edges at `l = 1949`. -/
def rowEntry1949 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1949,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 530129, 0), (31, 261167, 0), (37, 4649655239, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 3453629, 0), (61, 1, 0), (67, 22358929, 0), (71, 1, 0), (73, 8446967, 0),
    (79, 1847653, 0), (83, 132533, 0), (89, 35083, 0), (97, 1, 0), (1949, 1, 0), (35083, 1, 0),
    (132533, 1, 0), (261167, 1, 0), (530129, 35083, 0), (1847653, 1, 0), (3453629, 1, 0),
    (8446967, 1, 0), (22358929, 1, 0)],
    [
    (29, 530129), (31, 261167), (37, 35083), (59, 3453629), (67, 22358929), (73, 8446967),
    (79, 1847653), (83, 132533), (89, 35083)])

/-- The entry at `l = 1949` passes the row test (kernel evaluation). -/
theorem rowEntry1949_ok : rowTableCheck (2 ^ 50) [rowEntry1949] = true := by decide +kernel

/-- Rows and edges at `l = 1951`. -/
def rowEntry1951 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1951,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (1951, 265337, 0), (265337, 1, 0)],
    [
    (1951, 265337)])

/-- The entry at `l = 1951` passes the row test (kernel evaluation). -/
theorem rowEntry1951_ok : rowTableCheck (2 ^ 50) [rowEntry1951] = true := by decide +kernel

/-- Rows and edges at `l = 1973`. -/
def rowEntry1973 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1973,
    [
    (3, 3947, 0), (5, 1, 0), (7, 3947, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 46728533, 0),
    (23, 3947, 0), (29, 11839, 0), (31, 1, 0), (37, 3947, 0), (41, 11839, 0), (43, 3947, 0),
    (47, 3947, 0), (53, 7375351305151, 0), (59, 1, 0), (61, 1, 0), (67, 155752567, 0),
    (71, 3947, 0), (73, 1, 0), (79, 1, 0), (83, 3947, 0), (89, 47353, 0), (97, 1, 0),
    (1973, 3947, 0), (3947, 1, 0)],
    [
    (3, 3947)])

/-- The entry at `l = 1973` passes the row test (kernel evaluation). -/
theorem rowEntry1973_ok : rowTableCheck (2 ^ 50) [rowEntry1973] = true := by decide +kernel

/-- Rows and edges at `l = 1979`. -/
def rowEntry1979 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1979,
    [
    (3, 1, 0), (5, 13298881, 0), (7, 1151779, 0), (11, 1, 0), (13, 1, 0), (17, 25647841, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 47497, 0), (41, 1, 0), (43, 1, 0),
    (47, 47497, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1979, 1, 0), (1151779, 1, 0),
    (13298881, 1, 0), (25647841, 1, 0)],
    [
    (5, 13298881), (7, 1151779), (17, 25647841)])

/-- The entry at `l = 1979` passes the row test (kernel evaluation). -/
theorem rowEntry1979_ok : rowTableCheck (2 ^ 50) [rowEntry1979] = true := by decide +kernel

/-- Rows and edges at `l = 1987`. -/
def rowEntry1987 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1987,
    [
    (3, 1, 0), (5, 79481, 0), (7, 1, 0), (11, 11923, 0), (13, 1, 0), (17, 1, 0), (19, 31793, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 11923, 0), (41, 7949, 0), (43, 31793, 0),
    (47, 79481, 0), (53, 31793, 0), (59, 31793, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 7949, 0), (83, 7949, 0), (89, 1, 0), (97, 1, 0), (1987, 252722557, 0),
    (7949, 1, 0)],
    [
    (1987, 7949)])

/-- The entry at `l = 1987` passes the row test (kernel evaluation). -/
theorem rowEntry1987_ok : rowTableCheck (2 ^ 50) [rowEntry1987] = true := by decide +kernel

/-- Rows and edges at `l = 1993`. -/
def rowEntry1993 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1993,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 11959, 0), (17, 23917, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 23917, 0), (37, 1, 0), (41, 1, 0), (43, 11959, 0), (47, 1, 0),
    (53, 1, 0), (59, 23917, 0), (61, 286023403, 0), (67, 1, 0), (71, 1, 0), (73, 23917, 0),
    (79, 11959, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1993, 23917, 0), (23917, 1, 0)],
    [
    (1993, 23917)])

/-- The entry at `l = 1993` passes the row test (kernel evaluation). -/
theorem rowEntry1993_ok : rowTableCheck (2 ^ 50) [rowEntry1993] = true := by decide +kernel

/-- Rows and edges at `l = 1997`. -/
def rowEntry1997 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1997,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 2624059, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 107839, 0),
    (89, 2624059, 0), (97, 1, 0), (1997, 107839, 0), (107839, 1, 0)],
    [
    (1997, 107839)])

/-- The entry at `l = 1997` passes the row test (kernel evaluation). -/
theorem rowEntry1997_ok : rowTableCheck (2 ^ 50) [rowEntry1997] = true := by decide +kernel

/-- Rows and edges at `l = 1999`. -/
def rowEntry1999 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1999,
    [
    (3, 19991, 0), (5, 1198880261, 0), (7, 19991, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 19991, 0), (59, 1, 0), (61, 295853, 0), (67, 1, 0), (71, 59971, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1999, 295853, 0), (19991, 1, 0)],
    [
    (3, 19991)])

/-- The entry at `l = 1999` passes the row test (kernel evaluation). -/
theorem rowEntry1999_ok : rowTableCheck (2 ^ 50) [rowEntry1999] = true := by decide +kernel

/-- Rows and edges at `l = 2003`. -/
def rowEntry2003 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2003,
    [
    (3, 4007, 0), (5, 1, 0), (7, 4007, 0), (11, 1, 0), (13, 4007, 0), (17, 60091, 0), (19, 1, 0),
    (23, 4007, 0), (29, 4007, 0), (31, 1, 0), (37, 4007, 0), (41, 1, 0), (43, 4007, 0),
    (47, 1, 0), (53, 60091, 0), (59, 4007, 0), (61, 4007, 0), (67, 1, 0), (71, 4007, 0),
    (73, 4007, 0), (79, 4007, 0), (83, 1, 0), (89, 4007, 0), (97, 60091, 0), (2003, 1, 0),
    (4007, 1, 0)],
    [
    (3, 4007)])

/-- The entry at `l = 2003` passes the row test (kernel evaluation). -/
theorem rowEntry2003_ok : rowTableCheck (2 ^ 50) [rowEntry2003] = true := by decide +kernel

/-- Rows and edges at `l = 2011`. -/
def rowEntry2011 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2011,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 116639, 0), (17, 116639, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2011, 201101, 0), (201101, 1, 0)],
    [
    (2011, 201101)])

/-- The entry at `l = 2011` passes the row test (kernel evaluation). -/
theorem rowEntry2011_ok : rowTableCheck (2 ^ 50) [rowEntry2011] = true := by decide +kernel

/-- Rows and edges at `l = 2017`. -/
def rowEntry2017 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2017,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 8069, 0), (53, 8069, 0),
    (59, 8069, 0), (61, 1, 0), (67, 390612221, 0), (71, 1, 0), (73, 1, 0), (79, 8069, 0),
    (83, 1, 0), (89, 1, 0), (97, 8069, 0), (2017, 390612221, 0), (8069, 1, 0)],
    [
    (2017, 8069)])

/-- The entry at `l = 2017` passes the row test (kernel evaluation). -/
theorem rowEntry2017_ok : rowTableCheck (2 ^ 50) [rowEntry2017] = true := by decide +kernel

/-- Rows and edges at `l = 2027`. -/
def rowEntry2027 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2027,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 583777, 0), (17, 16217, 0),
    (19, 4256701, 0), (23, 12163, 0), (29, 3818869, 0), (31, 16217, 0), (37, 11387687, 0),
    (41, 1, 0), (43, 197247371, 0), (47, 16217, 0), (53, 316213, 0), (59, 121621, 0), (61, 1, 0),
    (67, 1, 0), (71, 12163, 0), (73, 1, 0), (79, 16217, 0), (83, 1, 0), (89, 121621, 0),
    (97, 1, 0), (2027, 1, 0), (12163, 4256701, 0), (16217, 12163, 0), (121621, 1, 0),
    (316213, 1, 0), (583777, 1, 0), (3818869, 1, 0), (4256701, 1, 0), (11387687, 197247371, 0)],
    [
    (13, 583777), (17, 16217), (19, 4256701), (23, 12163), (29, 3818869), (31, 16217),
    (37, 11387687), (43, 12163), (47, 16217), (53, 316213), (59, 121621), (71, 12163),
    (79, 16217), (89, 121621)])

/-- The entry at `l = 2027` passes the row test (kernel evaluation). -/
theorem rowEntry2027_ok : rowTableCheck (2 ^ 50) [rowEntry2027] = true := by decide +kernel

/-- Rows and edges at `l = 2029`. -/
def rowEntry2029 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2029,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 8117, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 296457191, 0), (43, 1, 0), (47, 1, 0),
    (53, 36523, 0), (59, 1, 0), (61, 1, 0), (67, 8117, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 8117, 0), (97, 1, 0), (2029, 8117, 0), (8117, 1, 0)],
    [
    (2029, 8117)])

/-- The entry at `l = 2029` passes the row test (kernel evaluation). -/
theorem rowEntry2029_ok : rowTableCheck (2 ^ 50) [rowEntry2029] = true := by decide +kernel

/-- Rows and edges at `l = 2039`. -/
def rowEntry2039 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2039,
    [
    (3, 99809051, 0), (5, 99809051, 0), (7, 4079, 0), (11, 1, 0), (13, 99809051, 0),
    (17, 4079, 0), (19, 4079, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 4079, 0),
    (41, 4079, 0), (43, 4079, 0), (47, 1, 0), (53, 1, 0), (59, 4079, 0), (61, 1, 0),
    (67, 28547, 0), (71, 1, 0), (73, 4079, 0), (79, 1, 0), (83, 1, 0), (89, 28547, 0),
    (97, 1, 0), (2039, 24469, 0), (4079, 1, 0)],
    [
    (3, 4079)])

/-- The entry at `l = 2039` passes the row test (kernel evaluation). -/
theorem rowEntry2039_ok : rowTableCheck (2 ^ 50) [rowEntry2039] = true := by decide +kernel

/-- Rows and edges at `l = 2053`. -/
def rowEntry2053 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2053,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2053, 500933, 0), (500933, 1, 0)],
    [
    (2053, 500933)])

/-- The entry at `l = 2053` passes the row test (kernel evaluation). -/
theorem rowEntry2053_ok : rowTableCheck (2 ^ 50) [rowEntry2053] = true := by decide +kernel

/-- Rows and edges at `l = 2063`. -/
def rowEntry2063 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2063,
    [
    (3, 4127, 0), (5, 12379, 0), (7, 1, 0), (11, 4127, 0), (13, 12379, 0), (17, 4127, 0),
    (19, 12379, 0), (23, 51088133, 0), (29, 4127, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 4127, 0), (47, 4127, 0), (53, 4127, 0), (59, 4127, 0), (61, 1, 0), (67, 1, 0),
    (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 4127, 0), (89, 1, 0), (97, 4127, 0), (2063, 1, 0),
    (4127, 1, 0)],
    [
    (3, 4127)])

/-- The entry at `l = 2063` passes the row test (kernel evaluation). -/
theorem rowEntry2063_ok : rowTableCheck (2 ^ 50) [rowEntry2063] = true := by decide +kernel

/-- Rows and edges at `l = 2069`. -/
def rowEntry2069 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2069,
    [
    (3, 4139, 0), (5, 4139, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 4139, 0), (19, 1, 0),
    (23, 4139, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 4139, 0), (43, 16553, 0),
    (47, 78623, 0), (53, 78623, 0), (59, 1, 0), (61, 633709873, 0), (67, 4139, 0), (71, 4139, 0),
    (73, 1, 0), (79, 1, 0), (83, 4139, 0), (89, 68512867, 0), (97, 4139, 0),
    (2069, 10489799527769, 0), (4139, 1, 0)],
    [
    (3, 4139)])

/-- The entry at `l = 2069` passes the row test (kernel evaluation). -/
theorem rowEntry2069_ok : rowTableCheck (2 ^ 50) [rowEntry2069] = true := by decide +kernel

/-- Rows and edges at `l = 2081`. -/
def rowEntry2081 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2081,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 16649, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 12487, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2081, 207896063, 0), (12487, 16649, 0)],
    [
    (2081, 12487)])

/-- The entry at `l = 2081` passes the row test (kernel evaluation). -/
theorem rowEntry2081_ok : rowTableCheck (2 ^ 50) [rowEntry2081] = true := by decide +kernel

/-- Rows and edges at `l = 2083`. -/
def rowEntry2083 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2083,
    [
    (3, 95819, 0), (5, 1, 0), (7, 33329, 0), (11, 49993, 0), (13, 1, 0), (17, 70823, 0),
    (19, 95819, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 49993, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 124981, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 70823, 0), (97, 1, 0), (2083, 4165491749, 0), (33329, 1, 0)],
    [
    (2083, 33329)])

/-- The entry at `l = 2083` passes the row test (kernel evaluation). -/
theorem rowEntry2083_ok : rowTableCheck (2 ^ 50) [rowEntry2083] = true := by decide +kernel

/-- Rows and edges at `l = 2087`. -/
def rowEntry2087 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2087,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2087, 517577, 0), (517577, 1, 0)],
    [
    (2087, 517577)])

/-- The entry at `l = 2087` passes the row test (kernel evaluation). -/
theorem rowEntry2087_ok : rowTableCheck (2 ^ 50) [rowEntry2087] = true := by decide +kernel

/-- Rows and edges at `l = 2089`. -/
def rowEntry2089 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2089,
    [
    (3, 1, 2), (5, 1, 2), (7, 133697, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1750583, 0),
    (23, 1, 0), (29, 171299, 0), (31, 1, 0), (37, 17422261, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 271571, 0), (67, 69246173, 0), (71, 1, 0),
    (73, 288283, 0), (79, 271571, 0), (83, 1, 0), (89, 1, 0), (97, 133697, 0), (2089, 1, 0),
    (133697, 1, 0), (171299, 1, 0), (271571, 1, 0), (288283, 1, 0), (1750583, 1, 0),
    (17422261, 1, 0), (69246173, 1, 0)],
    [
    (7, 133697), (19, 1750583), (29, 171299), (37, 17422261), (61, 271571), (67, 69246173),
    (73, 288283), (79, 271571), (97, 133697)])

/-- The entry at `l = 2089` passes the row test (kernel evaluation). -/
theorem rowEntry2089_ok : rowTableCheck (2 ^ 50) [rowEntry2089] = true := by decide +kernel

/-- Rows and edges at `l = 2099`. -/
def rowEntry2099 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2099,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 176317, 0), (61, 25189, 0), (67, 176317, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 25189, 0), (97, 1, 0), (2099, 25189, 0), (25189, 1, 0)],
    [
    (2099, 25189)])

/-- The entry at `l = 2099` passes the row test (kernel evaluation). -/
theorem rowEntry2099_ok : rowTableCheck (2 ^ 50) [rowEntry2099] = true := by decide +kernel

/-- Rows and edges at `l = 2111`. -/
def rowEntry2111 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2111,
    [
    (3, 1, 0), (5, 16889, 0), (7, 434867, 0), (11, 519307, 0), (13, 1, 0), (17, 1, 0),
    (19, 16889, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2111, 1, 0), (16889, 1, 0), (434867, 1, 0),
    (519307, 1, 0)],
    [
    (5, 16889), (7, 434867), (11, 519307)])

/-- The entry at `l = 2111` passes the row test (kernel evaluation). -/
theorem rowEntry2111_ok : rowTableCheck (2 ^ 50) [rowEntry2111] = true := by decide +kernel

/-- Rows and edges at `l = 2113`. -/
def rowEntry2113 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2113,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 25357, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 33809, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2113, 857294813, 0), (25357, 1, 0)],
    [
    (2113, 25357)])

/-- The entry at `l = 2113` passes the row test (kernel evaluation). -/
theorem rowEntry2113_ok : rowTableCheck (2 ^ 50) [rowEntry2113] = true := by decide +kernel

/-- Rows and edges at `l = 2129`. -/
def rowEntry2129 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2129,
    [
    (3, 4259, 0), (5, 4259, 0), (7, 4259, 0), (11, 4259, 0), (13, 1, 0), (17, 4259, 0),
    (19, 4259, 0), (23, 1, 0), (29, 4259, 0), (31, 4259, 0), (37, 4259, 0), (41, 4259, 0),
    (43, 4259, 0), (47, 4259, 0), (53, 1, 0), (59, 4259, 0), (61, 1, 0), (67, 4259, 0),
    (71, 72543547, 0), (73, 4259, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 4259, 0),
    (2129, 72543547, 0), (4259, 1, 0)],
    [
    (3, 4259)])

/-- The entry at `l = 2129` passes the row test (kernel evaluation). -/
theorem rowEntry2129_ok : rowTableCheck (2 ^ 50) [rowEntry2129] = true := by decide +kernel

/-- Rows and edges at `l = 2131`. -/
def rowEntry2131 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2131,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 59669, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 76717, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 468821, 0), (67, 1, 0), (71, 59669, 0), (73, 1, 0), (79, 1, 0),
    (83, 59669, 0), (89, 1, 0), (97, 1, 0), (2131, 35966540657, 0), (76717, 1, 0)],
    [
    (2131, 76717)])

/-- The entry at `l = 2131` passes the row test (kernel evaluation). -/
theorem rowEntry2131_ok : rowTableCheck (2 ^ 50) [rowEntry2131] = true := by decide +kernel

/-- Rows and edges at `l = 2137`. -/
def rowEntry2137 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2137,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 12823, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 2082621899, 0), (31, 1, 0), (37, 12823, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2137, 162413, 0), (162413, 1, 0)],
    [
    (2137, 162413)])

/-- The entry at `l = 2137` passes the row test (kernel evaluation). -/
theorem rowEntry2137_ok : rowTableCheck (2 ^ 50) [rowEntry2137] = true := by decide +kernel

/-- Rows and edges at `l = 2141`. -/
def rowEntry2141 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2141,
    [
    (3, 4283, 0), (5, 1, 0), (7, 4283, 0), (11, 1, 0), (13, 1, 0), (17, 4283, 0),
    (19, 110043119, 0), (23, 4283, 0), (29, 4283, 0), (31, 1, 0), (37, 4283, 0), (41, 1, 0),
    (43, 4283, 0), (47, 1, 0), (53, 4283, 0), (59, 1, 0), (61, 110043119, 0), (67, 1, 0),
    (71, 4283, 0), (73, 4283, 0), (79, 4283, 0), (83, 4283, 0), (89, 4283, 0), (97, 1, 0),
    (2141, 4283, 0), (4283, 1, 0)],
    [
    (3, 4283)])

/-- The entry at `l = 2141` passes the row test (kernel evaluation). -/
theorem rowEntry2141_ok : rowTableCheck (2 ^ 50) [rowEntry2141] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable09 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry1933, rowEntry1949, rowEntry1951, rowEntry1973, rowEntry1979, rowEntry1987,
    rowEntry1993, rowEntry1997, rowEntry1999, rowEntry2003, rowEntry2011, rowEntry2017,
    rowEntry2027, rowEntry2029, rowEntry2039, rowEntry2053, rowEntry2063, rowEntry2069,
    rowEntry2081, rowEntry2083, rowEntry2087, rowEntry2089, rowEntry2099, rowEntry2111,
    rowEntry2113, rowEntry2129, rowEntry2131, rowEntry2137, rowEntry2141]

/-- Every entry of `rowTable09` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable09_ok : rowTableCheck (2 ^ 50) rowTable09 = true :=
  rowTableCheck_cons_of rowEntry1933_ok
    (rowTableCheck_cons_of rowEntry1949_ok
    (rowTableCheck_cons_of rowEntry1951_ok
    (rowTableCheck_cons_of rowEntry1973_ok
    (rowTableCheck_cons_of rowEntry1979_ok
    (rowTableCheck_cons_of rowEntry1987_ok
    (rowTableCheck_cons_of rowEntry1993_ok
    (rowTableCheck_cons_of rowEntry1997_ok
    (rowTableCheck_cons_of rowEntry1999_ok
    (rowTableCheck_cons_of rowEntry2003_ok
    (rowTableCheck_cons_of rowEntry2011_ok
    (rowTableCheck_cons_of rowEntry2017_ok
    (rowTableCheck_cons_of rowEntry2027_ok
    (rowTableCheck_cons_of rowEntry2029_ok
    (rowTableCheck_cons_of rowEntry2039_ok
    (rowTableCheck_cons_of rowEntry2053_ok
    (rowTableCheck_cons_of rowEntry2063_ok
    (rowTableCheck_cons_of rowEntry2069_ok
    (rowTableCheck_cons_of rowEntry2081_ok
    (rowTableCheck_cons_of rowEntry2083_ok
    (rowTableCheck_cons_of rowEntry2087_ok
    (rowTableCheck_cons_of rowEntry2089_ok
    (rowTableCheck_cons_of rowEntry2099_ok
    (rowTableCheck_cons_of rowEntry2111_ok
    (rowTableCheck_cons_of rowEntry2113_ok
    (rowTableCheck_cons_of rowEntry2129_ok
    (rowTableCheck_cons_of rowEntry2131_ok
    (rowTableCheck_cons_of rowEntry2137_ok
    (rowTableCheck_cons_of rowEntry2141_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))))

end OddPerfect.SixData
