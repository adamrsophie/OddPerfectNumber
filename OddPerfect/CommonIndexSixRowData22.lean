import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 4889 to 5099 (28 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 4889`. -/
def rowEntry4889 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4889,
    [
    (3, 1, 0), (5, 1, 0), (7, 39113, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 39113, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 39113, 0), (43, 1, 0), (47, 39113, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 88003, 0), (79, 39113, 0),
    (83, 1, 0), (89, 1, 0), (97, 88003, 0), (4889, 39113, 0), (39113, 1, 0)],
    [
    (4889, 39113)])

/-- The entry at `l = 4889` passes the row test (kernel evaluation). -/
theorem rowEntry4889_ok : rowTableCheck (2 ^ 50) [rowEntry4889] = true := by decide +kernel

/-- Rows and edges at `l = 4903`. -/
def rowEntry4903 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4903,
    [
    (3, 49031, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 117673, 0), (37, 1, 0), (41, 49031, 0), (43, 264763, 0),
    (47, 49031, 0), (53, 1, 0), (59, 264763, 0), (61, 117673, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4903, 1, 0), (49031, 1, 0)],
    [
    (3, 49031)])

/-- The entry at `l = 4903` passes the row test (kernel evaluation). -/
theorem rowEntry4903_ok : rowTableCheck (2 ^ 50) [rowEntry4903] = true := by decide +kernel

/-- Rows and edges at `l = 4909`. -/
def rowEntry4909 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4909,
    [
    (3, 58909, 0), (5, 1, 0), (7, 58909, 0), (11, 58909, 0), (13, 1, 0), (17, 1, 0),
    (19, 137453, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 137453, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 58909, 0), (97, 1, 0), (4909, 1, 0), (58909, 1, 0)],
    [
    (3, 58909)])

/-- The entry at `l = 4909` passes the row test (kernel evaluation). -/
theorem rowEntry4909_ok : rowTableCheck (2 ^ 50) [rowEntry4909] = true := by decide +kernel

/-- Rows and edges at `l = 4919`. -/
def rowEntry4919 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4919,
    [
    (3, 9839, 0), (5, 9839, 0), (7, 1, 0), (11, 1, 0), (13, 59029, 0), (17, 9839, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 9839, 0), (37, 9839, 0), (41, 9839, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 59029, 0), (67, 9839, 0), (71, 9839, 0), (73, 9839, 0),
    (79, 9839, 0), (83, 9839, 0), (89, 9839, 0), (97, 1, 0), (4919, 59029, 0), (9839, 1, 0)],
    [
    (3, 9839)])

/-- The entry at `l = 4919` passes the row test (kernel evaluation). -/
theorem rowEntry4919_ok : rowTableCheck (2 ^ 50) [rowEntry4919] = true := by decide +kernel

/-- Rows and edges at `l = 4931`. -/
def rowEntry4931 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4931,
    [
    (3, 1, 0), (5, 1, 0), (7, 29587, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 29587, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 29587, 0), (89, 1, 0), (97, 1, 0), (4931, 3727837, 0), (3727837, 29587, 0)],
    [
    (4931, 3727837)])

/-- The entry at `l = 4931` passes the row test (kernel evaluation). -/
theorem rowEntry4931_ok : rowTableCheck (2 ^ 50) [rowEntry4931] = true := by decide +kernel

/-- Rows and edges at `l = 4933`. -/
def rowEntry4933 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4933,
    [
    (3, 59197, 0), (5, 78929, 0), (7, 29599, 0), (11, 1, 0), (13, 1, 0), (17, 29599, 0),
    (19, 1, 0), (23, 59197, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 78929, 0),
    (47, 4672360013, 0), (53, 1, 0), (59, 2336219471, 0), (61, 1, 0), (67, 1, 0), (71, 59197, 0),
    (73, 59197, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4933, 29599, 0),
    (29599, 1, 0)],
    [
    (4933, 29599)])

/-- The entry at `l = 4933` passes the row test (kernel evaluation). -/
theorem rowEntry4933_ok : rowTableCheck (2 ^ 50) [rowEntry4933] = true := by decide +kernel

/-- Rows and edges at `l = 4937`. -/
def rowEntry4937 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4937,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 88867, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 296221, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 88867, 0), (97, 1, 0), (4937, 11848801, 0), (11848801, 296221, 0)],
    [
    (4937, 11848801)])

/-- The entry at `l = 4937` passes the row test (kernel evaluation). -/
theorem rowEntry4937_ok : rowTableCheck (2 ^ 50) [rowEntry4937] = true := by decide +kernel

/-- Rows and edges at `l = 4943`. -/
def rowEntry4943 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4943,
    [
    (3, 9887, 0), (5, 1, 0), (7, 9887, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 9887, 0), (29, 1, 0), (31, 9887, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 9887, 0), (59, 9887, 0), (61, 9887, 0), (67, 9887, 0), (71, 1, 0), (73, 9887, 0),
    (79, 9887, 0), (83, 1, 0), (89, 9887, 0), (97, 128519, 0), (4943, 1, 0), (9887, 128519, 0)],
    [
    (3, 9887)])

/-- The entry at `l = 4943` passes the row test (kernel evaluation). -/
theorem rowEntry4943_ok : rowTableCheck (2 ^ 50) [rowEntry4943] = true := by decide +kernel

/-- Rows and edges at `l = 4951`. -/
def rowEntry4951 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4951,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 148531, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 89119, 0),
    (83, 89119, 0), (89, 148531, 0), (97, 1, 0), (4951, 6376889, 0), (6376889, 1, 0)],
    [
    (4951, 6376889)])

/-- The entry at `l = 4951` passes the row test (kernel evaluation). -/
theorem rowEntry4951_ok : rowTableCheck (2 ^ 50) [rowEntry4951] = true := by decide +kernel

/-- Rows and edges at `l = 4957`. -/
def rowEntry4957 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4957,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1308649, 0),
    (23, 89227, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 89227, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1308649, 0), (4957, 495701, 0), (495701, 1, 0)],
    [
    (4957, 495701)])

/-- The entry at `l = 4957` passes the row test (kernel evaluation). -/
theorem rowEntry4957_ok : rowTableCheck (2 ^ 50) [rowEntry4957] = true := by decide +kernel

/-- Rows and edges at `l = 4967`. -/
def rowEntry4967 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4967,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 298021, 0), (17, 2072470817, 0),
    (19, 238417, 0), (23, 993401, 0), (29, 1, 0), (31, 1, 0), (37, 57945023, 0), (41, 1, 0),
    (43, 36189563, 0), (47, 69539, 0), (53, 1, 0), (59, 29803, 0), (61, 1, 0), (67, 1, 0),
    (71, 2622577, 0), (73, 1, 0), (79, 1, 0), (83, 248351, 0), (89, 3278221, 0), (97, 29803, 0),
    (4967, 1, 0), (29803, 1, 0), (69539, 29803, 0), (238417, 1, 0), (248351, 29803, 0),
    (298021, 1, 0), (993401, 2072470817, 0), (2622577, 1, 0), (3278221, 1, 0),
    (36189563, 248351, 0), (57945023, 1, 0)],
    [
    (13, 298021), (17, 29803), (19, 238417), (23, 993401), (37, 57945023), (43, 36189563),
    (47, 69539), (59, 29803), (71, 2622577), (83, 248351), (89, 3278221), (97, 29803)])

/-- The entry at `l = 4967` passes the row test (kernel evaluation). -/
theorem rowEntry4967_ok : rowTableCheck (2 ^ 50) [rowEntry4967] = true := by decide +kernel

/-- Rows and edges at `l = 4969`. -/
def rowEntry4969 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4969,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 139133, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 139133, 0), (31, 1, 0), (37, 1, 0), (41, 139133, 0), (43, 1, 0), (47, 1, 0),
    (53, 59629, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4969, 7244803, 0), (7244803, 59629, 0)],
    [
    (4969, 7244803)])

/-- The entry at `l = 4969` passes the row test (kernel evaluation). -/
theorem rowEntry4969_ok : rowTableCheck (2 ^ 50) [rowEntry4969] = true := by decide +kernel

/-- Rows and edges at `l = 4973`. -/
def rowEntry4973 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4973,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 179029, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (4973, 12464536067, 0), (69623, 1, 0)],
    [
    (4973, 69623)])

/-- The entry at `l = 4973` passes the row test (kernel evaluation). -/
theorem rowEntry4973_ok : rowTableCheck (2 ^ 50) [rowEntry4973] = true := by decide +kernel

/-- Rows and edges at `l = 4987`. -/
def rowEntry4987 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4987,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 49871, 0), (31, 994876579, 0), (37, 1, 0), (41, 19949, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 16713611333, 0), (61, 49871, 0), (67, 1, 0), (71, 1, 0), (73, 49871, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4987, 19949, 0), (19949, 837817, 0)],
    [
    (4987, 19949)])

/-- The entry at `l = 4987` passes the row test (kernel evaluation). -/
theorem rowEntry4987_ok : rowTableCheck (2 ^ 50) [rowEntry4987] = true := by decide +kernel

/-- Rows and edges at `l = 4993`. -/
def rowEntry4993 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4993,
    [
    (3, 1, 0), (5, 1, 0), (7, 598371107, 0), (11, 1, 0), (13, 109847, 0), (17, 1, 0),
    (19, 19973, 0), (23, 19973, 0), (29, 79889, 0), (31, 1, 0), (37, 598371107, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 109847, 0), (67, 79889, 0), (71, 1, 0),
    (73, 1, 0), (79, 79889, 0), (83, 29959, 0), (89, 1, 0), (97, 19973, 0), (4993, 19973, 0),
    (19973, 1, 0)],
    [
    (4993, 19973)])

/-- The entry at `l = 4993` passes the row test (kernel evaluation). -/
theorem rowEntry4993_ok : rowTableCheck (2 ^ 50) [rowEntry4993] = true := by decide +kernel

/-- Rows and edges at `l = 4999`. -/
def rowEntry4999 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4999,
    [
    (3, 1, 0), (5, 259949, 0), (7, 1, 0), (11, 49991, 0), (13, 19997, 0), (17, 259949, 0),
    (19, 1, 0), (23, 1, 0), (29, 19997, 0), (31, 1799390051, 0), (37, 49991, 0),
    (41, 41983611599, 0), (43, 1, 0), (47, 1, 0), (53, 89983, 0), (59, 1, 0), (61, 209959, 0),
    (67, 1, 0), (71, 199961, 0), (73, 1, 0), (79, 19997, 0), (83, 1, 0), (89, 1, 0),
    (97, 259949, 0), (4999, 19997, 0), (19997, 89983, 0)],
    [
    (4999, 19997)])

/-- The entry at `l = 4999` passes the row test (kernel evaluation). -/
theorem rowEntry4999_ok : rowTableCheck (2 ^ 50) [rowEntry4999] = true := by decide +kernel

/-- Rows and edges at `l = 5003`. -/
def rowEntry5003 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5003,
    [
    (3, 10007, 0), (5, 1, 0), (7, 1, 0), (11, 10007, 0), (13, 2703521141, 0), (17, 1, 0),
    (19, 2703521141, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 10007, 0), (53, 10007, 0), (59, 1, 0), (61, 10007, 0), (67, 1, 0), (71, 10007, 0),
    (73, 10007, 0), (79, 10007, 0), (83, 10007, 0), (89, 10007, 0), (97, 10007, 0), (5003, 1, 0),
    (10007, 1, 0)],
    [
    (3, 10007)])

/-- The entry at `l = 5003` passes the row test (kernel evaluation). -/
theorem rowEntry5003_ok : rowTableCheck (2 ^ 50) [rowEntry5003] = true := by decide +kernel

/-- Rows and edges at `l = 5009`. -/
def rowEntry5009 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5009,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 821477, 0), (29, 1, 0), (31, 1, 0), (37, 821477, 0), (41, 961729, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 90163, 0), (61, 961729, 0), (67, 1, 0), (71, 1, 0),
    (73, 821477, 0), (79, 90163, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5009, 420757, 0),
    (420757, 1, 0)],
    [
    (5009, 420757)])

/-- The entry at `l = 5009` passes the row test (kernel evaluation). -/
theorem rowEntry5009_ok : rowTableCheck (2 ^ 50) [rowEntry5009] = true := by decide +kernel

/-- Rows and edges at `l = 5011`. -/
def rowEntry5011 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5011,
    [
    (3, 1, 0), (5, 350771, 0), (7, 19272307, 0), (11, 50111, 0), (13, 230507, 0), (17, 1, 0),
    (19, 1, 0), (23, 50111, 0), (29, 1, 0), (31, 230507, 0), (37, 1, 0), (41, 1, 0),
    (43, 90199, 0), (47, 1, 0), (53, 90199, 0), (59, 1, 0), (61, 90199, 0), (67, 1, 0),
    (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5011, 1, 0),
    (50111, 1, 0), (350771, 1, 0), (19272307, 1, 0)],
    [
    (5, 350771), (7, 19272307), (11, 50111)])

/-- The entry at `l = 5011` passes the row test (kernel evaluation). -/
theorem rowEntry5011_ok : rowTableCheck (2 ^ 50) [rowEntry5011] = true := by decide +kernel

/-- Rows and edges at `l = 5021`. -/
def rowEntry5021 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5021,
    [
    (3, 311303, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 130547, 0), (17, 130547, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 130547, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5021, 1, 0), (311303, 1, 0)],
    [
    (3, 311303)])

/-- The entry at `l = 5021` passes the row test (kernel evaluation). -/
theorem rowEntry5021_ok : rowTableCheck (2 ^ 50) [rowEntry5021] = true := by decide +kernel

/-- Rows and edges at `l = 5023`. -/
def rowEntry5023 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5023,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 50231, 0), (17, 30139, 0), (19, 50231, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 50231, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 30139, 0), (67, 1, 0), (71, 1513912109, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5023, 80369, 0), (80369, 1, 0)],
    [
    (5023, 80369)])

/-- The entry at `l = 5023` passes the row test (kernel evaluation). -/
theorem rowEntry5023_ok : rowTableCheck (2 ^ 50) [rowEntry5023] = true := by decide +kernel

/-- Rows and edges at `l = 5039`. -/
def rowEntry5039 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5039,
    [
    (3, 10079, 0), (5, 10079, 0), (7, 10079, 0), (11, 90703, 0), (13, 10079, 0), (17, 10079, 0),
    (19, 1, 0), (23, 10079, 0), (29, 10079, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 120937, 0), (47, 90703, 0), (53, 10079, 0), (59, 1, 0), (61, 10079, 0), (67, 342653, 0),
    (71, 10079, 0), (73, 1, 0), (79, 120937, 0), (83, 1, 0), (89, 10079, 0), (97, 10079, 0),
    (5039, 1, 0), (10079, 342653, 0)],
    [
    (3, 10079)])

/-- The entry at `l = 5039` passes the row test (kernel evaluation). -/
theorem rowEntry5039_ok : rowTableCheck (2 ^ 50) [rowEntry5039] = true := by decide +kernel

/-- Rows and edges at `l = 5051`. -/
def rowEntry5051 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5051,
    [
    (3, 10103, 0), (5, 1, 0), (7, 939487, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
    (19, 306191621, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 30307, 0),
    (43, 1, 0), (47, 10103, 0), (53, 1, 0), (59, 306191621, 0), (61, 1, 0), (67, 9491637161, 0),
    (71, 10103, 0), (73, 1, 0), (79, 10103, 0), (83, 10103, 0), (89, 1, 0), (97, 1, 0),
    (5051, 1, 0), (10103, 1, 0)],
    [
    (3, 10103)])

/-- The entry at `l = 5051` passes the row test (kernel evaluation). -/
theorem rowEntry5051_ok : rowTableCheck (2 ^ 50) [rowEntry5051] = true := by decide +kernel

/-- Rows and edges at `l = 5059`. -/
def rowEntry5059 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5059,
    [
    (3, 50591, 0), (5, 50591, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 50591, 0), (5059, 1, 0), (50591, 1, 0)],
    [
    (3, 50591)])

/-- The entry at `l = 5059` passes the row test (kernel evaluation). -/
theorem rowEntry5059_ok : rowTableCheck (2 ^ 50) [rowEntry5059] = true := by decide +kernel

/-- Rows and edges at `l = 5077`. -/
def rowEntry5077 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5077,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 81233, 0), (5077, 81233, 0), (81233, 1, 0)],
    [
    (5077, 81233)])

/-- The entry at `l = 5077` passes the row test (kernel evaluation). -/
theorem rowEntry5077_ok : rowTableCheck (2 ^ 50) [rowEntry5077] = true := by decide +kernel

/-- Rows and edges at `l = 5081`. -/
def rowEntry5081 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5081,
    [
    (3, 10163, 0), (5, 1, 0), (7, 10163, 0), (11, 10163, 0), (13, 10163, 0), (17, 1, 0),
    (19, 91459, 0), (23, 10163, 0), (29, 929497817, 0), (31, 10163, 0), (37, 10163, 0),
    (41, 10163, 0), (43, 1, 0), (47, 10163, 0), (53, 10163, 0), (59, 1, 0), (61, 1, 0),
    (67, 10163, 0), (71, 1, 0), (73, 10163, 0), (79, 1, 0), (83, 1, 0), (89, 10163, 0),
    (97, 10163, 0), (5081, 10163, 0), (10163, 1, 0)],
    [
    (3, 10163)])

/-- The entry at `l = 5081` passes the row test (kernel evaluation). -/
theorem rowEntry5081_ok : rowTableCheck (2 ^ 50) [rowEntry5081] = true := by decide +kernel

/-- Rows and edges at `l = 5087`. -/
def rowEntry5087 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5087,
    [
    (3, 10876007, 0), (5, 1, 0), (7, 14416559, 0), (11, 223829, 0), (13, 14416559, 0),
    (17, 1, 0), (19, 1, 0), (23, 223829, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5087, 1, 0), (10876007, 1, 0)],
    [
    (3, 10876007)])

/-- The entry at `l = 5087` passes the row test (kernel evaluation). -/
theorem rowEntry5087_ok : rowTableCheck (2 ^ 50) [rowEntry5087] = true := by decide +kernel

/-- Rows and edges at `l = 5099`. -/
def rowEntry5099 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5099,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 524891406733, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 71387, 0), (47, 1, 0),
    (53, 1, 0), (59, 71387, 0), (61, 1, 0), (67, 71387, 0), (71, 7352759, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 71387, 0), (97, 1, 0), (5099, 7097809, 0), (7097809, 1, 0)],
    [
    (5099, 7097809)])

/-- The entry at `l = 5099` passes the row test (kernel evaluation). -/
theorem rowEntry5099_ok : rowTableCheck (2 ^ 50) [rowEntry5099] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable22 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry4889, rowEntry4903, rowEntry4909, rowEntry4919, rowEntry4931, rowEntry4933,
    rowEntry4937, rowEntry4943, rowEntry4951, rowEntry4957, rowEntry4967, rowEntry4969,
    rowEntry4973, rowEntry4987, rowEntry4993, rowEntry4999, rowEntry5003, rowEntry5009,
    rowEntry5011, rowEntry5021, rowEntry5023, rowEntry5039, rowEntry5051, rowEntry5059,
    rowEntry5077, rowEntry5081, rowEntry5087, rowEntry5099]

/-- Every entry of `rowTable22` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable22_ok : rowTableCheck (2 ^ 50) rowTable22 = true :=
  rowTableCheck_cons_of rowEntry4889_ok
    (rowTableCheck_cons_of rowEntry4903_ok
    (rowTableCheck_cons_of rowEntry4909_ok
    (rowTableCheck_cons_of rowEntry4919_ok
    (rowTableCheck_cons_of rowEntry4931_ok
    (rowTableCheck_cons_of rowEntry4933_ok
    (rowTableCheck_cons_of rowEntry4937_ok
    (rowTableCheck_cons_of rowEntry4943_ok
    (rowTableCheck_cons_of rowEntry4951_ok
    (rowTableCheck_cons_of rowEntry4957_ok
    (rowTableCheck_cons_of rowEntry4967_ok
    (rowTableCheck_cons_of rowEntry4969_ok
    (rowTableCheck_cons_of rowEntry4973_ok
    (rowTableCheck_cons_of rowEntry4987_ok
    (rowTableCheck_cons_of rowEntry4993_ok
    (rowTableCheck_cons_of rowEntry4999_ok
    (rowTableCheck_cons_of rowEntry5003_ok
    (rowTableCheck_cons_of rowEntry5009_ok
    (rowTableCheck_cons_of rowEntry5011_ok
    (rowTableCheck_cons_of rowEntry5021_ok
    (rowTableCheck_cons_of rowEntry5023_ok
    (rowTableCheck_cons_of rowEntry5039_ok
    (rowTableCheck_cons_of rowEntry5051_ok
    (rowTableCheck_cons_of rowEntry5059_ok
    (rowTableCheck_cons_of rowEntry5077_ok
    (rowTableCheck_cons_of rowEntry5081_ok
    (rowTableCheck_cons_of rowEntry5087_ok
    (rowTableCheck_cons_of rowEntry5099_ok
    (rowTableCheck_nil _))))))))))))))))))))))))))))

end OddPerfect.SixData
