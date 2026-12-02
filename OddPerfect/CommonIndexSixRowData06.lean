import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 1301 to 1511 (29 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 1301`. -/
def rowEntry1301 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1301,
    [
    (3, 189947, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1301, 1, 0), (189947, 1, 0)],
    [
    (3, 189947)])

/-- The entry at `l = 1301` passes the row test (kernel evaluation). -/
theorem rowEntry1301_ok : rowTableCheck (2 ^ 50) [rowEntry1301] = true := by decide +kernel

/-- Rows and edges at `l = 1303`. -/
def rowEntry1303 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1303,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (1303, 20849, 0), (20849, 1, 0)],
    [
    (1303, 20849)])

/-- The entry at `l = 1303` passes the row test (kernel evaluation). -/
theorem rowEntry1303_ok : rowTableCheck (2 ^ 50) [rowEntry1303] = true := by decide +kernel

/-- Rows and edges at `l = 1307`. -/
def rowEntry1307 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1307,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 10457, 0), (19, 1, 0),
    (23, 196051, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1307, 10457, 0), (10457, 196051, 0)],
    [
    (1307, 10457)])

/-- The entry at `l = 1307` passes the row test (kernel evaluation). -/
theorem rowEntry1307_ok : rowTableCheck (2 ^ 50) [rowEntry1307] = true := by decide +kernel

/-- Rows and edges at `l = 1319`. -/
def rowEntry1319 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1319,
    [
    (3, 3102289, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 145091, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 145091, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1319, 1, 0), (3102289, 1, 0)],
    [
    (3, 3102289)])

/-- The entry at `l = 1319` passes the row test (kernel evaluation). -/
theorem rowEntry1319_ok : rowTableCheck (2 ^ 50) [rowEntry1319] = true := by decide +kernel

/-- Rows and edges at `l = 1321`. -/
def rowEntry1321 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1321,
    [
    (3, 70332683, 0), (5, 1, 0), (7, 1, 0), (11, 7927, 0), (13, 7927, 0), (17, 39631, 0),
    (19, 1, 0), (23, 7927, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 7927, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 7927, 0), (73, 1, 0),
    (79, 1, 0), (83, 7927, 0), (89, 1, 0), (97, 1, 0), (1321, 1, 0), (70332683, 39631, 0)],
    [
    (3, 70332683)])

/-- The entry at `l = 1321` passes the row test (kernel evaluation). -/
theorem rowEntry1321_ok : rowTableCheck (2 ^ 50) [rowEntry1321] = true := by decide +kernel

/-- Rows and edges at `l = 1327`. -/
def rowEntry1327 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1327,
    [
    (3, 45119, 0), (5, 5309, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 7963, 0),
    (23, 7963, 0), (29, 1, 0), (31, 190212181, 0), (37, 1, 0), (41, 42275567, 0), (43, 1, 0),
    (47, 7963, 0), (53, 8582183394539, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 7963, 0),
    (73, 1, 0), (79, 5309, 0), (83, 1, 0), (89, 1, 0), (97, 7963, 0), (1327, 5309, 0),
    (5309, 1, 0)],
    [
    (1327, 5309)])

/-- The entry at `l = 1327` passes the row test (kernel evaluation). -/
theorem rowEntry1327_ok : rowTableCheck (2 ^ 50) [rowEntry1327] = true := by decide +kernel

/-- Rows and edges at `l = 1361`. -/
def rowEntry1361 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1361,
    [
    (3, 1, 0), (5, 10889, 0), (7, 8167, 0), (11, 16333, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 362027, 0), (31, 1, 0), (37, 8167, 0), (41, 1, 0), (43, 16333, 0),
    (47, 1, 0), (53, 362027, 0), (59, 16333, 0), (61, 16333, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1361, 10889, 0), (10889, 1, 0)],
    [
    (1361, 10889)])

/-- The entry at `l = 1361` passes the row test (kernel evaluation). -/
theorem rowEntry1361_ok : rowTableCheck (2 ^ 50) [rowEntry1361] = true := by decide +kernel

/-- Rows and edges at `l = 1367`. -/
def rowEntry1367 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1367,
    [
    (3, 1, 0), (5, 7414609, 0), (7, 41011, 0), (11, 19139, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 209323243, 0), (31, 35543, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 19139, 0), (59, 1, 0), (61, 19139, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 10937, 0), (97, 1, 0), (1367, 1, 0), (19139, 1, 0),
    (41011, 1, 0), (7414609, 35543, 0)],
    [
    (5, 7414609), (7, 41011), (11, 19139)])

/-- The entry at `l = 1367` passes the row test (kernel evaluation). -/
theorem rowEntry1367_ok : rowTableCheck (2 ^ 50) [rowEntry1367] = true := by decide +kernel

/-- Rows and edges at `l = 1373`. -/
def rowEntry1373 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1373,
    [
    (3, 1, 2), (5, 1963391, 0), (7, 1, 2), (11, 562931, 0), (13, 1, 0), (17, 6617861, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 109841, 0), (37, 16477, 0), (41, 1, 0),
    (43, 24755191, 0), (47, 1, 0), (53, 74143, 0), (59, 1, 0), (61, 1, 0), (67, 13938697, 0),
    (71, 90619, 0), (73, 49429, 0), (79, 1, 0), (83, 11360203, 0), (89, 1, 0), (97, 1, 0),
    (1373, 1, 0), (16477, 1, 0), (49429, 1, 0), (74143, 16477, 0), (90619, 562931, 0),
    (109841, 90619, 0), (562931, 1, 0), (1963391, 1, 0), (6617861, 1, 0), (11360203, 1, 0),
    (13938697, 1, 0), (24755191, 1, 0)],
    [
    (5, 1963391), (11, 562931), (17, 6617861), (31, 109841), (37, 16477), (43, 24755191),
    (53, 74143), (67, 13938697), (71, 90619), (73, 49429), (83, 11360203)])

/-- The entry at `l = 1373` passes the row test (kernel evaluation). -/
theorem rowEntry1373_ok : rowTableCheck (2 ^ 50) [rowEntry1373] = true := by decide +kernel

/-- Rows and edges at `l = 1381`. -/
def rowEntry1381 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1381,
    [
    (3, 16573, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 8287, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 137340451, 0), (71, 16573, 0), (73, 8287, 0),
    (79, 1, 0), (83, 1, 0), (89, 8287, 0), (97, 1, 0), (1381, 1, 0), (16573, 1, 0)],
    [
    (3, 16573)])

/-- The entry at `l = 1381` passes the row test (kernel evaluation). -/
theorem rowEntry1381_ok : rowTableCheck (2 ^ 50) [rowEntry1381] = true := by decide +kernel

/-- Rows and edges at `l = 1399`. -/
def rowEntry1399 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1399,
    [
    (3, 1275889, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 67153, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 67153, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1399, 1, 0), (1275889, 1, 0)],
    [
    (3, 1275889)])

/-- The entry at `l = 1399` passes the row test (kernel evaluation). -/
theorem rowEntry1399_ok : rowTableCheck (2 ^ 50) [rowEntry1399] = true := by decide +kernel

/-- Rows and edges at `l = 1409`. -/
def rowEntry1409 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1409,
    [
    (3, 2819, 0), (5, 2819, 0), (7, 2819, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 317684413, 0), (29, 2819, 0), (31, 31778587, 0), (37, 2819, 0), (41, 2819, 0),
    (43, 1, 0), (47, 2819, 0), (53, 79442239, 0), (59, 1, 0), (61, 79442239, 0), (67, 2819, 0),
    (71, 1, 0), (73, 1, 0), (79, 2819, 0), (83, 2819, 0), (89, 1, 0), (97, 2819, 0),
    (1409, 2819, 0), (2819, 1, 0)],
    [
    (3, 2819)])

/-- The entry at `l = 1409` passes the row test (kernel evaluation). -/
theorem rowEntry1409_ok : rowTableCheck (2 ^ 50) [rowEntry1409] = true := by decide +kernel

/-- Rows and edges at `l = 1423`. -/
def rowEntry1423 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1423,
    [
    (3, 1, 0), (5, 1, 0), (7, 5693, 0), (11, 1, 0), (13, 5693, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1379594155310866219, 0), (31, 1, 0), (37, 1, 0), (41, 364289, 0),
    (43, 5693, 0), (47, 40396297224637, 0), (53, 1, 0), (59, 5693, 0), (61, 53120805217367, 0),
    (67, 48612527, 0), (71, 1, 0), (73, 5693, 0), (79, 48612527, 0), (83, 1, 0), (89, 1, 0),
    (97, 1, 0), (1423, 129623917, 0), (5693, 1, 0)],
    [
    (1423, 5693)])

/-- The entry at `l = 1423` passes the row test (kernel evaluation). -/
theorem rowEntry1423_ok : rowTableCheck (2 ^ 50) [rowEntry1423] = true := by decide +kernel

/-- Rows and edges at `l = 1427`. -/
def rowEntry1427 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1427,
    [
    (3, 362459, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 85621, 0), (31, 1, 0), (37, 8563, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 8563, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 85621, 0), (89, 1, 0), (97, 1, 0), (1427, 1, 0), (362459, 1, 0)],
    [
    (3, 362459)])

/-- The entry at `l = 1427` passes the row test (kernel evaluation). -/
theorem rowEntry1427_ok : rowTableCheck (2 ^ 50) [rowEntry1427] = true := by decide +kernel

/-- Rows and edges at `l = 1429`. -/
def rowEntry1429 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1429,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 5717, 0), (17, 1, 0), (19, 5717, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 5717, 0), (43, 5717, 0), (47, 1, 0),
    (53, 1, 0), (59, 5717, 0), (61, 1, 0), (67, 5717, 0), (71, 1, 0), (73, 5717, 0), (79, 1, 0),
    (83, 1, 0), (89, 5717, 0), (97, 5717, 0), (1429, 5717, 0), (5717, 1, 0)],
    [
    (1429, 5717)])

/-- The entry at `l = 1429` passes the row test (kernel evaluation). -/
theorem rowEntry1429_ok : rowTableCheck (2 ^ 50) [rowEntry1429] = true := by decide +kernel

/-- Rows and edges at `l = 1433`. -/
def rowEntry1433 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1433,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 8599, 0), (37, 1, 0), (41, 77383, 0), (43, 1, 0), (47, 20063, 0),
    (53, 8599, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1552535129, 0),
    (79, 1, 0), (83, 223549, 0), (89, 1, 0), (97, 1, 0), (1433, 23065115173, 0), (103177, 1, 0)],
    [
    (1433, 103177)])

/-- The entry at `l = 1433` passes the row test (kernel evaluation). -/
theorem rowEntry1433_ok : rowTableCheck (2 ^ 50) [rowEntry1433] = true := by decide +kernel

/-- Rows and edges at `l = 1439`. -/
def rowEntry1439 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1439,
    [
    (3, 2879, 0), (5, 2879, 0), (7, 1, 0), (11, 2879, 0), (13, 1, 0), (17, 1, 0), (19, 2879, 0),
    (23, 1, 0), (29, 1, 0), (31, 2879, 0), (37, 2879, 0), (41, 2879, 0), (43, 1, 0), (47, 1, 0),
    (53, 2879, 0), (59, 2879, 0), (61, 2879, 0), (67, 1, 0), (71, 2879, 0), (73, 2879, 0),
    (79, 2879, 0), (83, 2879, 0), (89, 1, 0), (97, 2879, 0), (1439, 1, 0), (2879, 1, 0)],
    [
    (3, 2879)])

/-- The entry at `l = 1439` passes the row test (kernel evaluation). -/
theorem rowEntry1439_ok : rowTableCheck (2 ^ 50) [rowEntry1439] = true := by decide +kernel

/-- Rows and edges at `l = 1447`. -/
def rowEntry1447 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1447,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 49199, 0), (41, 1, 0), (43, 1, 0), (47, 43411, 0), (53, 1, 0),
    (59, 49199, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 49199, 0),
    (83, 43411, 0), (89, 1, 0), (97, 1, 0), (1447, 225733, 0), (225733, 1, 0)],
    [
    (1447, 225733)])

/-- The entry at `l = 1447` passes the row test (kernel evaluation). -/
theorem rowEntry1447_ok : rowTableCheck (2 ^ 50) [rowEntry1447] = true := by decide +kernel

/-- Rows and edges at `l = 1451`. -/
def rowEntry1451 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1451,
    [
    (3, 2903, 0), (5, 1, 0), (7, 2903, 0), (11, 2903, 0), (13, 2903, 0), (17, 2903, 0),
    (19, 2903, 0), (23, 2903, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 2903, 0),
    (43, 2903, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 25276421, 0), (67, 1, 0),
    (71, 2903, 0), (73, 1, 0), (79, 25276421, 0), (83, 1, 0), (89, 2903, 0), (97, 1, 0),
    (1451, 1, 0), (2903, 8707, 0)],
    [
    (3, 2903)])

/-- The entry at `l = 1451` passes the row test (kernel evaluation). -/
theorem rowEntry1451_ok : rowTableCheck (2 ^ 50) [rowEntry1451] = true := by decide +kernel

/-- Rows and edges at `l = 1453`. -/
def rowEntry1453 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1453,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 5813, 0), (19, 1, 0),
    (23, 1, 0), (29, 5813, 0), (31, 5813, 0), (37, 5813, 0), (41, 1, 0), (43, 8719, 0),
    (47, 1, 0), (53, 5813, 0), (59, 1, 0), (61, 8719, 0), (67, 1, 0), (71, 1, 0), (73, 5813, 0),
    (79, 5813, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1453, 5813, 0), (5813, 1, 0)],
    [
    (1453, 5813)])

/-- The entry at `l = 1453` passes the row test (kernel evaluation). -/
theorem rowEntry1453_ok : rowTableCheck (2 ^ 50) [rowEntry1453] = true := by decide +kernel

/-- Rows and edges at `l = 1459`. -/
def rowEntry1459 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1459,
    [
    (3, 1, 0), (5, 20647769, 0), (7, 2424859, 0), (11, 1, 0), (13, 1, 0), (17, 1532755369, 0),
    (19, 1, 0), (23, 1, 0), (29, 17509, 0), (31, 14591, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 14591, 0), (59, 1, 0), (61, 1, 0), (67, 255473819, 0), (71, 17509, 0),
    (73, 1, 0), (79, 2299089283, 0), (83, 1, 0), (89, 26263, 0), (97, 1, 0), (1459, 1, 0),
    (17509, 1, 0), (2424859, 1, 0), (20647769, 17509, 0)],
    [
    (5, 20647769), (7, 2424859), (17, 17509)])

/-- The entry at `l = 1459` passes the row test (kernel evaluation). -/
theorem rowEntry1459_ok : rowTableCheck (2 ^ 50) [rowEntry1459] = true := by decide +kernel

/-- Rows and edges at `l = 1471`. -/
def rowEntry1471 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1471,
    [
    (3, 52957, 0), (5, 1168544749, 0), (7, 26479, 0), (11, 1, 0), (13, 1, 0), (17, 23537, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 52957, 0),
    (47, 23537, 0), (53, 1, 0), (59, 1, 0), (61, 26479, 0), (67, 1, 0), (71, 23537, 0),
    (73, 1, 0), (79, 1, 0), (83, 1038711347, 0), (89, 1, 0), (97, 26479, 0), (1471, 1, 0),
    (52957, 1, 0)],
    [
    (3, 52957)])

/-- The entry at `l = 1471` passes the row test (kernel evaluation). -/
theorem rowEntry1471_ok : rowTableCheck (2 ^ 50) [rowEntry1471] = true := by decide +kernel

/-- Rows and edges at `l = 1481`. -/
def rowEntry1481 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1481,
    [
    (3, 2963, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 2963, 0), (17, 1, 0), (19, 2963, 0),
    (23, 2963, 0), (29, 2963, 0), (31, 1, 0), (37, 26332181, 0), (41, 1, 0), (43, 2963, 0),
    (47, 1, 0), (53, 1, 0), (59, 26332181, 0), (61, 1, 0), (67, 8887, 0), (71, 2963, 0),
    (73, 1, 0), (79, 1, 0), (83, 2963, 0), (89, 1, 0), (97, 2963, 0), (1481, 26332181, 0),
    (2963, 1, 0)],
    [
    (3, 2963)])

/-- The entry at `l = 1481` passes the row test (kernel evaluation). -/
theorem rowEntry1481_ok : rowTableCheck (2 ^ 50) [rowEntry1481] = true := by decide +kernel

/-- Rows and edges at `l = 1483`. -/
def rowEntry1483 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1483,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 14831, 0), (47, 14831, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 14831, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (1483, 379649, 0), (379649, 1, 0)],
    [
    (1483, 379649)])

/-- The entry at `l = 1483` passes the row test (kernel evaluation). -/
theorem rowEntry1483_ok : rowTableCheck (2 ^ 50) [rowEntry1483] = true := by decide +kernel

/-- Rows and edges at `l = 1487`. -/
def rowEntry1487 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1487,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 8923, 0), (13, 1, 0), (17, 8923, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 8923, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 8923, 0), (89, 1, 0), (97, 8923, 0), (1487, 83273, 0), (83273, 8923, 0)],
    [
    (1487, 83273)])

/-- The entry at `l = 1487` passes the row test (kernel evaluation). -/
theorem rowEntry1487_ok : rowTableCheck (2 ^ 50) [rowEntry1487] = true := by decide +kernel

/-- Rows and edges at `l = 1489`. -/
def rowEntry1489 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1489,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 14891, 0), (19, 14891, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 14891, 0),
    (53, 1, 0), (59, 1, 0), (61, 59561, 0), (67, 1, 0), (71, 1, 0), (73, 14891, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1489, 59561, 0), (59561, 1, 0)],
    [
    (1489, 59561)])

/-- The entry at `l = 1489` passes the row test (kernel evaluation). -/
theorem rowEntry1489_ok : rowTableCheck (2 ^ 50) [rowEntry1489] = true := by decide +kernel

/-- Rows and edges at `l = 1493`. -/
def rowEntry1493 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1493,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 20903, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (1493, 2538101, 0), (2538101, 20903, 0)],
    [
    (1493, 2538101)])

/-- The entry at `l = 1493` passes the row test (kernel evaluation). -/
theorem rowEntry1493_ok : rowTableCheck (2 ^ 50) [rowEntry1493] = true := by decide +kernel

/-- Rows and edges at `l = 1499`. -/
def rowEntry1499 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1499,
    [
    (3, 2999, 0), (5, 2999, 0), (7, 2999, 0), (11, 2999, 0), (13, 2999, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 17989, 0), (31, 53949011, 0), (37, 1, 0), (41, 47969, 0),
    (43, 143859031, 0), (47, 2999, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 2999, 0),
    (71, 2999, 0), (73, 2999, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 53949011, 0),
    (1499, 1, 0), (2999, 1, 0)],
    [
    (3, 2999)])

/-- The entry at `l = 1499` passes the row test (kernel evaluation). -/
theorem rowEntry1499_ok : rowTableCheck (2 ^ 50) [rowEntry1499] = true := by decide +kernel

/-- Rows and edges at `l = 1511`. -/
def rowEntry1511 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1511,
    [
    (3, 5963603506787, 0), (5, 1, 0), (7, 3023, 0), (11, 1, 0), (13, 108793, 0), (17, 1, 0),
    (19, 146171119, 0), (23, 3023, 0), (29, 3023, 0), (31, 108793, 0), (37, 3023, 0), (41, 1, 0),
    (43, 438416651, 0), (47, 3023, 0), (53, 9067, 0), (59, 3023, 0), (61, 3023, 0),
    (67, 3023, 0), (71, 3023, 0), (73, 1, 0), (79, 18133, 0), (83, 3023, 0), (89, 1, 0),
    (97, 3023, 0), (1511, 18133, 0), (3023, 1, 0)],
    [
    (3, 3023)])

/-- The entry at `l = 1511` passes the row test (kernel evaluation). -/
theorem rowEntry1511_ok : rowTableCheck (2 ^ 50) [rowEntry1511] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable06 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry1301, rowEntry1303, rowEntry1307, rowEntry1319, rowEntry1321, rowEntry1327,
    rowEntry1361, rowEntry1367, rowEntry1373, rowEntry1381, rowEntry1399, rowEntry1409,
    rowEntry1423, rowEntry1427, rowEntry1429, rowEntry1433, rowEntry1439, rowEntry1447,
    rowEntry1451, rowEntry1453, rowEntry1459, rowEntry1471, rowEntry1481, rowEntry1483,
    rowEntry1487, rowEntry1489, rowEntry1493, rowEntry1499, rowEntry1511]

/-- Every entry of `rowTable06` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable06_ok : rowTableCheck (2 ^ 50) rowTable06 = true :=
  rowTableCheck_cons_of rowEntry1301_ok
    (rowTableCheck_cons_of rowEntry1303_ok
    (rowTableCheck_cons_of rowEntry1307_ok
    (rowTableCheck_cons_of rowEntry1319_ok
    (rowTableCheck_cons_of rowEntry1321_ok
    (rowTableCheck_cons_of rowEntry1327_ok
    (rowTableCheck_cons_of rowEntry1361_ok
    (rowTableCheck_cons_of rowEntry1367_ok
    (rowTableCheck_cons_of rowEntry1373_ok
    (rowTableCheck_cons_of rowEntry1381_ok
    (rowTableCheck_cons_of rowEntry1399_ok
    (rowTableCheck_cons_of rowEntry1409_ok
    (rowTableCheck_cons_of rowEntry1423_ok
    (rowTableCheck_cons_of rowEntry1427_ok
    (rowTableCheck_cons_of rowEntry1429_ok
    (rowTableCheck_cons_of rowEntry1433_ok
    (rowTableCheck_cons_of rowEntry1439_ok
    (rowTableCheck_cons_of rowEntry1447_ok
    (rowTableCheck_cons_of rowEntry1451_ok
    (rowTableCheck_cons_of rowEntry1453_ok
    (rowTableCheck_cons_of rowEntry1459_ok
    (rowTableCheck_cons_of rowEntry1471_ok
    (rowTableCheck_cons_of rowEntry1481_ok
    (rowTableCheck_cons_of rowEntry1483_ok
    (rowTableCheck_cons_of rowEntry1487_ok
    (rowTableCheck_cons_of rowEntry1489_ok
    (rowTableCheck_cons_of rowEntry1493_ok
    (rowTableCheck_cons_of rowEntry1499_ok
    (rowTableCheck_cons_of rowEntry1511_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))))

end OddPerfect.SixData
