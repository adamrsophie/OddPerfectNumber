import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 337 to 503 (29 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 10 ^ 8`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 337`. -/
def rowEntry337 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (337,
    [
    (3, 8089, 0), (5, 1, 0), (7, 1, 0), (11, 6067, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 42463, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 6067, 0), (89, 343483207, 0), (97, 6067, 0), (337, 1, 0), (8089, 6067, 0)],
    [
    (3, 8089)])

/-- The entry at `l = 337` passes the row test (kernel evaluation). -/
theorem rowEntry337_ok : rowTableCheck (10 ^ 8) [rowEntry337] = true := by decide +kernel

/-- Rows and edges at `l = 347`. -/
def rowEntry347 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (347,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 17347919, 0), (13, 25679, 0), (17, 2083, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 53489357, 0), (37, 2083, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 16657, 0), (59, 16657, 0), (61, 6247, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 2083, 0), (83, 1, 0), (89, 2777, 0), (97, 1, 0), (347, 152681, 0),
    (152681, 1, 0)],
    [
    (347, 152681)])

/-- The entry at `l = 347` passes the row test (kernel evaluation). -/
theorem rowEntry347_ok : rowTableCheck (10 ^ 8) [rowEntry347] = true := by decide +kernel

/-- Rows and edges at `l = 349`. -/
def rowEntry349 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (349,
    [
    (3, 1, 0), (5, 1, 0), (7, 127037, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 28619, 0), (59, 3491, 0), (61, 1, 0), (67, 3491, 0), (71, 1, 0), (73, 28619, 0),
    (79, 127037, 0), (83, 1, 0), (89, 1, 0), (97, 28619, 0), (349, 3491, 0), (3491, 1, 0)],
    [
    (349, 3491)])

/-- The entry at `l = 349` passes the row test (kernel evaluation). -/
theorem rowEntry349_ok : rowTableCheck (10 ^ 8) [rowEntry349] = true := by decide +kernel

/-- Rows and edges at `l = 353`. -/
def rowEntry353 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (353,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 4943, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 4943, 0),
    (89, 1, 0), (97, 1, 0), (353, 4943, 0), (4943, 1, 0)],
    [
    (353, 4943)])

/-- The entry at `l = 353` passes the row test (kernel evaluation). -/
theorem rowEntry353_ok : rowTableCheck (10 ^ 8) [rowEntry353] = true := by decide +kernel

/-- Rows and edges at `l = 359`. -/
def rowEntry359 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (359,
    [
    (3, 719, 0), (5, 719, 0), (7, 719, 0), (11, 1, 0), (13, 8260591, 0), (17, 1, 0), (19, 1, 0),
    (23, 11489, 0), (29, 719, 0), (31, 719, 0), (37, 719, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 719, 0), (61, 719, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 719, 0), (89, 1, 0), (97, 1, 0), (359, 1, 0), (719, 1, 0)],
    [
    (3, 719)])

/-- The entry at `l = 359` passes the row test (kernel evaluation). -/
theorem rowEntry359_ok : rowTableCheck (10 ^ 8) [rowEntry359] = true := by decide +kernel

/-- Rows and edges at `l = 367`. -/
def rowEntry367 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (367,
    [
    (3, 11665463, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 3671, 0), (37, 38903, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 38903, 0), (73, 1, 0), (79, 1, 0),
    (83, 3671, 0), (89, 1, 0), (97, 1, 0), (367, 1, 0), (11665463, 1, 0)],
    [
    (3, 11665463)])

/-- The entry at `l = 367` passes the row test (kernel evaluation). -/
theorem rowEntry367_ok : rowTableCheck (10 ^ 8) [rowEntry367] = true := by decide +kernel

/-- Rows and edges at `l = 373`. -/
def rowEntry373 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (373,
    [
    (3, 1, 0), (5, 2239, 0), (7, 2239, 0), (11, 1, 0), (13, 2239, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 3342827, 0),
    (47, 3342827, 0), (53, 3342827, 0), (59, 26111, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 2239, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (373, 87284555797, 0),
    (1493, 1, 0)],
    [
    (373, 1493)])

/-- The entry at `l = 373` passes the row test (kernel evaluation). -/
theorem rowEntry373_ok : rowTableCheck (10 ^ 8) [rowEntry373] = true := by decide +kernel

/-- Rows and edges at `l = 379`. -/
def rowEntry379 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (379,
    [
    (3, 1, 2), (5, 313747571, 0), (7, 1, 0), (11, 15919, 0), (13, 19709, 0), (17, 1, 0),
    (19, 54577, 0), (23, 7023629, 0), (29, 4549, 0), (31, 1, 0), (37, 1, 0), (41, 163729, 0),
    (43, 31079, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 4549, 0), (79, 1, 0), (83, 1, 0), (89, 4549, 0), (97, 6823, 0), (379, 1, 0),
    (4549, 1, 0), (15919, 1, 0), (19709, 1, 0), (31079, 1, 0), (54577, 1, 0), (163729, 1, 0),
    (7023629, 31037827, 0)],
    [
    (5, 15919), (11, 15919), (13, 19709), (19, 54577), (23, 7023629), (29, 4549), (41, 163729),
    (43, 31079)])

/-- The entry at `l = 379` passes the row test (kernel evaluation). -/
theorem rowEntry379_ok : rowTableCheck (10 ^ 8) [rowEntry379] = true := by decide +kernel

/-- Rows and edges at `l = 383`. -/
def rowEntry383 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (383,
    [
    (3, 23747, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (383, 1, 0), (23747, 1, 0)],
    [
    (3, 23747)])

/-- The entry at `l = 383` passes the row test (kernel evaluation). -/
theorem rowEntry383_ok : rowTableCheck (10 ^ 8) [rowEntry383] = true := by decide +kernel

/-- Rows and edges at `l = 389`. -/
def rowEntry389 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (389,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (389, 16339, 0), (16339, 1, 0)],
    [
    (389, 16339)])

/-- The entry at `l = 389` passes the row test (kernel evaluation). -/
theorem rowEntry389_ok : rowTableCheck (10 ^ 8) [rowEntry389] = true := by decide +kernel

/-- Rows and edges at `l = 397`. -/
def rowEntry397 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (397,
    [
    (3, 1, 0), (5, 1, 0), (7, 26491811, 0), (11, 2383, 0), (13, 1, 0), (17, 1, 0), (19, 2383, 0),
    (23, 1, 0), (29, 1, 0), (31, 2383, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (397, 26491811, 0), (2383, 1, 0)],
    [
    (397, 2383)])

/-- The entry at `l = 397` passes the row test (kernel evaluation). -/
theorem rowEntry397_ok : rowTableCheck (10 ^ 8) [rowEntry397] = true := by decide +kernel

/-- Rows and edges at `l = 401`. -/
def rowEntry401 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (401,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 4813, 0), (19, 3209, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 4813, 0), (71, 10427, 0), (73, 1, 0), (79, 3209, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (401, 16843, 0), (16843, 10427, 0)],
    [
    (401, 16843)])

/-- The entry at `l = 401` passes the row test (kernel evaluation). -/
theorem rowEntry401_ok : rowTableCheck (10 ^ 8) [rowEntry401] = true := by decide +kernel

/-- Rows and edges at `l = 409`. -/
def rowEntry409 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (409,
    [
    (3, 1, 0), (5, 4909, 0), (7, 4091, 0), (11, 1637, 0), (13, 1637, 0), (17, 1, 0), (19, 1, 0),
    (23, 46868947, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 4909, 0),
    (53, 191740862177, 0), (59, 1, 0), (61, 1, 0), (67, 1637, 0), (71, 1637, 0), (73, 1, 0),
    (79, 1, 0), (83, 20082719, 0), (89, 1, 0), (97, 1637, 0), (409, 1637, 0), (1637, 4091, 0)],
    [
    (409, 1637)])

/-- The entry at `l = 409` passes the row test (kernel evaluation). -/
theorem rowEntry409_ok : rowTableCheck (10 ^ 8) [rowEntry409] = true := by decide +kernel

/-- Rows and edges at `l = 419`. -/
def rowEntry419 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (419,
    [
    (3, 839, 0), (5, 839, 0), (7, 839, 0), (11, 33521, 0), (13, 1, 0), (17, 1, 0),
    (19, 28124119, 0), (23, 839, 0), (29, 1, 0), (31, 1, 0), (37, 839, 0), (41, 1, 0),
    (43, 839, 0), (47, 839, 0), (53, 839, 0), (59, 839, 0), (61, 839, 0), (67, 1, 0), (71, 1, 0),
    (73, 839, 0), (79, 1, 0), (83, 1, 0), (89, 33521, 0), (97, 5867, 0), (419, 1, 0),
    (839, 5867, 0)],
    [
    (3, 839)])

/-- The entry at `l = 419` passes the row test (kernel evaluation). -/
theorem rowEntry419_ok : rowTableCheck (10 ^ 8) [rowEntry419] = true := by decide +kernel

/-- Rows and edges at `l = 421`. -/
def rowEntry421 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (421,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 4211, 0), (37, 4211, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 4211, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (421, 6737, 0), (6737, 1, 0)],
    [
    (421, 6737)])

/-- The entry at `l = 421` passes the row test (kernel evaluation). -/
theorem rowEntry421_ok : rowTableCheck (10 ^ 8) [rowEntry421] = true := by decide +kernel

/-- Rows and edges at `l = 431`. -/
def rowEntry431 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (431,
    [
    (3, 863, 0), (5, 2063291821, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 863, 0),
    (19, 863, 0), (23, 1, 0), (29, 863, 0), (31, 863, 0), (37, 863, 0), (41, 2976487, 0),
    (43, 863, 0), (47, 1, 0), (53, 863, 0), (59, 863, 0), (61, 863, 0), (67, 1, 0), (71, 863, 0),
    (73, 1, 0), (79, 3449, 0), (83, 598229, 0), (89, 3449, 0), (97, 1, 0), (431, 1, 0),
    (863, 1, 0)],
    [
    (3, 863)])

/-- The entry at `l = 431` passes the row test (kernel evaluation). -/
theorem rowEntry431_ok : rowTableCheck (10 ^ 8) [rowEntry431] = true := by decide +kernel

/-- Rows and edges at `l = 433`. -/
def rowEntry433 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (433,
    [
    (3, 1, 0), (5, 1, 0), (7, 1733, 0), (11, 1, 0), (13, 5197, 0), (17, 25514959, 0), (19, 1, 0),
    (23, 1733, 0), (29, 1, 0), (31, 1733, 0), (37, 1, 0), (41, 76515431, 0), (43, 1733, 0),
    (47, 32909, 0), (53, 1, 0), (59, 1733, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1733, 0),
    (79, 1, 0), (83, 1, 0), (89, 57031297, 0), (97, 1, 0), (433, 1733, 0), (1733, 1, 0)],
    [
    (433, 1733)])

/-- The entry at `l = 433` passes the row test (kernel evaluation). -/
theorem rowEntry433_ok : rowTableCheck (10 ^ 8) [rowEntry433] = true := by decide +kernel

/-- Rows and edges at `l = 439`. -/
def rowEntry439 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (439,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 4391, 0), (17, 13171, 0), (19, 508363, 0),
    (23, 4391, 0), (29, 357347, 0), (31, 1, 0), (37, 4391, 0), (41, 4391, 0), (43, 341543, 0),
    (47, 18439, 0), (53, 1, 0), (59, 1, 0), (61, 158071609, 0), (67, 1, 0), (71, 1, 0),
    (73, 28097, 0), (79, 13171, 0), (83, 1, 0), (89, 1, 0), (97, 545239, 0), (439, 1, 0),
    (4391, 35999, 0), (13171, 1, 0), (18439, 1, 0), (28097, 1, 0), (341543, 1, 0),
    (357347, 1, 0), (508363, 4391, 0), (545239, 1, 0)],
    [
    (13, 4391), (17, 13171), (19, 508363), (23, 4391), (29, 357347), (37, 4391), (41, 4391),
    (43, 341543), (47, 18439), (61, 4391), (73, 28097), (79, 13171), (97, 545239)])

/-- The entry at `l = 439` passes the row test (kernel evaluation). -/
theorem rowEntry439_ok : rowTableCheck (10 ^ 8) [rowEntry439] = true := by decide +kernel

/-- Rows and edges at `l = 443`. -/
def rowEntry443 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (443,
    [
    (3, 887, 0), (5, 1, 0), (7, 887, 0), (11, 2358533, 0), (13, 887, 0), (17, 1, 0),
    (19, 887, 0), (23, 2659, 0), (29, 37696643, 0), (31, 1, 0), (37, 887, 0), (41, 1, 0),
    (43, 887, 0), (47, 887, 0), (53, 2659, 0), (59, 887, 0), (61, 14177, 0), (67, 2659, 0),
    (71, 887, 0), (73, 1, 0), (79, 1, 0), (83, 887, 0), (89, 1, 0), (97, 1, 0), (443, 1, 0),
    (887, 2659, 0)],
    [
    (3, 887)])

/-- The entry at `l = 443` passes the row test (kernel evaluation). -/
theorem rowEntry443_ok : rowTableCheck (10 ^ 8) [rowEntry443] = true := by decide +kernel

/-- Rows and edges at `l = 449`. -/
def rowEntry449 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (449,
    [
    (3, 14112071, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (449, 1, 0), (14112071, 1, 0)],
    [
    (3, 14112071)])

/-- The entry at `l = 449` passes the row test (kernel evaluation). -/
theorem rowEntry449_ok : rowTableCheck (10 ^ 8) [rowEntry449] = true := by decide +kernel

/-- Rows and edges at `l = 457`. -/
def rowEntry457 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (457,
    [
    (3, 1, 0), (5, 13711, 0), (7, 1, 0), (11, 1, 0), (13, 13711, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 13711, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (457, 98713, 0), (98713, 1, 0)],
    [
    (457, 98713)])

/-- The entry at `l = 457` passes the row test (kernel evaluation). -/
theorem rowEntry457_ok : rowTableCheck (10 ^ 8) [rowEntry457] = true := by decide +kernel

/-- Rows and edges at `l = 461`. -/
def rowEntry461 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (461,
    [
    (3, 11987, 0), (5, 1, 0), (7, 13831, 0), (11, 2767, 0), (13, 1, 0), (17, 2767, 0),
    (19, 2767, 0), (23, 2767, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (461, 13831, 0), (11987, 1, 0)],
    [
    (3, 11987)])

/-- The entry at `l = 461` passes the row test (kernel evaluation). -/
theorem rowEntry461_ok : rowTableCheck (10 ^ 8) [rowEntry461] = true := by decide +kernel

/-- Rows and edges at `l = 463`. -/
def rowEntry463 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (463,
    [
    (3, 11113, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 5557, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 5557, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (463, 5557, 0), (5557, 11113, 0)],
    [
    (463, 5557)])

/-- The entry at `l = 463` passes the row test (kernel evaluation). -/
theorem rowEntry463_ok : rowTableCheck (10 ^ 8) [rowEntry463] = true := by decide +kernel

/-- Rows and edges at `l = 467`. -/
def rowEntry467 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (467,
    [
    (3, 1, 0), (5, 1, 0), (7, 249526507, 0), (11, 1, 0), (13, 12143, 0), (17, 57598847, 0),
    (19, 2803, 0), (23, 2803, 0), (29, 17747, 0), (31, 1, 0), (37, 1, 0), (41, 20549, 0),
    (43, 26182823, 0), (47, 1, 0), (53, 12143, 0), (59, 464666559781, 0), (61, 1, 0), (67, 1, 0),
    (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (467, 268993, 0),
    (268993, 2803, 0)],
    [
    (467, 268993)])

/-- The entry at `l = 467` passes the row test (kernel evaluation). -/
theorem rowEntry467_ok : rowTableCheck (10 ^ 8) [rowEntry467] = true := by decide +kernel

/-- Rows and edges at `l = 479`. -/
def rowEntry479 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (479,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 33051959, 0), (13, 8623, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 3833, 0), (31, 5749, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 5749, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 3833, 0), (79, 1, 0),
    (83, 1, 0), (89, 5749, 0), (97, 1, 0), (479, 3833, 0), (3833, 1, 0)],
    [
    (479, 3833)])

/-- The entry at `l = 479` passes the row test (kernel evaluation). -/
theorem rowEntry479_ok : rowTableCheck (10 ^ 8) [rowEntry479] = true := by decide +kernel

/-- Rows and edges at `l = 487`. -/
def rowEntry487 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (487,
    [
    (3, 1, 0), (5, 1949, 0), (7, 1, 0), (11, 1, 0), (13, 56951729, 0), (17, 4871, 0), (19, 1, 0),
    (23, 1, 0), (29, 9493579, 0), (31, 1, 0), (37, 1949, 0), (41, 1, 0), (43, 15188557, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 7793, 0), (73, 1, 0),
    (79, 1, 0), (83, 23726641, 0), (89, 1949, 0), (97, 29221, 0), (487, 1949, 0),
    (1949, 142335491, 0)],
    [
    (487, 1949)])

/-- The entry at `l = 487` passes the row test (kernel evaluation). -/
theorem rowEntry487_ok : rowTableCheck (10 ^ 8) [rowEntry487] = true := by decide +kernel

/-- Rows and edges at `l = 491`. -/
def rowEntry491 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (491,
    [
    (3, 24133633, 0), (5, 1, 0), (7, 983, 0), (11, 1, 0), (13, 1, 0), (17, 3929, 0),
    (19, 983, 0), (23, 983, 0), (29, 1, 0), (31, 983, 0), (37, 983, 0), (41, 983, 0),
    (43, 983, 0), (47, 983, 0), (53, 3862207, 0), (59, 983, 0), (61, 1, 0), (67, 983, 0),
    (71, 1, 0), (73, 24551, 0), (79, 24133633, 0), (83, 1, 0), (89, 983, 0), (97, 3929, 0),
    (491, 1, 0), (983, 1, 0)],
    [
    (3, 983)])

/-- The entry at `l = 491` passes the row test (kernel evaluation). -/
theorem rowEntry491_ok : rowTableCheck (10 ^ 8) [rowEntry491] = true := by decide +kernel

/-- Rows and edges at `l = 499`. -/
def rowEntry499 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (499,
    [
    (3, 1, 0), (5, 1, 0), (7, 1997, 0), (11, 1, 0), (13, 1, 0), (17, 1997, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1997, 0), (59, 1, 0), (61, 1997, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (499, 1997, 0), (1997, 1, 0)],
    [
    (499, 1997)])

/-- The entry at `l = 499` passes the row test (kernel evaluation). -/
theorem rowEntry499_ok : rowTableCheck (10 ^ 8) [rowEntry499] = true := by decide +kernel

/-- Rows and edges at `l = 503`. -/
def rowEntry503 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (503,
    [
    (3, 85030139, 0), (5, 30181, 0), (7, 1, 0), (11, 1, 0), (13, 3019, 0), (17, 1, 0),
    (19, 1, 0), (23, 7043, 0), (29, 1, 0), (31, 30181, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 12073, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 3019, 0), (83, 1, 0), (89, 1, 0), (97, 3019, 0), (503, 1, 0), (7043, 1, 0)],
    [
    (3, 7043)])

/-- The entry at `l = 503` passes the row test (kernel evaluation). -/
theorem rowEntry503_ok : rowTableCheck (10 ^ 8) [rowEntry503] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable01 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry337, rowEntry347, rowEntry349, rowEntry353, rowEntry359, rowEntry367, rowEntry373,
    rowEntry379, rowEntry383, rowEntry389, rowEntry397, rowEntry401, rowEntry409, rowEntry419,
    rowEntry421, rowEntry431, rowEntry433, rowEntry439, rowEntry443, rowEntry449, rowEntry457,
    rowEntry461, rowEntry463, rowEntry467, rowEntry479, rowEntry487, rowEntry491, rowEntry499,
    rowEntry503]

/-- Every entry of `rowTable01` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable01_ok : rowTableCheck (10 ^ 8) rowTable01 = true :=
  rowTableCheck_cons_of rowEntry337_ok
    (rowTableCheck_cons_of rowEntry347_ok
    (rowTableCheck_cons_of rowEntry349_ok
    (rowTableCheck_cons_of rowEntry353_ok
    (rowTableCheck_cons_of rowEntry359_ok
    (rowTableCheck_cons_of rowEntry367_ok
    (rowTableCheck_cons_of rowEntry373_ok
    (rowTableCheck_cons_of rowEntry379_ok
    (rowTableCheck_cons_of rowEntry383_ok
    (rowTableCheck_cons_of rowEntry389_ok
    (rowTableCheck_cons_of rowEntry397_ok
    (rowTableCheck_cons_of rowEntry401_ok
    (rowTableCheck_cons_of rowEntry409_ok
    (rowTableCheck_cons_of rowEntry419_ok
    (rowTableCheck_cons_of rowEntry421_ok
    (rowTableCheck_cons_of rowEntry431_ok
    (rowTableCheck_cons_of rowEntry433_ok
    (rowTableCheck_cons_of rowEntry439_ok
    (rowTableCheck_cons_of rowEntry443_ok
    (rowTableCheck_cons_of rowEntry449_ok
    (rowTableCheck_cons_of rowEntry457_ok
    (rowTableCheck_cons_of rowEntry461_ok
    (rowTableCheck_cons_of rowEntry463_ok
    (rowTableCheck_cons_of rowEntry467_ok
    (rowTableCheck_cons_of rowEntry479_ok
    (rowTableCheck_cons_of rowEntry487_ok
    (rowTableCheck_cons_of rowEntry491_ok
    (rowTableCheck_cons_of rowEntry499_ok
    (rowTableCheck_cons_of rowEntry503_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))))

end OddPerfect.SixData
