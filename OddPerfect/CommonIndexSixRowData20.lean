import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 4421 to 4649 (28 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 4421`. -/
def rowEntry4421 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4421,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 79579, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 79579, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4421, 79579, 0), (79579, 1, 0)],
    [
    (4421, 79579)])

/-- The entry at `l = 4421` passes the row test (kernel evaluation). -/
theorem rowEntry4421_ok : rowTableCheck (2 ^ 50) [rowEntry4421] = true := by decide +kernel

/-- Rows and edges at `l = 4423`. -/
def rowEntry4423 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4423,
    [
    (3, 265381, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 2034581, 0),
    (23, 53077, 0), (29, 26539, 0), (31, 1, 0), (37, 26539, 0), (41, 53077, 0), (43, 26539, 0),
    (47, 1878138491, 0), (53, 1, 0), (59, 53077, 0), (61, 1, 0), (67, 3821224889157271, 0),
    (71, 1, 0), (73, 1, 0), (79, 26539, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4423, 1, 0),
    (265381, 1, 0)],
    [
    (3, 265381)])

/-- The entry at `l = 4423` passes the row test (kernel evaluation). -/
theorem rowEntry4423_ok : rowTableCheck (2 ^ 50) [rowEntry4423] = true := by decide +kernel

/-- Rows and edges at `l = 4441`. -/
def rowEntry4441 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4441,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 26647, 0), (17, 26647, 0), (19, 1, 0),
    (23, 1, 0), (29, 26647, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 26647, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 26647, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4441, 69945751, 0), (69945751, 1, 0)],
    [
    (4441, 69945751)])

/-- The entry at `l = 4441` passes the row test (kernel evaluation). -/
theorem rowEntry4441_ok : rowTableCheck (2 ^ 50) [rowEntry4441] = true := by decide +kernel

/-- Rows and edges at `l = 4447`. -/
def rowEntry4447 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4447,
    [
    (3, 1, 0), (5, 17789, 0), (7, 26683, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 17789, 0),
    (23, 1, 0), (29, 71153, 0), (31, 26683, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 26683, 0),
    (83, 17789, 0), (89, 71153, 0), (97, 26683, 0), (4447, 17789, 0), (17789, 1, 0)],
    [
    (4447, 17789)])

/-- The entry at `l = 4447` passes the row test (kernel evaluation). -/
theorem rowEntry4447_ok : rowTableCheck (2 ^ 50) [rowEntry4447] = true := by decide +kernel

/-- Rows and edges at `l = 4451`. -/
def rowEntry4451 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4451,
    [
    (3, 1, 0), (5, 1, 0), (7, 115727, 0), (11, 115727, 0), (13, 89021, 0), (17, 1, 0),
    (19, 1, 0), (23, 213649, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 213649, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 89021, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4451, 1370909, 0), (1370909, 1, 0)],
    [
    (4451, 1370909)])

/-- The entry at `l = 4451` passes the row test (kernel evaluation). -/
theorem rowEntry4451_ok : rowTableCheck (2 ^ 50) [rowEntry4451] = true := by decide +kernel

/-- Rows and edges at `l = 4457`. -/
def rowEntry4457 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4457,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 115883, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (4457, 115883, 0), (115883, 1, 0)],
    [
    (4457, 115883)])

/-- The entry at `l = 4457` passes the row test (kernel evaluation). -/
theorem rowEntry4457_ok : rowTableCheck (2 ^ 50) [rowEntry4457] = true := by decide +kernel

/-- Rows and edges at `l = 4463`. -/
def rowEntry4463 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4463,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 160669, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 89261, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4463, 160669, 0), (160669, 89261, 0)],
    [
    (4463, 160669)])

/-- The entry at `l = 4463` passes the row test (kernel evaluation). -/
theorem rowEntry4463_ok : rowTableCheck (2 ^ 50) [rowEntry4463] = true := by decide +kernel

/-- Rows and edges at `l = 4481`. -/
def rowEntry4481 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4481,
    [
    (3, 8963, 0), (5, 1, 0), (7, 8963, 0), (11, 1, 0), (13, 1, 0), (17, 8963, 0), (19, 8963, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 8963, 0), (41, 8963, 0), (43, 8963, 0),
    (47, 8963, 0), (53, 8963, 0), (59, 8963, 0), (61, 8963, 0), (67, 8963, 0),
    (71, 3695023639, 0), (73, 8963, 0), (79, 1, 0), (83, 8963, 0), (89, 1, 0), (97, 412253, 0),
    (4481, 8963, 0), (8963, 1, 0)],
    [
    (3, 8963)])

/-- The entry at `l = 4481` passes the row test (kernel evaluation). -/
theorem rowEntry4481_ok : rowTableCheck (2 ^ 50) [rowEntry4481] = true := by decide +kernel

/-- Rows and edges at `l = 4483`. -/
def rowEntry4483 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4483,
    [
    (3, 1, 2), (5, 3927109, 0), (7, 1, 2), (11, 1, 0), (13, 98627, 0), (17, 1, 0),
    (19, 12471707, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 914533, 0), (41, 233117, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 806941, 0), (61, 179321, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 295879, 0), (89, 1, 0), (97, 1, 0), (4483, 1, 0), (98627, 1, 0),
    (179321, 1, 0), (233117, 1, 0), (295879, 1, 0), (806941, 1, 0), (914533, 1, 0),
    (3927109, 1, 0), (12471707, 1, 0)],
    [
    (5, 3927109), (13, 98627), (19, 12471707), (37, 914533), (41, 233117), (59, 806941),
    (61, 179321), (83, 295879)])

/-- The entry at `l = 4483` passes the row test (kernel evaluation). -/
theorem rowEntry4483_ok : rowTableCheck (2 ^ 50) [rowEntry4483] = true := by decide +kernel

/-- Rows and edges at `l = 4493`. -/
def rowEntry4493 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4493,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 62903, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 62903, 0), (71, 1, 0), (73, 62903, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (4493, 62903, 0), (62903, 1, 0)],
    [
    (4493, 62903)])

/-- The entry at `l = 4493` passes the row test (kernel evaluation). -/
theorem rowEntry4493_ok : rowTableCheck (2 ^ 50) [rowEntry4493] = true := by decide +kernel

/-- Rows and edges at `l = 4507`. -/
def rowEntry4507 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4507,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 27043, 0), (17, 1, 0), (19, 1, 0),
    (23, 135211, 0), (29, 1, 0), (31, 1, 0), (37, 27043, 0), (41, 1, 0), (43, 3656511073, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 27043, 0), (67, 27043, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 135211, 0), (97, 1, 0), (4507, 270421, 0), (270421, 1, 0)],
    [
    (4507, 270421)])

/-- The entry at `l = 4507` passes the row test (kernel evaluation). -/
theorem rowEntry4507_ok : rowTableCheck (2 ^ 50) [rowEntry4507] = true := by decide +kernel

/-- Rows and edges at `l = 4513`. -/
def rowEntry4513 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4513,
    [
    (3, 1, 0), (5, 135391, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 32995192873, 0), (59, 45131, 0), (61, 1, 0), (67, 135391, 0), (71, 1, 0),
    (73, 135391, 0), (79, 1, 0), (83, 1, 0), (89, 243703, 0), (97, 1, 0), (4513, 45131, 0),
    (45131, 1, 0)],
    [
    (4513, 45131)])

/-- The entry at `l = 4513` passes the row test (kernel evaluation). -/
theorem rowEntry4513_ok : rowTableCheck (2 ^ 50) [rowEntry4513] = true := by decide +kernel

/-- Rows and edges at `l = 4517`. -/
def rowEntry4517 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4517,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 27103, 0), (43, 1, 0), (47, 81307, 0), (53, 1, 0),
    (59, 36137, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 2203663621, 0), (97, 1, 0), (4517, 36137, 0), (36137, 1, 0)],
    [
    (4517, 36137)])

/-- The entry at `l = 4517` passes the row test (kernel evaluation). -/
theorem rowEntry4517_ok : rowTableCheck (2 ^ 50) [rowEntry4517] = true := by decide +kernel

/-- Rows and edges at `l = 4519`. -/
def rowEntry4519 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4519,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 18077, 0), (13, 45191, 0), (17, 1, 0), (19, 1, 0),
    (23, 81343, 0), (29, 45191, 0), (31, 18077, 0), (37, 1, 0), (41, 1, 0), (43, 18077, 0),
    (47, 1, 0), (53, 18077, 0), (59, 1, 0), (61, 1, 0), (67, 81343, 0), (71, 1, 0),
    (73, 18077, 0), (79, 18077, 0), (83, 1, 0), (89, 18077, 0), (97, 816917707, 0),
    (4519, 18077, 0), (18077, 3675971513, 0)],
    [
    (4519, 18077)])

/-- The entry at `l = 4519` passes the row test (kernel evaluation). -/
theorem rowEntry4519_ok : rowTableCheck (2 ^ 50) [rowEntry4519] = true := by decide +kernel

/-- Rows and edges at `l = 4523`. -/
def rowEntry4523 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4523,
    [
    (3, 58672357, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1329763, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1329763, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4523, 1, 0), (58672357, 1, 0)],
    [
    (3, 58672357)])

/-- The entry at `l = 4523` passes the row test (kernel evaluation). -/
theorem rowEntry4523_ok : rowTableCheck (2 ^ 50) [rowEntry4523] = true := by decide +kernel

/-- Rows and edges at `l = 4547`. -/
def rowEntry4547 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4547,
    [
    (3, 3546661, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 27283, 0), (19, 1, 0),
    (23, 1, 0), (29, 27283, 0), (31, 27283, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 27283, 0),
    (83, 1, 0), (89, 27283, 0), (97, 1, 0), (4547, 1, 0), (3546661, 1, 0)],
    [
    (3, 3546661)])

/-- The entry at `l = 4547` passes the row test (kernel evaluation). -/
theorem rowEntry4547_ok : rowTableCheck (2 ^ 50) [rowEntry4547] = true := by decide +kernel

/-- Rows and edges at `l = 4549`. -/
def rowEntry4549 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4549,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 154667, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 136471, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 154667, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 154667, 0), (4549, 136471, 0), (136471, 1, 0)],
    [
    (4549, 136471)])

/-- The entry at `l = 4549` passes the row test (kernel evaluation). -/
theorem rowEntry4549_ok : rowTableCheck (2 ^ 50) [rowEntry4549] = true := by decide +kernel

/-- Rows and edges at `l = 4561`. -/
def rowEntry4561 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4561,
    [
    (3, 5911057, 0), (5, 1, 0), (7, 1, 0), (11, 27367, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 301027, 0), (37, 538199, 0), (41, 538199, 0), (43, 27367, 0),
    (47, 301027, 0), (53, 1, 0), (59, 27367, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 27367, 0), (97, 1, 0), (4561, 1, 0), (5911057, 1, 0)],
    [
    (3, 5911057)])

/-- The entry at `l = 4561` passes the row test (kernel evaluation). -/
theorem rowEntry4561_ok : rowTableCheck (2 ^ 50) [rowEntry4561] = true := by decide +kernel

/-- Rows and edges at `l = 4567`. -/
def rowEntry4567 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4567,
    [
    (3, 1, 0), (5, 18269, 0), (7, 1, 0), (11, 1, 0), (13, 18269, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 18269, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 18269, 0), (79, 18269, 0),
    (83, 3337399189, 0), (89, 1, 0), (97, 1, 0), (4567, 18269, 0), (18269, 182681, 0)],
    [
    (4567, 18269)])

/-- The entry at `l = 4567` passes the row test (kernel evaluation). -/
theorem rowEntry4567_ok : rowTableCheck (2 ^ 50) [rowEntry4567] = true := by decide +kernel

/-- Rows and edges at `l = 4583`. -/
def rowEntry4583 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4583,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (4583, 714949, 0), (714949, 1, 0)],
    [
    (4583, 714949)])

/-- The entry at `l = 4583` passes the row test (kernel evaluation). -/
theorem rowEntry4583_ok : rowTableCheck (2 ^ 50) [rowEntry4583] = true := by decide +kernel

/-- Rows and edges at `l = 4591`. -/
def rowEntry4591 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4591,
    [
    (3, 20328949, 0), (5, 1, 0), (7, 1, 0), (11, 128549, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 128549, 0), (79, 128549, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4591, 1, 0), (20328949, 1, 0)],
    [
    (3, 20328949)])

/-- The entry at `l = 4591` passes the row test (kernel evaluation). -/
theorem rowEntry4591_ok : rowTableCheck (2 ^ 50) [rowEntry4591] = true := by decide +kernel

/-- Rows and edges at `l = 4597`. -/
def rowEntry4597 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4597,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 349373, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 349373, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 73553, 0), (97, 1, 0), (4597, 827461, 0), (827461, 73553, 0)],
    [
    (4597, 827461)])

/-- The entry at `l = 4597` passes the row test (kernel evaluation). -/
theorem rowEntry4597_ok : rowTableCheck (2 ^ 50) [rowEntry4597] = true := by decide +kernel

/-- Rows and edges at `l = 4603`. -/
def rowEntry4603 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4603,
    [
    (3, 1, 0), (5, 165709, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 18413, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 18413, 0), (47, 18413, 0),
    (53, 1, 0), (59, 1, 0), (61, 18413, 0), (67, 18413, 0), (71, 18413, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 18413, 0), (97, 1, 0), (4603, 3051199817, 0), (18413, 1, 0)],
    [
    (4603, 18413)])

/-- The entry at `l = 4603` passes the row test (kernel evaluation). -/
theorem rowEntry4603_ok : rowTableCheck (2 ^ 50) [rowEntry4603] = true := by decide +kernel

/-- Rows and edges at `l = 4621`. -/
def rowEntry4621 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4621,
    [
    (3, 166357, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 166357, 0),
    (83, 101663, 0), (89, 101663, 0), (97, 1, 0), (4621, 166357, 0), (166357, 1, 0)],
    [
    (3, 166357)])

/-- The entry at `l = 4621` passes the row test (kernel evaluation). -/
theorem rowEntry4621_ok : rowTableCheck (2 ^ 50) [rowEntry4621] = true := by decide +kernel

/-- Rows and edges at `l = 4637`. -/
def rowEntry4637 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4637,
    [
    (3, 120563, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 27823, 0), (17, 120563, 0),
    (19, 37097, 0), (23, 1, 0), (29, 37097, 0), (31, 1, 0), (37, 28899444047, 0),
    (41, 120563, 0), (43, 1, 0), (47, 1038689, 0), (53, 64919, 0), (59, 1032149831, 0),
    (61, 1, 0), (67, 1806241337, 0), (71, 1, 0), (73, 1, 0), (79, 27823, 0), (83, 64919, 0),
    (89, 1, 0), (97, 1, 0), (4637, 7826829397, 0), (64919, 1, 0)],
    [
    (4637, 64919)])

/-- The entry at `l = 4637` passes the row test (kernel evaluation). -/
theorem rowEntry4637_ok : rowTableCheck (2 ^ 50) [rowEntry4637] = true := by decide +kernel

/-- Rows and edges at `l = 4639`. -/
def rowEntry4639 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4639,
    [
    (3, 1, 0), (5, 102059, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 102059, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4639, 6457489, 0), (6457489, 1, 0)],
    [
    (4639, 6457489)])

/-- The entry at `l = 4639` passes the row test (kernel evaluation). -/
theorem rowEntry4639_ok : rowTableCheck (2 ^ 50) [rowEntry4639] = true := by decide +kernel

/-- Rows and edges at `l = 4643`. -/
def rowEntry4643 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4643,
    [
    (3, 18712218601, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 287867, 0), (29, 1, 0), (31, 65003, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 65003, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4643, 1, 0), (65003, 1, 0)],
    [
    (3, 65003)])

/-- The entry at `l = 4643` passes the row test (kernel evaluation). -/
theorem rowEntry4643_ok : rowTableCheck (2 ^ 50) [rowEntry4643] = true := by decide +kernel

/-- Rows and edges at `l = 4649`. -/
def rowEntry4649 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4649,
    [
    (3, 1, 0), (5, 1, 0), (7, 502093, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 502093, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4649, 5774059, 0), (5774059, 1, 0)],
    [
    (4649, 5774059)])

/-- The entry at `l = 4649` passes the row test (kernel evaluation). -/
theorem rowEntry4649_ok : rowTableCheck (2 ^ 50) [rowEntry4649] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable20 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry4421, rowEntry4423, rowEntry4441, rowEntry4447, rowEntry4451, rowEntry4457,
    rowEntry4463, rowEntry4481, rowEntry4483, rowEntry4493, rowEntry4507, rowEntry4513,
    rowEntry4517, rowEntry4519, rowEntry4523, rowEntry4547, rowEntry4549, rowEntry4561,
    rowEntry4567, rowEntry4583, rowEntry4591, rowEntry4597, rowEntry4603, rowEntry4621,
    rowEntry4637, rowEntry4639, rowEntry4643, rowEntry4649]

/-- Every entry of `rowTable20` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable20_ok : rowTableCheck (2 ^ 50) rowTable20 = true :=
  rowTableCheck_cons_of rowEntry4421_ok
    (rowTableCheck_cons_of rowEntry4423_ok
    (rowTableCheck_cons_of rowEntry4441_ok
    (rowTableCheck_cons_of rowEntry4447_ok
    (rowTableCheck_cons_of rowEntry4451_ok
    (rowTableCheck_cons_of rowEntry4457_ok
    (rowTableCheck_cons_of rowEntry4463_ok
    (rowTableCheck_cons_of rowEntry4481_ok
    (rowTableCheck_cons_of rowEntry4483_ok
    (rowTableCheck_cons_of rowEntry4493_ok
    (rowTableCheck_cons_of rowEntry4507_ok
    (rowTableCheck_cons_of rowEntry4513_ok
    (rowTableCheck_cons_of rowEntry4517_ok
    (rowTableCheck_cons_of rowEntry4519_ok
    (rowTableCheck_cons_of rowEntry4523_ok
    (rowTableCheck_cons_of rowEntry4547_ok
    (rowTableCheck_cons_of rowEntry4549_ok
    (rowTableCheck_cons_of rowEntry4561_ok
    (rowTableCheck_cons_of rowEntry4567_ok
    (rowTableCheck_cons_of rowEntry4583_ok
    (rowTableCheck_cons_of rowEntry4591_ok
    (rowTableCheck_cons_of rowEntry4597_ok
    (rowTableCheck_cons_of rowEntry4603_ok
    (rowTableCheck_cons_of rowEntry4621_ok
    (rowTableCheck_cons_of rowEntry4637_ok
    (rowTableCheck_cons_of rowEntry4639_ok
    (rowTableCheck_cons_of rowEntry4643_ok
    (rowTableCheck_cons_of rowEntry4649_ok
    (rowTableCheck_nil _))))))))))))))))))))))))))))

end OddPerfect.SixData
