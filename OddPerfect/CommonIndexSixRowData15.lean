import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 3313 to 3527 (27 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 3313`. -/
def rowEntry3313 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3313,
    [
    (3, 1, 2), (5, 99391, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 112643, 0), (19, 1, 0),
    (23, 510203, 0), (29, 112643, 0), (31, 470447, 0), (37, 1133047, 0), (41, 1, 0), (43, 1, 0),
    (47, 99391, 0), (53, 1, 0), (59, 1, 0), (61, 31440371, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 25715507, 0), (3313, 1, 0),
    (99391, 1, 0), (112643, 1, 0), (470447, 1, 0), (510203, 1, 0), (1133047, 1, 0),
    (25715507, 1, 0), (31440371, 1, 0)],
    [
    (5, 99391), (17, 112643), (23, 510203), (29, 112643), (31, 470447), (37, 1133047),
    (47, 99391), (61, 31440371), (97, 25715507)])

/-- The entry at `l = 3313` passes the row test (kernel evaluation). -/
theorem rowEntry3313_ok : rowTableCheck (2 ^ 50) [rowEntry3313] = true := by decide +kernel

/-- Rows and edges at `l = 3319`. -/
def rowEntry3319 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3319,
    [
    (3, 33191, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 79657, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 79657, 0), (97, 1, 0), (3319, 1, 0), (33191, 1, 0)],
    [
    (3, 33191)])

/-- The entry at `l = 3319` passes the row test (kernel evaluation). -/
theorem rowEntry3319_ok : rowTableCheck (2 ^ 50) [rowEntry3319] = true := by decide +kernel

/-- Rows and edges at `l = 3323`. -/
def rowEntry3323 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3323,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (3323, 39877, 0), (39877, 1, 0)],
    [
    (3323, 39877)])

/-- The entry at `l = 3323` passes the row test (kernel evaluation). -/
theorem rowEntry3323_ok : rowTableCheck (2 ^ 50) [rowEntry3323] = true := by decide +kernel

/-- Rows and edges at `l = 3329`. -/
def rowEntry3329 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3329,
    [
    (3, 6659, 0), (5, 6659, 0), (7, 346217, 0), (11, 1, 0), (13, 6659, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 9220797361, 0), (37, 6659, 0), (41, 1, 0),
    (43, 6659, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0),
    (71, 177349147, 0), (73, 177349147, 0), (79, 1, 0), (83, 6659, 0), (89, 177349147, 0),
    (97, 1, 0), (3329, 6659, 0), (6659, 1, 0)],
    [
    (3, 6659)])

/-- The entry at `l = 3329` passes the row test (kernel evaluation). -/
theorem rowEntry3329_ok : rowTableCheck (2 ^ 50) [rowEntry3329] = true := by decide +kernel

/-- Rows and edges at `l = 3331`. -/
def rowEntry3331 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3331,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 52371574219, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 33311, 0), (37, 975766935404497, 0), (41, 393059, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 4350287, 0), (61, 1292429, 0), (67, 33311, 0),
    (71, 1, 0), (73, 1, 0), (79, 219847, 0), (83, 1, 0), (89, 53522509, 0), (97, 659539, 0),
    (3331, 1, 0), (33311, 86412841973, 0), (133241, 1, 0), (219847, 1, 0), (393059, 1, 0),
    (659539, 1, 0), (1292429, 1, 0), (4350287, 1, 0), (53522509, 1, 0)],
    [
    (13, 133241), (31, 33311), (37, 33311), (41, 393059), (59, 4350287), (61, 1292429),
    (67, 33311), (79, 219847), (89, 53522509), (97, 659539)])

/-- The entry at `l = 3331` passes the row test (kernel evaluation). -/
theorem rowEntry3331_ok : rowTableCheck (2 ^ 50) [rowEntry3331] = true := by decide +kernel

/-- Rows and edges at `l = 3343`. -/
def rowEntry3343 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3343,
    [
    (3, 1, 2), (5, 120349, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 140407, 0),
    (19, 782263, 0), (23, 314243, 0), (29, 314243, 0), (31, 1, 0), (37, 73547, 0), (41, 1, 0),
    (43, 1, 0), (47, 401161, 0), (53, 1, 0), (59, 1, 0), (61, 120349, 0), (67, 16897842043, 0),
    (71, 67233232579, 0), (73, 1, 0), (79, 73547, 0), (83, 1, 0), (89, 120349, 0), (97, 1, 0),
    (3343, 1, 0), (73547, 1, 0), (120349, 73547, 0), (140407, 1, 0), (213953, 1, 0),
    (314243, 80233, 0), (401161, 80233, 0), (782263, 1, 0)],
    [
    (5, 120349), (17, 140407), (19, 782263), (23, 314243), (29, 314243), (37, 73547),
    (47, 401161), (61, 120349), (67, 120349), (71, 213953), (79, 73547), (89, 120349)])

/-- The entry at `l = 3343` passes the row test (kernel evaluation). -/
theorem rowEntry3343_ok : rowTableCheck (2 ^ 50) [rowEntry3343] = true := by decide +kernel

/-- Rows and edges at `l = 3347`. -/
def rowEntry3347 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3347,
    [
    (3, 1, 2), (5, 1, 2), (7, 26777, 0), (11, 26777, 0), (13, 1, 0), (17, 1, 0),
    (19, 91453429, 0), (23, 1, 0), (29, 1, 0), (31, 368171, 0), (37, 1, 0), (41, 1, 0),
    (43, 47641199, 0), (47, 26777, 0), (53, 1, 0), (59, 1, 0), (61, 2429923, 0), (67, 1, 0),
    (71, 26777, 0), (73, 1, 0), (79, 328007, 0), (83, 1, 0), (89, 2630743, 0), (97, 1, 0),
    (3347, 1, 0), (26777, 1, 0), (328007, 1, 0), (368171, 1, 0), (2429923, 1, 0),
    (2630743, 1, 0), (47641199, 187433, 0), (91453429, 187433, 0)],
    [
    (7, 26777), (11, 26777), (19, 91453429), (31, 368171), (43, 47641199), (47, 26777),
    (61, 2429923), (71, 26777), (79, 328007), (89, 2630743)])

/-- The entry at `l = 3347` passes the row test (kernel evaluation). -/
theorem rowEntry3347_ok : rowTableCheck (2 ^ 50) [rowEntry3347] = true := by decide +kernel

/-- Rows and edges at `l = 3359`. -/
def rowEntry3359 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3359,
    [
    (3, 6719, 0), (5, 6719, 0), (7, 6719, 0), (11, 1, 0), (13, 1, 0), (17, 6719, 0),
    (19, 6719, 0), (23, 1, 0), (29, 6719, 0), (31, 6719, 0), (37, 1, 0), (41, 6719, 0),
    (43, 1, 0), (47, 6719, 0), (53, 1, 0), (59, 6719, 0), (61, 6719, 0), (67, 1, 0), (71, 1, 0),
    (73, 6719, 0), (79, 1, 0), (83, 6719, 0), (89, 6719, 0), (97, 1, 0), (3359, 1, 0),
    (6719, 1, 0)],
    [
    (3, 6719)])

/-- The entry at `l = 3359` passes the row test (kernel evaluation). -/
theorem rowEntry3359_ok : rowTableCheck (2 ^ 50) [rowEntry3359] = true := by decide +kernel

/-- Rows and edges at `l = 3361`. -/
def rowEntry3361 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3361,
    [
    (3, 1, 0), (5, 94109, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 94109, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 94109, 0), (97, 1, 0), (3361, 557927, 0), (557927, 1, 0)],
    [
    (3361, 557927)])

/-- The entry at `l = 3361` passes the row test (kernel evaluation). -/
theorem rowEntry3361_ok : rowTableCheck (2 ^ 50) [rowEntry3361] = true := by decide +kernel

/-- Rows and edges at `l = 3371`. -/
def rowEntry3371 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3371,
    [
    (3, 734879, 0), (5, 1, 0), (7, 60679, 0), (11, 1, 0), (13, 107873, 0), (17, 1, 0),
    (19, 1, 0), (23, 60679, 0), (29, 1, 0), (31, 1, 0), (37, 60679, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 60679, 0), (59, 107873, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3371, 1, 0), (734879, 1, 0)],
    [
    (3, 734879)])

/-- The entry at `l = 3371` passes the row test (kernel evaluation). -/
theorem rowEntry3371_ok : rowTableCheck (2 ^ 50) [rowEntry3371] = true := by decide +kernel

/-- Rows and edges at `l = 3373`. -/
def rowEntry3373 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3373,
    [
    (3, 94228129, 0), (5, 1, 0), (7, 1, 0), (11, 80953, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 80953, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3373, 1, 0), (94228129, 1, 0)],
    [
    (3, 94228129)])

/-- The entry at `l = 3373` passes the row test (kernel evaluation). -/
theorem rowEntry3373_ok : rowTableCheck (2 ^ 50) [rowEntry3373] = true := by decide +kernel

/-- Rows and edges at `l = 3389`. -/
def rowEntry3389 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3389,
    [
    (3, 6779, 0), (5, 6779, 0), (7, 6779, 0), (11, 1, 0), (13, 1, 0), (17, 6779, 0),
    (19, 6779, 0), (23, 6779, 0), (29, 6779, 0), (31, 6779, 0), (37, 1, 0), (41, 1, 0),
    (43, 6779, 0), (47, 6779, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 6779, 0),
    (71, 6779, 0), (73, 1, 0), (79, 1, 0), (83, 6779, 0), (89, 1, 0), (97, 6779, 0),
    (3389, 6779, 0), (6779, 1, 0)],
    [
    (3, 6779)])

/-- The entry at `l = 3389` passes the row test (kernel evaluation). -/
theorem rowEntry3389_ok : rowTableCheck (2 ^ 50) [rowEntry3389] = true := by decide +kernel

/-- Rows and edges at `l = 3391`. -/
def rowEntry3391 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3391,
    [
    (3, 40693, 0), (5, 1, 0), (7, 20347, 0), (11, 20347, 0), (13, 1, 0), (17, 20347, 0),
    (19, 1, 0), (23, 827980471, 0), (29, 1, 0), (31, 1, 0), (37, 40693, 0), (41, 1, 0),
    (43, 20347, 0), (47, 20347, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 20347, 0),
    (71, 20347, 0), (73, 1, 0), (79, 1, 0), (83, 40693, 0), (89, 1, 0), (97, 1, 0), (3391, 1, 0),
    (40693, 1, 0)],
    [
    (3, 40693)])

/-- The entry at `l = 3391` passes the row test (kernel evaluation). -/
theorem rowEntry3391_ok : rowTableCheck (2 ^ 50) [rowEntry3391] = true := by decide +kernel

/-- Rows and edges at `l = 3407`. -/
def rowEntry3407 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3407,
    [
    (3, 122653, 0), (5, 1, 0), (7, 20443, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1671603667, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 20443, 0),
    (47, 1671603667, 0), (53, 20443, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 81769, 0),
    (73, 20443, 0), (79, 20443, 0), (83, 1, 0), (89, 122653, 0), (97, 1, 0), (3407, 1, 0),
    (122653, 1, 0)],
    [
    (3, 122653)])

/-- The entry at `l = 3407` passes the row test (kernel evaluation). -/
theorem rowEntry3407_ok : rowTableCheck (2 ^ 50) [rowEntry3407] = true := by decide +kernel

/-- Rows and edges at `l = 3413`. -/
def rowEntry3413 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3413,
    [
    (3, 6827, 0), (5, 20479, 0), (7, 1, 0), (11, 6827, 0), (13, 20479, 0), (17, 1, 0),
    (19, 1, 0), (23, 6827, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 6827, 0), (43, 6827, 0),
    (47, 1, 0), (53, 6827, 0), (59, 139810133, 0), (61, 6827, 0), (67, 1, 0), (71, 139810133, 0),
    (73, 6827, 0), (79, 6827, 0), (83, 1, 0), (89, 1, 0), (97, 20479, 0), (3413, 6827, 0),
    (6827, 1, 0)],
    [
    (3, 6827)])

/-- The entry at `l = 3413` passes the row test (kernel evaluation). -/
theorem rowEntry3413_ok : rowTableCheck (2 ^ 50) [rowEntry3413] = true := by decide +kernel

/-- Rows and edges at `l = 3433`. -/
def rowEntry3433 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3433,
    [
    (3, 1, 0), (5, 1, 0), (7, 20599, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 20599, 0), (29, 1, 0), (31, 1, 0), (37, 20599, 0), (41, 1, 0), (43, 1, 0),
    (47, 1697213407, 0), (53, 1, 0), (59, 20599, 0), (61, 1, 0), (67, 8910282841, 0), (71, 1, 0),
    (73, 1, 0), (79, 20599, 0), (83, 1, 0), (89, 1, 0), (97, 20599, 0), (3433, 20599, 0),
    (20599, 35639833687, 0)],
    [
    (3433, 20599)])

/-- The entry at `l = 3433` passes the row test (kernel evaluation). -/
theorem rowEntry3433_ok : rowTableCheck (2 ^ 50) [rowEntry3433] = true := by decide +kernel

/-- Rows and edges at `l = 3449`. -/
def rowEntry3449 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3449,
    [
    (3, 6899, 0), (5, 6899, 0), (7, 1, 0), (11, 6899, 0), (13, 6899, 0), (17, 1, 0),
    (19, 285542711, 0), (23, 6899, 0), (29, 41389, 0), (31, 285542711, 0), (37, 1, 0),
    (41, 1, 0), (43, 6899, 0), (47, 1, 0), (53, 6899, 0), (59, 6899, 0), (61, 1, 0), (67, 1, 0),
    (71, 1, 0), (73, 6899, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 6899, 0),
    (3449, 6899, 0), (6899, 1, 0)],
    [
    (3, 6899)])

/-- The entry at `l = 3449` passes the row test (kernel evaluation). -/
theorem rowEntry3449_ok : rowTableCheck (2 ^ 50) [rowEntry3449] = true := by decide +kernel

/-- Rows and edges at `l = 3457`. -/
def rowEntry3457 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3457,
    [
    (3, 159023, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 20743, 0),
    (23, 1, 0), (29, 13829, 0), (31, 1, 0), (37, 13829, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 13829, 0), (59, 20743, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 20743, 0), (89, 13829, 0), (97, 1, 0), (3457, 45616534236781, 0), (13829, 1, 0)],
    [
    (3457, 13829)])

/-- The entry at `l = 3457` passes the row test (kernel evaluation). -/
theorem rowEntry3457_ok : rowTableCheck (2 ^ 50) [rowEntry3457] = true := by decide +kernel

/-- Rows and edges at `l = 3461`. -/
def rowEntry3461 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3461,
    [
    (3, 1, 0), (5, 69221, 0), (7, 1724997011, 0), (11, 1, 0), (13, 69221, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 62299, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1724997011, 0), (3461, 207661, 0),
    (207661, 27689, 0)],
    [
    (3461, 207661)])

/-- The entry at `l = 3461` passes the row test (kernel evaluation). -/
theorem rowEntry3461_ok : rowTableCheck (2 ^ 50) [rowEntry3461] = true := by decide +kernel

/-- Rows and edges at `l = 3463`. -/
def rowEntry3463 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3463,
    [
    (3, 34631, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 34631, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 34631, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3463, 1, 0), (34631, 1, 0)],
    [
    (3, 34631)])

/-- The entry at `l = 3463` passes the row test (kernel evaluation). -/
theorem rowEntry3463_ok : rowTableCheck (2 ^ 50) [rowEntry3463] = true := by decide +kernel

/-- Rows and edges at `l = 3467`. -/
def rowEntry3467 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3467,
    [
    (3, 1, 2), (5, 1, 2), (7, 693401, 0), (11, 1, 0), (13, 1, 0), (17, 547787, 0), (19, 1, 0),
    (23, 10782371, 0), (29, 1, 0), (31, 1, 0), (37, 1213451, 0), (41, 27737, 0), (43, 1, 0),
    (47, 19678693, 0), (53, 1, 0), (59, 1, 0), (61, 5769089, 0), (67, 4728989, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 48539, 0), (89, 1, 0), (97, 1, 0), (3467, 1, 0), (27737, 1, 0),
    (48539, 1, 0), (547787, 1, 0), (693401, 1, 0), (1213451, 1, 0), (4728989, 1, 0),
    (5769089, 1, 0), (10782371, 1, 0), (19678693, 27737, 0)],
    [
    (7, 693401), (17, 547787), (23, 10782371), (37, 1213451), (41, 27737), (47, 19678693),
    (61, 5769089), (67, 4728989), (83, 48539)])

/-- The entry at `l = 3467` passes the row test (kernel evaluation). -/
theorem rowEntry3467_ok : rowTableCheck (2 ^ 50) [rowEntry3467] = true := by decide +kernel

/-- Rows and edges at `l = 3469`. -/
def rowEntry3469 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3469,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 13877, 0),
    (23, 13877, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 83257, 0), (47, 1, 0),
    (53, 13877, 0), (59, 1, 0), (61, 201203, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 13877, 0), (83, 13877, 0), (89, 1, 0), (97, 201203, 0), (3469, 1155357389, 0),
    (13877, 1, 0)],
    [
    (3469, 13877)])

/-- The entry at `l = 3469` passes the row test (kernel evaluation). -/
theorem rowEntry3469_ok : rowTableCheck (2 ^ 50) [rowEntry3469] = true := by decide +kernel

/-- Rows and edges at `l = 3491`. -/
def rowEntry3491 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3491,
    [
    (3, 6983, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 20947, 0), (17, 6983, 0), (19, 6983, 0),
    (23, 6983, 0), (29, 6983, 0), (31, 1, 0), (37, 6983, 0), (41, 877532671, 0), (43, 41893, 0),
    (47, 1, 0), (53, 6983, 0), (59, 20947, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 292538819, 0), (79, 20947, 0), (83, 1, 0), (89, 20947, 0), (97, 292538819, 0),
    (3491, 1, 0), (6983, 1, 0)],
    [
    (3, 6983)])

/-- The entry at `l = 3491` passes the row test (kernel evaluation). -/
theorem rowEntry3491_ok : rowTableCheck (2 ^ 50) [rowEntry3491] = true := by decide +kernel

/-- Rows and edges at `l = 3499`. -/
def rowEntry3499 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3499,
    [
    (3, 1, 0), (5, 1, 0), (7, 13997, 0), (11, 13997, 0), (13, 13997, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 13997, 0), (41, 13997, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 13997, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3499, 13997, 0), (13997, 1, 0)],
    [
    (3499, 13997)])

/-- The entry at `l = 3499` passes the row test (kernel evaluation). -/
theorem rowEntry3499_ok : rowTableCheck (2 ^ 50) [rowEntry3499] = true := by decide +kernel

/-- Rows and edges at `l = 3511`. -/
def rowEntry3511 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3511,
    [
    (3, 1, 2), (5, 90225679, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 126397, 0), (19, 1, 0),
    (23, 21067, 0), (29, 1627278281, 0), (31, 1, 0), (37, 1, 0), (41, 2864977, 0), (43, 1, 0),
    (47, 1, 0), (53, 35111, 0), (59, 1931051, 0), (61, 1, 0), (67, 35111, 0), (71, 463453, 0),
    (73, 1, 0), (79, 21067, 0), (83, 6109141, 0), (89, 42293507, 0), (97, 1053301, 0),
    (3511, 1, 0), (21067, 1, 0), (35111, 63199, 0), (126397, 35111, 0), (463453, 1, 0),
    (1053301, 63199, 0), (1931051, 77243, 0), (2864977, 1, 0), (6109141, 35111, 0),
    (42293507, 1, 0), (90225679, 1, 0)],
    [
    (5, 90225679), (17, 126397), (23, 21067), (29, 21067), (41, 2864977), (53, 35111),
    (59, 1931051), (67, 35111), (71, 463453), (79, 21067), (83, 6109141), (89, 42293507),
    (97, 1053301)])

/-- The entry at `l = 3511` passes the row test (kernel evaluation). -/
theorem rowEntry3511_ok : rowTableCheck (2 ^ 50) [rowEntry3511] = true := by decide +kernel

/-- Rows and edges at `l = 3517`. -/
def rowEntry3517 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3517,
    [
    (3, 1934351, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 35171, 0),
    (19, 35171, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 35171, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3517, 1, 0), (1934351, 1, 0)],
    [
    (3, 1934351)])

/-- The entry at `l = 3517` passes the row test (kernel evaluation). -/
theorem rowEntry3517_ok : rowTableCheck (2 ^ 50) [rowEntry3517] = true := by decide +kernel

/-- Rows and edges at `l = 3527`. -/
def rowEntry3527 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3527,
    [
    (3, 931129, 0), (5, 1, 0), (7, 1, 0), (11, 682384917423679, 0), (13, 21163, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 84649, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 380917, 0), (89, 1, 0), (97, 1, 0), (3527, 1, 0), (931129, 1, 0)],
    [
    (3, 931129)])

/-- The entry at `l = 3527` passes the row test (kernel evaluation). -/
theorem rowEntry3527_ok : rowTableCheck (2 ^ 50) [rowEntry3527] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable15 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry3313, rowEntry3319, rowEntry3323, rowEntry3329, rowEntry3331, rowEntry3343,
    rowEntry3347, rowEntry3359, rowEntry3361, rowEntry3371, rowEntry3373, rowEntry3389,
    rowEntry3391, rowEntry3407, rowEntry3413, rowEntry3433, rowEntry3449, rowEntry3457,
    rowEntry3461, rowEntry3463, rowEntry3467, rowEntry3469, rowEntry3491, rowEntry3499,
    rowEntry3511, rowEntry3517, rowEntry3527]

/-- Every entry of `rowTable15` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable15_ok : rowTableCheck (2 ^ 50) rowTable15 = true :=
  rowTableCheck_cons_of rowEntry3313_ok
    (rowTableCheck_cons_of rowEntry3319_ok
    (rowTableCheck_cons_of rowEntry3323_ok
    (rowTableCheck_cons_of rowEntry3329_ok
    (rowTableCheck_cons_of rowEntry3331_ok
    (rowTableCheck_cons_of rowEntry3343_ok
    (rowTableCheck_cons_of rowEntry3347_ok
    (rowTableCheck_cons_of rowEntry3359_ok
    (rowTableCheck_cons_of rowEntry3361_ok
    (rowTableCheck_cons_of rowEntry3371_ok
    (rowTableCheck_cons_of rowEntry3373_ok
    (rowTableCheck_cons_of rowEntry3389_ok
    (rowTableCheck_cons_of rowEntry3391_ok
    (rowTableCheck_cons_of rowEntry3407_ok
    (rowTableCheck_cons_of rowEntry3413_ok
    (rowTableCheck_cons_of rowEntry3433_ok
    (rowTableCheck_cons_of rowEntry3449_ok
    (rowTableCheck_cons_of rowEntry3457_ok
    (rowTableCheck_cons_of rowEntry3461_ok
    (rowTableCheck_cons_of rowEntry3463_ok
    (rowTableCheck_cons_of rowEntry3467_ok
    (rowTableCheck_cons_of rowEntry3469_ok
    (rowTableCheck_cons_of rowEntry3491_ok
    (rowTableCheck_cons_of rowEntry3499_ok
    (rowTableCheck_cons_of rowEntry3511_ok
    (rowTableCheck_cons_of rowEntry3517_ok
    (rowTableCheck_cons_of rowEntry3527_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))

end OddPerfect.SixData
