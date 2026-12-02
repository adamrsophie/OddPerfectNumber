import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 2621 to 2801 (28 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 2621`. -/
def rowEntry2621 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2621,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 15727, 0),
    (23, 1, 0), (29, 15727, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 15727, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 15727, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2621, 235891, 0), (235891, 1, 0)],
    [
    (2621, 235891)])

/-- The entry at `l = 2621` passes the row test (kernel evaluation). -/
theorem rowEntry2621_ok : rowTableCheck (2 ^ 50) [rowEntry2621] = true := by decide +kernel

/-- Rows and edges at `l = 2633`. -/
def rowEntry2633 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2633,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 94789, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2633, 94789, 0), (94789, 1, 0)],
    [
    (2633, 94789)])

/-- The entry at `l = 2633` passes the row test (kernel evaluation). -/
theorem rowEntry2633_ok : rowTableCheck (2 ^ 50) [rowEntry2633] = true := by decide +kernel

/-- Rows and edges at `l = 2647`. -/
def rowEntry2647 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2647,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 10589, 0), (19, 1, 0),
    (23, 10589, 0), (29, 10589, 0), (31, 10589, 0), (37, 10589, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 10589, 0), (73, 169409, 0),
    (79, 1, 0), (83, 10589, 0), (89, 10589, 0), (97, 1793871901, 0), (2647, 10589, 0),
    (10589, 1, 0)],
    [
    (2647, 10589)])

/-- The entry at `l = 2647` passes the row test (kernel evaluation). -/
theorem rowEntry2647_ok : rowTableCheck (2 ^ 50) [rowEntry2647] = true := by decide +kernel

/-- Rows and edges at `l = 2657`. -/
def rowEntry2657 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2657,
    [
    (3, 1, 2), (5, 1, 2), (7, 1232849, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 3815453, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 85900811, 0), (59, 12105293, 0), (61, 1312559, 0), (67, 621739, 0), (71, 148793, 0),
    (73, 1, 0), (79, 48825882241, 0), (83, 1, 0), (89, 1, 0), (97, 37199, 0), (2657, 1, 0),
    (37199, 1, 0), (148793, 1, 0), (621739, 1, 0), (1232849, 1, 0), (1312559, 1, 0),
    (3815453, 1, 0), (12105293, 1, 0), (85900811, 1, 0)],
    [
    (7, 1232849), (31, 3815453), (53, 85900811), (59, 12105293), (61, 1312559), (67, 621739),
    (71, 148793), (79, 37199), (97, 37199)])

/-- The entry at `l = 2657` passes the row test (kernel evaluation). -/
theorem rowEntry2657_ok : rowTableCheck (2 ^ 50) [rowEntry2657] = true := by decide +kernel

/-- Rows and edges at `l = 2659`. -/
def rowEntry2659 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2659,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 7636217243, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 26591, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2659, 287173, 0), (287173, 1, 0)],
    [
    (2659, 287173)])

/-- The entry at `l = 2659` passes the row test (kernel evaluation). -/
theorem rowEntry2659_ok : rowTableCheck (2 ^ 50) [rowEntry2659] = true := by decide +kernel

/-- Rows and edges at `l = 2663`. -/
def rowEntry2663 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2663,
    [
    (3, 1, 2), (5, 1, 2), (7, 31957, 0), (11, 5975773, 0), (13, 1, 0), (17, 1, 0),
    (19, 63913, 0), (23, 239671, 0), (29, 69239, 0), (31, 111847, 0), (37, 3967871, 0),
    (41, 708359, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 335539, 0),
    (71, 1, 0), (73, 63913, 0), (79, 1, 0), (83, 1, 0), (89, 237682070501, 0), (97, 276953, 0),
    (2663, 1, 0), (31957, 63913, 0), (63913, 1, 0), (69239, 1, 0), (111847, 1, 0),
    (239671, 1, 0), (276953, 1, 0), (335539, 1, 0), (708359, 1, 0), (3967871, 1, 0),
    (5975773, 1, 0)],
    [
    (7, 31957), (11, 5975773), (19, 63913), (23, 239671), (29, 69239), (31, 111847),
    (37, 3967871), (41, 708359), (67, 335539), (73, 63913), (89, 335539), (97, 276953)])

/-- The entry at `l = 2663` passes the row test (kernel evaluation). -/
theorem rowEntry2663_ok : rowTableCheck (2 ^ 50) [rowEntry2663] = true := by decide +kernel

/-- Rows and edges at `l = 2671`. -/
def rowEntry2671 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2671,
    [
    (3, 1, 0), (5, 1, 0), (7, 26711, 0), (11, 1, 0), (13, 26711, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 26711, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 26711, 0), (97, 1, 0), (2671, 138893, 0), (138893, 1, 0)],
    [
    (2671, 138893)])

/-- The entry at `l = 2671` passes the row test (kernel evaluation). -/
theorem rowEntry2671_ok : rowTableCheck (2 ^ 50) [rowEntry2671] = true := by decide +kernel

/-- Rows and edges at `l = 2677`. -/
def rowEntry2677 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2677,
    [
    (3, 1, 0), (5, 4988241491, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 48187, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 465799, 0), (37, 1, 0), (41, 10709, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 947659, 0),
    (83, 48187, 0), (89, 1, 0), (97, 1, 0), (2677, 10709, 0), (10709, 947659, 0)],
    [
    (2677, 10709)])

/-- The entry at `l = 2677` passes the row test (kernel evaluation). -/
theorem rowEntry2677_ok : rowTableCheck (2 ^ 50) [rowEntry2677] = true := by decide +kernel

/-- Rows and edges at `l = 2683`. -/
def rowEntry2683 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2683,
    [
    (3, 1, 0), (5, 1, 0), (7, 10733, 0), (11, 499039, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 42929, 0), (41, 10733, 0), (43, 1, 0),
    (47, 10733, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 42929, 0), (83, 10733, 0), (89, 499039, 0), (97, 1, 0), (2683, 460756957, 0),
    (10733, 1, 0)],
    [
    (2683, 10733)])

/-- The entry at `l = 2683` passes the row test (kernel evaluation). -/
theorem rowEntry2683_ok : rowTableCheck (2 ^ 50) [rowEntry2683] = true := by decide +kernel

/-- Rows and edges at `l = 2687`. -/
def rowEntry2687 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2687,
    [
    (3, 1, 0), (5, 2426011691, 0), (7, 1, 0), (11, 37619, 0), (13, 1, 0), (17, 1, 0),
    (19, 37619, 0), (23, 37619, 0), (29, 1, 0), (31, 64489, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 37619, 0), (79, 1, 0), (83, 37619, 0), (89, 1, 0), (97, 1, 0), (2687, 2375309, 0),
    (2375309, 1, 0)],
    [
    (2687, 2375309)])

/-- The entry at `l = 2687` passes the row test (kernel evaluation). -/
theorem rowEntry2687_ok : rowTableCheck (2 ^ 50) [rowEntry2687] = true := by decide +kernel

/-- Rows and edges at `l = 2689`. -/
def rowEntry2689 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2689,
    [
    (3, 59159, 0), (5, 1, 0), (7, 1, 0), (11, 209743, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 371083, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 209743, 0), (67, 112939, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 371083, 0), (89, 1, 0), (97, 1, 0), (2689, 112939, 0), (59159, 1, 0)],
    [
    (3, 59159)])

/-- The entry at `l = 2689` passes the row test (kernel evaluation). -/
theorem rowEntry2689_ok : rowTableCheck (2 ^ 50) [rowEntry2689] = true := by decide +kernel

/-- Rows and edges at `l = 2693`. -/
def rowEntry2693 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2693,
    [
    (3, 5387, 0), (5, 1, 0), (7, 1, 0), (11, 5387, 0), (13, 1, 0), (17, 5387, 0), (19, 5387, 0),
    (23, 5387, 0), (29, 5387, 0), (31, 5387, 0), (37, 1, 0), (41, 5387, 0), (43, 5387, 0),
    (47, 5387, 0), (53, 1, 0), (59, 5387, 0), (61, 5387, 0), (67, 5387, 0), (71, 5387, 0),
    (73, 1, 0), (79, 5387, 0), (83, 1, 0), (89, 5387, 0), (97, 1, 0), (2693, 5387, 0),
    (5387, 1, 0)],
    [
    (3, 5387)])

/-- The entry at `l = 2693` passes the row test (kernel evaluation). -/
theorem rowEntry2693_ok : rowTableCheck (2 ^ 50) [rowEntry2693] = true := by decide +kernel

/-- Rows and edges at `l = 2699`. -/
def rowEntry2699 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2699,
    [
    (3, 728600449, 0), (5, 5399, 0), (7, 1, 0), (11, 1, 0), (13, 5399, 0), (17, 1, 0),
    (19, 5399, 0), (23, 728600449, 0), (29, 5399, 0), (31, 1, 0), (37, 5399, 0), (41, 1, 0),
    (43, 1, 0), (47, 5399, 0), (53, 5399, 0), (59, 5399, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 5399, 0), (79, 5399, 0), (83, 1, 0), (89, 1, 0), (97, 5399, 0), (2699, 1, 0),
    (5399, 1, 0)],
    [
    (3, 5399)])

/-- The entry at `l = 2699` passes the row test (kernel evaluation). -/
theorem rowEntry2699_ok : rowTableCheck (2 ^ 50) [rowEntry2699] = true := by decide +kernel

/-- Rows and edges at `l = 2707`. -/
def rowEntry2707 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2707,
    [
    (3, 1, 2), (5, 1542991, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 43313, 0), (29, 454777, 0), (31, 1, 0), (37, 1, 0), (41, 1786621, 0), (43, 97453, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 48736829, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 942037, 0), (89, 33631769, 0), (97, 1, 0), (2707, 1, 0), (43313, 1, 0),
    (97453, 1, 0), (454777, 64969, 0), (942037, 1, 0), (1542991, 1, 0), (1786621, 64969, 0),
    (33631769, 1, 0), (48736829, 1, 0)],
    [
    (5, 1542991), (23, 43313), (29, 454777), (41, 1786621), (43, 97453), (61, 48736829),
    (83, 942037), (89, 33631769)])

/-- The entry at `l = 2707` passes the row test (kernel evaluation). -/
theorem rowEntry2707_ok : rowTableCheck (2 ^ 50) [rowEntry2707] = true := by decide +kernel

/-- Rows and edges at `l = 2711`. -/
def rowEntry2711 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2711,
    [
    (3, 168083, 0), (5, 1, 0), (7, 1, 0), (11, 81331, 0), (13, 70487, 0), (17, 16267, 0),
    (19, 1, 0), (23, 70487, 0), (29, 1, 0), (31, 16267, 0), (37, 32533, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 529214311, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0),
    (71, 32533, 0), (73, 1, 0), (79, 1, 0), (83, 81331, 0), (89, 1, 0), (97, 1, 0), (2711, 1, 0),
    (168083, 16267, 0)],
    [
    (3, 168083)])

/-- The entry at `l = 2711` passes the row test (kernel evaluation). -/
theorem rowEntry2711_ok : rowTableCheck (2 ^ 50) [rowEntry2711] = true := by decide +kernel

/-- Rows and edges at `l = 2713`. -/
def rowEntry2713 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2713,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 10853, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 10853, 0), (67, 1, 0), (71, 1, 0), (73, 10853, 0), (79, 1, 0), (83, 1, 0),
    (89, 10853, 0), (97, 10853, 0), (2713, 10853, 0), (10853, 1, 0)],
    [
    (2713, 10853)])

/-- The entry at `l = 2713` passes the row test (kernel evaluation). -/
theorem rowEntry2713_ok : rowTableCheck (2 ^ 50) [rowEntry2713] = true := by decide +kernel

/-- Rows and edges at `l = 2719`. -/
def rowEntry2719 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2719,
    [
    (3, 1, 2), (5, 1, 2), (7, 108761, 0), (11, 1, 0), (13, 1, 0), (17, 239273, 0),
    (19, 27191, 0), (23, 1, 0), (29, 4861573, 0), (31, 1, 0), (37, 391537, 0), (41, 27191, 0),
    (43, 114199, 0), (47, 1, 0), (53, 22409999, 0), (59, 57892949, 0), (61, 1, 0),
    (67, 9163031, 0), (71, 1, 0), (73, 2957320351, 0), (79, 1, 0), (83, 1, 0), (89, 255587, 0),
    (97, 1, 0), (2719, 1, 0), (27191, 1, 0), (108761, 1, 0), (114199, 1, 0), (239273, 1, 0),
    (255587, 1, 0), (391537, 1, 0), (4861573, 27191, 0), (9163031, 1, 0), (22409999, 1, 0),
    (57892949, 1, 0)],
    [
    (7, 108761), (17, 239273), (19, 27191), (29, 4861573), (37, 391537), (41, 27191),
    (43, 114199), (53, 22409999), (59, 57892949), (67, 9163031), (73, 27191), (89, 255587)])

/-- The entry at `l = 2719` passes the row test (kernel evaluation). -/
theorem rowEntry2719_ok : rowTableCheck (2 ^ 50) [rowEntry2719] = true := by decide +kernel

/-- Rows and edges at `l = 2729`. -/
def rowEntry2729 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2729,
    [
    (3, 169199, 0), (5, 32749, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 32749, 0), (73, 1, 0), (79, 1, 0),
    (83, 169199, 0), (89, 169199, 0), (97, 1, 0), (2729, 1, 0), (169199, 1, 0)],
    [
    (3, 169199)])

/-- The entry at `l = 2729` passes the row test (kernel evaluation). -/
theorem rowEntry2729_ok : rowTableCheck (2 ^ 50) [rowEntry2729] = true := by decide +kernel

/-- Rows and edges at `l = 2731`. -/
def rowEntry2731 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2731,
    [
    (3, 60083, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2731, 1, 0), (60083, 1, 0)],
    [
    (3, 60083)])

/-- The entry at `l = 2731` passes the row test (kernel evaluation). -/
theorem rowEntry2731_ok : rowTableCheck (2 ^ 50) [rowEntry2731] = true := by decide +kernel

/-- Rows and edges at `l = 2741`. -/
def rowEntry2741 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2741,
    [
    (3, 5483, 0), (5, 1, 0), (7, 1, 0), (11, 16447, 0), (13, 270525737, 0), (17, 5483, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 90178901, 0), (37, 5483, 0), (41, 1, 0),
    (43, 5483, 0), (47, 5483, 0), (53, 4449336796439, 0), (59, 5483, 0), (61, 1, 0), (67, 1, 0),
    (71, 1, 0), (73, 5483, 0), (79, 49339, 0), (83, 5483, 0), (89, 16447, 0), (97, 16447, 0),
    (2741, 5483, 0), (5483, 1, 0)],
    [
    (3, 5483)])

/-- The entry at `l = 2741` passes the row test (kernel evaluation). -/
theorem rowEntry2741_ok : rowTableCheck (2 ^ 50) [rowEntry2741] = true := by decide +kernel

/-- Rows and edges at `l = 2749`. -/
def rowEntry2749 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2749,
    [
    (3, 1, 2), (5, 11789146979, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 142949, 0),
    (19, 1, 0), (23, 659761, 0), (29, 1698883, 0), (31, 1, 0), (37, 1, 0), (41, 1154581, 0),
    (43, 175937, 0), (47, 109961, 0), (53, 13915439, 0), (59, 1314023, 0), (61, 1, 0),
    (67, 1, 0), (71, 192431, 0), (73, 1, 0), (79, 1, 0), (83, 82471, 0), (89, 1517449, 0),
    (97, 1, 0), (2749, 1, 0), (82471, 1, 0), (109961, 1, 0), (142949, 1, 0), (175937, 1, 0),
    (192431, 1, 0), (659761, 1, 0), (1154581, 1, 0), (1314023, 1, 0), (1517449, 1, 0),
    (1698883, 1, 0), (13915439, 1, 0)],
    [
    (5, 82471), (17, 142949), (23, 659761), (29, 1698883), (41, 1154581), (43, 175937),
    (47, 109961), (53, 13915439), (59, 1314023), (71, 192431), (83, 82471), (89, 1517449)])

/-- The entry at `l = 2749` passes the row test (kernel evaluation). -/
theorem rowEntry2749_ok : rowTableCheck (2 ^ 50) [rowEntry2749] = true := by decide +kernel

/-- Rows and edges at `l = 2753`. -/
def rowEntry2753 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2753,
    [
    (3, 5507, 0), (5, 1, 0), (7, 5507, 0), (11, 90970133, 0), (13, 1, 0), (17, 212256301, 0),
    (19, 16519, 0), (23, 5507, 0), (29, 33037, 0), (31, 1, 0), (37, 1, 0), (41, 33037, 0),
    (43, 5008906493113, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1819050257, 0),
    (67, 212256301, 0), (71, 16519, 0), (73, 11687044189361, 0), (79, 212256301, 0),
    (83, 16519, 0), (89, 181934759, 0), (97, 5507, 0), (2753, 5507, 0), (5507, 1, 0)],
    [
    (3, 5507)])

/-- The entry at `l = 2753` passes the row test (kernel evaluation). -/
theorem rowEntry2753_ok : rowTableCheck (2 ^ 50) [rowEntry2753] = true := by decide +kernel

/-- Rows and edges at `l = 2767`. -/
def rowEntry2767 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2767,
    [
    (3, 1, 0), (5, 1, 0), (7, 11069, 0), (11, 1, 0), (13, 1, 0), (17, 1041360451, 0),
    (19, 11069, 0), (23, 11069, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 16603, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 183778607, 0), (61, 1, 0), (67, 1, 0),
    (71, 11069, 0), (73, 11069, 0), (79, 1041360451, 0), (83, 1, 0), (89, 1, 0), (97, 16603, 0),
    (2767, 11069, 0), (11069, 1, 0)],
    [
    (2767, 11069)])

/-- The entry at `l = 2767` passes the row test (kernel evaluation). -/
theorem rowEntry2767_ok : rowTableCheck (2 ^ 50) [rowEntry2767] = true := by decide +kernel

/-- Rows and edges at `l = 2777`. -/
def rowEntry2777 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2777,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 55541, 0), (73, 55541, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2777, 1888361, 0), (1888361, 1, 0)],
    [
    (2777, 1888361)])

/-- The entry at `l = 2777` passes the row test (kernel evaluation). -/
theorem rowEntry2777_ok : rowTableCheck (2 ^ 50) [rowEntry2777] = true := by decide +kernel

/-- Rows and edges at `l = 2789`. -/
def rowEntry2789 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2789,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 3095791, 0), (17, 39047, 0), (19, 1, 0),
    (23, 29267767, 0), (29, 42543407, 0), (31, 33469, 0), (37, 1, 0), (41, 1, 0),
    (43, 189653, 0), (47, 775343, 0), (53, 96108941, 0), (59, 368149, 0), (61, 368149, 0),
    (67, 1, 0), (71, 836701, 0), (73, 150607, 0), (79, 1, 0), (83, 641471, 0), (89, 33469, 0),
    (97, 39047, 0), (2789, 1, 0), (33469, 1, 0), (39047, 1, 0), (150607, 1, 0), (189653, 1, 0),
    (368149, 1, 0), (641471, 1, 0), (775343, 39047, 0), (836701, 1, 0), (3095791, 775343, 0),
    (29267767, 1, 0), (42543407, 150607, 0), (96108941, 1, 0)],
    [
    (13, 3095791), (17, 39047), (23, 29267767), (29, 42543407), (31, 33469), (43, 189653),
    (47, 775343), (53, 96108941), (59, 368149), (61, 368149), (71, 836701), (73, 150607),
    (83, 641471), (89, 33469), (97, 39047)])

/-- The entry at `l = 2789` passes the row test (kernel evaluation). -/
theorem rowEntry2789_ok : rowTableCheck (2 ^ 50) [rowEntry2789] = true := by decide +kernel

/-- Rows and edges at `l = 2791`. -/
def rowEntry2791 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2791,
    [
    (3, 1, 0), (5, 1, 0), (7, 16747, 0), (11, 1, 0), (13, 16747, 0), (17, 1, 0), (19, 16747, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 33493, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 44657, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 560907271, 0), (83, 44657, 0), (89, 1, 0), (97, 1, 0), (2791, 44657, 0), (44657, 1, 0)],
    [
    (2791, 44657)])

/-- The entry at `l = 2791` passes the row test (kernel evaluation). -/
theorem rowEntry2791_ok : rowTableCheck (2 ^ 50) [rowEntry2791] = true := by decide +kernel

/-- Rows and edges at `l = 2797`. -/
def rowEntry2797 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2797,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 44753, 0), (13, 1, 0), (17, 78317, 0), (19, 1, 0),
    (23, 44753, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 78317, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 83911, 0), (97, 1, 0), (2797, 3755268983, 0), (44753, 1, 0)],
    [
    (2797, 44753)])

/-- The entry at `l = 2797` passes the row test (kernel evaluation). -/
theorem rowEntry2797_ok : rowTableCheck (2 ^ 50) [rowEntry2797] = true := by decide +kernel

/-- Rows and edges at `l = 2801`. -/
def rowEntry2801 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2801,
    [
    (3, 1249247, 0), (5, 22409, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 22409, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 22409, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2801, 1, 0), (1249247, 1, 0)],
    [
    (3, 1249247)])

/-- The entry at `l = 2801` passes the row test (kernel evaluation). -/
theorem rowEntry2801_ok : rowTableCheck (2 ^ 50) [rowEntry2801] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable12 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry2621, rowEntry2633, rowEntry2647, rowEntry2657, rowEntry2659, rowEntry2663,
    rowEntry2671, rowEntry2677, rowEntry2683, rowEntry2687, rowEntry2689, rowEntry2693,
    rowEntry2699, rowEntry2707, rowEntry2711, rowEntry2713, rowEntry2719, rowEntry2729,
    rowEntry2731, rowEntry2741, rowEntry2749, rowEntry2753, rowEntry2767, rowEntry2777,
    rowEntry2789, rowEntry2791, rowEntry2797, rowEntry2801]

/-- Every entry of `rowTable12` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable12_ok : rowTableCheck (2 ^ 50) rowTable12 = true :=
  rowTableCheck_cons_of rowEntry2621_ok
    (rowTableCheck_cons_of rowEntry2633_ok
    (rowTableCheck_cons_of rowEntry2647_ok
    (rowTableCheck_cons_of rowEntry2657_ok
    (rowTableCheck_cons_of rowEntry2659_ok
    (rowTableCheck_cons_of rowEntry2663_ok
    (rowTableCheck_cons_of rowEntry2671_ok
    (rowTableCheck_cons_of rowEntry2677_ok
    (rowTableCheck_cons_of rowEntry2683_ok
    (rowTableCheck_cons_of rowEntry2687_ok
    (rowTableCheck_cons_of rowEntry2689_ok
    (rowTableCheck_cons_of rowEntry2693_ok
    (rowTableCheck_cons_of rowEntry2699_ok
    (rowTableCheck_cons_of rowEntry2707_ok
    (rowTableCheck_cons_of rowEntry2711_ok
    (rowTableCheck_cons_of rowEntry2713_ok
    (rowTableCheck_cons_of rowEntry2719_ok
    (rowTableCheck_cons_of rowEntry2729_ok
    (rowTableCheck_cons_of rowEntry2731_ok
    (rowTableCheck_cons_of rowEntry2741_ok
    (rowTableCheck_cons_of rowEntry2749_ok
    (rowTableCheck_cons_of rowEntry2753_ok
    (rowTableCheck_cons_of rowEntry2767_ok
    (rowTableCheck_cons_of rowEntry2777_ok
    (rowTableCheck_cons_of rowEntry2789_ok
    (rowTableCheck_cons_of rowEntry2791_ok
    (rowTableCheck_cons_of rowEntry2797_ok
    (rowTableCheck_cons_of rowEntry2801_ok
    (rowTableCheck_nil _))))))))))))))))))))))))))))

end OddPerfect.SixData
