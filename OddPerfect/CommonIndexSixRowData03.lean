import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 701 to 887 (29 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 701`. -/
def rowEntry701 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (701,
    [
    (3, 25237, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 12619, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 12619, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 318465703, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (701, 1, 0), (25237, 1, 0)],
    [
    (3, 25237)])

/-- The entry at `l = 701` passes the row test (kernel evaluation). -/
theorem rowEntry701_ok : rowTableCheck (2 ^ 50) [rowEntry701] = true := by decide +kernel

/-- Rows and edges at `l = 709`. -/
def rowEntry709 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (709,
    [
    (3, 1, 0), (5, 1, 0), (7, 2837, 0), (11, 1, 0), (13, 168963209, 0), (17, 2837, 0),
    (19, 59557, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 2837, 0), (41, 2837, 0), (43, 1, 0),
    (47, 1, 0), (53, 2837, 0), (59, 1, 0), (61, 1, 0), (67, 2837, 0), (71, 1, 0), (73, 1, 0),
    (79, 2837, 0), (83, 1, 0), (89, 2837, 0), (97, 1, 0), (709, 2837, 0), (2837, 1, 0)],
    [
    (709, 2837)])

/-- The entry at `l = 709` passes the row test (kernel evaluation). -/
theorem rowEntry709_ok : rowTableCheck (2 ^ 50) [rowEntry709] = true := by decide +kernel

/-- Rows and edges at `l = 719`. -/
def rowEntry719 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (719,
    [
    (3, 24832823, 0), (5, 12417131, 0), (7, 17257, 0), (11, 8629, 0), (13, 1439, 0), (17, 1, 0),
    (19, 1439, 0), (23, 1, 0), (29, 8629, 0), (31, 1439, 0), (37, 1439, 0), (41, 1439, 0),
    (43, 1439, 0), (47, 1439, 0), (53, 1, 0), (59, 1439, 0), (61, 1439, 0), (67, 1439, 0),
    (71, 1, 0), (73, 1, 0), (79, 12417131, 0), (83, 1, 0), (89, 8629, 0), (97, 1439, 0),
    (719, 1, 0), (1439, 1, 0)],
    [
    (3, 1439)])

/-- The entry at `l = 719` passes the row test (kernel evaluation). -/
theorem rowEntry719_ok : rowTableCheck (2 ^ 50) [rowEntry719] = true := by decide +kernel

/-- Rows and edges at `l = 727`. -/
def rowEntry727 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (727,
    [
    (3, 1, 0), (5, 2909, 0), (7, 2909, 0), (11, 4363, 0), (13, 1, 0), (17, 1, 0), (19, 4363, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 4363, 0), (41, 1, 0), (43, 4363, 0), (47, 4363, 0),
    (53, 4363, 0), (59, 1, 0), (61, 2909, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 2909, 0),
    (83, 12691967, 0), (89, 1, 0), (97, 2909, 0), (727, 2909, 0), (2909, 1, 0)],
    [
    (727, 2909)])

/-- The entry at `l = 727` passes the row test (kernel evaluation). -/
theorem rowEntry727_ok : rowTableCheck (2 ^ 50) [rowEntry727] = true := by decide +kernel

/-- Rows and edges at `l = 733`. -/
def rowEntry733 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (733,
    [
    (3, 118227037, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 7331, 0),
    (19, 24923, 0), (23, 1, 0), (29, 1, 0), (31, 7331, 0), (37, 1, 0), (41, 7331, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 16127, 0), (97, 1, 0), (733, 118227037, 0), (7331, 24923, 0)],
    [
    (3, 7331)])

/-- The entry at `l = 733` passes the row test (kernel evaluation). -/
theorem rowEntry733_ok : rowTableCheck (2 ^ 50) [rowEntry733] = true := by decide +kernel

/-- Rows and edges at `l = 739`. -/
def rowEntry739 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (739,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 20693, 0), (17, 2957, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 2957, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 2957, 0), (61, 1, 0), (67, 2957, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (739, 61189201, 0), (2957, 1, 0)],
    [
    (739, 2957)])

/-- The entry at `l = 739` passes the row test (kernel evaluation). -/
theorem rowEntry739_ok : rowTableCheck (2 ^ 50) [rowEntry739] = true := by decide +kernel

/-- Rows and edges at `l = 743`. -/
def rowEntry743 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (743,
    [
    (3, 1487, 0), (5, 1, 0), (7, 1487, 0), (11, 1487, 0), (13, 1, 0), (17, 2554393879, 0),
    (19, 1, 0), (23, 1487, 0), (29, 1, 0), (31, 1487, 0), (37, 1487, 0), (41, 1, 0), (43, 1, 0),
    (47, 1487, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1487, 0), (71, 1487, 0),
    (73, 2554393879, 0), (79, 1, 0), (83, 1487, 0), (89, 1, 0), (97, 1487, 0), (743, 1, 0),
    (1487, 1, 0)],
    [
    (3, 1487)])

/-- The entry at `l = 743` passes the row test (kernel evaluation). -/
theorem rowEntry743_ok : rowTableCheck (2 ^ 50) [rowEntry743] = true := by decide +kernel

/-- Rows and edges at `l = 751`. -/
def rowEntry751 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (751,
    [
    (3, 1, 0), (5, 1, 0), (7, 40621591, 0), (11, 1, 0), (13, 4507, 0), (17, 4507, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 4507, 0), (37, 4507, 0), (41, 45061, 0), (43, 45061, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 9013, 0), (67, 45061, 0), (71, 4507, 0), (73, 1, 0),
    (79, 1, 0), (83, 9013, 0), (89, 4507, 0), (97, 1, 0), (751, 687917, 0), (687917, 9013, 0)],
    [
    (751, 687917)])

/-- The entry at `l = 751` passes the row test (kernel evaluation). -/
theorem rowEntry751_ok : rowTableCheck (2 ^ 50) [rowEntry751] = true := by decide +kernel

/-- Rows and edges at `l = 757`. -/
def rowEntry757 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (757,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 13627, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 13627, 0), (73, 1, 0), (79, 1, 0),
    (83, 13627, 0), (89, 1, 0), (97, 1, 0), (757, 12113, 0), (12113, 1, 0)],
    [
    (757, 12113)])

/-- The entry at `l = 757` passes the row test (kernel evaluation). -/
theorem rowEntry757_ok : rowTableCheck (2 ^ 50) [rowEntry757] = true := by decide +kernel

/-- Rows and edges at `l = 761`. -/
def rowEntry761 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (761,
    [
    (3, 1523, 0), (5, 6089, 0), (7, 1, 0), (11, 1, 0), (13, 4567, 0), (17, 1, 0), (19, 1523, 0),
    (23, 1523, 0), (29, 1, 0), (31, 1, 0), (37, 4567, 0), (41, 6089, 0), (43, 1523, 0),
    (47, 1523, 0), (53, 1, 0), (59, 27808463, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1523, 0), (97, 4567, 0), (761, 1523, 0), (1523, 1, 0)],
    [
    (3, 1523)])

/-- The entry at `l = 761` passes the row test (kernel evaluation). -/
theorem rowEntry761_ok : rowTableCheck (2 ^ 50) [rowEntry761] = true := by decide +kernel

/-- Rows and edges at `l = 769`. -/
def rowEntry769 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (769,
    [
    (3, 18457, 0), (5, 23071, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 36913, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 36913, 0), (89, 1, 0), (97, 1, 0), (769, 1, 0), (18457, 23071, 0)],
    [
    (3, 18457)])

/-- The entry at `l = 769` passes the row test (kernel evaluation). -/
theorem rowEntry769_ok : rowTableCheck (2 ^ 50) [rowEntry769] = true := by decide +kernel

/-- Rows and edges at `l = 773`. -/
def rowEntry773 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (773,
    [
    (3, 9277, 0), (5, 4639, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 4639, 0), (19, 4639, 0),
    (23, 9277, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 4639, 0),
    (53, 1, 0), (59, 4639, 0), (61, 9277, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 4639, 0), (89, 1, 0), (97, 1, 0), (773, 9277, 0), (9277, 1, 0)],
    [
    (3, 9277)])

/-- The entry at `l = 773` passes the row test (kernel evaluation). -/
theorem rowEntry773_ok : rowTableCheck (2 ^ 50) [rowEntry773] = true := by decide +kernel

/-- Rows and edges at `l = 787`. -/
def rowEntry787 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (787,
    [
    (3, 15507049, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 4723, 0),
    (53, 4723, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (787, 1, 0), (15507049, 1, 0)],
    [
    (3, 15507049)])

/-- The entry at `l = 787` passes the row test (kernel evaluation). -/
theorem rowEntry787_ok : rowTableCheck (2 ^ 50) [rowEntry787] = true := by decide +kernel

/-- Rows and edges at `l = 797`. -/
def rowEntry797 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (797,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 4783, 0), (29, 1, 0), (31, 11159, 0), (37, 4783, 0), (41, 1, 0), (43, 11159, 0),
    (47, 1, 0), (53, 391334971, 0), (59, 111581, 0), (61, 4783, 0), (67, 1, 0), (71, 1, 0),
    (73, 4783, 0), (79, 1, 0), (83, 4783, 0), (89, 11159, 0), (97, 11159, 0),
    (797, 838534859, 0), (23911, 1245132379, 0)],
    [
    (797, 23911)])

/-- The entry at `l = 797` passes the row test (kernel evaluation). -/
theorem rowEntry797_ok : rowTableCheck (2 ^ 50) [rowEntry797] = true := by decide +kernel

/-- Rows and edges at `l = 809`. -/
def rowEntry809 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (809,
    [
    (3, 1619, 0), (5, 1619, 0), (7, 1, 0), (11, 1619, 0), (13, 6473, 0), (17, 10479787, 0),
    (19, 1, 0), (23, 1, 0), (29, 10479787, 0), (31, 1, 0), (37, 1619, 0), (41, 1619, 0),
    (43, 1619, 0), (47, 1, 0), (53, 1619, 0), (59, 1, 0), (61, 1, 0), (67, 1619, 0),
    (71, 6473, 0), (73, 1, 0), (79, 1619, 0), (83, 1619, 0), (89, 1619, 0), (97, 1, 0),
    (809, 1619, 0), (1619, 1, 0)],
    [
    (3, 1619)])

/-- The entry at `l = 809` passes the row test (kernel evaluation). -/
theorem rowEntry809_ok : rowTableCheck (2 ^ 50) [rowEntry809] = true := by decide +kernel

/-- Rows and edges at `l = 811`. -/
def rowEntry811 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (811,
    [
    (3, 601763, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 9733, 0), (29, 8111, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 115163, 0), (59, 9733, 0), (61, 139493, 0), (67, 1, 0), (71, 8111, 0), (73, 8111, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (811, 1, 0), (601763, 16064432359, 0)],
    [
    (3, 601763)])

/-- The entry at `l = 811` passes the row test (kernel evaluation). -/
theorem rowEntry811_ok : rowTableCheck (2 ^ 50) [rowEntry811] = true := by decide +kernel

/-- Rows and edges at `l = 821`. -/
def rowEntry821 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (821,
    [
    (3, 21347, 0), (5, 269664019, 0), (7, 1, 0), (11, 41051, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 21347, 0), (67, 1, 0), (71, 6569, 0), (73, 1, 0),
    (79, 1, 0), (83, 6569, 0), (89, 6569, 0), (97, 1, 0), (821, 6569, 0), (6569, 1, 0)],
    [
    (821, 6569)])

/-- The entry at `l = 821` passes the row test (kernel evaluation). -/
theorem rowEntry821_ok : rowTableCheck (2 ^ 50) [rowEntry821] = true := by decide +kernel

/-- Rows and edges at `l = 823`. -/
def rowEntry823 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (823,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 29629, 0), (19, 1, 0),
    (23, 1, 0), (29, 8231, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 8231, 0), (47, 1, 0),
    (53, 8231, 0), (59, 8231, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 29629, 0),
    (83, 8231, 0), (89, 1, 0), (97, 1, 0), (823, 29629, 0), (29629, 1, 0)],
    [
    (823, 29629)])

/-- The entry at `l = 823` passes the row test (kernel evaluation). -/
theorem rowEntry823_ok : rowTableCheck (2 ^ 50) [rowEntry823] = true := by decide +kernel

/-- Rows and edges at `l = 827`. -/
def rowEntry827 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (827,
    [
    (3, 41351, 0), (5, 1, 0), (7, 14887, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 14887, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (827, 1, 0), (41351, 1, 0)],
    [
    (3, 41351)])

/-- The entry at `l = 827` passes the row test (kernel evaluation). -/
theorem rowEntry827_ok : rowTableCheck (2 ^ 50) [rowEntry827] = true := by decide +kernel

/-- Rows and edges at `l = 829`. -/
def rowEntry829 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (829,
    [
    (3, 1, 0), (5, 1, 0), (7, 148468927, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 8291, 0), (71, 82487159, 0), (73, 1, 0),
    (79, 14923, 0), (83, 8291, 0), (89, 1, 0), (97, 1, 0), (829, 14923, 0), (14923, 1, 0)],
    [
    (829, 14923)])

/-- The entry at `l = 829` passes the row test (kernel evaluation). -/
theorem rowEntry829_ok : rowTableCheck (2 ^ 50) [rowEntry829] = true := by decide +kernel

/-- Rows and edges at `l = 839`. -/
def rowEntry839 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (839,
    [
    (3, 1, 0), (5, 10069, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
    (19, 16472430991, 0), (23, 1, 0), (29, 1, 0), (31, 25171, 0), (37, 25171, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 10069, 0),
    (73, 654421, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (839, 110749, 0),
    (110749, 1, 0)],
    [
    (839, 110749)])

/-- The entry at `l = 839` passes the row test (kernel evaluation). -/
theorem rowEntry839_ok : rowTableCheck (2 ^ 50) [rowEntry839] = true := by decide +kernel

/-- Rows and edges at `l = 853`. -/
def rowEntry853 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (853,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 3413, 0), (13, 5119, 0), (17, 3413, 0),
    (19, 288194581, 0), (23, 3413, 0), (29, 3413, 0), (31, 1, 0), (37, 1, 0), (41, 3413, 0),
    (43, 3413, 0), (47, 5119, 0), (53, 1, 0), (59, 1, 0), (61, 5119, 0), (67, 1, 0),
    (71, 17471147, 0), (73, 5119, 0), (79, 1, 0), (83, 3413, 0), (89, 1, 0), (97, 1, 0),
    (853, 983608104953, 0), (3413, 1, 0)],
    [
    (853, 3413)])

/-- The entry at `l = 853` passes the row test (kernel evaluation). -/
theorem rowEntry853_ok : rowTableCheck (2 ^ 50) [rowEntry853] = true := by decide +kernel

/-- Rows and edges at `l = 857`. -/
def rowEntry857 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (857,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 6857, 0),
    (23, 6857, 0), (29, 6857, 0), (31, 1, 0), (37, 1, 0), (41, 6857, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 6857, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 6857, 0), (89, 1, 0), (97, 1, 0), (857, 83987, 0), (83987, 1, 0)],
    [
    (857, 83987)])

/-- The entry at `l = 857` passes the row test (kernel evaluation). -/
theorem rowEntry857_ok : rowTableCheck (2 ^ 50) [rowEntry857] = true := by decide +kernel

/-- Rows and edges at `l = 859`. -/
def rowEntry859 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (859,
    [
    (3, 1, 2), (5, 1, 2), (7, 431219, 0), (11, 1, 0), (13, 1, 0), (17, 49823, 0),
    (19, 16121713, 0), (23, 1, 0), (29, 1, 0), (31, 6658969, 0), (37, 1, 0), (41, 25771, 0),
    (43, 34361, 0), (47, 463861, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 25771, 0), (83, 1, 0), (89, 1, 0), (97, 25771, 0), (859, 1, 0),
    (25771, 1, 0), (34361, 1, 0), (49823, 1, 0), (431219, 1, 0), (463861, 1, 0), (6658969, 1, 0),
    (16121713, 1, 0)],
    [
    (7, 431219), (17, 49823), (19, 16121713), (31, 6658969), (41, 25771), (43, 34361),
    (47, 463861), (79, 25771), (97, 25771)])

/-- The entry at `l = 859` passes the row test (kernel evaluation). -/
theorem rowEntry859_ok : rowTableCheck (2 ^ 50) [rowEntry859] = true := by decide +kernel

/-- Rows and edges at `l = 863`. -/
def rowEntry863 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (863,
    [
    (3, 554171999, 0), (5, 5179, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 43151, 0), (37, 10357, 0), (41, 53507, 0), (43, 5179, 0),
    (47, 27617, 0), (53, 43151, 0), (59, 1, 0), (61, 27617, 0), (67, 5179, 0), (71, 5179, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 10357, 0), (863, 1, 0), (10357, 1, 0)],
    [
    (3, 10357)])

/-- The entry at `l = 863` passes the row test (kernel evaluation). -/
theorem rowEntry863_ok : rowTableCheck (2 ^ 50) [rowEntry863] = true := by decide +kernel

/-- Rows and edges at `l = 877`. -/
def rowEntry877 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (877,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (877, 14033, 0), (14033, 1, 0)],
    [
    (877, 14033)])

/-- The entry at `l = 877` passes the row test (kernel evaluation). -/
theorem rowEntry877_ok : rowTableCheck (2 ^ 50) [rowEntry877] = true := by decide +kernel

/-- Rows and edges at `l = 881`. -/
def rowEntry881 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (881,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 15859, 0), (13, 22907, 0), (17, 1, 0), (19, 15859, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 15859, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 121579, 0),
    (83, 121579, 0), (89, 22907, 0), (97, 1, 0), (881, 22907, 0), (22907, 1, 0)],
    [
    (881, 22907)])

/-- The entry at `l = 881` passes the row test (kernel evaluation). -/
theorem rowEntry881_ok : rowTableCheck (2 ^ 50) [rowEntry881] = true := by decide +kernel

/-- Rows and edges at `l = 883`. -/
def rowEntry883 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (883,
    [
    (3, 8831, 0), (5, 1, 0), (7, 21193, 0), (11, 1, 0), (13, 1, 0), (17, 8831, 0), (19, 1, 0),
    (23, 8831, 0), (29, 3533, 0), (31, 8831, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 21193, 0), (61, 3533, 0), (67, 3533, 0), (71, 3533, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 187155383, 0), (883, 3533, 0), (3533, 1, 0)],
    [
    (883, 3533)])

/-- The entry at `l = 883` passes the row test (kernel evaluation). -/
theorem rowEntry883_ok : rowTableCheck (2 ^ 50) [rowEntry883] = true := by decide +kernel

/-- Rows and edges at `l = 887`. -/
def rowEntry887 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (887,
    [
    (3, 1, 0), (5, 1, 0), (7, 5323, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 5323, 0), (37, 1, 0), (41, 1, 0), (43, 5323, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 5323, 0), (71, 58543, 0), (73, 311624389, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 5323, 0), (887, 42577, 0), (42577, 1, 0)],
    [
    (887, 42577)])

/-- The entry at `l = 887` passes the row test (kernel evaluation). -/
theorem rowEntry887_ok : rowTableCheck (2 ^ 50) [rowEntry887] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable03 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry701, rowEntry709, rowEntry719, rowEntry727, rowEntry733, rowEntry739, rowEntry743,
    rowEntry751, rowEntry757, rowEntry761, rowEntry769, rowEntry773, rowEntry787, rowEntry797,
    rowEntry809, rowEntry811, rowEntry821, rowEntry823, rowEntry827, rowEntry829, rowEntry839,
    rowEntry853, rowEntry857, rowEntry859, rowEntry863, rowEntry877, rowEntry881, rowEntry883,
    rowEntry887]

/-- Every entry of `rowTable03` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable03_ok : rowTableCheck (2 ^ 50) rowTable03 = true :=
  rowTableCheck_cons_of rowEntry701_ok
    (rowTableCheck_cons_of rowEntry709_ok
    (rowTableCheck_cons_of rowEntry719_ok
    (rowTableCheck_cons_of rowEntry727_ok
    (rowTableCheck_cons_of rowEntry733_ok
    (rowTableCheck_cons_of rowEntry739_ok
    (rowTableCheck_cons_of rowEntry743_ok
    (rowTableCheck_cons_of rowEntry751_ok
    (rowTableCheck_cons_of rowEntry757_ok
    (rowTableCheck_cons_of rowEntry761_ok
    (rowTableCheck_cons_of rowEntry769_ok
    (rowTableCheck_cons_of rowEntry773_ok
    (rowTableCheck_cons_of rowEntry787_ok
    (rowTableCheck_cons_of rowEntry797_ok
    (rowTableCheck_cons_of rowEntry809_ok
    (rowTableCheck_cons_of rowEntry811_ok
    (rowTableCheck_cons_of rowEntry821_ok
    (rowTableCheck_cons_of rowEntry823_ok
    (rowTableCheck_cons_of rowEntry827_ok
    (rowTableCheck_cons_of rowEntry829_ok
    (rowTableCheck_cons_of rowEntry839_ok
    (rowTableCheck_cons_of rowEntry853_ok
    (rowTableCheck_cons_of rowEntry857_ok
    (rowTableCheck_cons_of rowEntry859_ok
    (rowTableCheck_cons_of rowEntry863_ok
    (rowTableCheck_cons_of rowEntry877_ok
    (rowTableCheck_cons_of rowEntry881_ok
    (rowTableCheck_cons_of rowEntry883_ok
    (rowTableCheck_cons_of rowEntry887_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))))

end OddPerfect.SixData
