import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 1093 to 1297 (29 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 1093`. -/
def rowEntry1093 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1093,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 76479397, 0), (19, 1, 0),
    (23, 1, 0), (29, 4373, 0), (31, 1, 0), (37, 4373, 0), (41, 1, 0), (43, 1, 0), (47, 4373, 0),
    (53, 1, 0), (59, 1, 0), (61, 8909344669, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 4373, 0), (1093, 155815528916141, 0), (4373, 1, 0)],
    [
    (1093, 4373)])

/-- The entry at `l = 1093` passes the row test (kernel evaluation). -/
theorem rowEntry1093_ok : rowTableCheck (2 ^ 50) [rowEntry1093] = true := by decide +kernel

/-- Rows and edges at `l = 1097`. -/
def rowEntry1097 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1097,
    [
    (3, 41687, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 107507, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 15359, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 15359, 0),
    (83, 107507, 0), (89, 1, 0), (97, 1, 0), (1097, 41687, 0), (41687, 1, 0)],
    [
    (3, 41687)])

/-- The entry at `l = 1097` passes the row test (kernel evaluation). -/
theorem rowEntry1097_ok : rowTableCheck (2 ^ 50) [rowEntry1097] = true := by decide +kernel

/-- Rows and edges at `l = 1103`. -/
def rowEntry1103 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1103,
    [
    (3, 2207, 0), (5, 1, 0), (7, 1, 0), (11, 2207, 0), (13, 34082701, 0), (17, 1, 0),
    (19, 2207, 0), (23, 34082701, 0), (29, 1, 0), (31, 2207, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 2207, 0), (53, 1, 0), (59, 34082701, 0), (61, 1, 0), (67, 14608133, 0),
    (71, 1, 0), (73, 6619, 0), (79, 2207, 0), (83, 1, 0), (89, 2207, 0), (97, 2207, 0),
    (1103, 1, 0), (2207, 6619, 0)],
    [
    (3, 2207)])

/-- The entry at `l = 1103` passes the row test (kernel evaluation). -/
theorem rowEntry1103_ok : rowTableCheck (2 ^ 50) [rowEntry1103] = true := by decide +kernel

/-- Rows and edges at `l = 1109`. -/
def rowEntry1109 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1109,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1066859, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 321611, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1109, 343113589849, 0), (321611, 1, 0)],
    [
    (1109, 321611)])

/-- The entry at `l = 1109` passes the row test (kernel evaluation). -/
theorem rowEntry1109_ok : rowTableCheck (2 ^ 50) [rowEntry1109] = true := by decide +kernel

/-- Rows and edges at `l = 1117`. -/
def rowEntry1117 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1117,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 6703, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 31277, 0), (41, 6703, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 703711, 0), (61, 1, 0), (67, 31277, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 703711, 0), (1117, 98297, 0), (98297, 6703, 0)],
    [
    (1117, 98297)])

/-- The entry at `l = 1117` passes the row test (kernel evaluation). -/
theorem rowEntry1117_ok : rowTableCheck (2 ^ 50) [rowEntry1117] = true := by decide +kernel

/-- Rows and edges at `l = 1123`. -/
def rowEntry1123 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1123,
    [
    (3, 363245581, 0), (5, 1, 0), (7, 1, 0), (11, 4493, 0), (13, 1, 0), (17, 1, 0),
    (19, 4493, 0), (23, 4493, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 4493, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 4493, 0), (71, 4493, 0), (73, 1, 0),
    (79, 1, 0), (83, 13477, 0), (89, 1, 0), (97, 4493, 0), (1123, 121099829, 0), (4493, 1, 0)],
    [
    (1123, 4493)])

/-- The entry at `l = 1123` passes the row test (kernel evaluation). -/
theorem rowEntry1123_ok : rowTableCheck (2 ^ 50) [rowEntry1123] = true := by decide +kernel

/-- Rows and edges at `l = 1129`. -/
def rowEntry1129 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1129,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 45161, 0),
    (23, 1, 0), (29, 91798991, 0), (31, 1, 0), (37, 203992237, 0), (41, 1, 0), (43, 1, 0),
    (47, 20323, 0), (53, 1, 0), (59, 45161, 0), (61, 4517, 0), (67, 1, 0), (71, 20323, 0),
    (73, 4517, 0), (79, 1, 0), (83, 1, 0), (89, 4517, 0), (97, 1, 0), (1129, 4517, 0),
    (4517, 1, 0)],
    [
    (1129, 4517)])

/-- The entry at `l = 1129` passes the row test (kernel evaluation). -/
theorem rowEntry1129_ok : rowTableCheck (2 ^ 50) [rowEntry1129] = true := by decide +kernel

/-- Rows and edges at `l = 1151`. -/
def rowEntry1151 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1151,
    [
    (3, 1, 0), (5, 9209, 0), (7, 1, 0), (11, 6907, 0), (13, 1, 0), (17, 55249, 0), (19, 1, 0),
    (23, 6907, 0), (29, 20719, 0), (31, 1144704031, 0), (37, 23021, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 6907, 0), (67, 23021, 0), (71, 1, 0), (73, 1, 0),
    (79, 2342820534979, 0), (83, 36833, 0), (89, 9209, 0), (97, 1, 0), (1151, 9209, 0),
    (9209, 1, 0)],
    [
    (1151, 9209)])

/-- The entry at `l = 1151` passes the row test (kernel evaluation). -/
theorem rowEntry1151_ok : rowTableCheck (2 ^ 50) [rowEntry1151] = true := by decide +kernel

/-- Rows and edges at `l = 1153`. -/
def rowEntry1153 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1153,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 34591, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 34591, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (1153, 50736613, 0), (50736613, 1, 0)],
    [
    (1153, 50736613)])

/-- The entry at `l = 1153` passes the row test (kernel evaluation). -/
theorem rowEntry1153_ok : rowTableCheck (2 ^ 50) [rowEntry1153] = true := by decide +kernel

/-- Rows and edges at `l = 1163`. -/
def rowEntry1163 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1163,
    [
    (3, 1, 2), (5, 60703949, 0), (7, 1, 2), (11, 327967, 0), (13, 1, 0), (17, 1, 0),
    (19, 65129, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 483809, 0), (41, 6035971, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1025767, 0), (61, 162821, 0), (67, 1, 0),
    (71, 2130617, 0), (73, 1, 0), (79, 1256041, 0), (83, 7829317, 0), (89, 1, 0),
    (97, 188407, 0), (1163, 1, 0), (65129, 1, 0), (162821, 1, 0), (188407, 1, 0), (327967, 1, 0),
    (483809, 1, 0), (1025767, 1, 0), (1256041, 1, 0), (2130617, 1, 0), (6035971, 1, 0),
    (7829317, 1, 0), (60703949, 1, 0)],
    [
    (5, 60703949), (11, 327967), (19, 65129), (37, 483809), (41, 6035971), (59, 1025767),
    (61, 162821), (71, 2130617), (79, 1256041), (83, 7829317), (97, 188407)])

/-- The entry at `l = 1163` passes the row test (kernel evaluation). -/
theorem rowEntry1163_ok : rowTableCheck (2 ^ 50) [rowEntry1163] = true := by decide +kernel

/-- Rows and edges at `l = 1171`. -/
def rowEntry1171 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1171,
    [
    (3, 1, 0), (5, 1, 0), (7, 7027, 0), (11, 81971, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 7027, 0), (37, 81971, 0), (41, 394980643, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 7027, 0), (61, 7027, 0), (67, 1, 0), (71, 1, 0), (73, 56209, 0),
    (79, 1, 0), (83, 1, 0), (89, 7027, 0), (97, 1, 0), (1171, 252937, 0), (252937, 1, 0)],
    [
    (1171, 252937)])

/-- The entry at `l = 1171` passes the row test (kernel evaluation). -/
theorem rowEntry1171_ok : rowTableCheck (2 ^ 50) [rowEntry1171] = true := by decide +kernel

/-- Rows and edges at `l = 1181`. -/
def rowEntry1181 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1181,
    [
    (3, 435210311, 0), (5, 1, 0), (7, 30707, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 14173, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1181, 1, 0), (14173, 1, 0)],
    [
    (3, 14173)])

/-- The entry at `l = 1181` passes the row test (kernel evaluation). -/
theorem rowEntry1181_ok : rowTableCheck (2 ^ 50) [rowEntry1181] = true := by decide +kernel

/-- Rows and edges at `l = 1187`. -/
def rowEntry1187 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1187,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 9497, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 9497, 0), (59, 9497, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 16619, 0),
    (79, 16619, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1187, 897373, 0), (897373, 1, 0)],
    [
    (1187, 897373)])

/-- The entry at `l = 1187` passes the row test (kernel evaluation). -/
theorem rowEntry1187_ok : rowTableCheck (2 ^ 50) [rowEntry1187] = true := by decide +kernel

/-- Rows and edges at `l = 1193`. -/
def rowEntry1193 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1193,
    [
    (3, 16703, 0), (5, 1, 0), (7, 7159, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 66809, 0),
    (23, 1, 0), (29, 7159, 0), (31, 1, 0), (37, 16703, 0), (41, 31019, 0), (43, 1, 0),
    (47, 31019, 0), (53, 66809, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 31019, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1193, 7159, 0), (7159, 1, 0)],
    [
    (1193, 7159)])

/-- The entry at `l = 1193` passes the row test (kernel evaluation). -/
theorem rowEntry1193_ok : rowTableCheck (2 ^ 50) [rowEntry1193] = true := by decide +kernel

/-- Rows and edges at `l = 1201`. -/
def rowEntry1201 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1201,
    [
    (3, 26423, 0), (5, 12011, 0), (7, 1, 0), (11, 7207, 0), (13, 1, 0), (17, 7207, 0),
    (19, 12011, 0), (23, 1, 0), (29, 12011, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 7207, 0), (59, 12011, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 26423, 0), (79, 1, 0), (83, 1, 0), (89, 7207, 0), (97, 1, 0), (1201, 1, 0),
    (26423, 1, 0)],
    [
    (3, 26423)])

/-- The entry at `l = 1201` passes the row test (kernel evaluation). -/
theorem rowEntry1201_ok : rowTableCheck (2 ^ 50) [rowEntry1201] = true := by decide +kernel

/-- Rows and edges at `l = 1213`. -/
def rowEntry1213 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1213,
    [
    (3, 8617153, 0), (5, 254731, 0), (7, 1, 0), (11, 1, 0), (13, 3708119167, 0), (17, 1, 0),
    (19, 1, 0), (23, 26687, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 14557, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 26687, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1213, 1, 0), (8617153, 1, 0)],
    [
    (3, 8617153)])

/-- The entry at `l = 1213` passes the row test (kernel evaluation). -/
theorem rowEntry1213_ok : rowTableCheck (2 ^ 50) [rowEntry1213] = true := by decide +kernel

/-- Rows and edges at `l = 1217`. -/
def rowEntry1217 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1217,
    [
    (3, 131437, 0), (5, 1, 0), (7, 1, 0), (11, 29209, 0), (13, 1, 0), (17, 1, 0), (19, 53549, 0),
    (23, 1, 0), (29, 1, 0), (31, 1919586271, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 53549, 0), (73, 65719, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1217, 1, 0), (131437, 1, 0)],
    [
    (3, 131437)])

/-- The entry at `l = 1217` passes the row test (kernel evaluation). -/
theorem rowEntry1217_ok : rowTableCheck (2 ^ 50) [rowEntry1217] = true := by decide +kernel

/-- Rows and edges at `l = 1223`. -/
def rowEntry1223 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1223,
    [
    (3, 2447, 0), (5, 31799, 0), (7, 61151, 0), (11, 220141, 0), (13, 2447, 0),
    (17, 41899981, 0), (19, 77812153, 0), (23, 1, 0), (29, 1, 0), (31, 41899981, 0), (37, 1, 0),
    (41, 1, 0), (43, 17129645173573, 0), (47, 1, 0), (53, 41899981, 0), (59, 1, 0), (61, 1, 0),
    (67, 1, 0), (71, 2447, 0), (73, 2447, 0), (79, 2447, 0), (83, 1, 0), (89, 149636497, 0),
    (97, 2447, 0), (1223, 1, 0), (2447, 1, 0)],
    [
    (3, 2447)])

/-- The entry at `l = 1223` passes the row test (kernel evaluation). -/
theorem rowEntry1223_ok : rowTableCheck (2 ^ 50) [rowEntry1223] = true := by decide +kernel

/-- Rows and edges at `l = 1229`. -/
def rowEntry1229 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1229,
    [
    (3, 2459, 0), (5, 2459, 0), (7, 1, 0), (11, 90665789, 0), (13, 1, 0), (17, 36871, 0),
    (19, 2459, 0), (23, 253859783, 0), (29, 2459, 0), (31, 1, 0), (37, 46703, 0), (41, 2459, 0),
    (43, 114842677, 0), (47, 2459, 0), (53, 103237, 0), (59, 253859783, 0), (61, 2459, 0),
    (67, 1, 0), (71, 36871, 0), (73, 2459, 0), (79, 1, 0), (83, 2459, 0), (89, 1, 0), (97, 1, 0),
    (1229, 2459, 0), (2459, 1, 0)],
    [
    (3, 2459)])

/-- The entry at `l = 1229` passes the row test (kernel evaluation). -/
theorem rowEntry1229_ok : rowTableCheck (2 ^ 50) [rowEntry1229] = true := by decide +kernel

/-- Rows and edges at `l = 1231`. -/
def rowEntry1231 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1231,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 19697, 0), (29, 1, 0), (31, 1, 0), (37, 184651, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 184651, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1231, 19697, 0), (19697, 1, 0)],
    [
    (1231, 19697)])

/-- The entry at `l = 1231` passes the row test (kernel evaluation). -/
theorem rowEntry1231_ok : rowTableCheck (2 ^ 50) [rowEntry1231] = true := by decide +kernel

/-- Rows and edges at `l = 1237`. -/
def rowEntry1237 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1237,
    [
    (3, 59377, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 19793, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1237, 1, 0), (59377, 19793, 0)],
    [
    (3, 59377)])

/-- The entry at `l = 1237` passes the row test (kernel evaluation). -/
theorem rowEntry1237_ok : rowTableCheck (2 ^ 50) [rowEntry1237] = true := by decide +kernel

/-- Rows and edges at `l = 1249`. -/
def rowEntry1249 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1249,
    [
    (3, 1, 0), (5, 936088031, 0), (7, 1, 0), (11, 74941, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 27479, 0),
    (53, 22483, 0), (59, 12491, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 280835153, 0),
    (79, 1, 0), (83, 27479, 0), (89, 1, 0), (97, 1, 0), (1249, 13089521, 0), (13089521, 1, 0)],
    [
    (1249, 13089521)])

/-- The entry at `l = 1249` passes the row test (kernel evaluation). -/
theorem rowEntry1249_ok : rowTableCheck (2 ^ 50) [rowEntry1249] = true := by decide +kernel

/-- Rows and edges at `l = 1259`. -/
def rowEntry1259 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1259,
    [
    (3, 47843, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1259, 1, 0), (47843, 1, 0)],
    [
    (3, 47843)])

/-- The entry at `l = 1259` passes the row test (kernel evaluation). -/
theorem rowEntry1259_ok : rowTableCheck (2 ^ 50) [rowEntry1259] = true := by decide +kernel

/-- Rows and edges at `l = 1277`. -/
def rowEntry1277 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1277,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 222199, 0), (17, 1, 0), (19, 25541, 0),
    (23, 1, 0), (29, 222199, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 25541, 0), (97, 1, 0), (1277, 33203, 0), (33203, 1, 0)],
    [
    (1277, 33203)])

/-- The entry at `l = 1277` passes the row test (kernel evaluation). -/
theorem rowEntry1277_ok : rowTableCheck (2 ^ 50) [rowEntry1277] = true := by decide +kernel

/-- Rows and edges at `l = 1279`. -/
def rowEntry1279 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1279,
    [
    (3, 1, 0), (5, 15349, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 12791, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 12791, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 15349, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1279, 15349, 0), (15349, 1, 0)],
    [
    (1279, 15349)])

/-- The entry at `l = 1279` passes the row test (kernel evaluation). -/
theorem rowEntry1279_ok : rowTableCheck (2 ^ 50) [rowEntry1279] = true := by decide +kernel

/-- Rows and edges at `l = 1283`. -/
def rowEntry1283 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1283,
    [
    (3, 1, 0), (5, 123169, 0), (7, 7699, 0), (11, 1, 0), (13, 7699, 0), (17, 7699, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 7699, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 7699, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1283, 123169, 0), (123169, 7699, 0)],
    [
    (1283, 123169)])

/-- The entry at `l = 1283` passes the row test (kernel evaluation). -/
theorem rowEntry1283_ok : rowTableCheck (2 ^ 50) [rowEntry1283] = true := by decide +kernel

/-- Rows and edges at `l = 1289`. -/
def rowEntry1289 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1289,
    [
    (3, 2579, 0), (5, 2579, 0), (7, 2579, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 2579, 0),
    (23, 10313, 0), (29, 1, 0), (31, 2579, 0), (37, 46543213, 0), (41, 2579, 0), (43, 2579, 0),
    (47, 2579, 0), (53, 1, 0), (59, 1439907380581, 0), (61, 1, 0), (67, 10313, 0), (71, 2579, 0),
    (73, 2579, 0), (79, 23203, 0), (83, 59840537, 0), (89, 2579, 0), (97, 1, 0), (1289, 2579, 0),
    (2579, 30937, 0)],
    [
    (3, 2579)])

/-- The entry at `l = 1289` passes the row test (kernel evaluation). -/
theorem rowEntry1289_ok : rowTableCheck (2 ^ 50) [rowEntry1289] = true := by decide +kernel

/-- Rows and edges at `l = 1291`. -/
def rowEntry1291 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1291,
    [
    (3, 1, 0), (5, 12911, 0), (7, 15493, 0), (11, 139429, 0), (13, 1, 0), (17, 12911, 0),
    (19, 12911, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1800167819, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1291, 1, 0), (12911, 1, 0),
    (15493, 1, 0), (139429, 1, 0)],
    [
    (5, 12911), (7, 15493), (11, 139429)])

/-- The entry at `l = 1291` passes the row test (kernel evaluation). -/
theorem rowEntry1291_ok : rowTableCheck (2 ^ 50) [rowEntry1291] = true := by decide +kernel

/-- Rows and edges at `l = 1297`. -/
def rowEntry1297 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1297,
    [
    (3, 1, 0), (5, 5189, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 5189, 0),
    (19, 25381654471, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 5189, 0), (41, 430733701, 0),
    (43, 1, 0), (47, 1, 0), (53, 59663, 0), (59, 1, 0), (61, 5189, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 20753, 0), (97, 2207488813, 0),
    (1297, 8939016496853, 0), (5189, 1, 0)],
    [
    (1297, 5189)])

/-- The entry at `l = 1297` passes the row test (kernel evaluation). -/
theorem rowEntry1297_ok : rowTableCheck (2 ^ 50) [rowEntry1297] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable05 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry1093, rowEntry1097, rowEntry1103, rowEntry1109, rowEntry1117, rowEntry1123,
    rowEntry1129, rowEntry1151, rowEntry1153, rowEntry1163, rowEntry1171, rowEntry1181,
    rowEntry1187, rowEntry1193, rowEntry1201, rowEntry1213, rowEntry1217, rowEntry1223,
    rowEntry1229, rowEntry1231, rowEntry1237, rowEntry1249, rowEntry1259, rowEntry1277,
    rowEntry1279, rowEntry1283, rowEntry1289, rowEntry1291, rowEntry1297]

/-- Every entry of `rowTable05` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable05_ok : rowTableCheck (2 ^ 50) rowTable05 = true :=
  rowTableCheck_cons_of rowEntry1093_ok
    (rowTableCheck_cons_of rowEntry1097_ok
    (rowTableCheck_cons_of rowEntry1103_ok
    (rowTableCheck_cons_of rowEntry1109_ok
    (rowTableCheck_cons_of rowEntry1117_ok
    (rowTableCheck_cons_of rowEntry1123_ok
    (rowTableCheck_cons_of rowEntry1129_ok
    (rowTableCheck_cons_of rowEntry1151_ok
    (rowTableCheck_cons_of rowEntry1153_ok
    (rowTableCheck_cons_of rowEntry1163_ok
    (rowTableCheck_cons_of rowEntry1171_ok
    (rowTableCheck_cons_of rowEntry1181_ok
    (rowTableCheck_cons_of rowEntry1187_ok
    (rowTableCheck_cons_of rowEntry1193_ok
    (rowTableCheck_cons_of rowEntry1201_ok
    (rowTableCheck_cons_of rowEntry1213_ok
    (rowTableCheck_cons_of rowEntry1217_ok
    (rowTableCheck_cons_of rowEntry1223_ok
    (rowTableCheck_cons_of rowEntry1229_ok
    (rowTableCheck_cons_of rowEntry1231_ok
    (rowTableCheck_cons_of rowEntry1237_ok
    (rowTableCheck_cons_of rowEntry1249_ok
    (rowTableCheck_cons_of rowEntry1259_ok
    (rowTableCheck_cons_of rowEntry1277_ok
    (rowTableCheck_cons_of rowEntry1279_ok
    (rowTableCheck_cons_of rowEntry1283_ok
    (rowTableCheck_cons_of rowEntry1289_ok
    (rowTableCheck_cons_of rowEntry1291_ok
    (rowTableCheck_cons_of rowEntry1297_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))))

end OddPerfect.SixData
