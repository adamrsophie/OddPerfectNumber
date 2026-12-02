import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 3061 to 3307 (28 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 3061`. -/
def rowEntry3061 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3061,
    [
    (3, 1, 2), (5, 1377451, 0), (7, 1, 0), (11, 18367, 0), (13, 67343, 0), (17, 2326361, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 90042377, 0), (41, 1, 0),
    (43, 67343, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 2361316621, 0), (89, 1, 0), (97, 1, 0), (3061, 1, 0),
    (18367, 1, 0), (67343, 1, 0), (1377451, 1, 0), (2326361, 2361316621, 0), (90042377, 1, 0)],
    [
    (5, 1377451), (11, 18367), (13, 67343), (17, 2326361), (37, 90042377)])

/-- The entry at `l = 3061` passes the row test (kernel evaluation). -/
theorem rowEntry3061_ok : rowTableCheck (2 ^ 50) [rowEntry3061] = true := by decide +kernel

/-- Rows and edges at `l = 3067`. -/
def rowEntry3067 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3067,
    [
    (3, 1, 0), (5, 12269, 0), (7, 73609, 0), (11, 1, 0), (13, 1, 0), (17, 55207, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 55207, 0), (37, 73609, 0), (41, 55207, 0), (43, 903108821, 0),
    (47, 12269, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 12269, 0), (3067, 12269, 0), (12269, 1, 0)],
    [
    (3067, 12269)])

/-- The entry at `l = 3067` passes the row test (kernel evaluation). -/
theorem rowEntry3067_ok : rowTableCheck (2 ^ 50) [rowEntry3067] = true := by decide +kernel

/-- Rows and edges at `l = 3079`. -/
def rowEntry3079 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3079,
    [
    (3, 1, 2), (5, 1, 2), (7, 3011263, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1089967, 0), (29, 1, 0), (31, 83169949, 0), (37, 21670003, 0), (41, 1, 0),
    (43, 5911681, 0), (47, 492641, 0), (53, 1, 0), (59, 1, 0), (61, 997597, 0), (67, 258637, 0),
    (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3079, 1, 0),
    (258637, 1, 0), (492641, 1, 0), (997597, 1, 0), (1089967, 1, 0), (3011263, 1, 0),
    (5911681, 1, 0), (21670003, 1, 0), (83169949, 1, 0)],
    [
    (7, 3011263), (23, 1089967), (31, 83169949), (37, 21670003), (43, 5911681), (47, 492641),
    (61, 997597), (67, 258637)])

/-- The entry at `l = 3079` passes the row test (kernel evaluation). -/
theorem rowEntry3079_ok : rowTableCheck (2 ^ 50) [rowEntry3079] = true := by decide +kernel

/-- Rows and edges at `l = 3083`. -/
def rowEntry3083 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3083,
    [
    (3, 369961, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 36997, 0), (73, 1, 0), (79, 36997, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3083, 1, 0), (369961, 1, 0)],
    [
    (3, 369961)])

/-- The entry at `l = 3083` passes the row test (kernel evaluation). -/
theorem rowEntry3083_ok : rowTableCheck (2 ^ 50) [rowEntry3083] = true := by decide +kernel

/-- Rows and edges at `l = 3089`. -/
def rowEntry3089 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3089,
    [
    (3, 2780101, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 55603, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 55603, 0), (3089, 1, 0), (2780101, 1, 0)],
    [
    (3, 2780101)])

/-- The entry at `l = 3089` passes the row test (kernel evaluation). -/
theorem rowEntry3089_ok : rowTableCheck (2 ^ 50) [rowEntry3089] = true := by decide +kernel

/-- Rows and edges at `l = 3109`. -/
def rowEntry3109 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3109,
    [
    (3, 1159974119, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
    (19, 634237, 0), (23, 634237, 0), (29, 12437, 0), (31, 31091, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 37309, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3109, 464012033, 0),
    (12437, 1, 0)],
    [
    (3109, 12437)])

/-- The entry at `l = 3109` passes the row test (kernel evaluation). -/
theorem rowEntry3109_ok : rowTableCheck (2 ^ 50) [rowEntry3109] = true := by decide +kernel

/-- Rows and edges at `l = 3119`. -/
def rowEntry3119 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3119,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 0), (11, 417947, 0), (13, 804703, 0), (17, 1, 0),
    (19, 24953, 0), (23, 2008637, 0), (29, 24953, 0), (31, 50870891, 0), (37, 224569, 0),
    (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 2490533977, 0), (67, 1, 0),
    (71, 193379, 0), (73, 74857, 0), (79, 1, 0), (83, 1, 0), (89, 64606967, 0),
    (97, 2490533977, 0), (3119, 1, 0), (24953, 1, 0), (74857, 1, 0), (193379, 1, 0),
    (224569, 1, 0), (417947, 74857, 0), (804703, 305663, 0), (2008637, 1, 0),
    (50870891, 305663, 0), (64606967, 1, 0)],
    [
    (11, 417947), (13, 804703), (19, 24953), (23, 2008637), (29, 24953), (31, 50870891),
    (37, 224569), (61, 24953), (71, 193379), (73, 74857), (89, 64606967), (97, 24953)])

/-- The entry at `l = 3119` passes the row test (kernel evaluation). -/
theorem rowEntry3119_ok : rowTableCheck (2 ^ 50) [rowEntry3119] = true := by decide +kernel

/-- Rows and edges at `l = 3121`. -/
def rowEntry3121 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3121,
    [
    (3, 1, 0), (5, 1, 0), (7, 255923, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 49937, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 49937, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 967511, 0), (73, 1, 0), (79, 1, 0),
    (83, 255923, 0), (89, 1, 0), (97, 967511, 0), (3121, 49937, 0), (49937, 1, 0)],
    [
    (3121, 49937)])

/-- The entry at `l = 3121` passes the row test (kernel evaluation). -/
theorem rowEntry3121_ok : rowTableCheck (2 ^ 50) [rowEntry3121] = true := by decide +kernel

/-- Rows and edges at `l = 3137`. -/
def rowEntry3137 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3137,
    [
    (3, 75289, 0), (5, 94111, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
    (19, 2046986611, 0), (23, 25097, 0), (29, 1, 0), (31, 1, 0), (37, 432907, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 81563, 0), (59, 25097, 0), (61, 94111, 0), (67, 1, 0),
    (71, 1, 0), (73, 1, 0), (79, 432907, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0),
    (3137, 75289, 0), (75289, 94111, 0)],
    [
    (3, 75289)])

/-- The entry at `l = 3137` passes the row test (kernel evaluation). -/
theorem rowEntry3137_ok : rowTableCheck (2 ^ 50) [rowEntry3137] = true := by decide +kernel

/-- Rows and edges at `l = 3163`. -/
def rowEntry3163 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3163,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 12653, 0), (13, 12653, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 9115042830659, 0), (31, 1, 0), (37, 12653, 0), (41, 240141287, 0),
    (43, 37957, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 37957, 0),
    (71, 240141287, 0), (73, 12653, 0), (79, 12653, 0), (83, 75913, 0), (89, 75913, 0),
    (97, 1, 0), (3163, 12653, 0), (12653, 1, 0)],
    [
    (3163, 12653)])

/-- The entry at `l = 3163` passes the row test (kernel evaluation). -/
theorem rowEntry3163_ok : rowTableCheck (2 ^ 50) [rowEntry3163] = true := by decide +kernel

/-- Rows and edges at `l = 3167`. -/
def rowEntry3167 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3167,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (3167, 1127453, 0), (1127453, 1, 0)],
    [
    (3167, 1127453)])

/-- The entry at `l = 3167` passes the row test (kernel evaluation). -/
theorem rowEntry3167_ok : rowTableCheck (2 ^ 50) [rowEntry3167] = true := by decide +kernel

/-- Rows and edges at `l = 3169`. -/
def rowEntry3169 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3169,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 754223, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 754223, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 126761, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3169, 41108269, 0), (41108269, 126761, 0)],
    [
    (3169, 41108269)])

/-- The entry at `l = 3169` passes the row test (kernel evaluation). -/
theorem rowEntry3169_ok : rowTableCheck (2 ^ 50) [rowEntry3169] = true := by decide +kernel

/-- Rows and edges at `l = 3181`. -/
def rowEntry3181 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3181,
    [
    (3, 1, 0), (5, 1, 0), (7, 11333228629, 0), (11, 1, 0), (13, 19087, 0), (17, 1, 0),
    (19, 127241, 0), (23, 1, 0), (29, 1, 0), (31, 19087, 0), (37, 1, 0), (41, 1, 0),
    (43, 89069, 0), (47, 19087, 0), (53, 1, 0), (59, 1, 0), (61, 89069, 0), (67, 1, 0),
    (71, 1, 0), (73, 1, 0), (79, 89069, 0), (83, 1, 0), (89, 89069, 0), (97, 1, 0),
    (3181, 19087, 0), (19087, 1, 0)],
    [
    (3181, 19087)])

/-- The entry at `l = 3181` passes the row test (kernel evaluation). -/
theorem rowEntry3181_ok : rowTableCheck (2 ^ 50) [rowEntry3181] = true := by decide +kernel

/-- Rows and edges at `l = 3187`. -/
def rowEntry3187 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3187,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 50993, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 50993, 0), (97, 1, 0), (3187, 471677, 0), (471677, 1, 0)],
    [
    (3187, 471677)])

/-- The entry at `l = 3187` passes the row test (kernel evaluation). -/
theorem rowEntry3187_ok : rowTableCheck (2 ^ 50) [rowEntry3187] = true := by decide +kernel

/-- Rows and edges at `l = 3191`. -/
def rowEntry3191 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3191,
    [
    (3, 1, 0), (5, 121259, 0), (7, 178697, 0), (11, 5616161, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 229753, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 4978430341267819, 0), (89, 1, 0), (97, 1, 0), (3191, 1, 0), (121259, 1, 0),
    (178697, 1, 0), (5616161, 1, 0)],
    [
    (5, 121259), (7, 178697), (11, 5616161)])

/-- The entry at `l = 3191` passes the row test (kernel evaluation). -/
theorem rowEntry3191_ok : rowTableCheck (2 ^ 50) [rowEntry3191] = true := by decide +kernel

/-- Rows and edges at `l = 3203`. -/
def rowEntry3203 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3203,
    [
    (3, 1, 2), (5, 19219, 0), (7, 1, 2), (11, 44843, 0), (13, 1, 0), (17, 76873, 0),
    (19, 4596272971, 0), (23, 19219, 0), (29, 44843, 0), (31, 1, 0), (37, 1, 0), (41, 19219, 0),
    (43, 787939, 0), (47, 19219, 0), (53, 1, 0), (59, 1, 0), (61, 19219, 0), (67, 1, 0),
    (71, 9461663, 0), (73, 1729621, 0), (79, 1, 0), (83, 19219, 0), (89, 19219, 0),
    (97, 76873, 0), (3203, 1, 0), (19219, 76873, 0), (44843, 1, 0), (76873, 19219, 0),
    (787939, 19219, 0), (1729621, 102497, 0), (9461663, 1, 0)],
    [
    (5, 19219), (11, 44843), (17, 76873), (19, 44843), (23, 19219), (29, 44843), (41, 19219),
    (43, 787939), (47, 19219), (61, 19219), (71, 9461663), (73, 1729621), (83, 19219),
    (89, 19219), (97, 76873)])

/-- The entry at `l = 3203` passes the row test (kernel evaluation). -/
theorem rowEntry3203_ok : rowTableCheck (2 ^ 50) [rowEntry3203] = true := by decide +kernel

/-- Rows and edges at `l = 3209`. -/
def rowEntry3209 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3209,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1214350036721, 0), (19, 1, 0),
    (23, 1, 0), (29, 44927, 0), (31, 1, 0), (37, 44927, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 44927, 0), (59, 1, 0), (61, 6103519, 0), (67, 1, 0), (71, 1, 0), (73, 44927, 0),
    (79, 1, 0), (83, 1, 0), (89, 8938630993, 0), (97, 1, 0), (3209, 25673, 0), (25673, 1, 0)],
    [
    (3209, 25673)])

/-- The entry at `l = 3209` passes the row test (kernel evaluation). -/
theorem rowEntry3209_ok : rowTableCheck (2 ^ 50) [rowEntry3209] = true := by decide +kernel

/-- Rows and edges at `l = 3217`. -/
def rowEntry3217 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3217,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 51473, 0),
    (59, 51473, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (3217, 51473, 0), (51473, 1, 0)],
    [
    (3217, 51473)])

/-- The entry at `l = 3217` passes the row test (kernel evaluation). -/
theorem rowEntry3217_ok : rowTableCheck (2 ^ 50) [rowEntry3217] = true := by decide +kernel

/-- Rows and edges at `l = 3221`. -/
def rowEntry3221 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3221,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 212587, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 38653, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 212587, 0), (73, 38653, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3221, 38653, 0), (38653, 1, 0)],
    [
    (3221, 38653)])

/-- The entry at `l = 3221` passes the row test (kernel evaluation). -/
theorem rowEntry3221_ok : rowTableCheck (2 ^ 50) [rowEntry3221] = true := by decide +kernel

/-- Rows and edges at `l = 3229`. -/
def rowEntry3229 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3229,
    [
    (3, 1, 0), (5, 1, 0), (7, 12917, 0), (11, 1, 0), (13, 38749, 0), (17, 1, 0), (19, 12917, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 594137, 0), (41, 12917, 0), (43, 1, 0), (47, 1, 0),
    (53, 500520833, 0), (59, 38749, 0), (61, 1, 0), (67, 1, 0), (71, 38749, 0), (73, 1, 0),
    (79, 12917, 0), (83, 1, 0), (89, 1, 0), (97, 594137, 0), (3229, 500520833, 0), (12917, 1, 0)],
    [
    (3229, 12917)])

/-- The entry at `l = 3229` passes the row test (kernel evaluation). -/
theorem rowEntry3229_ok : rowTableCheck (2 ^ 50) [rowEntry3229] = true := by decide +kernel

/-- Rows and edges at `l = 3251`. -/
def rowEntry3251 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3251,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 19507, 0), (19, 19507, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 19507, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3251, 117037, 0), (117037, 19507, 0)],
    [
    (3251, 117037)])

/-- The entry at `l = 3251` passes the row test (kernel evaluation). -/
theorem rowEntry3251_ok : rowTableCheck (2 ^ 50) [rowEntry3251] = true := by decide +kernel

/-- Rows and edges at `l = 3253`. -/
def rowEntry3253 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3253,
    [
    (3, 117109, 0), (5, 32531, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 32531, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3253, 1, 0), (117109, 1, 0)],
    [
    (3, 117109)])

/-- The entry at `l = 3253` passes the row test (kernel evaluation). -/
theorem rowEntry3253_ok : rowTableCheck (2 ^ 50) [rowEntry3253] = true := by decide +kernel

/-- Rows and edges at `l = 3257`. -/
def rowEntry3257 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3257,
    [
    (3, 1, 0), (5, 1, 0), (7, 19543, 0), (11, 19543, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 19543, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1273050563, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 65141, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3257, 19543, 0), (19543, 1, 0)],
    [
    (3257, 19543)])

/-- The entry at `l = 3257` passes the row test (kernel evaluation). -/
theorem rowEntry3257_ok : rowTableCheck (2 ^ 50) [rowEntry3257] = true := by decide +kernel

/-- Rows and edges at `l = 3259`. -/
def rowEntry3259 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3259,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1444590859, 0), (19, 1, 0),
    (23, 1, 0), (29, 13037, 0), (31, 1, 0), (37, 1, 0), (41, 13037, 0), (43, 1, 0), (47, 1, 0),
    (53, 110807, 0), (59, 13037, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 13037, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3259, 13037, 0), (13037, 1, 0)],
    [
    (3259, 13037)])

/-- The entry at `l = 3259` passes the row test (kernel evaluation). -/
theorem rowEntry3259_ok : rowTableCheck (2 ^ 50) [rowEntry3259] = true := by decide +kernel

/-- Rows and edges at `l = 3271`. -/
def rowEntry3271 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3271,
    [
    (3, 1, 2), (5, 1, 2), (7, 130841, 0), (11, 1, 0), (13, 130841, 0), (17, 1, 0), (19, 1, 0),
    (23, 17889785911, 0), (29, 1, 0), (31, 248597, 0), (37, 7804607, 0), (41, 130841, 0),
    (43, 6313031, 0), (47, 32651123, 0), (53, 1, 0), (59, 1426157, 0), (61, 294391, 0),
    (67, 1, 0), (71, 562613, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 55011679, 0),
    (97, 1, 0), (3271, 1, 0), (71963, 1, 0), (130841, 1, 0), (248597, 1, 0), (294391, 1, 0),
    (562613, 1, 0), (1426157, 1, 0), (6313031, 1, 0), (7804607, 1, 0), (32651123, 1, 0),
    (55011679, 1, 0)],
    [
    (7, 130841), (13, 130841), (23, 71963), (31, 248597), (37, 7804607), (41, 130841),
    (43, 6313031), (47, 32651123), (59, 1426157), (61, 294391), (71, 562613), (89, 55011679)])

/-- The entry at `l = 3271` passes the row test (kernel evaluation). -/
theorem rowEntry3271_ok : rowTableCheck (2 ^ 50) [rowEntry3271] = true := by decide +kernel

/-- Rows and edges at `l = 3299`. -/
def rowEntry3299 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3299,
    [
    (3, 6599, 0), (5, 6599, 0), (7, 6599, 0), (11, 6599, 0), (13, 26393, 0), (17, 1, 0),
    (19, 1, 0), (23, 6599, 0), (29, 6599, 0), (31, 6599, 0), (37, 26393, 0), (41, 6599, 0),
    (43, 6599, 0), (47, 6599, 0), (53, 1, 0), (59, 174167407, 0), (61, 1, 0), (67, 1, 0),
    (71, 6599, 0), (73, 1, 0), (79, 1, 0), (83, 6599, 0), (89, 1, 0), (97, 174167407, 0),
    (3299, 1, 0), (6599, 1, 0)],
    [
    (3, 6599)])

/-- The entry at `l = 3299` passes the row test (kernel evaluation). -/
theorem rowEntry3299_ok : rowTableCheck (2 ^ 50) [rowEntry3299] = true := by decide +kernel

/-- Rows and edges at `l = 3301`. -/
def rowEntry3301 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3301,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 52817, 0),
    (23, 1, 0), (29, 72623, 0), (31, 1, 0), (37, 1, 0), (41, 52817, 0), (43, 1, 0),
    (47, 59419, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 59419, 0), (71, 52817, 0),
    (73, 72623, 0), (79, 52817, 0), (83, 1, 0), (89, 72623, 0), (97, 52817, 0), (3301, 52817, 0),
    (52817, 1, 0)],
    [
    (3301, 52817)])

/-- The entry at `l = 3301` passes the row test (kernel evaluation). -/
theorem rowEntry3301_ok : rowTableCheck (2 ^ 50) [rowEntry3301] = true := by decide +kernel

/-- Rows and edges at `l = 3307`. -/
def rowEntry3307 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3307,
    [
    (3, 1, 0), (5, 1, 0), (7, 19843, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 33071, 0), (29, 1, 0), (31, 19843, 0), (37, 1, 0), (41, 203021571449, 0), (43, 1, 0),
    (47, 26029092757, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 13229, 0), (79, 67711873464509, 0), (83, 1, 0), (89, 262503047, 0), (97, 1, 0),
    (3307, 13229, 0), (13229, 1, 0)],
    [
    (3307, 13229)])

/-- The entry at `l = 3307` passes the row test (kernel evaluation). -/
theorem rowEntry3307_ok : rowTableCheck (2 ^ 50) [rowEntry3307] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable14 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry3061, rowEntry3067, rowEntry3079, rowEntry3083, rowEntry3089, rowEntry3109,
    rowEntry3119, rowEntry3121, rowEntry3137, rowEntry3163, rowEntry3167, rowEntry3169,
    rowEntry3181, rowEntry3187, rowEntry3191, rowEntry3203, rowEntry3209, rowEntry3217,
    rowEntry3221, rowEntry3229, rowEntry3251, rowEntry3253, rowEntry3257, rowEntry3259,
    rowEntry3271, rowEntry3299, rowEntry3301, rowEntry3307]

/-- Every entry of `rowTable14` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable14_ok : rowTableCheck (2 ^ 50) rowTable14 = true :=
  rowTableCheck_cons_of rowEntry3061_ok
    (rowTableCheck_cons_of rowEntry3067_ok
    (rowTableCheck_cons_of rowEntry3079_ok
    (rowTableCheck_cons_of rowEntry3083_ok
    (rowTableCheck_cons_of rowEntry3089_ok
    (rowTableCheck_cons_of rowEntry3109_ok
    (rowTableCheck_cons_of rowEntry3119_ok
    (rowTableCheck_cons_of rowEntry3121_ok
    (rowTableCheck_cons_of rowEntry3137_ok
    (rowTableCheck_cons_of rowEntry3163_ok
    (rowTableCheck_cons_of rowEntry3167_ok
    (rowTableCheck_cons_of rowEntry3169_ok
    (rowTableCheck_cons_of rowEntry3181_ok
    (rowTableCheck_cons_of rowEntry3187_ok
    (rowTableCheck_cons_of rowEntry3191_ok
    (rowTableCheck_cons_of rowEntry3203_ok
    (rowTableCheck_cons_of rowEntry3209_ok
    (rowTableCheck_cons_of rowEntry3217_ok
    (rowTableCheck_cons_of rowEntry3221_ok
    (rowTableCheck_cons_of rowEntry3229_ok
    (rowTableCheck_cons_of rowEntry3251_ok
    (rowTableCheck_cons_of rowEntry3253_ok
    (rowTableCheck_cons_of rowEntry3257_ok
    (rowTableCheck_cons_of rowEntry3259_ok
    (rowTableCheck_cons_of rowEntry3271_ok
    (rowTableCheck_cons_of rowEntry3299_ok
    (rowTableCheck_cons_of rowEntry3301_ok
    (rowTableCheck_cons_of rowEntry3307_ok
    (rowTableCheck_nil _))))))))))))))))))))))))))))

end OddPerfect.SixData
