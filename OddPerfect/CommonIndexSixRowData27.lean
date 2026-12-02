import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 5939 to 6151 (23 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 5939`. -/
def rowEntry5939 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5939,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (5939, 47513, 0), (47513, 1, 0)],
    [
    (5939, 47513)])

/-- The entry at `l = 5939` passes the row test (kernel evaluation). -/
theorem rowEntry5939_ok : rowTableCheck (2 ^ 50) [rowEntry5939] = true := by decide +kernel

/-- Rows and edges at `l = 5953`. -/
def rowEntry5953 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5953,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 23813, 0), (13, 1, 0), (17, 23813, 0), (19, 1, 0),
    (23, 1, 0), (29, 23813, 0), (31, 23813, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 23813, 0), (59, 23813, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 23813, 0), (97, 1, 0), (5953, 23813, 0), (23813, 1, 0)],
    [
    (5953, 23813)])

/-- The entry at `l = 5953` passes the row test (kernel evaluation). -/
theorem rowEntry5953_ok : rowTableCheck (2 ^ 50) [rowEntry5953] = true := by decide +kernel

/-- Rows and edges at `l = 5981`. -/
def rowEntry5981 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5981,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 0), (11, 478481, 0), (13, 251203, 0), (17, 1124429, 0),
    (19, 4126891, 0), (23, 478481, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 33732841, 0),
    (43, 1, 0), (47, 251203, 0), (53, 1, 0), (59, 1, 0), (61, 31292593, 0), (67, 1, 0),
    (71, 610063, 0), (73, 9617449, 0), (79, 657911, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0),
    (5981, 1, 0), (251203, 1, 0), (478481, 1, 0), (610063, 1, 0), (657911, 1, 0),
    (1124429, 1, 0), (4126891, 1, 0), (9617449, 1, 0), (31292593, 1, 0), (33732841, 251203, 0)],
    [
    (11, 478481), (13, 251203), (17, 1124429), (19, 4126891), (23, 478481), (41, 33732841),
    (47, 251203), (61, 31292593), (71, 610063), (73, 9617449), (79, 657911)])

/-- The entry at `l = 5981` passes the row test (kernel evaluation). -/
theorem rowEntry5981_ok : rowTableCheck (2 ^ 50) [rowEntry5981] = true := by decide +kernel

/-- Rows and edges at `l = 5987`. -/
def rowEntry5987 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5987,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 35923, 0), (17, 1, 0), (19, 1, 0),
    (23, 35923, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 35923, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 35923, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 35923, 0), (5987, 933973, 0), (933973, 1, 0)],
    [
    (5987, 933973)])

/-- The entry at `l = 5987` passes the row test (kernel evaluation). -/
theorem rowEntry5987_ok : rowTableCheck (2 ^ 50) [rowEntry5987] = true := by decide +kernel

/-- Rows and edges at `l = 6007`. -/
def rowEntry6007 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6007,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 24029, 0), (13, 1, 0), (17, 24029, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 108127, 0), (43, 1, 0), (47, 24029, 0),
    (53, 180211, 0), (59, 24029, 0), (61, 1, 0), (67, 1, 0), (71, 180211, 0), (73, 24029, 0),
    (79, 24029, 0), (83, 1, 0), (89, 2598183683, 0), (97, 24029, 0), (6007, 24029, 0),
    (24029, 1, 0)],
    [
    (6007, 24029)])

/-- The entry at `l = 6007` passes the row test (kernel evaluation). -/
theorem rowEntry6007_ok : rowTableCheck (2 ^ 50) [rowEntry6007] = true := by decide +kernel

/-- Rows and edges at `l = 6011`. -/
def rowEntry6011 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6011,
    [
    (3, 1238267, 0), (5, 228419, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 180331, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 180331, 0),
    (47, 41191026689, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (6011, 1, 0), (1238267, 1, 0)],
    [
    (3, 1238267)])

/-- The entry at `l = 6011` passes the row test (kernel evaluation). -/
theorem rowEntry6011_ok : rowTableCheck (2 ^ 50) [rowEntry6011] = true := by decide +kernel

/-- Rows and edges at `l = 6029`. -/
def rowEntry6029 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6029,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (6029, 795829, 0), (795829, 1, 0)],
    [
    (6029, 795829)])

/-- The entry at `l = 6029` passes the row test (kernel evaluation). -/
theorem rowEntry6029_ok : rowTableCheck (2 ^ 50) [rowEntry6029] = true := by decide +kernel

/-- Rows and edges at `l = 6037`. -/
def rowEntry6037 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6037,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 470887, 0), (47, 1, 0), (53, 1, 0),
    (59, 470887, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (6037, 12303407, 0), (12303407, 1, 0)],
    [
    (6037, 12303407)])

/-- The entry at `l = 6037` passes the row test (kernel evaluation). -/
theorem rowEntry6037_ok : rowTableCheck (2 ^ 50) [rowEntry6037] = true := by decide +kernel

/-- Rows and edges at `l = 6043`. -/
def rowEntry6043 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6043,
    [
    (3, 1, 0), (5, 33236501, 0), (7, 205463, 0), (11, 1, 0), (13, 1, 0), (17, 326323, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1631611, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1631611, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (6043, 1, 0), (205463, 1, 0),
    (326323, 1, 0), (33236501, 1, 0)],
    [
    (5, 33236501), (7, 205463), (17, 326323)])

/-- The entry at `l = 6043` passes the row test (kernel evaluation). -/
theorem rowEntry6043_ok : rowTableCheck (2 ^ 50) [rowEntry6043] = true := by decide +kernel

/-- Rows and edges at `l = 6047`. -/
def rowEntry6047 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6047,
    [
    (3, 4583627, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 10238744119, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 120941, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (6047, 1, 0), (4583627, 84659, 0)],
    [
    (3, 4583627)])

/-- The entry at `l = 6047` passes the row test (kernel evaluation). -/
theorem rowEntry6047_ok : rowTableCheck (2 ^ 50) [rowEntry6047] = true := by decide +kernel

/-- Rows and edges at `l = 6053`. -/
def rowEntry6053 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6053,
    [
    (3, 12107, 0), (5, 36319, 0), (7, 36319, 0), (11, 439714133, 0), (13, 2638224263, 0),
    (17, 1, 0), (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 12107, 0), (37, 1, 0), (41, 1, 0),
    (43, 36319, 0), (47, 1, 0), (53, 1, 0), (59, 36319, 0), (61, 1, 0), (67, 217909, 0),
    (71, 1, 0), (73, 36319, 0), (79, 1, 0), (83, 12107, 0), (89, 1, 0), (97, 2638224263, 0),
    (6053, 12107, 0), (12107, 1, 0)],
    [
    (3, 12107)])

/-- The entry at `l = 6053` passes the row test (kernel evaluation). -/
theorem rowEntry6053_ok : rowTableCheck (2 ^ 50) [rowEntry6053] = true := by decide +kernel

/-- Rows and edges at `l = 6067`. -/
def rowEntry6067 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6067,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 242681, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 461093, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 461093, 0),
    (83, 1, 0), (89, 242681, 0), (97, 1, 0), (6067, 97073, 0), (97073, 1, 0)],
    [
    (6067, 97073)])

/-- The entry at `l = 6067` passes the row test (kernel evaluation). -/
theorem rowEntry6067_ok : rowTableCheck (2 ^ 50) [rowEntry6067] = true := by decide +kernel

/-- Rows and edges at `l = 6073`. -/
def rowEntry6073 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6073,
    [
    (3, 6996097, 0), (5, 97169, 0), (7, 97169, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 97169, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (6073, 1, 0), (6996097, 1, 0)],
    [
    (3, 6996097)])

/-- The entry at `l = 6073` passes the row test (kernel evaluation). -/
theorem rowEntry6073_ok : rowTableCheck (2 ^ 50) [rowEntry6073] = true := by decide +kernel

/-- Rows and edges at `l = 6079`. -/
def rowEntry6079 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6079,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 24317, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 24317, 0),
    (53, 24317, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 24317, 0),
    (79, 24317, 0), (83, 24317, 0), (89, 1, 0), (97, 1, 0), (6079, 24317, 0), (24317, 1, 0)],
    [
    (6079, 24317)])

/-- The entry at `l = 6079` passes the row test (kernel evaluation). -/
theorem rowEntry6079_ok : rowTableCheck (2 ^ 50) [rowEntry6079] = true := by decide +kernel

/-- Rows and edges at `l = 6089`. -/
def rowEntry6089 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6089,
    [
    (3, 1, 2), (5, 5297431, 0), (7, 1, 2), (11, 85247, 0), (13, 1, 0), (17, 85247, 0),
    (19, 1, 0), (23, 1, 0), (29, 3397663, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 32113387, 0), (53, 1, 0), (59, 30956477, 0), (61, 1, 0), (67, 1, 0), (71, 85247, 0),
    (73, 1, 0), (79, 1, 0), (83, 85247, 0), (89, 1, 0), (97, 1, 0), (6089, 1, 0), (85247, 1, 0),
    (3397663, 1, 0), (5297431, 1, 0), (30956477, 1, 0), (32113387, 1, 0)],
    [
    (5, 5297431), (11, 85247), (17, 85247), (29, 3397663), (47, 32113387), (59, 30956477),
    (71, 85247), (83, 85247)])

/-- The entry at `l = 6089` passes the row test (kernel evaluation). -/
theorem rowEntry6089_ok : rowTableCheck (2 ^ 50) [rowEntry6089] = true := by decide +kernel

/-- Rows and edges at `l = 6091`. -/
def rowEntry6091 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6091,
    [
    (3, 1, 2), (5, 1, 2), (7, 1011107, 0), (11, 1, 0), (13, 71873801, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 109639, 0), (37, 1, 0), (41, 1, 0), (43, 5981363, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 219277, 0), (83, 1, 0), (89, 109639, 0), (97, 1, 0), (6091, 1, 0), (109639, 1, 0),
    (219277, 1, 0), (1011107, 1, 0), (5981363, 1, 0), (71873801, 1, 0)],
    [
    (7, 1011107), (13, 71873801), (31, 109639), (43, 5981363), (79, 219277), (89, 109639)])

/-- The entry at `l = 6091` passes the row test (kernel evaluation). -/
theorem rowEntry6091_ok : rowTableCheck (2 ^ 50) [rowEntry6091] = true := by decide +kernel

/-- Rows and edges at `l = 6101`. -/
def rowEntry6101 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6101,
    [
    (3, 12203, 0), (5, 48809, 0), (7, 1, 0), (11, 1, 0), (13, 12203, 0), (17, 1, 0),
    (19, 1786751063, 0), (23, 1, 0), (29, 12203, 0), (31, 1, 0), (37, 12203, 0), (41, 1, 0),
    (43, 12203, 0), (47, 12203, 0), (53, 12203, 0), (59, 1, 0), (61, 65409978432913, 0),
    (67, 1, 0), (71, 12203, 0), (73, 1340121257, 0), (79, 12203, 0), (83, 12203, 0),
    (89, 12203, 0), (97, 1, 0), (6101, 446715221, 0), (12203, 1, 0)],
    [
    (3, 12203)])

/-- The entry at `l = 6101` passes the row test (kernel evaluation). -/
theorem rowEntry6101_ok : rowTableCheck (2 ^ 50) [rowEntry6101] = true := by decide +kernel

/-- Rows and edges at `l = 6113`. -/
def rowEntry6113 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6113,
    [
    (3, 12227, 0), (5, 1, 0), (7, 12227, 0), (11, 12227, 0), (13, 1, 0), (17, 12227, 0),
    (19, 12227, 0), (23, 12227, 0), (29, 1, 0), (31, 12227, 0), (37, 1, 0), (41, 12227, 0),
    (43, 1, 0), (47, 1, 0), (53, 12227, 0), (59, 12227, 0), (61, 12227, 0), (67, 1, 0),
    (71, 1, 0), (73, 12227, 0), (79, 12227, 0), (83, 1, 0), (89, 12227, 0), (97, 1, 0),
    (6113, 12227, 0), (12227, 1, 0)],
    [
    (3, 12227)])

/-- The entry at `l = 6113` passes the row test (kernel evaluation). -/
theorem rowEntry6113_ok : rowTableCheck (2 ^ 50) [rowEntry6113] = true := by decide +kernel

/-- Rows and edges at `l = 6121`. -/
def rowEntry6121 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6121,
    [
    (3, 61211, 0), (5, 1, 0), (7, 61211, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 61211, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 61211, 0), (97, 1, 0), (6121, 1, 0), (61211, 1, 0)],
    [
    (3, 61211)])

/-- The entry at `l = 6121` passes the row test (kernel evaluation). -/
theorem rowEntry6121_ok : rowTableCheck (2 ^ 50) [rowEntry6121] = true := by decide +kernel

/-- Rows and edges at `l = 6131`. -/
def rowEntry6131 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6131,
    [
    (3, 12263, 0), (5, 110359, 0), (7, 12263, 0), (11, 110359, 0), (13, 12263, 0),
    (17, 36787, 0), (19, 12263, 0), (23, 1, 0), (29, 12263, 0), (31, 1, 0), (37, 12263, 0),
    (41, 451118981, 0), (43, 12263, 0), (47, 12263, 0), (53, 1, 0), (59, 12263, 0), (61, 1, 0),
    (67, 12263, 0), (71, 2405914759, 0), (73, 12263, 0), (79, 1, 0), (83, 1353332417, 0),
    (89, 1, 0), (97, 1, 0), (6131, 1, 0), (12263, 196193, 0)],
    [
    (3, 12263)])

/-- The entry at `l = 6131` passes the row test (kernel evaluation). -/
theorem rowEntry6131_ok : rowTableCheck (2 ^ 50) [rowEntry6131] = true := by decide +kernel

/-- Rows and edges at `l = 6133`. -/
def rowEntry6133 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6133,
    [
    (3, 1, 0), (5, 98129, 0), (7, 1, 0), (11, 24533, 0), (13, 318917, 0), (17, 24533, 0),
    (19, 5416616537, 0), (23, 1, 0), (29, 24533, 0), (31, 220789, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 318917, 0), (67, 1, 0), (71, 220789, 0),
    (73, 1, 0), (79, 245321, 0), (83, 7823990761, 0), (89, 1, 0), (97, 6018460093, 0),
    (6133, 2407398757, 0), (24533, 1, 0)],
    [
    (6133, 24533)])

/-- The entry at `l = 6133` passes the row test (kernel evaluation). -/
theorem rowEntry6133_ok : rowTableCheck (2 ^ 50) [rowEntry6133] = true := by decide +kernel

/-- Rows and edges at `l = 6143`. -/
def rowEntry6143 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6143,
    [
    (3, 1, 2), (5, 30751859, 0), (7, 1, 2), (11, 39990931, 0), (13, 1, 0), (17, 1, 0),
    (19, 184291, 0), (23, 1, 0), (29, 1, 0), (31, 3624371, 0), (37, 1511179, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 48627989, 0), (67, 1, 0),
    (71, 1142599, 0), (73, 1, 0), (79, 14460623, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0),
    (6143, 1, 0), (184291, 1, 0), (1142599, 1, 0), (1511179, 1, 0), (3624371, 1, 0),
    (14460623, 1, 0), (30751859, 1, 0), (39990931, 1, 0), (48627989, 1, 0)],
    [
    (5, 30751859), (11, 39990931), (19, 184291), (31, 3624371), (37, 1511179), (61, 48627989),
    (71, 1142599), (79, 14460623)])

/-- The entry at `l = 6143` passes the row test (kernel evaluation). -/
theorem rowEntry6143_ok : rowTableCheck (2 ^ 50) [rowEntry6143] = true := by decide +kernel

/-- Rows and edges at `l = 6151`. -/
def rowEntry6151 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (6151,
    [
    (3, 1, 0), (5, 61511, 0), (7, 1, 0), (11, 61511, 0), (13, 1, 0), (17, 1, 0), (19, 61511, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 61511, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (6151, 738121, 0), (738121, 1, 0)],
    [
    (6151, 738121)])

/-- The entry at `l = 6151` passes the row test (kernel evaluation). -/
theorem rowEntry6151_ok : rowTableCheck (2 ^ 50) [rowEntry6151] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable27 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry5939, rowEntry5953, rowEntry5981, rowEntry5987, rowEntry6007, rowEntry6011,
    rowEntry6029, rowEntry6037, rowEntry6043, rowEntry6047, rowEntry6053, rowEntry6067,
    rowEntry6073, rowEntry6079, rowEntry6089, rowEntry6091, rowEntry6101, rowEntry6113,
    rowEntry6121, rowEntry6131, rowEntry6133, rowEntry6143, rowEntry6151]

/-- Every entry of `rowTable27` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable27_ok : rowTableCheck (2 ^ 50) rowTable27 = true :=
  rowTableCheck_cons_of rowEntry5939_ok
    (rowTableCheck_cons_of rowEntry5953_ok
    (rowTableCheck_cons_of rowEntry5981_ok
    (rowTableCheck_cons_of rowEntry5987_ok
    (rowTableCheck_cons_of rowEntry6007_ok
    (rowTableCheck_cons_of rowEntry6011_ok
    (rowTableCheck_cons_of rowEntry6029_ok
    (rowTableCheck_cons_of rowEntry6037_ok
    (rowTableCheck_cons_of rowEntry6043_ok
    (rowTableCheck_cons_of rowEntry6047_ok
    (rowTableCheck_cons_of rowEntry6053_ok
    (rowTableCheck_cons_of rowEntry6067_ok
    (rowTableCheck_cons_of rowEntry6073_ok
    (rowTableCheck_cons_of rowEntry6079_ok
    (rowTableCheck_cons_of rowEntry6089_ok
    (rowTableCheck_cons_of rowEntry6091_ok
    (rowTableCheck_cons_of rowEntry6101_ok
    (rowTableCheck_cons_of rowEntry6113_ok
    (rowTableCheck_cons_of rowEntry6121_ok
    (rowTableCheck_cons_of rowEntry6131_ok
    (rowTableCheck_cons_of rowEntry6133_ok
    (rowTableCheck_cons_of rowEntry6143_ok
    (rowTableCheck_cons_of rowEntry6151_ok
    (rowTableCheck_nil _)))))))))))))))))))))))

end OddPerfect.SixData
