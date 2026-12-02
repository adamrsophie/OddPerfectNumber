import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 907 to 1091 (28 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 907`. -/
def rowEntry907 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (907,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 5443, 0), (17, 1282499, 0), (19, 27211, 0),
    (23, 30839, 0), (29, 23491301, 0), (31, 2049821, 0), (37, 1, 0), (41, 1, 0), (43, 32653, 0),
    (47, 1, 0), (53, 5443, 0), (59, 1, 0), (61, 4585793, 0), (67, 1, 0), (71, 1, 0),
    (73, 5443, 0), (79, 5443, 0), (83, 1, 0), (89, 54421, 0), (97, 177730279, 0), (907, 1, 0),
    (5443, 1, 0), (27211, 1, 0), (30839, 5443, 0), (32653, 1, 0), (54421, 1, 0), (1282499, 1, 0),
    (2049821, 1, 0), (4585793, 1, 0), (23491301, 5443, 0)],
    [
    (13, 5443), (17, 1282499), (19, 27211), (23, 30839), (29, 23491301), (31, 2049821),
    (43, 32653), (53, 5443), (61, 4585793), (73, 5443), (79, 5443), (89, 54421), (97, 5443)])

/-- The entry at `l = 907` passes the row test (kernel evaluation). -/
theorem rowEntry907_ok : rowTableCheck (2 ^ 50) [rowEntry907] = true := by decide +kernel

/-- Rows and edges at `l = 911`. -/
def rowEntry911 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (911,
    [
    (3, 1823, 0), (5, 1, 0), (7, 1823, 0), (11, 1823, 0), (13, 1823, 0), (17, 1823, 0),
    (19, 53145919, 0), (23, 1, 0), (29, 1823, 0), (31, 1, 0), (37, 1823, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 29153, 0),
    (73, 1823, 0), (79, 1823, 0), (83, 1823, 0), (89, 1, 0), (97, 29153, 0), (911, 1, 0),
    (1823, 1, 0)],
    [
    (3, 1823)])

/-- The entry at `l = 911` passes the row test (kernel evaluation). -/
theorem rowEntry911_ok : rowTableCheck (2 ^ 50) [rowEntry911] = true := by decide +kernel

/-- Rows and edges at `l = 919`. -/
def rowEntry919 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (919,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 3677, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 3677, 0), (31, 3677, 0), (37, 1, 0), (41, 121309, 0), (43, 1, 0),
    (47, 25733, 0), (53, 25733, 0), (59, 94620241, 0), (61, 36761, 0), (67, 1, 0), (71, 1, 0),
    (73, 31247, 0), (79, 1, 0), (83, 1, 0), (89, 139344126335803, 0), (97, 1, 0), (919, 3677, 0),
    (3677, 1, 0)],
    [
    (919, 3677)])

/-- The entry at `l = 919` passes the row test (kernel evaluation). -/
theorem rowEntry919_ok : rowTableCheck (2 ^ 50) [rowEntry919] = true := by decide +kernel

/-- Rows and edges at `l = 929`. -/
def rowEntry929 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (929,
    [
    (3, 11149, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 7433, 0),
    (19, 345270283, 0), (23, 635291077, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 157931, 0), (59, 1, 0), (61, 7433, 0), (67, 46451, 0),
    (71, 11149, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 7433, 0),
    (929, 150491483520211, 0), (11149, 1, 0)],
    [
    (3, 11149)])

/-- The entry at `l = 929` passes the row test (kernel evaluation). -/
theorem rowEntry929_ok : rowTableCheck (2 ^ 50) [rowEntry929] = true := by decide +kernel

/-- Rows and edges at `l = 937`. -/
def rowEntry937 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (937,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 5623, 0), (13, 1, 0), (17, 1, 0), (19, 179143157, 0),
    (23, 9371, 0), (29, 1, 0), (31, 1, 0), (37, 52693133, 0), (41, 31859, 0), (43, 1, 0),
    (47, 5623, 0), (53, 1, 0), (59, 5623, 0), (61, 1, 0), (67, 9371, 0), (71, 1, 0),
    (73, 5623, 0), (79, 1, 0), (83, 1, 0), (89, 5623, 0), (97, 1, 0), (937, 1926473, 0),
    (1926473, 1, 0)],
    [
    (937, 1926473)])

/-- The entry at `l = 937` passes the row test (kernel evaluation). -/
theorem rowEntry937_ok : rowTableCheck (2 ^ 50) [rowEntry937] = true := by decide +kernel

/-- Rows and edges at `l = 941`. -/
def rowEntry941 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (941,
    [
    (3, 1, 2), (5, 4008661, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 7529, 0),
    (23, 124213, 0), (29, 1, 0), (31, 316177, 0), (37, 1, 0), (41, 1, 0), (43, 7529, 0),
    (47, 1, 0), (53, 5647, 0), (59, 5647, 0), (61, 1, 0), (67, 7529, 0), (71, 7529, 0),
    (73, 378283, 0), (79, 1, 0), (83, 7529, 0), (89, 16313177, 0), (97, 1230829, 0), (941, 1, 0),
    (5647, 7529, 0), (7529, 1, 0), (124213, 5647, 0), (316177, 1, 0), (378283, 7529, 0),
    (1230829, 1, 0), (4008661, 1, 0), (16313177, 1, 0)],
    [
    (5, 4008661), (19, 7529), (23, 124213), (31, 316177), (43, 7529), (53, 5647), (59, 5647),
    (67, 7529), (71, 7529), (73, 378283), (83, 7529), (89, 16313177), (97, 1230829)])

/-- The entry at `l = 941` passes the row test (kernel evaluation). -/
theorem rowEntry941_ok : rowTableCheck (2 ^ 50) [rowEntry941] = true := by decide +kernel

/-- Rows and edges at `l = 947`. -/
def rowEntry947 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (947,
    [
    (3, 1, 0), (5, 13259, 0), (7, 1, 0), (11, 5683, 0), (13, 1, 0), (17, 1, 0), (19, 5683, 0),
    (23, 1, 0), (29, 5683, 0), (31, 376701449, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 28411, 0), (67, 7577, 0), (71, 1, 0), (73, 1, 0),
    (79, 430532717, 0), (83, 56821, 0), (89, 1, 0), (97, 1, 0), (947, 7577, 0), (7577, 1, 0)],
    [
    (947, 7577)])

/-- The entry at `l = 947` passes the row test (kernel evaluation). -/
theorem rowEntry947_ok : rowTableCheck (2 ^ 50) [rowEntry947] = true := by decide +kernel

/-- Rows and edges at `l = 953`. -/
def rowEntry953 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (953,
    [
    (3, 1907, 0), (5, 1, 0), (7, 1907, 0), (11, 1, 0), (13, 1907, 0), (17, 1, 0), (19, 1, 0),
    (23, 1907, 0), (29, 1907, 0), (31, 1, 0), (37, 1, 0), (41, 1907, 0), (43, 1, 0), (47, 1, 0),
    (53, 1907, 0), (59, 1, 0), (61, 1907, 0), (67, 1907, 0), (71, 1907, 0), (73, 1907, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1907, 0), (953, 1907, 0), (1907, 1, 0)],
    [
    (3, 1907)])

/-- The entry at `l = 953` passes the row test (kernel evaluation). -/
theorem rowEntry953_ok : rowTableCheck (2 ^ 50) [rowEntry953] = true := by decide +kernel

/-- Rows and edges at `l = 967`. -/
def rowEntry967 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (967,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 23209, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 15473, 0), (47, 1, 0),
    (53, 1, 0), (59, 15473, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 23209, 0), (97, 1, 0), (967, 15473, 0), (15473, 1, 0)],
    [
    (967, 15473)])

/-- The entry at `l = 967` passes the row test (kernel evaluation). -/
theorem rowEntry967_ok : rowTableCheck (2 ^ 50) [rowEntry967] = true := by decide +kernel

/-- Rows and edges at `l = 971`. -/
def rowEntry971 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (971,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 5827, 0), (13, 25247, 0), (17, 1, 0), (19, 5827, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 5827, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 25247, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 5827, 0), (97, 25247, 0), (971, 5845421, 0), (5845421, 1, 0)],
    [
    (971, 5845421)])

/-- The entry at `l = 971` passes the row test (kernel evaluation). -/
theorem rowEntry971_ok : rowTableCheck (2 ^ 50) [rowEntry971] = true := by decide +kernel

/-- Rows and edges at `l = 977`. -/
def rowEntry977 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (977,
    [
    (3, 1, 0), (5, 2993635471, 0), (7, 1, 0), (11, 13679, 0), (13, 1, 0), (17, 728843, 0),
    (19, 1, 0), (23, 13679, 0), (29, 13679, 0), (31, 1, 0), (37, 7817, 0), (41, 1, 0),
    (43, 1, 0), (47, 218849, 0), (53, 1, 0), (59, 1, 0), (61, 9969843397, 0), (67, 1, 0),
    (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 13679, 0), (89, 1, 0), (97, 13679, 0),
    (977, 106928743, 0), (7817, 1, 0)],
    [
    (977, 7817)])

/-- The entry at `l = 977` passes the row test (kernel evaluation). -/
theorem rowEntry977_ok : rowTableCheck (2 ^ 50) [rowEntry977] = true := by decide +kernel

/-- Rows and edges at `l = 983`. -/
def rowEntry983 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (983,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 13763, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 13763, 0), (97, 1, 0), (983, 19661, 0), (19661, 1, 0)],
    [
    (983, 19661)])

/-- The entry at `l = 983` passes the row test (kernel evaluation). -/
theorem rowEntry983_ok : rowTableCheck (2 ^ 50) [rowEntry983] = true := by decide +kernel

/-- Rows and edges at `l = 991`. -/
def rowEntry991 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (991,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 21803, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 21803, 0), (97, 1, 0), (991, 368653, 0), (368653, 1, 0)],
    [
    (991, 368653)])

/-- The entry at `l = 991` passes the row test (kernel evaluation). -/
theorem rowEntry991_ok : rowTableCheck (2 ^ 50) [rowEntry991] = true := by decide +kernel

/-- Rows and edges at `l = 997`. -/
def rowEntry997 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (997,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 3989, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 3989, 0), (61, 45863, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 3989, 0), (97, 3989, 0), (997, 182947507, 0), (3989, 1, 0)],
    [
    (997, 3989)])

/-- The entry at `l = 997` passes the row test (kernel evaluation). -/
theorem rowEntry997_ok : rowTableCheck (2 ^ 50) [rowEntry997] = true := by decide +kernel

/-- Rows and edges at `l = 1009`. -/
def rowEntry1009 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1009,
    [
    (3, 10091, 0), (5, 122191919, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 10091, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 12109, 0), (1009, 1, 0), (10091, 1, 0)],
    [
    (3, 10091)])

/-- The entry at `l = 1009` passes the row test (kernel evaluation). -/
theorem rowEntry1009_ok : rowTableCheck (2 ^ 50) [rowEntry1009] = true := by decide +kernel

/-- Rows and edges at `l = 1013`. -/
def rowEntry1013 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1013,
    [
    (3, 2027, 0), (5, 6079, 0), (7, 1, 0), (11, 1, 0), (13, 2027, 0), (17, 2027, 0),
    (19, 12322133, 0), (23, 1, 0), (29, 1, 0), (31, 2027, 0), (37, 1, 0), (41, 2027, 0),
    (43, 1, 0), (47, 1, 0), (53, 2027, 0), (59, 6079, 0), (61, 2027, 0), (67, 1, 0),
    (71, 2027, 0), (73, 1, 0), (79, 6079, 0), (83, 12322133, 0), (89, 2027, 0), (97, 1, 0),
    (1013, 12322133, 0), (2027, 1, 0)],
    [
    (3, 2027)])

/-- The entry at `l = 1013` passes the row test (kernel evaluation). -/
theorem rowEntry1013_ok : rowTableCheck (2 ^ 50) [rowEntry1013] = true := by decide +kernel

/-- Rows and edges at `l = 1019`. -/
def rowEntry1019 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1019,
    [
    (3, 128821981, 0), (5, 2039, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 2039, 0),
    (19, 1, 0), (23, 2039, 0), (29, 2039, 0), (31, 216087103, 0), (37, 2039, 0), (41, 1, 0),
    (43, 2039, 0), (47, 63179, 0), (53, 2039, 0), (59, 2039, 0), (61, 1, 0), (67, 1, 0),
    (71, 216087103, 0), (73, 1, 0), (79, 1, 0), (83, 2039, 0), (89, 2039, 0), (97, 2039, 0),
    (1019, 1, 0), (2039, 1, 0)],
    [
    (3, 2039)])

/-- The entry at `l = 1019` passes the row test (kernel evaluation). -/
theorem rowEntry1019_ok : rowTableCheck (2 ^ 50) [rowEntry1019] = true := by decide +kernel

/-- Rows and edges at `l = 1021`. -/
def rowEntry1021 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1021,
    [
    (3, 59219, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 12253, 0), (19, 12253, 0),
    (23, 10211, 0), (29, 1, 0), (31, 10211, 0), (37, 1, 0), (41, 10211, 0), (43, 10211, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 59219, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1021, 1, 0), (59219, 1, 0)],
    [
    (3, 59219)])

/-- The entry at `l = 1021` passes the row test (kernel evaluation). -/
theorem rowEntry1021_ok : rowTableCheck (2 ^ 50) [rowEntry1021] = true := by decide +kernel

/-- Rows and edges at `l = 1031`. -/
def rowEntry1031 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1031,
    [
    (3, 2063, 0), (5, 1, 0), (7, 2063, 0), (11, 2063, 0), (13, 2063, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 2063, 0), (31, 2063, 0), (37, 2063, 0), (41, 12373, 0), (43, 2063, 0),
    (47, 12373, 0), (53, 2063, 0), (59, 1, 0), (61, 1, 0), (67, 2063, 0), (71, 1, 0),
    (73, 2063, 0), (79, 1, 0), (83, 2063, 0), (89, 2063, 0), (97, 1, 0), (1031, 1, 0),
    (2063, 1, 0)],
    [
    (3, 2063)])

/-- The entry at `l = 1031` passes the row test (kernel evaluation). -/
theorem rowEntry1031_ok : rowTableCheck (2 ^ 50) [rowEntry1031] = true := by decide +kernel

/-- Rows and edges at `l = 1033`. -/
def rowEntry1033 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1033,
    [
    (3, 1, 0), (5, 102463271, 0), (7, 10331, 0), (11, 230534611, 0), (13, 42698023, 0),
    (17, 4133, 0), (19, 1, 0), (23, 4133, 0), (29, 1, 0), (31, 6199, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 153702137, 0), (59, 1, 0), (61, 42698023, 0), (67, 10331, 0),
    (71, 4133, 0), (73, 1, 0), (79, 10331, 0), (83, 1, 0), (89, 4133, 0), (97, 1, 0),
    (1033, 705755622167, 0), (4133, 1, 0)],
    [
    (1033, 4133)])

/-- The entry at `l = 1033` passes the row test (kernel evaluation). -/
theorem rowEntry1033_ok : rowTableCheck (2 ^ 50) [rowEntry1033] = true := by decide +kernel

/-- Rows and edges at `l = 1039`. -/
def rowEntry1039 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1039,
    [
    (3, 1, 0), (5, 10391, 0), (7, 1, 0), (11, 10391, 0), (13, 4157, 0), (17, 4157, 0),
    (19, 22859, 0), (23, 1, 0), (29, 10391, 0), (31, 22859, 0), (37, 1, 0), (41, 10391, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 4157, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 4157, 0), (89, 1, 0), (97, 22859, 0), (1039, 4157, 0),
    (4157, 1, 0)],
    [
    (1039, 4157)])

/-- The entry at `l = 1039` passes the row test (kernel evaluation). -/
theorem rowEntry1039_ok : rowTableCheck (2 ^ 50) [rowEntry1039] = true := by decide +kernel

/-- Rows and edges at `l = 1049`. -/
def rowEntry1049 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1049,
    [
    (3, 2099, 0), (5, 2099, 0), (7, 2099, 0), (11, 264129809, 0), (13, 1, 0), (17, 2099, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 44039119, 0), (37, 2099, 0), (41, 2099, 0),
    (43, 1, 0), (47, 2099, 0), (53, 20981, 0), (59, 2099, 0), (61, 44039119, 0), (67, 12589, 0),
    (71, 20981, 0), (73, 2099, 0), (79, 1, 0), (83, 2099, 0), (89, 1, 0), (97, 2099, 0),
    (1049, 2099, 0), (2099, 1, 0)],
    [
    (3, 2099)])

/-- The entry at `l = 1049` passes the row test (kernel evaluation). -/
theorem rowEntry1049_ok : rowTableCheck (2 ^ 50) [rowEntry1049] = true := by decide +kernel

/-- Rows and edges at `l = 1051`. -/
def rowEntry1051 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1051,
    [
    (3, 1, 0), (5, 1, 0), (7, 29429, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 29429, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 12613, 0), (47, 1, 0),
    (53, 12613, 0), (59, 1, 0), (61, 29429, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 12613, 0), (83, 1, 0), (89, 1, 0), (97, 12613, 0), (1051, 92489, 0), (92489, 1, 0)],
    [
    (1051, 92489)])

/-- The entry at `l = 1051` passes the row test (kernel evaluation). -/
theorem rowEntry1051_ok : rowTableCheck (2 ^ 50) [rowEntry1051] = true := by decide +kernel

/-- Rows and edges at `l = 1061`. -/
def rowEntry1061 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1061,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 6367, 0), (53, 6367, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (1061, 318301, 0), (318301, 1, 0)],
    [
    (1061, 318301)])

/-- The entry at `l = 1061` passes the row test (kernel evaluation). -/
theorem rowEntry1061_ok : rowTableCheck (2 ^ 50) [rowEntry1061] = true := by decide +kernel

/-- Rows and edges at `l = 1063`. -/
def rowEntry1063 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1063,
    [
    (3, 1, 0), (5, 10631, 0), (7, 1441908288913, 0), (11, 1, 0), (13, 1, 0), (17, 6379, 0),
    (19, 1, 0), (23, 1, 0), (29, 6379, 0), (31, 6379, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 4253, 0), (61, 1, 0), (67, 31891, 0), (71, 4253, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1063, 4253, 0), (4253, 1, 0)],
    [
    (1063, 4253)])

/-- The entry at `l = 1063` passes the row test (kernel evaluation). -/
theorem rowEntry1063_ok : rowTableCheck (2 ^ 50) [rowEntry1063] = true := by decide +kernel

/-- Rows and edges at `l = 1069`. -/
def rowEntry1069 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1069,
    [
    (3, 1, 2), (5, 10691, 0), (7, 1, 2), (11, 4372211, 0), (13, 1, 0), (17, 654229, 0),
    (19, 10691, 0), (23, 1, 0), (29, 5000783, 0), (31, 1, 0), (37, 1, 0), (41, 12829, 0),
    (43, 17657743, 0), (47, 1, 0), (53, 1152383, 0), (59, 25657, 0), (61, 1, 0), (67, 10691, 0),
    (71, 74831, 0), (73, 4759189, 0), (79, 1, 0), (83, 190283, 0), (89, 25657, 0), (97, 1, 0),
    (1069, 1, 0), (10691, 1, 0), (12829, 1, 0), (25657, 1, 0), (74831, 10691, 0),
    (190283, 25657, 0), (654229, 10691, 0), (1152383, 25657, 0), (4372211, 10691, 0),
    (4759189, 10691, 0), (5000783, 1, 0), (17657743, 1, 0)],
    [
    (5, 10691), (11, 4372211), (17, 654229), (19, 10691), (29, 5000783), (41, 12829),
    (43, 17657743), (53, 1152383), (59, 25657), (67, 10691), (71, 74831), (73, 4759189),
    (83, 190283), (89, 25657)])

/-- The entry at `l = 1069` passes the row test (kernel evaluation). -/
theorem rowEntry1069_ok : rowTableCheck (2 ^ 50) [rowEntry1069] = true := by decide +kernel

/-- Rows and edges at `l = 1087`. -/
def rowEntry1087 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1087,
    [
    (3, 1, 0), (5, 55735614119, 0), (7, 4349, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
    (19, 4349, 0), (23, 4349, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 423931, 0),
    (43, 4349, 0), (47, 4349, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 12815731, 0),
    (71, 423931, 0), (73, 1, 0), (79, 17393, 0), (83, 4349, 0), (89, 1, 0), (97, 1, 0),
    (1087, 75642157, 0), (4349, 1, 0)],
    [
    (1087, 4349)])

/-- The entry at `l = 1087` passes the row test (kernel evaluation). -/
theorem rowEntry1087_ok : rowTableCheck (2 ^ 50) [rowEntry1087] = true := by decide +kernel

/-- Rows and edges at `l = 1091`. -/
def rowEntry1091 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1091,
    [
    (3, 1, 0), (5, 1, 2), (7, 13321111, 0), (11, 1, 0), (13, 1, 0), (17, 2686043, 0), (19, 1, 2),
    (23, 362213, 0), (29, 6547, 0), (31, 144013, 0), (37, 1, 2), (41, 1, 2), (43, 34913, 0),
    (47, 1448849, 0), (53, 183289, 0), (59, 1, 2), (61, 1, 2), (67, 1, 2), (71, 13093, 0),
    (73, 6547, 0), (79, 1, 2), (83, 1, 2), (89, 1075727, 0), (97, 21821, 0), (1091, 1, 0),
    (6547, 1, 0), (13093, 1, 0), (21821, 1, 0), (34913, 1, 0), (144013, 13093, 0),
    (183289, 6547, 0), (362213, 6547, 0), (1075727, 1, 0), (1448849, 1, 0), (2686043, 1, 0),
    (13321111, 85719871, 0)],
    [
    (7, 13321111), (17, 2686043), (23, 362213), (29, 6547), (31, 144013), (43, 34913),
    (47, 1448849), (53, 183289), (71, 13093), (73, 6547), (89, 1075727), (97, 21821)])

/-- The entry at `l = 1091` passes the row test (kernel evaluation). -/
theorem rowEntry1091_ok : rowTableCheck (2 ^ 50) [rowEntry1091] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable04 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry907, rowEntry911, rowEntry919, rowEntry929, rowEntry937, rowEntry941, rowEntry947,
    rowEntry953, rowEntry967, rowEntry971, rowEntry977, rowEntry983, rowEntry991, rowEntry997,
    rowEntry1009, rowEntry1013, rowEntry1019, rowEntry1021, rowEntry1031, rowEntry1033,
    rowEntry1039, rowEntry1049, rowEntry1051, rowEntry1061, rowEntry1063, rowEntry1069,
    rowEntry1087, rowEntry1091]

/-- Every entry of `rowTable04` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable04_ok : rowTableCheck (2 ^ 50) rowTable04 = true :=
  rowTableCheck_cons_of rowEntry907_ok
    (rowTableCheck_cons_of rowEntry911_ok
    (rowTableCheck_cons_of rowEntry919_ok
    (rowTableCheck_cons_of rowEntry929_ok
    (rowTableCheck_cons_of rowEntry937_ok
    (rowTableCheck_cons_of rowEntry941_ok
    (rowTableCheck_cons_of rowEntry947_ok
    (rowTableCheck_cons_of rowEntry953_ok
    (rowTableCheck_cons_of rowEntry967_ok
    (rowTableCheck_cons_of rowEntry971_ok
    (rowTableCheck_cons_of rowEntry977_ok
    (rowTableCheck_cons_of rowEntry983_ok
    (rowTableCheck_cons_of rowEntry991_ok
    (rowTableCheck_cons_of rowEntry997_ok
    (rowTableCheck_cons_of rowEntry1009_ok
    (rowTableCheck_cons_of rowEntry1013_ok
    (rowTableCheck_cons_of rowEntry1019_ok
    (rowTableCheck_cons_of rowEntry1021_ok
    (rowTableCheck_cons_of rowEntry1031_ok
    (rowTableCheck_cons_of rowEntry1033_ok
    (rowTableCheck_cons_of rowEntry1039_ok
    (rowTableCheck_cons_of rowEntry1049_ok
    (rowTableCheck_cons_of rowEntry1051_ok
    (rowTableCheck_cons_of rowEntry1061_ok
    (rowTableCheck_cons_of rowEntry1063_ok
    (rowTableCheck_cons_of rowEntry1069_ok
    (rowTableCheck_cons_of rowEntry1087_ok
    (rowTableCheck_cons_of rowEntry1091_ok
    (rowTableCheck_nil _))))))))))))))))))))))))))))

end OddPerfect.SixData
