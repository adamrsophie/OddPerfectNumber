import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 509 to 691 (29 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 10 ^ 8`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 509`. -/
def rowEntry509 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (509,
    [
    (3, 56017487, 0), (5, 1019, 0), (7, 1, 0), (11, 1019, 0), (13, 4073, 0), (17, 93361799, 0),
    (19, 4150387, 0), (23, 4150387, 0), (29, 1019, 0), (31, 1019, 0), (37, 1, 0), (41, 1, 0),
    (43, 1019, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 4073, 0), (67, 54973, 0), (71, 1, 0),
    (73, 1019, 0), (79, 1019, 0), (83, 1, 0), (89, 1019, 0), (97, 93361799, 0), (509, 1019, 0),
    (1019, 1, 0)],
    [
    (3, 1019)])

/-- The entry at `l = 509` passes the row test (kernel evaluation). -/
theorem rowEntry509_ok : rowTableCheck (10 ^ 8) [rowEntry509] = true := by decide +kernel

/-- Rows and edges at `l = 521`. -/
def rowEntry521 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (521,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 0), (11, 51059, 0), (13, 66780739, 0), (17, 16673, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 162553, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 138587, 0), (67, 193813, 0), (71, 1, 0),
    (73, 90185101, 0), (79, 16673, 0), (83, 1, 0), (89, 443893, 0), (97, 16673, 0), (521, 1, 0),
    (16673, 1, 0), (51059, 1, 0), (138587, 18757, 0), (162553, 18757, 0), (193813, 1, 0),
    (443893, 1, 0), (66780739, 1, 0), (90185101, 1, 0)],
    [
    (11, 51059), (13, 66780739), (17, 16673), (43, 162553), (61, 138587), (67, 193813),
    (73, 90185101), (79, 16673), (89, 443893), (97, 16673)])

/-- The entry at `l = 521` passes the row test (kernel evaluation). -/
theorem rowEntry521_ok : rowTableCheck (10 ^ 8) [rowEntry521] = true := by decide +kernel

/-- Rows and edges at `l = 523`. -/
def rowEntry523 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (523,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 6277, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 6277, 0), (43, 5231, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 65664743, 0), (71, 1, 0), (73, 12553, 0),
    (79, 1, 0), (83, 1, 0), (89, 5231, 0), (97, 1, 0), (523, 1244741, 0), (1244741, 1, 0)],
    [
    (523, 1244741)])

/-- The entry at `l = 523` passes the row test (kernel evaluation). -/
theorem rowEntry523_ok : rowTableCheck (10 ^ 8) [rowEntry523] = true := by decide +kernel

/-- Rows and edges at `l = 541`. -/
def rowEntry541 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (541,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 9739, 0), (19, 1, 0),
    (23, 9739, 0), (29, 1, 0), (31, 1, 0), (37, 47609, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 47609, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (541, 219647, 0), (219647, 1, 0)],
    [
    (541, 219647)])

/-- The entry at `l = 541` passes the row test (kernel evaluation). -/
theorem rowEntry541_ok : rowTableCheck (10 ^ 8) [rowEntry541] = true := by decide +kernel

/-- Rows and edges at `l = 547`. -/
def rowEntry547 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (547,
    [
    (3, 1, 0), (5, 100649, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 100649, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 272407, 0),
    (83, 1, 0), (89, 272407, 0), (97, 1, 0), (547, 8753, 0), (8753, 1, 0)],
    [
    (547, 8753)])

/-- The entry at `l = 547` passes the row test (kernel evaluation). -/
theorem rowEntry547_ok : rowTableCheck (10 ^ 8) [rowEntry547] = true := by decide +kernel

/-- Rows and edges at `l = 557`. -/
def rowEntry557 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (557,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 4457, 0), (31, 1, 0), (37, 63499, 0), (41, 1, 0), (43, 3343, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (557, 946119288749, 0), (3343, 4457, 0)],
    [
    (557, 3343)])

/-- The entry at `l = 557` passes the row test (kernel evaluation). -/
theorem rowEntry557_ok : rowTableCheck (10 ^ 8) [rowEntry557] = true := by decide +kernel

/-- Rows and edges at `l = 563`. -/
def rowEntry563 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (563,
    [
    (3, 14639, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 28151, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 28151, 0), (43, 1, 0), (47, 1, 0),
    (53, 14639, 0), (59, 11261, 0), (61, 1, 0), (67, 1, 0), (71, 11261, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (563, 1, 0), (14639, 1, 0)],
    [
    (3, 14639)])

/-- The entry at `l = 563` passes the row test (kernel evaluation). -/
theorem rowEntry563_ok : rowTableCheck (10 ^ 8) [rowEntry563] = true := by decide +kernel

/-- Rows and edges at `l = 569`. -/
def rowEntry569 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (569,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 6829, 0), (37, 6829, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 6829, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (569, 10243, 0), (10243, 1, 0)],
    [
    (569, 10243)])

/-- The entry at `l = 569` passes the row test (kernel evaluation). -/
theorem rowEntry569_ok : rowTableCheck (10 ^ 8) [rowEntry569] = true := by decide +kernel

/-- Rows and edges at `l = 571`. -/
def rowEntry571 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (571,
    [
    (3, 1, 0), (5, 5711, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 5711, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 68521, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (571, 68521, 0), (68521, 1, 0)],
    [
    (571, 68521)])

/-- The entry at `l = 571` passes the row test (kernel evaluation). -/
theorem rowEntry571_ok : rowTableCheck (10 ^ 8) [rowEntry571] = true := by decide +kernel

/-- Rows and edges at `l = 577`. -/
def rowEntry577 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (577,
    [
    (3, 1, 0), (5, 2309, 0), (7, 3463, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 2309, 0), (67, 3463, 0), (71, 7996067, 0), (73, 1, 0),
    (79, 1, 0), (83, 7996067, 0), (89, 2309, 0), (97, 1, 0), (577, 2309, 0), (2309, 1, 0)],
    [
    (577, 2309)])

/-- The entry at `l = 577` passes the row test (kernel evaluation). -/
theorem rowEntry577_ok : rowTableCheck (10 ^ 8) [rowEntry577] = true := by decide +kernel

/-- Rows and edges at `l = 587`. -/
def rowEntry587 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (587,
    [
    (3, 466079, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 10567, 0), (47, 10567, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (587, 1, 0), (466079, 1, 0)],
    [
    (3, 466079)])

/-- The entry at `l = 587` passes the row test (kernel evaluation). -/
theorem rowEntry587_ok : rowTableCheck (10 ^ 8) [rowEntry587] = true := by decide +kernel

/-- Rows and edges at `l = 593`. -/
def rowEntry593 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (593,
    [
    (3, 1187, 0), (5, 1, 0), (7, 1, 0), (11, 4224533, 0), (13, 1187, 0), (17, 1, 0), (19, 1, 0),
    (23, 4224533, 0), (29, 1, 0), (31, 1, 0), (37, 1187, 0), (41, 1187, 0), (43, 4224533, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 4224533, 0), (71, 1187, 0),
    (73, 1187, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (593, 4224533, 0),
    (1187, 1, 0)],
    [
    (3, 1187)])

/-- The entry at `l = 593` passes the row test (kernel evaluation). -/
theorem rowEntry593_ok : rowTableCheck (10 ^ 8) [rowEntry593] = true := by decide +kernel

/-- Rows and edges at `l = 599`. -/
def rowEntry599 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (599,
    [
    (3, 1, 0), (5, 732027119, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 4793, 0),
    (23, 1, 0), (29, 11981, 0), (31, 1, 0), (37, 1, 0), (41, 57424933, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 292847507, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (599, 71881, 0), (71881, 1, 0)],
    [
    (599, 71881)])

/-- The entry at `l = 599` passes the row test (kernel evaluation). -/
theorem rowEntry599_ok : rowTableCheck (10 ^ 8) [rowEntry599] = true := by decide +kernel

/-- Rows and edges at `l = 601`. -/
def rowEntry601 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (601,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 7213, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 7213, 0),
    (89, 7213, 0), (97, 3607, 0), (601, 3607, 0), (3607, 1, 0)],
    [
    (601, 3607)])

/-- The entry at `l = 601` passes the row test (kernel evaluation). -/
theorem rowEntry601_ok : rowTableCheck (10 ^ 8) [rowEntry601] = true := by decide +kernel

/-- Rows and edges at `l = 607`. -/
def rowEntry607 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (607,
    [
    (3, 1, 2), (5, 20639, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 2256827, 0), (19, 3643, 0),
    (23, 1, 0), (29, 32779, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1102313, 0), (61, 3037429, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 53215691, 0), (83, 1, 0), (89, 29137, 0), (97, 50989, 0), (607, 1, 0), (3643, 1, 0),
    (20639, 1, 0), (29137, 1, 0), (32779, 3643, 0), (50989, 1, 0), (1102313, 3643, 0),
    (2256827, 1, 0), (3037429, 1, 0), (53215691, 1, 0)],
    [
    (5, 20639), (17, 2256827), (19, 3643), (29, 32779), (59, 1102313), (61, 3037429),
    (79, 53215691), (89, 29137), (97, 50989)])

/-- The entry at `l = 607` passes the row test (kernel evaluation). -/
theorem rowEntry607_ok : rowTableCheck (10 ^ 8) [rowEntry607] = true := by decide +kernel

/-- Rows and edges at `l = 613`. -/
def rowEntry613 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (613,
    [
    (3, 1, 0), (5, 1, 0), (7, 13487, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 13487, 0), (43, 13487, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (613, 36781, 0), (36781, 1, 0)],
    [
    (613, 36781)])

/-- The entry at `l = 613` passes the row test (kernel evaluation). -/
theorem rowEntry613_ok : rowTableCheck (10 ^ 8) [rowEntry613] = true := by decide +kernel

/-- Rows and edges at `l = 617`. -/
def rowEntry617 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (617,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 4937, 0), (13, 4937, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 4937, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 4937, 0), (79, 1, 0),
    (83, 4937, 0), (89, 1, 0), (97, 1, 0), (617, 4937, 0), (4937, 1, 0)],
    [
    (617, 4937)])

/-- The entry at `l = 617` passes the row test (kernel evaluation). -/
theorem rowEntry617_ok : rowTableCheck (10 ^ 8) [rowEntry617] = true := by decide +kernel

/-- Rows and edges at `l = 619`. -/
def rowEntry619 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (619,
    [
    (3, 13619, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 2477, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 13619, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 17333, 0), (73, 1, 0), (79, 1, 0),
    (83, 2477, 0), (89, 1, 0), (97, 1, 0), (619, 2477, 0), (2477, 17333, 0)],
    [
    (619, 2477)])

/-- The entry at `l = 619` passes the row test (kernel evaluation). -/
theorem rowEntry619_ok : rowTableCheck (10 ^ 8) [rowEntry619] = true := by decide +kernel

/-- Rows and edges at `l = 631`. -/
def rowEntry631 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (631,
    [
    (3, 143366987, 0), (5, 1, 0), (7, 22717, 0), (11, 6311, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 22717, 0), (37, 1, 0), (41, 1, 0), (43, 6311, 0),
    (47, 6311, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 6311, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (631, 1, 0), (6311, 1, 0)],
    [
    (3, 6311)])

/-- The entry at `l = 631` passes the row test (kernel evaluation). -/
theorem rowEntry631_ok : rowTableCheck (10 ^ 8) [rowEntry631] = true := by decide +kernel

/-- Rows and edges at `l = 641`. -/
def rowEntry641 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (641,
    [
    (3, 1283, 0), (5, 1, 0), (7, 1, 0), (11, 4935701, 0), (13, 1283, 0), (17, 1283, 0),
    (19, 1283, 0), (23, 1, 0), (29, 1283, 0), (31, 1283, 0), (37, 1283, 0), (41, 1, 0),
    (43, 3847, 0), (47, 1, 0), (53, 1283, 0), (59, 1283, 0), (61, 1, 0), (67, 73981657, 0),
    (71, 3847, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 3847, 0), (97, 1283, 0),
    (641, 1283, 0), (1283, 19231, 0)],
    [
    (3, 1283)])

/-- The entry at `l = 641` passes the row test (kernel evaluation). -/
theorem rowEntry641_ok : rowTableCheck (10 ^ 8) [rowEntry641] = true := by decide +kernel

/-- Rows and edges at `l = 643`. -/
def rowEntry643 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (643,
    [
    (3, 7717, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 81019, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 10289, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (643, 10289, 0), (7717, 81019, 0)],
    [
    (3, 7717)])

/-- The entry at `l = 643` passes the row test (kernel evaluation). -/
theorem rowEntry643_ok : rowTableCheck (10 ^ 8) [rowEntry643] = true := by decide +kernel

/-- Rows and edges at `l = 647`. -/
def rowEntry647 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (647,
    [
    (3, 9059, 0), (5, 420551, 0), (7, 1, 0), (11, 9059, 0), (13, 1, 0), (17, 1, 0),
    (19, 9059, 0), (23, 1, 0), (29, 420551, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 9059, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (647, 1, 0), (9059, 1, 0)],
    [
    (3, 9059)])

/-- The entry at `l = 647` passes the row test (kernel evaluation). -/
theorem rowEntry647_ok : rowTableCheck (10 ^ 8) [rowEntry647] = true := by decide +kernel

/-- Rows and edges at `l = 653`. -/
def rowEntry653 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (653,
    [
    (3, 1307, 0), (5, 1, 0), (7, 5122133, 0), (11, 1, 0), (13, 1, 0), (17, 1307, 0),
    (19, 27312379, 0), (23, 27312379, 0), (29, 3919, 0), (31, 1, 0), (37, 1307, 0),
    (41, 1307, 0), (43, 1, 0), (47, 1307, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0),
    (67, 27312379, 0), (71, 1, 0), (73, 1, 0), (79, 5122133, 0), (83, 5122133, 0),
    (89, 16979, 0), (97, 1, 0), (653, 5122133, 0), (1307, 16979, 0)],
    [
    (3, 1307)])

/-- The entry at `l = 653` passes the row test (kernel evaluation). -/
theorem rowEntry653_ok : rowTableCheck (10 ^ 8) [rowEntry653] = true := by decide +kernel

/-- Rows and edges at `l = 659`. -/
def rowEntry659 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (659,
    [
    (3, 1319, 0), (5, 1319, 0), (7, 6955087, 0), (11, 1319, 0), (13, 1, 0), (17, 9227, 0),
    (19, 20862623, 0), (23, 1, 0), (29, 1, 0), (31, 1319, 0), (37, 1, 0), (41, 5273, 0),
    (43, 1319, 0), (47, 9227, 0), (53, 1319, 0), (59, 1, 0), (61, 1, 0), (67, 1319, 0),
    (71, 1319, 0), (73, 1, 0), (79, 1, 0), (83, 1319, 0), (89, 1319, 0), (97, 83403041, 0),
    (659, 1, 0), (1319, 1, 0)],
    [
    (3, 1319)])

/-- The entry at `l = 659` passes the row test (kernel evaluation). -/
theorem rowEntry659_ok : rowTableCheck (10 ^ 8) [rowEntry659] = true := by decide +kernel

/-- Rows and edges at `l = 661`. -/
def rowEntry661 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (661,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 3967, 0),
    (23, 3967, 0), (29, 7933, 0), (31, 1, 0), (37, 1, 0), (41, 3967, 0), (43, 7933, 0),
    (47, 1, 0), (53, 58169, 0), (59, 1, 0), (61, 58169, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (661, 1193767, 0), (1193767, 1, 0)],
    [
    (661, 1193767)])

/-- The entry at `l = 661` passes the row test (kernel evaluation). -/
theorem rowEntry661_ok : rowTableCheck (10 ^ 8) [rowEntry661] = true := by decide +kernel

/-- Rows and edges at `l = 673`. -/
def rowEntry673 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (673,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 2693, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 2693, 0), (59, 1, 0), (61, 2693, 0), (67, 1, 0), (71, 36343, 0), (73, 2693, 0),
    (79, 1, 0), (83, 97871699, 0), (89, 1, 0), (97, 1, 0), (673, 2693, 0), (2693, 1, 0)],
    [
    (673, 2693)])

/-- The entry at `l = 673` passes the row test (kernel evaluation). -/
theorem rowEntry673_ok : rowTableCheck (10 ^ 8) [rowEntry673] = true := by decide +kernel

/-- Rows and edges at `l = 677`. -/
def rowEntry677 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (677,
    [
    (3, 33851, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 24373, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 24373, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (677, 1, 0), (33851, 1, 0)],
    [
    (3, 33851)])

/-- The entry at `l = 677` passes the row test (kernel evaluation). -/
theorem rowEntry677_ok : rowTableCheck (10 ^ 8) [rowEntry677] = true := by decide +kernel

/-- Rows and edges at `l = 683`. -/
def rowEntry683 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (683,
    [
    (3, 1367, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1367, 0),
    (23, 1367, 0), (29, 1367, 0), (31, 1367, 0), (37, 1, 0), (41, 1, 0), (43, 1367, 0),
    (47, 1, 0), (53, 1367, 0), (59, 1367, 0), (61, 1367, 0), (67, 5603333, 0), (71, 1, 0),
    (73, 1, 0), (79, 5603333, 0), (83, 1367, 0), (89, 1367, 0), (97, 1367, 0), (683, 1, 0),
    (1367, 1, 0)],
    [
    (3, 1367)])

/-- The entry at `l = 683` passes the row test (kernel evaluation). -/
theorem rowEntry683_ok : rowTableCheck (10 ^ 8) [rowEntry683] = true := by decide +kernel

/-- Rows and edges at `l = 691`. -/
def rowEntry691 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (691,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 6911, 0),
    (23, 8293, 0), (29, 8293, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 11057, 0), (67, 1, 0), (71, 1, 0), (73, 171924947, 0),
    (79, 1, 0), (83, 1, 0), (89, 11057, 0), (97, 1, 0), (691, 35933, 0), (35933, 206304961, 0)],
    [
    (691, 35933)])

/-- The entry at `l = 691` passes the row test (kernel evaluation). -/
theorem rowEntry691_ok : rowTableCheck (10 ^ 8) [rowEntry691] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable02 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry509, rowEntry521, rowEntry523, rowEntry541, rowEntry547, rowEntry557, rowEntry563,
    rowEntry569, rowEntry571, rowEntry577, rowEntry587, rowEntry593, rowEntry599, rowEntry601,
    rowEntry607, rowEntry613, rowEntry617, rowEntry619, rowEntry631, rowEntry641, rowEntry643,
    rowEntry647, rowEntry653, rowEntry659, rowEntry661, rowEntry673, rowEntry677, rowEntry683,
    rowEntry691]

/-- Every entry of `rowTable02` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable02_ok : rowTableCheck (10 ^ 8) rowTable02 = true :=
  rowTableCheck_cons_of rowEntry509_ok
    (rowTableCheck_cons_of rowEntry521_ok
    (rowTableCheck_cons_of rowEntry523_ok
    (rowTableCheck_cons_of rowEntry541_ok
    (rowTableCheck_cons_of rowEntry547_ok
    (rowTableCheck_cons_of rowEntry557_ok
    (rowTableCheck_cons_of rowEntry563_ok
    (rowTableCheck_cons_of rowEntry569_ok
    (rowTableCheck_cons_of rowEntry571_ok
    (rowTableCheck_cons_of rowEntry577_ok
    (rowTableCheck_cons_of rowEntry587_ok
    (rowTableCheck_cons_of rowEntry593_ok
    (rowTableCheck_cons_of rowEntry599_ok
    (rowTableCheck_cons_of rowEntry601_ok
    (rowTableCheck_cons_of rowEntry607_ok
    (rowTableCheck_cons_of rowEntry613_ok
    (rowTableCheck_cons_of rowEntry617_ok
    (rowTableCheck_cons_of rowEntry619_ok
    (rowTableCheck_cons_of rowEntry631_ok
    (rowTableCheck_cons_of rowEntry641_ok
    (rowTableCheck_cons_of rowEntry643_ok
    (rowTableCheck_cons_of rowEntry647_ok
    (rowTableCheck_cons_of rowEntry653_ok
    (rowTableCheck_cons_of rowEntry659_ok
    (rowTableCheck_cons_of rowEntry661_ok
    (rowTableCheck_cons_of rowEntry673_ok
    (rowTableCheck_cons_of rowEntry677_ok
    (rowTableCheck_cons_of rowEntry683_ok
    (rowTableCheck_cons_of rowEntry691_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))))

end OddPerfect.SixData
