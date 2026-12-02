import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 3947 to 4159 (26 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 3947`. -/
def rowEntry3947 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3947,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (3947, 4483793, 0), (4483793, 1, 0)],
    [
    (3947, 4483793)])

/-- The entry at `l = 3947` passes the row test (kernel evaluation). -/
theorem rowEntry3947_ok : rowTableCheck (2 ^ 50) [rowEntry3947] = true := by decide +kernel

/-- Rows and edges at `l = 3967`. -/
def rowEntry3967 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3967,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 39671, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 39671, 0), (79, 1, 0),
    (83, 39671, 0), (89, 1, 0), (97, 1, 0), (3967, 1967633, 0), (1967633, 1, 0)],
    [
    (3967, 1967633)])

/-- The entry at `l = 3967` passes the row test (kernel evaluation). -/
theorem rowEntry3967_ok : rowTableCheck (2 ^ 50) [rowEntry3967] = true := by decide +kernel

/-- Rows and edges at `l = 3989`. -/
def rowEntry3989 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3989,
    [
    (3, 47869, 0), (5, 47869, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 47869, 0), (47, 1, 0),
    (53, 47869, 0), (59, 1, 0), (61, 47869, 0), (67, 1, 0), (71, 1, 0), (73, 47869, 0),
    (79, 1, 0), (83, 47869, 0), (89, 1, 0), (97, 47869, 0), (3989, 1, 0), (47869, 1, 0)],
    [
    (3, 47869)])

/-- The entry at `l = 3989` passes the row test (kernel evaluation). -/
theorem rowEntry3989_ok : rowTableCheck (2 ^ 50) [rowEntry3989] = true := by decide +kernel

/-- Rows and edges at `l = 4001`. -/
def rowEntry4001 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4001,
    [
    (3, 1, 0), (5, 1, 0), (7, 5763032399, 0), (11, 1, 0), (13, 144037, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 32009, 0), (31, 24007, 0), (37, 1, 0), (41, 1, 0),
    (43, 168043, 0), (47, 1, 0), (53, 1, 0), (59, 128033, 0), (61, 5378888387, 0), (67, 1, 0),
    (71, 18441489221, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 72019, 0),
    (97, 61491342281323, 0), (4001, 110683801354331, 0), (24007, 32009, 0)],
    [
    (4001, 24007)])

/-- The entry at `l = 4001` passes the row test (kernel evaluation). -/
theorem rowEntry4001_ok : rowTableCheck (2 ^ 50) [rowEntry4001] = true := by decide +kernel

/-- Rows and edges at `l = 4003`. -/
def rowEntry4003 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4003,
    [
    (3, 384289, 0), (5, 24019, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 24019, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 24019, 0), (79, 1, 0),
    (83, 1, 0), (89, 24019, 0), (97, 1, 0), (4003, 1, 0), (384289, 1, 0)],
    [
    (3, 384289)])

/-- The entry at `l = 4003` passes the row test (kernel evaluation). -/
theorem rowEntry4003_ok : rowTableCheck (2 ^ 50) [rowEntry4003] = true := by decide +kernel

/-- Rows and edges at `l = 4007`. -/
def rowEntry4007 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4007,
    [
    (3, 26398117, 0), (5, 1, 0), (7, 1, 0), (11, 56099, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 32057, 0), (29, 1, 0), (31, 1, 0), (37, 272477, 0), (41, 1, 0), (43, 1, 0),
    (47, 24043, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 272477, 0), (71, 32057, 0),
    (73, 5844562117, 0), (79, 2504871869, 0), (83, 104183, 0), (89, 1, 0), (97, 32057, 0),
    (4007, 1, 0), (26398117, 1, 0)],
    [
    (3, 26398117)])

/-- The entry at `l = 4007` passes the row test (kernel evaluation). -/
theorem rowEntry4007_ok : rowTableCheck (2 ^ 50) [rowEntry4007] = true := by decide +kernel

/-- Rows and edges at `l = 4013`. -/
def rowEntry4013 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4013,
    [
    (3, 48157, 0), (5, 1, 0), (7, 224729, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 48157, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 224729, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 48157, 0), (73, 48157, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4013, 10822274453, 0), (48157, 1, 0)],
    [
    (3, 48157)])

/-- The entry at `l = 4013` passes the row test (kernel evaluation). -/
theorem rowEntry4013_ok : rowTableCheck (2 ^ 50) [rowEntry4013] = true := by decide +kernel

/-- Rows and edges at `l = 4019`. -/
def rowEntry4019 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4019,
    [
    (3, 8039, 0), (5, 8039, 0), (7, 775417823, 0), (11, 1, 0), (13, 1, 0), (17, 8039, 0),
    (19, 8039, 0), (23, 1, 0), (29, 8039, 0), (31, 1, 0), (37, 8039, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 8039, 0), (59, 96457, 0), (61, 8039, 0), (67, 8039, 0), (71, 1, 0),
    (73, 8039, 0), (79, 8039, 0), (83, 775417823, 0), (89, 1, 0), (97, 8039, 0), (4019, 1, 0),
    (8039, 1, 0)],
    [
    (3, 8039)])

/-- The entry at `l = 4019` passes the row test (kernel evaluation). -/
theorem rowEntry4019_ok : rowTableCheck (2 ^ 50) [rowEntry4019] = true := by decide +kernel

/-- Rows and edges at `l = 4021`. -/
def rowEntry4021 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4021,
    [
    (3, 1, 2), (5, 72379, 0), (7, 1, 0), (11, 72379, 0), (13, 44793941, 0), (17, 1, 0),
    (19, 72379, 0), (23, 72379, 0), (29, 1, 0), (31, 3731489, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4021, 1, 0), (72379, 1, 0),
    (3731489, 1, 0), (44793941, 1, 0)],
    [
    (5, 72379), (11, 72379), (13, 44793941), (19, 72379), (23, 72379), (31, 3731489)])

/-- The entry at `l = 4021` passes the row test (kernel evaluation). -/
theorem rowEntry4021_ok : rowTableCheck (2 ^ 50) [rowEntry4021] = true := by decide +kernel

/-- Rows and edges at `l = 4027`. -/
def rowEntry4027 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4027,
    [
    (3, 1, 2), (5, 765131, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 3809543, 0), (29, 1, 0), (31, 4929049, 0), (37, 1, 0), (41, 1, 0), (43, 112757, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 982589, 0), (67, 1, 0), (71, 354377, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1159777, 0), (97, 185243, 0), (4027, 1, 0), (112757, 1, 0),
    (185243, 1, 0), (354377, 1, 0), (765131, 1, 0), (982589, 1, 0), (1159777, 1, 0),
    (3809543, 1, 0), (4929049, 1, 0)],
    [
    (5, 765131), (23, 3809543), (31, 4929049), (43, 112757), (61, 982589), (71, 354377),
    (89, 1159777), (97, 185243)])

/-- The entry at `l = 4027` passes the row test (kernel evaluation). -/
theorem rowEntry4027_ok : rowTableCheck (2 ^ 50) [rowEntry4027] = true := by decide +kernel

/-- Rows and edges at `l = 4049`. -/
def rowEntry4049 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4049,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 56687, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 56687, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 340117, 0), (4049, 29225683, 0), (29225683, 340117, 0)],
    [
    (4049, 29225683)])

/-- The entry at `l = 4049` passes the row test (kernel evaluation). -/
theorem rowEntry4049_ok : rowTableCheck (2 ^ 50) [rowEntry4049] = true := by decide +kernel

/-- Rows and edges at `l = 4051`. -/
def rowEntry4051 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4051,
    [
    (3, 1, 2), (5, 1, 2), (7, 5776685491, 0), (11, 1, 0), (13, 1, 0), (17, 121531, 0),
    (19, 1, 0), (23, 10831207313, 0), (29, 89123, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 64817, 0), (47, 15239863, 0), (53, 656263, 0), (59, 332183, 0), (61, 1, 0), (67, 1, 0),
    (71, 1, 0), (73, 1, 0), (79, 4901711, 0), (83, 575243, 0), (89, 1, 0), (97, 29556097, 0),
    (4051, 1, 0), (64817, 1, 0), (89123, 1, 0), (121531, 64817, 0), (332183, 1, 0),
    (575243, 1, 0), (656263, 1, 0), (4901711, 1, 0), (15239863, 1, 0), (29556097, 1, 0)],
    [
    (7, 64817), (17, 121531), (23, 89123), (29, 89123), (43, 64817), (47, 15239863),
    (53, 656263), (59, 332183), (79, 4901711), (83, 575243), (97, 29556097)])

/-- The entry at `l = 4051` passes the row test (kernel evaluation). -/
theorem rowEntry4051_ok : rowTableCheck (2 ^ 50) [rowEntry4051] = true := by decide +kernel

/-- Rows and edges at `l = 4057`. -/
def rowEntry4057 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4057,
    [
    (3, 97369, 0), (5, 16229, 0), (7, 1, 0), (11, 16229, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 4203053, 0), (31, 1, 0), (37, 4203053, 0), (41, 1, 0), (43, 97369, 0),
    (47, 16229, 0), (53, 16229, 0), (59, 16229, 0), (61, 16229, 0), (67, 16229, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 16229, 0), (89, 1, 0), (97, 1, 0), (4057, 16229, 0),
    (16229, 1, 0)],
    [
    (4057, 16229)])

/-- The entry at `l = 4057` passes the row test (kernel evaluation). -/
theorem rowEntry4057_ok : rowTableCheck (2 ^ 50) [rowEntry4057] = true := by decide +kernel

/-- Rows and edges at `l = 4073`. -/
def rowEntry4073 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4073,
    [
    (3, 8147, 0), (5, 1, 0), (7, 8147, 0), (11, 199104533, 0), (13, 8147, 0), (17, 8147, 0),
    (19, 1791875621, 0), (23, 8147, 0), (29, 1, 0), (31, 2588065661, 0), (37, 8147, 0),
    (41, 1, 0), (43, 8147, 0), (47, 24439, 0), (53, 8147, 0), (59, 5375186977, 0), (61, 8147, 0),
    (67, 1, 0), (71, 8147, 0), (73, 1, 0), (79, 24439, 0), (83, 8147, 0), (89, 24439, 0),
    (97, 8147, 0), (4073, 862759153, 0), (8147, 1, 0)],
    [
    (3, 8147)])

/-- The entry at `l = 4073` passes the row test (kernel evaluation). -/
theorem rowEntry4073_ok : rowTableCheck (2 ^ 50) [rowEntry4073] = true := by decide +kernel

/-- Rows and edges at `l = 4079`. -/
def rowEntry4079 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4079,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 0), (11, 155003, 0), (13, 465007, 0), (17, 734221, 0),
    (19, 57107, 0), (23, 1, 0), (29, 1, 0), (31, 155003, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 277373, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 3426361, 0), (89, 1, 0), (97, 1647917, 0), (4079, 1, 0), (57107, 1, 0),
    (155003, 1, 0), (277373, 1, 0), (465007, 1, 0), (734221, 1, 0), (1647917, 57107, 0),
    (3426361, 1, 0)],
    [
    (11, 155003), (13, 465007), (17, 734221), (19, 57107), (31, 155003), (67, 277373),
    (83, 3426361), (97, 1647917)])

/-- The entry at `l = 4079` passes the row test (kernel evaluation). -/
theorem rowEntry4079_ok : rowTableCheck (2 ^ 50) [rowEntry4079] = true := by decide +kernel

/-- Rows and edges at `l = 4091`. -/
def rowEntry4091 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4091,
    [
    (3, 940931, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 24547, 0), (17, 106367, 0),
    (19, 1, 0), (23, 106367, 0), (29, 490921, 0), (31, 24547, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 3755539, 0), (67, 1, 0),
    (71, 490921, 0), (73, 3755539, 0), (79, 1, 0), (83, 1, 0), (89, 24547, 0), (97, 24547, 0),
    (4091, 1, 0), (940931, 1, 0)],
    [
    (3, 940931)])

/-- The entry at `l = 4091` passes the row test (kernel evaluation). -/
theorem rowEntry4091_ok : rowTableCheck (2 ^ 50) [rowEntry4091] = true := by decide +kernel

/-- Rows and edges at `l = 4093`. -/
def rowEntry4093 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4093,
    [
    (3, 49117, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 4837927, 0), (19, 1, 0),
    (23, 10453914929, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 49117, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 49117, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4093, 4837927, 0), (49117, 212837, 0)],
    [
    (3, 49117)])

/-- The entry at `l = 4093` passes the row test (kernel evaluation). -/
theorem rowEntry4093_ok : rowTableCheck (2 ^ 50) [rowEntry4093] = true := by decide +kernel

/-- Rows and edges at `l = 4099`. -/
def rowEntry4099 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4099,
    [
    (3, 98377, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 98377, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 98377, 0), (47, 1, 0),
    (53, 98377, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4099, 1, 0), (98377, 1, 0)],
    [
    (3, 98377)])

/-- The entry at `l = 4099` passes the row test (kernel evaluation). -/
theorem rowEntry4099_ok : rowTableCheck (2 ^ 50) [rowEntry4099] = true := by decide +kernel

/-- Rows and edges at `l = 4111`. -/
def rowEntry4111 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4111,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 65777, 0), (19, 49333, 0),
    (23, 1, 0), (29, 49333, 0), (31, 1, 0), (37, 1, 0), (41, 49333, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 49333, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4111, 65777, 0), (65777, 1, 0)],
    [
    (4111, 65777)])

/-- The entry at `l = 4111` passes the row test (kernel evaluation). -/
theorem rowEntry4111_ok : rowTableCheck (2 ^ 50) [rowEntry4111] = true := by decide +kernel

/-- Rows and edges at `l = 4127`. -/
def rowEntry4127 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4127,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 24763, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1839568981, 0), (29, 1, 0), (31, 1, 0), (37, 24763, 0), (41, 767623, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 24763, 0), (67, 10556867, 0), (71, 24763, 0),
    (73, 24763, 0), (79, 1, 0), (83, 2434931, 0), (89, 198097, 0), (97, 1, 0), (4127, 1, 0),
    (24763, 1, 0), (198097, 24763, 0), (767623, 74287, 0), (2434931, 1, 0), (10556867, 1, 0)],
    [
    (11, 24763), (23, 24763), (37, 24763), (41, 767623), (61, 24763), (67, 10556867),
    (71, 24763), (73, 24763), (83, 2434931), (89, 198097)])

/-- The entry at `l = 4127` passes the row test (kernel evaluation). -/
theorem rowEntry4127_ok : rowTableCheck (2 ^ 50) [rowEntry4127] = true := by decide +kernel

/-- Rows and edges at `l = 4129`. -/
def rowEntry4129 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4129,
    [
    (3, 1, 0), (5, 1, 0), (7, 115613, 0), (11, 5728508537, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 3682630327, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 115613, 0), (89, 74323, 0), (97, 1, 0), (4129, 74323, 0), (74323, 1, 0)],
    [
    (4129, 74323)])

/-- The entry at `l = 4129` passes the row test (kernel evaluation). -/
theorem rowEntry4129_ok : rowTableCheck (2 ^ 50) [rowEntry4129] = true := by decide +kernel

/-- Rows and edges at `l = 4133`. -/
def rowEntry4133 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4133,
    [
    (3, 41313469, 0), (5, 520759, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
    (19, 49597, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 520759, 0), (43, 1, 0),
    (47, 1, 0), (53, 49597, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 49597, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4133, 1, 0), (41313469, 1, 0)],
    [
    (3, 41313469)])

/-- The entry at `l = 4133` passes the row test (kernel evaluation). -/
theorem rowEntry4133_ok : rowTableCheck (2 ^ 50) [rowEntry4133] = true := by decide +kernel

/-- Rows and edges at `l = 4139`. -/
def rowEntry4139 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4139,
    [
    (3, 1, 2), (5, 124171, 0), (7, 1, 2), (11, 57947, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 33113, 0), (29, 57947, 0), (31, 8634409291, 0), (37, 1, 0), (41, 49669, 0),
    (43, 173839, 0), (47, 1, 0), (53, 223507, 0), (59, 1, 0), (61, 1945331, 0),
    (67, 10278999551, 0), (71, 1, 0), (73, 554627, 0), (79, 14834177, 0), (83, 1, 0),
    (89, 819523, 0), (97, 927137, 0), (4139, 1, 0), (33113, 1, 0), (49669, 1, 0), (57947, 1, 0),
    (82781, 57947, 0), (124171, 1, 0), (173839, 57947, 0), (223507, 5756330807, 0),
    (554627, 1, 0), (819523, 57947, 0), (927137, 1, 0), (1945331, 1, 0), (14834177, 1, 0)],
    [
    (5, 124171), (11, 57947), (23, 33113), (29, 57947), (31, 49669), (41, 49669), (43, 173839),
    (53, 223507), (61, 1945331), (67, 82781), (73, 554627), (79, 14834177), (89, 819523),
    (97, 927137)])

/-- The entry at `l = 4139` passes the row test (kernel evaluation). -/
theorem rowEntry4139_ok : rowTableCheck (2 ^ 50) [rowEntry4139] = true := by decide +kernel

/-- Rows and edges at `l = 4153`. -/
def rowEntry4153 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4153,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 91367, 0), (19, 66449, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 66449, 0), (41, 24919, 0), (43, 1, 0),
    (47, 333221528327, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 3044655101731891, 0), (83, 66449, 0), (89, 24919, 0), (97, 249181, 0),
    (4153, 1655842631, 0), (24919, 1, 0)],
    [
    (4153, 24919)])

/-- The entry at `l = 4153` passes the row test (kernel evaluation). -/
theorem rowEntry4153_ok : rowTableCheck (2 ^ 50) [rowEntry4153] = true := by decide +kernel

/-- Rows and edges at `l = 4157`. -/
def rowEntry4157 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4157,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (4157, 856343, 0), (856343, 1, 0)],
    [
    (4157, 856343)])

/-- The entry at `l = 4157` passes the row test (kernel evaluation). -/
theorem rowEntry4157_ok : rowTableCheck (2 ^ 50) [rowEntry4157] = true := by decide +kernel

/-- Rows and edges at `l = 4159`. -/
def rowEntry4159 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4159,
    [
    (3, 449173, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 449173, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4159, 1, 0), (449173, 1, 0)],
    [
    (3, 449173)])

/-- The entry at `l = 4159` passes the row test (kernel evaluation). -/
theorem rowEntry4159_ok : rowTableCheck (2 ^ 50) [rowEntry4159] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable18 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry3947, rowEntry3967, rowEntry3989, rowEntry4001, rowEntry4003, rowEntry4007,
    rowEntry4013, rowEntry4019, rowEntry4021, rowEntry4027, rowEntry4049, rowEntry4051,
    rowEntry4057, rowEntry4073, rowEntry4079, rowEntry4091, rowEntry4093, rowEntry4099,
    rowEntry4111, rowEntry4127, rowEntry4129, rowEntry4133, rowEntry4139, rowEntry4153,
    rowEntry4157, rowEntry4159]

/-- Every entry of `rowTable18` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable18_ok : rowTableCheck (2 ^ 50) rowTable18 = true :=
  rowTableCheck_cons_of rowEntry3947_ok
    (rowTableCheck_cons_of rowEntry3967_ok
    (rowTableCheck_cons_of rowEntry3989_ok
    (rowTableCheck_cons_of rowEntry4001_ok
    (rowTableCheck_cons_of rowEntry4003_ok
    (rowTableCheck_cons_of rowEntry4007_ok
    (rowTableCheck_cons_of rowEntry4013_ok
    (rowTableCheck_cons_of rowEntry4019_ok
    (rowTableCheck_cons_of rowEntry4021_ok
    (rowTableCheck_cons_of rowEntry4027_ok
    (rowTableCheck_cons_of rowEntry4049_ok
    (rowTableCheck_cons_of rowEntry4051_ok
    (rowTableCheck_cons_of rowEntry4057_ok
    (rowTableCheck_cons_of rowEntry4073_ok
    (rowTableCheck_cons_of rowEntry4079_ok
    (rowTableCheck_cons_of rowEntry4091_ok
    (rowTableCheck_cons_of rowEntry4093_ok
    (rowTableCheck_cons_of rowEntry4099_ok
    (rowTableCheck_cons_of rowEntry4111_ok
    (rowTableCheck_cons_of rowEntry4127_ok
    (rowTableCheck_cons_of rowEntry4129_ok
    (rowTableCheck_cons_of rowEntry4133_ok
    (rowTableCheck_cons_of rowEntry4139_ok
    (rowTableCheck_cons_of rowEntry4153_ok
    (rowTableCheck_cons_of rowEntry4157_ok
    (rowTableCheck_cons_of rowEntry4159_ok
    (rowTableCheck_nil _))))))))))))))))))))))))))

end OddPerfect.SixData
