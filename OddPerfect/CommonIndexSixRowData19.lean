import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 4177 to 4409 (27 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 4177`. -/
def rowEntry4177 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4177,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 350869, 0), (17, 41771, 0), (19, 1, 0),
    (23, 1, 0), (29, 142019, 0), (31, 1, 0), (37, 1, 0), (41, 41771, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 41771, 0), (61, 1, 0), (67, 142019, 0), (71, 1, 0), (73, 1, 0),
    (79, 150373, 0), (83, 142019, 0), (89, 1, 0), (97, 1, 0), (4177, 14656148999, 0),
    (41771, 150373, 0)],
    [
    (4177, 41771)])

/-- The entry at `l = 4177` passes the row test (kernel evaluation). -/
theorem rowEntry4177_ok : rowTableCheck (2 ^ 50) [rowEntry4177] = true := by decide +kernel

/-- Rows and edges at `l = 4201`. -/
def rowEntry4201 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4201,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 75619, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 67217, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 218453, 0), (59, 1, 0), (61, 1, 0), (67, 67217, 0), (71, 1, 0), (73, 5082882323, 0),
    (79, 218453, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4201, 2344159, 0), (2344159, 1, 0)],
    [
    (4201, 2344159)])

/-- The entry at `l = 4201` passes the row test (kernel evaluation). -/
theorem rowEntry4201_ok : rowTableCheck (2 ^ 50) [rowEntry4201] = true := by decide +kernel

/-- Rows and edges at `l = 4211`. -/
def rowEntry4211 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4211,
    [
    (3, 8423, 0), (5, 1, 0), (7, 1, 0), (11, 8423, 0), (13, 8423, 0), (17, 8423, 0), (19, 1, 0),
    (23, 8423, 0), (29, 8423, 0), (31, 8423, 0), (37, 1, 0), (41, 8423, 0), (43, 1, 0),
    (47, 8423, 0), (53, 709393483, 0), (59, 1, 0), (61, 8423, 0), (67, 8423, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 8423, 0), (97, 8423, 0), (4211, 84221, 0),
    (8423, 1, 0)],
    [
    (3, 8423)])

/-- The entry at `l = 4211` passes the row test (kernel evaluation). -/
theorem rowEntry4211_ok : rowTableCheck (2 ^ 50) [rowEntry4211] = true := by decide +kernel

/-- Rows and edges at `l = 4217`. -/
def rowEntry4217 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4217,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 101209, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 25303, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 25303, 0), (89, 101209, 0), (97, 1, 0), (4217, 25303, 0), (25303, 1, 0)],
    [
    (4217, 25303)])

/-- The entry at `l = 4217` passes the row test (kernel evaluation). -/
theorem rowEntry4217_ok : rowTableCheck (2 ^ 50) [rowEntry4217] = true := by decide +kernel

/-- Rows and edges at `l = 4219`. -/
def rowEntry4219 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4219,
    [
    (3, 1, 2), (5, 58011251, 0), (7, 1, 2), (11, 1, 0), (13, 5611271, 0), (17, 219389, 0),
    (19, 1, 0), (23, 3257069, 0), (29, 2252947, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 4219001, 0), (47, 810049, 0), (53, 1, 0), (59, 168761, 0), (61, 1, 0), (67, 1, 0),
    (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 244703, 0), (89, 1, 0), (97, 1, 0), (4219, 1, 0),
    (168761, 1, 0), (219389, 1, 0), (244703, 1, 0), (810049, 1, 0), (2252947, 1, 0),
    (3257069, 1, 0), (4219001, 1, 0), (5611271, 1, 0), (58011251, 1, 0)],
    [
    (5, 58011251), (13, 5611271), (17, 219389), (23, 3257069), (29, 2252947), (43, 4219001),
    (47, 810049), (59, 168761), (83, 244703)])

/-- The entry at `l = 4219` passes the row test (kernel evaluation). -/
theorem rowEntry4219_ok : rowTableCheck (2 ^ 50) [rowEntry4219] = true := by decide +kernel

/-- Rows and edges at `l = 4229`. -/
def rowEntry4229 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4229,
    [
    (3, 59207, 0), (5, 1, 0), (7, 76123, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 76123, 0), (61, 1, 0), (67, 76123, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4229, 59207, 0), (59207, 1, 0)],
    [
    (3, 59207)])

/-- The entry at `l = 4229` passes the row test (kernel evaluation). -/
theorem rowEntry4229_ok : rowTableCheck (2 ^ 50) [rowEntry4229] = true := by decide +kernel

/-- Rows and edges at `l = 4231`. -/
def rowEntry4231 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4231,
    [
    (3, 50773, 0), (5, 1, 0), (7, 1, 0), (11, 76159, 0), (13, 1, 0), (17, 76159, 0), (19, 1, 0),
    (23, 1, 0), (29, 50773, 0), (31, 1, 0), (37, 50773, 0), (41, 1, 0), (43, 1, 0),
    (47, 76159, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 76159, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4231, 50773, 0), (50773, 1, 0)],
    [
    (3, 50773)])

/-- The entry at `l = 4231` passes the row test (kernel evaluation). -/
theorem rowEntry4231_ok : rowTableCheck (2 ^ 50) [rowEntry4231] = true := by decide +kernel

/-- Rows and edges at `l = 4241`. -/
def rowEntry4241 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4241,
    [
    (3, 1, 2), (5, 203569, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 619187, 0),
    (23, 1, 0), (29, 1, 0), (31, 2493709, 0), (37, 8091829, 0), (41, 288389, 0), (43, 1, 0),
    (47, 25447, 0), (53, 6692299, 0), (59, 5097683, 0), (61, 1, 0), (67, 14676981377, 0),
    (71, 559813, 0), (73, 1, 0), (79, 161159, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0),
    (4241, 1, 0), (25447, 1, 0), (50893, 720971, 0), (161159, 25447, 0), (203569, 720971, 0),
    (288389, 150475918178848867519, 0), (559813, 1, 0), (619187, 25447, 0), (2493709, 1, 0),
    (5097683, 25447, 0), (6692299, 1, 0), (8091829, 1, 0)],
    [
    (5, 203569), (19, 619187), (31, 2493709), (37, 8091829), (41, 288389), (47, 25447),
    (53, 6692299), (59, 5097683), (67, 50893), (71, 559813), (79, 161159)])

/-- The entry at `l = 4241` passes the row test (kernel evaluation). -/
theorem rowEntry4241_ok : rowTableCheck (2 ^ 50) [rowEntry4241] = true := by decide +kernel

/-- Rows and edges at `l = 4243`. -/
def rowEntry4243 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4243,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 0), (11, 1468079, 0), (13, 1595369, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 271553, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 13000553, 0), (73, 1, 0),
    (79, 101833, 0), (83, 1, 0), (89, 97342907, 0), (97, 1, 0), (4243, 1, 0), (101833, 1, 0),
    (271553, 1, 0), (1468079, 1, 0), (1595369, 1, 0), (13000553, 101833, 0), (97342907, 1, 0)],
    [
    (11, 1468079), (13, 1595369), (47, 271553), (71, 13000553), (79, 101833), (89, 97342907)])

/-- The entry at `l = 4243` passes the row test (kernel evaluation). -/
theorem rowEntry4243_ok : rowTableCheck (2 ^ 50) [rowEntry4243] = true := by decide +kernel

/-- Rows and edges at `l = 4253`. -/
def rowEntry4253 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4253,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 212651, 0),
    (89, 1, 0), (97, 1, 0), (4253, 280699, 0), (280699, 212651, 0)],
    [
    (4253, 280699)])

/-- The entry at `l = 4253` passes the row test (kernel evaluation). -/
theorem rowEntry4253_ok : rowTableCheck (2 ^ 50) [rowEntry4253] = true := by decide +kernel

/-- Rows and edges at `l = 4259`. -/
def rowEntry4259 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4259,
    [
    (3, 51109, 0), (5, 1, 0), (7, 51109, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4259, 51109, 0), (51109, 1, 0)],
    [
    (3, 51109)])

/-- The entry at `l = 4259` passes the row test (kernel evaluation). -/
theorem rowEntry4259_ok : rowTableCheck (2 ^ 50) [rowEntry4259] = true := by decide +kernel

/-- Rows and edges at `l = 4261`. -/
def rowEntry4261 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4261,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 42611, 0), (13, 1, 0), (17, 1, 0), (19, 42611, 0),
    (23, 51133, 0), (29, 51133, 0), (31, 42611, 0), (37, 1, 0), (41, 349403, 0), (43, 51133, 0),
    (47, 1, 0), (53, 1, 0), (59, 42611, 0), (61, 349403, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 42611, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4261, 42611, 0), (42611, 1, 0)],
    [
    (4261, 42611)])

/-- The entry at `l = 4261` passes the row test (kernel evaluation). -/
theorem rowEntry4261_ok : rowTableCheck (2 ^ 50) [rowEntry4261] = true := by decide +kernel

/-- Rows and edges at `l = 4271`. -/
def rowEntry4271 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4271,
    [
    (3, 3575749537, 0), (5, 1, 0), (7, 8543, 0), (11, 8543, 0), (13, 1, 0), (17, 8543, 0),
    (19, 8543, 0), (23, 8543, 0), (29, 333139, 0), (31, 1, 0), (37, 8543, 0), (41, 1, 0),
    (43, 8543, 0), (47, 1, 0), (53, 8543, 0), (59, 8543, 0), (61, 8543, 0), (67, 8543, 0),
    (71, 3575749537, 0), (73, 8543, 0), (79, 333139, 0), (83, 418559, 0), (89, 8543, 0),
    (97, 1, 0), (4271, 1, 0), (8543, 1, 0)],
    [
    (3, 8543)])

/-- The entry at `l = 4271` passes the row test (kernel evaluation). -/
theorem rowEntry4271_ok : rowTableCheck (2 ^ 50) [rowEntry4271] = true := by decide +kernel

/-- Rows and edges at `l = 4273`. -/
def rowEntry4273 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4273,
    [
    (3, 1, 0), (5, 25639, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 17093, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 25639, 0), (59, 25639, 0), (61, 17093, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 25639, 0), (83, 17093, 0), (89, 17093, 0), (97, 1, 0), (4273, 17093, 0), (17093, 1, 0)],
    [
    (4273, 17093)])

/-- The entry at `l = 4273` passes the row test (kernel evaluation). -/
theorem rowEntry4273_ok : rowTableCheck (2 ^ 50) [rowEntry4273] = true := by decide +kernel

/-- Rows and edges at `l = 4283`. -/
def rowEntry4283 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4283,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 102793, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1284901, 0), (97, 1, 0), (4283, 110065904561, 0), (85661, 102793, 0)],
    [
    (4283, 85661)])

/-- The entry at `l = 4283` passes the row test (kernel evaluation). -/
theorem rowEntry4283_ok : rowTableCheck (2 ^ 50) [rowEntry4283] = true := by decide +kernel

/-- Rows and edges at `l = 4289`. -/
def rowEntry4289 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4289,
    [
    (3, 9212773, 0), (5, 85781, 0), (7, 1, 0), (11, 34313, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 85781, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 260483699753, 0), (53, 1, 0), (59, 3036613, 0), (61, 1, 0), (67, 1, 0), (71, 34313, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4289, 1, 0), (9212773, 1, 0)],
    [
    (3, 9212773)])

/-- The entry at `l = 4289` passes the row test (kernel evaluation). -/
theorem rowEntry4289_ok : rowTableCheck (2 ^ 50) [rowEntry4289] = true := by decide +kernel

/-- Rows and edges at `l = 4297`. -/
def rowEntry4297 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4297,
    [
    (3, 1, 0), (5, 2954462509, 0), (7, 17189, 0), (11, 1, 0), (13, 17189, 0), (17, 17189, 0),
    (19, 1, 0), (23, 2954462509, 0), (29, 1, 0), (31, 1, 0), (37, 17189, 0), (41, 17189, 0),
    (43, 1, 0), (47, 17189, 0), (53, 17189, 0), (59, 1, 0), (61, 17189, 0), (67, 1, 0),
    (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4297, 17189, 0),
    (17189, 1, 0)],
    [
    (4297, 17189)])

/-- The entry at `l = 4297` passes the row test (kernel evaluation). -/
theorem rowEntry4297_ok : rowTableCheck (2 ^ 50) [rowEntry4297] = true := by decide +kernel

/-- Rows and edges at `l = 4327`. -/
def rowEntry4327 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4327,
    [
    (3, 43271, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 43271, 0),
    (23, 1, 0), (29, 1, 0), (31, 43271, 0), (37, 1, 0), (41, 43271, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 2995781143, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 69233, 0), (89, 1, 0), (97, 1, 0), (4327, 1, 0), (43271, 1, 0)],
    [
    (3, 43271)])

/-- The entry at `l = 4327` passes the row test (kernel evaluation). -/
theorem rowEntry4327_ok : rowTableCheck (2 ^ 50) [rowEntry4327] = true := by decide +kernel

/-- Rows and edges at `l = 4337`. -/
def rowEntry4337 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4337,
    [
    (3, 104089, 0), (5, 104089, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 60719, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 60719, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 60719, 0), (97, 1, 0), (4337, 1, 0), (104089, 1, 0)],
    [
    (3, 104089)])

/-- The entry at `l = 4337` passes the row test (kernel evaluation). -/
theorem rowEntry4337_ok : rowTableCheck (2 ^ 50) [rowEntry4337] = true := by decide +kernel

/-- Rows and edges at `l = 4339`. -/
def rowEntry4339 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4339,
    [
    (3, 68825219, 0), (5, 1, 0), (7, 43391, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 2259325979, 0), (37, 2259325979, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 52069, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 52069, 0), (89, 52069, 0), (97, 43391, 0), (4339, 1, 0), (68825219, 1, 0)],
    [
    (3, 68825219)])

/-- The entry at `l = 4339` passes the row test (kernel evaluation). -/
theorem rowEntry4339_ok : rowTableCheck (2 ^ 50) [rowEntry4339] = true := by decide +kernel

/-- Rows and edges at `l = 4349`. -/
def rowEntry4349 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4349,
    [
    (3, 453992111, 0), (5, 8699, 0), (7, 8699, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 8699, 0), (29, 8699, 0), (31, 1, 0), (37, 8699, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 8699, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 8699, 0),
    (79, 1, 0), (83, 8699, 0), (89, 60887, 0), (97, 453992111, 0), (4349, 27642217662457, 0),
    (8699, 1, 0)],
    [
    (3, 8699)])

/-- The entry at `l = 4349` passes the row test (kernel evaluation). -/
theorem rowEntry4349_ok : rowTableCheck (2 ^ 50) [rowEntry4349] = true := by decide +kernel

/-- Rows and edges at `l = 4357`. -/
def rowEntry4357 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4357,
    [
    (3, 1, 0), (5, 1, 0), (7, 78427, 0), (11, 1, 0), (13, 174281, 0), (17, 1, 0),
    (19, 383417, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 174281, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 78427, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 78427, 0), (83, 1, 0), (89, 383417, 0), (97, 1, 0), (4357, 697121, 0), (697121, 1, 0)],
    [
    (4357, 697121)])

/-- The entry at `l = 4357` passes the row test (kernel evaluation). -/
theorem rowEntry4357_ok : rowTableCheck (2 ^ 50) [rowEntry4357] = true := by decide +kernel

/-- Rows and edges at `l = 4363`. -/
def rowEntry4363 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4363,
    [
    (3, 1, 0), (5, 69809, 0), (7, 1, 0), (11, 1, 0), (13, 69809, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 69809, 0), (37, 95987, 0), (41, 1, 0), (43, 1, 0),
    (47, 69809, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 95987, 0),
    (73, 95987, 0), (79, 1, 0), (83, 95987, 0), (89, 1, 0), (97, 1, 0), (4363, 69809, 0),
    (69809, 1, 0)],
    [
    (4363, 69809)])

/-- The entry at `l = 4363` passes the row test (kernel evaluation). -/
theorem rowEntry4363_ok : rowTableCheck (2 ^ 50) [rowEntry4363] = true := by decide +kernel

/-- Rows and edges at `l = 4373`. -/
def rowEntry4373 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4373,
    [
    (3, 918023891, 0), (5, 1, 0), (7, 1, 0), (11, 8747, 0), (13, 1, 0), (17, 8747, 0),
    (19, 1, 0), (23, 918023891, 0), (29, 1, 0), (31, 104953, 0), (37, 1, 0), (41, 1, 0),
    (43, 8747, 0), (47, 8747, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 8747, 0),
    (73, 1, 0), (79, 8747, 0), (83, 8747, 0), (89, 8747, 0), (97, 1, 0), (4373, 8747, 0),
    (8747, 1, 0)],
    [
    (3, 8747)])

/-- The entry at `l = 4373` passes the row test (kernel evaluation). -/
theorem rowEntry4373_ok : rowTableCheck (2 ^ 50) [rowEntry4373] = true := by decide +kernel

/-- Rows and edges at `l = 4391`. -/
def rowEntry4391 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4391,
    [
    (3, 8783, 0), (5, 1, 0), (7, 8783, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 8783, 0), (29, 8783, 0), (31, 1, 0), (37, 26347, 0), (41, 8783, 0), (43, 1, 0),
    (47, 8783, 0), (53, 231405701, 0), (59, 26347, 0), (61, 231405701, 0), (67, 114167, 0),
    (71, 114167, 0), (73, 231405701, 0), (79, 8783, 0), (83, 1, 0), (89, 1, 0), (97, 8783, 0),
    (4391, 1, 0), (8783, 1, 0)],
    [
    (3, 8783)])

/-- The entry at `l = 4391` passes the row test (kernel evaluation). -/
theorem rowEntry4391_ok : rowTableCheck (2 ^ 50) [rowEntry4391] = true := by decide +kernel

/-- Rows and edges at `l = 4397`. -/
def rowEntry4397 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4397,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 79147, 0), (31, 1, 0), (37, 79147, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (4397, 422113, 0), (422113, 1, 0)],
    [
    (4397, 422113)])

/-- The entry at `l = 4397` passes the row test (kernel evaluation). -/
theorem rowEntry4397_ok : rowTableCheck (2 ^ 50) [rowEntry4397] = true := by decide +kernel

/-- Rows and edges at `l = 4409`. -/
def rowEntry4409 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4409,
    [
    (3, 8819, 0), (5, 8819, 0), (7, 8819, 0), (11, 8819, 0), (13, 1, 0), (17, 8819, 0),
    (19, 8819, 0), (23, 8819, 0), (29, 1, 0), (31, 8819, 0), (37, 1, 0), (41, 8819, 0),
    (43, 1, 0), (47, 8819, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 8819, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 8819, 0), (97, 8819, 0), (4409, 8819, 0),
    (8819, 1, 0)],
    [
    (3, 8819)])

/-- The entry at `l = 4409` passes the row test (kernel evaluation). -/
theorem rowEntry4409_ok : rowTableCheck (2 ^ 50) [rowEntry4409] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable19 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry4177, rowEntry4201, rowEntry4211, rowEntry4217, rowEntry4219, rowEntry4229,
    rowEntry4231, rowEntry4241, rowEntry4243, rowEntry4253, rowEntry4259, rowEntry4261,
    rowEntry4271, rowEntry4273, rowEntry4283, rowEntry4289, rowEntry4297, rowEntry4327,
    rowEntry4337, rowEntry4339, rowEntry4349, rowEntry4357, rowEntry4363, rowEntry4373,
    rowEntry4391, rowEntry4397, rowEntry4409]

/-- Every entry of `rowTable19` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable19_ok : rowTableCheck (2 ^ 50) rowTable19 = true :=
  rowTableCheck_cons_of rowEntry4177_ok
    (rowTableCheck_cons_of rowEntry4201_ok
    (rowTableCheck_cons_of rowEntry4211_ok
    (rowTableCheck_cons_of rowEntry4217_ok
    (rowTableCheck_cons_of rowEntry4219_ok
    (rowTableCheck_cons_of rowEntry4229_ok
    (rowTableCheck_cons_of rowEntry4231_ok
    (rowTableCheck_cons_of rowEntry4241_ok
    (rowTableCheck_cons_of rowEntry4243_ok
    (rowTableCheck_cons_of rowEntry4253_ok
    (rowTableCheck_cons_of rowEntry4259_ok
    (rowTableCheck_cons_of rowEntry4261_ok
    (rowTableCheck_cons_of rowEntry4271_ok
    (rowTableCheck_cons_of rowEntry4273_ok
    (rowTableCheck_cons_of rowEntry4283_ok
    (rowTableCheck_cons_of rowEntry4289_ok
    (rowTableCheck_cons_of rowEntry4297_ok
    (rowTableCheck_cons_of rowEntry4327_ok
    (rowTableCheck_cons_of rowEntry4337_ok
    (rowTableCheck_cons_of rowEntry4339_ok
    (rowTableCheck_cons_of rowEntry4349_ok
    (rowTableCheck_cons_of rowEntry4357_ok
    (rowTableCheck_cons_of rowEntry4363_ok
    (rowTableCheck_cons_of rowEntry4373_ok
    (rowTableCheck_cons_of rowEntry4391_ok
    (rowTableCheck_cons_of rowEntry4397_ok
    (rowTableCheck_cons_of rowEntry4409_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))

end OddPerfect.SixData
