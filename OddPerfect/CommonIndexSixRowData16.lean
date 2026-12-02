import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 3529 to 3719 (27 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 3529`. -/
def rowEntry3529 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3529,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 42349, 0), (31, 1, 0), (37, 42349, 0), (41, 1, 0), (43, 141161, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 141161, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3529, 9542417, 0), (9542417, 1, 0)],
    [
    (3529, 9542417)])

/-- The entry at `l = 3529` passes the row test (kernel evaluation). -/
theorem rowEntry3529_ok : rowTableCheck (2 ^ 50) [rowEntry3529] = true := by decide +kernel

/-- Rows and edges at `l = 3533`. -/
def rowEntry3533 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3533,
    [
    (3, 18781429, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 42397, 0), (31, 42397, 0), (37, 155453, 0), (41, 1, 0), (43, 1, 0),
    (47, 49463, 0), (53, 155453, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 49463, 0), (97, 42397, 0), (3533, 1, 0), (18781429, 1, 0)],
    [
    (3, 18781429)])

/-- The entry at `l = 3533` passes the row test (kernel evaluation). -/
theorem rowEntry3533_ok : rowTableCheck (2 ^ 50) [rowEntry3533] = true := by decide +kernel

/-- Rows and edges at `l = 3539`. -/
def rowEntry3539 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3539,
    [
    (3, 7079, 0), (5, 7079, 0), (7, 63703, 0), (11, 7079, 0), (13, 1, 0), (17, 63703, 0),
    (19, 261887, 0), (23, 1, 0), (29, 1, 0), (31, 7079, 0), (37, 5711995547, 0), (41, 1, 0),
    (43, 7079, 0), (47, 7079, 0), (53, 1, 0), (59, 7079, 0), (61, 450953537, 0), (67, 7079, 0),
    (71, 1, 0), (73, 5711995547, 0), (79, 7079, 0), (83, 7079, 0), (89, 1, 0), (97, 7079, 0),
    (3539, 1, 0), (7079, 261887, 0)],
    [
    (3, 7079)])

/-- The entry at `l = 3539` passes the row test (kernel evaluation). -/
theorem rowEntry3539_ok : rowTableCheck (2 ^ 50) [rowEntry3539] = true := by decide +kernel

/-- Rows and edges at `l = 3541`. -/
def rowEntry3541 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3541,
    [
    (3, 1, 0), (5, 1, 0), (7, 311609, 0), (11, 21247, 0), (13, 1, 0), (17, 417839, 0),
    (19, 1, 0), (23, 417839, 0), (29, 1, 0), (31, 417839, 0), (37, 1, 0), (41, 21247, 0),
    (43, 1, 0), (47, 1, 0), (53, 21247, 0), (59, 1, 0), (61, 1, 0), (67, 21247, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 311609, 0), (97, 1, 0), (3541, 21247, 0),
    (21247, 1, 0)],
    [
    (3541, 21247)])

/-- The entry at `l = 3541` passes the row test (kernel evaluation). -/
theorem rowEntry3541_ok : rowTableCheck (2 ^ 50) [rowEntry3541] = true := by decide +kernel

/-- Rows and edges at `l = 3547`. -/
def rowEntry3547 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3547,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 354701, 0), (17, 333419, 0),
    (19, 1340767, 0), (23, 1, 0), (29, 333419, 0), (31, 1, 0), (37, 99317, 0), (41, 1, 0),
    (43, 1, 0), (47, 21283, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 333419, 0), (71, 1, 0),
    (73, 1, 0), (79, 106411, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3547, 1, 0),
    (21283, 106411, 0), (99317, 1, 0), (106411, 1, 0), (333419, 99317, 0), (354701, 21283, 0),
    (1340767, 1, 0)],
    [
    (13, 354701), (17, 333419), (19, 1340767), (29, 333419), (37, 99317), (47, 21283),
    (67, 333419), (79, 106411)])

/-- The entry at `l = 3547` passes the row test (kernel evaluation). -/
theorem rowEntry3547_ok : rowTableCheck (2 ^ 50) [rowEntry3547] = true := by decide +kernel

/-- Rows and edges at `l = 3557`. -/
def rowEntry3557 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3557,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 6004217, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 661603, 0), (71, 3891359, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3557, 1, 0), (661603, 1, 0), (3891359, 1, 0),
    (6004217, 1, 0)],
    [
    (43, 6004217), (67, 661603), (71, 3891359)])

/-- The entry at `l = 3557` passes the row test (kernel evaluation). -/
theorem rowEntry3557_ok : rowTableCheck (2 ^ 50) [rowEntry3557] = true := by decide +kernel

/-- Rows and edges at `l = 3559`. -/
def rowEntry3559 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3559,
    [
    (3, 35591, 0), (5, 1, 0), (7, 35591, 0), (11, 35591, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 35591, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 185069, 0), (43, 35591, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 185069, 0), (71, 1, 0), (73, 1, 0),
    (79, 35591, 0), (83, 1, 0), (89, 64063, 0), (97, 64063, 0), (3559, 1, 0), (35591, 1, 0)],
    [
    (3, 35591)])

/-- The entry at `l = 3559` passes the row test (kernel evaluation). -/
theorem rowEntry3559_ok : rowTableCheck (2 ^ 50) [rowEntry3559] = true := by decide +kernel

/-- Rows and edges at `l = 3571`. -/
def rowEntry3571 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3571,
    [
    (3, 49451209, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 64279, 0), (41, 1, 0), (43, 1, 0), (47, 64279, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 185693, 0), (97, 185693, 0), (3571, 1, 0), (49451209, 1, 0)],
    [
    (3, 49451209)])

/-- The entry at `l = 3571` passes the row test (kernel evaluation). -/
theorem rowEntry3571_ok : rowTableCheck (2 ^ 50) [rowEntry3571] = true := by decide +kernel

/-- Rows and edges at `l = 3581`. -/
def rowEntry3581 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3581,
    [
    (3, 1, 2), (5, 501341, 0), (7, 1, 2), (11, 522827, 0), (13, 1, 0), (17, 1, 0),
    (19, 179051, 0), (23, 988357, 0), (29, 222023, 0), (31, 1940903, 0), (37, 28649, 0),
    (41, 1, 0), (43, 5829869, 0), (47, 37170781, 0), (53, 28649, 0), (59, 1, 0), (61, 1, 0),
    (67, 1, 0), (71, 1, 0), (73, 21487, 0), (79, 1, 0), (83, 21487, 0), (89, 179051, 0),
    (97, 1, 0), (3581, 1, 0), (21487, 1, 0), (28649, 1, 0), (179051, 28649, 0), (222023, 1, 0),
    (501341, 1, 0), (522827, 28649, 0), (988357, 1, 0), (1940903, 1, 0), (5829869, 28649, 0),
    (37170781, 21487, 0)],
    [
    (5, 501341), (11, 522827), (19, 179051), (23, 988357), (29, 222023), (31, 1940903),
    (37, 28649), (43, 5829869), (47, 37170781), (53, 28649), (73, 21487), (83, 21487),
    (89, 179051)])

/-- The entry at `l = 3581` passes the row test (kernel evaluation). -/
theorem rowEntry3581_ok : rowTableCheck (2 ^ 50) [rowEntry3581] = true := by decide +kernel

/-- Rows and edges at `l = 3583`. -/
def rowEntry3583 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3583,
    [
    (3, 1, 2), (5, 21499, 0), (7, 35831, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 770330669, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 770330669, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 21499, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3583, 1, 0), (21499, 1, 0), (35831, 1, 0)],
    [
    (5, 21499), (7, 35831)])

/-- The entry at `l = 3583` passes the row test (kernel evaluation). -/
theorem rowEntry3583_ok : rowTableCheck (2 ^ 50) [rowEntry3583] = true := by decide +kernel

/-- Rows and edges at `l = 3593`. -/
def rowEntry3593 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3593,
    [
    (3, 309881879, 0), (5, 1, 0), (7, 7187, 0), (11, 1, 0), (13, 1, 0), (17, 7187, 0),
    (19, 1, 0), (23, 7187, 0), (29, 516465007, 0), (31, 2169130031, 0), (37, 2169130031, 0),
    (41, 1, 0), (43, 1, 0), (47, 7187, 0), (53, 3098430737, 0), (59, 1, 0), (61, 1, 0),
    (67, 7187, 0), (71, 71861, 0), (73, 21559, 0), (79, 7187, 0), (83, 43117, 0),
    (89, 154944533, 0), (97, 516465007, 0), (3593, 154944533, 0), (7187, 1, 0)],
    [
    (3, 7187)])

/-- The entry at `l = 3593` passes the row test (kernel evaluation). -/
theorem rowEntry3593_ok : rowTableCheck (2 ^ 50) [rowEntry3593] = true := by decide +kernel

/-- Rows and edges at `l = 3607`. -/
def rowEntry3607 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3607,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 988319, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 454483, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 449174184077, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3607, 57713, 0), (57713, 1, 0)],
    [
    (3607, 57713)])

/-- The entry at `l = 3607` passes the row test (kernel evaluation). -/
theorem rowEntry3607_ok : rowTableCheck (2 ^ 50) [rowEntry3607] = true := by decide +kernel

/-- Rows and edges at `l = 3613`. -/
def rowEntry3613 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3613,
    [
    (3, 867121, 0), (5, 1, 0), (7, 1, 0), (11, 57809, 0), (13, 36131, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 31329948851, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 57809, 0), (3613, 2088696979, 0), (36131, 1, 0)],
    [
    (3613, 36131)])

/-- The entry at `l = 3613` passes the row test (kernel evaluation). -/
theorem rowEntry3613_ok : rowTableCheck (2 ^ 50) [rowEntry3613] = true := by decide +kernel

/-- Rows and edges at `l = 3617`. -/
def rowEntry3617 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3617,
    [
    (3, 173617, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 72341, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 72341, 0), (47, 1, 0),
    (53, 173617, 0), (59, 72341, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3617, 1, 0), (173617, 1, 0)],
    [
    (3, 173617)])

/-- The entry at `l = 3617` passes the row test (kernel evaluation). -/
theorem rowEntry3617_ok : rowTableCheck (2 ^ 50) [rowEntry3617] = true := by decide +kernel

/-- Rows and edges at `l = 3623`. -/
def rowEntry3623 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3623,
    [
    (3, 7247, 0), (5, 72461, 0), (7, 72461, 0), (11, 1, 0), (13, 21739, 0), (17, 21739, 0),
    (19, 157542533, 0), (23, 1, 0), (29, 673879, 0), (31, 7247, 0), (37, 1, 0),
    (41, 157542533, 0), (43, 3675439303, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0),
    (61, 4883601113, 0), (67, 7247, 0), (71, 1, 0), (73, 1, 0), (79, 157542533, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (3623, 1, 0), (7247, 50723, 0)],
    [
    (3, 7247)])

/-- The entry at `l = 3623` passes the row test (kernel evaluation). -/
theorem rowEntry3623_ok : rowTableCheck (2 ^ 50) [rowEntry3623] = true := by decide +kernel

/-- Rows and edges at `l = 3631`. -/
def rowEntry3631 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3631,
    [
    (3, 43573, 0), (5, 1, 0), (7, 21787, 0), (11, 21787, 0), (13, 43573, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 43573, 0), (67, 1, 0), (71, 21787, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 21787, 0), (97, 1, 0), (3631, 1, 0), (43573, 1, 0)],
    [
    (3, 43573)])

/-- The entry at `l = 3631` passes the row test (kernel evaluation). -/
theorem rowEntry3631_ok : rowTableCheck (2 ^ 50) [rowEntry3631] = true := by decide +kernel

/-- Rows and edges at `l = 3637`. -/
def rowEntry3637 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3637,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 14549, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 14549, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 320057, 0), (71, 1, 0), (73, 320057, 0), (79, 14549, 0),
    (83, 1, 0), (89, 1, 0), (97, 14549, 0), (3637, 14549, 0), (14549, 1, 0)],
    [
    (3637, 14549)])

/-- The entry at `l = 3637` passes the row test (kernel evaluation). -/
theorem rowEntry3637_ok : rowTableCheck (2 ^ 50) [rowEntry3637] = true := by decide +kernel

/-- Rows and edges at `l = 3643`. -/
def rowEntry3643 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3643,
    [
    (3, 87433, 0), (5, 21859, 0), (7, 1, 0), (11, 43717, 0), (13, 1, 0), (17, 1, 0),
    (19, 43717, 0), (23, 1, 0), (29, 495449, 0), (31, 1, 0), (37, 1, 0), (41, 43318592417, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 43717, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3643, 87433, 0),
    (87433, 21859, 0)],
    [
    (3, 87433)])

/-- The entry at `l = 3643` passes the row test (kernel evaluation). -/
theorem rowEntry3643_ok : rowTableCheck (2 ^ 50) [rowEntry3643] = true := by decide +kernel

/-- Rows and edges at `l = 3659`. -/
def rowEntry3659 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3659,
    [
    (3, 175633, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3659, 1, 0), (175633, 1, 0)],
    [
    (3, 175633)])

/-- The entry at `l = 3659` passes the row test (kernel evaluation). -/
theorem rowEntry3659_ok : rowTableCheck (2 ^ 50) [rowEntry3659] = true := by decide +kernel

/-- Rows and edges at `l = 3671`. -/
def rowEntry3671 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3671,
    [
    (3, 1, 0), (5, 1, 0), (7, 44053, 0), (11, 44053, 0), (13, 1, 0), (17, 1, 0), (19, 73421, 0),
    (23, 1, 0), (29, 73421, 0), (31, 970355431, 0), (37, 1, 0), (41, 22027, 0), (43, 1, 0),
    (47, 1, 0), (53, 9703099097, 0), (59, 1, 0), (61, 1, 0), (67, 132157, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 22027, 0), (89, 22027, 0), (97, 1, 0), (3671, 1218773, 0),
    (1218773, 1, 0)],
    [
    (3671, 1218773)])

/-- The entry at `l = 3671` passes the row test (kernel evaluation). -/
theorem rowEntry3671_ok : rowTableCheck (2 ^ 50) [rowEntry3671] = true := by decide +kernel

/-- Rows and edges at `l = 3673`. -/
def rowEntry3673 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3673,
    [
    (3, 1, 0), (5, 1, 0), (7, 22039, 0), (11, 1, 0), (13, 4209382883, 0), (17, 1, 0), (19, 1, 0),
    (23, 22039, 0), (29, 22039, 0), (31, 22039, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 190997, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3673, 4995281, 0), (4995281, 1, 0)],
    [
    (3673, 4995281)])

/-- The entry at `l = 3673` passes the row test (kernel evaluation). -/
theorem rowEntry3673_ok : rowTableCheck (2 ^ 50) [rowEntry3673] = true := by decide +kernel

/-- Rows and edges at `l = 3677`. -/
def rowEntry3677 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3677,
    [
    (3, 51479, 0), (5, 1, 0), (7, 1, 0), (11, 51479, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 22063, 0), (41, 22063, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 22063, 0), (61, 22063, 0), (67, 1, 0), (71, 22063, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3677, 1, 0), (51479, 1, 0)],
    [
    (3, 51479)])

/-- The entry at `l = 3677` passes the row test (kernel evaluation). -/
theorem rowEntry3677_ok : rowTableCheck (2 ^ 50) [rowEntry3677] = true := by decide +kernel

/-- Rows and edges at `l = 3691`. -/
def rowEntry3691 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3691,
    [
    (3, 44293, 0), (5, 221461, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 22147, 0), (29, 22147, 0), (31, 1, 0), (37, 22147, 0), (41, 17983297583, 0), (43, 1, 0),
    (47, 1, 0), (53, 44293, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 44293, 0),
    (73, 81203, 0), (79, 22147, 0), (83, 1, 0), (89, 1, 0), (97, 980957071, 0), (3691, 1, 0),
    (44293, 1, 0)],
    [
    (3, 44293)])

/-- The entry at `l = 3691` passes the row test (kernel evaluation). -/
theorem rowEntry3691_ok : rowTableCheck (2 ^ 50) [rowEntry3691] = true := by decide +kernel

/-- Rows and edges at `l = 3697`. -/
def rowEntry3697 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3697,
    [
    (3, 170063, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 236609, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3697, 1, 0), (170063, 236609, 0)],
    [
    (3, 170063)])

/-- The entry at `l = 3697` passes the row test (kernel evaluation). -/
theorem rowEntry3697_ok : rowTableCheck (2 ^ 50) [rowEntry3697] = true := by decide +kernel

/-- Rows and edges at `l = 3701`. -/
def rowEntry3701 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3701,
    [
    (3, 444121, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 140639, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 140639, 0), (3701, 157794858937, 0), (355297, 1, 0)],
    [
    (3701, 355297)])

/-- The entry at `l = 3701` passes the row test (kernel evaluation). -/
theorem rowEntry3701_ok : rowTableCheck (2 ^ 50) [rowEntry3701] = true := by decide +kernel

/-- Rows and edges at `l = 3709`. -/
def rowEntry3709 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3709,
    [
    (3, 5563501, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1824829, 0), (19, 1, 0),
    (23, 111271, 0), (29, 89017, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 111271, 0),
    (47, 203050547659, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 89017, 0), (97, 1, 0), (3709, 1, 0),
    (5563501, 1, 0)],
    [
    (3, 5563501)])

/-- The entry at `l = 3709` passes the row test (kernel evaluation). -/
theorem rowEntry3709_ok : rowTableCheck (2 ^ 50) [rowEntry3709] = true := by decide +kernel

/-- Rows and edges at `l = 3719`. -/
def rowEntry3719 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3719,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 74381, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 312397, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 312397, 0),
    (89, 1, 0), (97, 1, 0), (3719, 74381, 0), (74381, 1, 0)],
    [
    (3719, 74381)])

/-- The entry at `l = 3719` passes the row test (kernel evaluation). -/
theorem rowEntry3719_ok : rowTableCheck (2 ^ 50) [rowEntry3719] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable16 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry3529, rowEntry3533, rowEntry3539, rowEntry3541, rowEntry3547, rowEntry3557,
    rowEntry3559, rowEntry3571, rowEntry3581, rowEntry3583, rowEntry3593, rowEntry3607,
    rowEntry3613, rowEntry3617, rowEntry3623, rowEntry3631, rowEntry3637, rowEntry3643,
    rowEntry3659, rowEntry3671, rowEntry3673, rowEntry3677, rowEntry3691, rowEntry3697,
    rowEntry3701, rowEntry3709, rowEntry3719]

/-- Every entry of `rowTable16` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable16_ok : rowTableCheck (2 ^ 50) rowTable16 = true :=
  rowTableCheck_cons_of rowEntry3529_ok
    (rowTableCheck_cons_of rowEntry3533_ok
    (rowTableCheck_cons_of rowEntry3539_ok
    (rowTableCheck_cons_of rowEntry3541_ok
    (rowTableCheck_cons_of rowEntry3547_ok
    (rowTableCheck_cons_of rowEntry3557_ok
    (rowTableCheck_cons_of rowEntry3559_ok
    (rowTableCheck_cons_of rowEntry3571_ok
    (rowTableCheck_cons_of rowEntry3581_ok
    (rowTableCheck_cons_of rowEntry3583_ok
    (rowTableCheck_cons_of rowEntry3593_ok
    (rowTableCheck_cons_of rowEntry3607_ok
    (rowTableCheck_cons_of rowEntry3613_ok
    (rowTableCheck_cons_of rowEntry3617_ok
    (rowTableCheck_cons_of rowEntry3623_ok
    (rowTableCheck_cons_of rowEntry3631_ok
    (rowTableCheck_cons_of rowEntry3637_ok
    (rowTableCheck_cons_of rowEntry3643_ok
    (rowTableCheck_cons_of rowEntry3659_ok
    (rowTableCheck_cons_of rowEntry3671_ok
    (rowTableCheck_cons_of rowEntry3673_ok
    (rowTableCheck_cons_of rowEntry3677_ok
    (rowTableCheck_cons_of rowEntry3691_ok
    (rowTableCheck_cons_of rowEntry3697_ok
    (rowTableCheck_cons_of rowEntry3701_ok
    (rowTableCheck_cons_of rowEntry3709_ok
    (rowTableCheck_cons_of rowEntry3719_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))

end OddPerfect.SixData
