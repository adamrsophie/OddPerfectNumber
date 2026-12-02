import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 2377 to 2617 (29 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 2377`. -/
def rowEntry2377 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2377,
    [
    (3, 1, 0), (5, 3494191, 0), (7, 1649639, 0), (11, 9398659, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2377, 1, 0), (1649639, 1, 0),
    (3494191, 1, 0), (9398659, 1, 0)],
    [
    (5, 3494191), (7, 1649639), (11, 9398659)])

/-- The entry at `l = 2377` passes the row test (kernel evaluation). -/
theorem rowEntry2377_ok : rowTableCheck (2 ^ 50) [rowEntry2377] = true := by decide +kernel

/-- Rows and edges at `l = 2381`. -/
def rowEntry2381 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2381,
    [
    (3, 28573, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 100003, 0), (19, 28573, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 28573, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2381, 1, 0), (28573, 100003, 0)],
    [
    (3, 28573)])

/-- The entry at `l = 2381` passes the row test (kernel evaluation). -/
theorem rowEntry2381_ok : rowTableCheck (2 ^ 50) [rowEntry2381] = true := by decide +kernel

/-- Rows and edges at `l = 2383`. -/
def rowEntry2383 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2383,
    [
    (3, 1, 0), (5, 1, 0), (7, 681495107, 0), (11, 1, 0), (13, 9533, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 23831, 0), (31, 9533, 0), (37, 1, 0), (41, 227180923, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 28597, 0), (61, 57193, 0), (67, 9533, 0), (71, 1, 0),
    (73, 1, 0), (79, 57193, 0), (83, 1, 0), (89, 227180923, 0), (97, 9533, 0), (2383, 9533, 0),
    (9533, 1, 0)],
    [
    (2383, 9533)])

/-- The entry at `l = 2383` passes the row test (kernel evaluation). -/
theorem rowEntry2383_ok : rowTableCheck (2 ^ 50) [rowEntry2383] = true := by decide +kernel

/-- Rows and edges at `l = 2389`. -/
def rowEntry2389 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2389,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 43003, 0), (17, 138563, 0), (19, 1, 0),
    (23, 1, 0), (29, 90701538481, 0), (31, 28669, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 654587, 0), (59, 1, 0), (61, 1, 0), (67, 3972462647, 0), (71, 1, 0),
    (73, 43003, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2389, 267569, 0),
    (267569, 1, 0)],
    [
    (2389, 267569)])

/-- The entry at `l = 2389` passes the row test (kernel evaluation). -/
theorem rowEntry2389_ok : rowTableCheck (2 ^ 50) [rowEntry2389] = true := by decide +kernel

/-- Rows and edges at `l = 2393`. -/
def rowEntry2393 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2393,
    [
    (3, 4787, 0), (5, 1, 0), (7, 4787, 0), (11, 4787, 0), (13, 4787, 0), (17, 1, 0),
    (19, 4787, 0), (23, 1, 0), (29, 1, 0), (31, 4787, 0), (37, 1, 0), (41, 4787, 0), (43, 1, 0),
    (47, 4787, 0), (53, 4787, 0), (59, 4787, 0), (61, 1, 0), (67, 160378861, 0), (71, 33503, 0),
    (73, 1, 0), (79, 4787, 0), (83, 4787, 0), (89, 1, 0), (97, 1, 0), (2393, 297842353, 0),
    (4787, 62219, 0)],
    [
    (3, 4787)])

/-- The entry at `l = 2393` passes the row test (kernel evaluation). -/
theorem rowEntry2393_ok : rowTableCheck (2 ^ 50) [rowEntry2393] = true := by decide +kernel

/-- Rows and edges at `l = 2399`. -/
def rowEntry2399 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2399,
    [
    (3, 4799, 0), (5, 138158411, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 230260819, 0), (29, 1, 0), (31, 1, 0), (37, 161184013, 0), (41, 161184013, 0),
    (43, 4799, 0), (47, 161184013, 0), (53, 4799, 0), (59, 1, 0), (61, 4799, 0),
    (67, 230260819, 0), (71, 4799, 0), (73, 138158411, 0), (79, 4799, 0), (83, 1, 0), (89, 1, 0),
    (97, 1, 0), (2399, 1, 0), (4799, 1, 0)],
    [
    (3, 4799)])

/-- The entry at `l = 2399` passes the row test (kernel evaluation). -/
theorem rowEntry2399_ok : rowTableCheck (2 ^ 50) [rowEntry2399] = true := by decide +kernel

/-- Rows and edges at `l = 2411`. -/
def rowEntry2411 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2411,
    [
    (3, 954757, 0), (5, 1, 0), (7, 19289, 0), (11, 1, 0), (13, 19289, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 2232267749, 0), (31, 1, 0), (37, 19289, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 28933, 0), (67, 1, 0), (71, 28933, 0),
    (73, 77153, 0), (79, 1, 0), (83, 19289, 0), (89, 1, 0), (97, 1, 0), (2411, 1, 0),
    (954757, 77153, 0)],
    [
    (3, 954757)])

/-- The entry at `l = 2411` passes the row test (kernel evaluation). -/
theorem rowEntry2411_ok : rowTableCheck (2 ^ 50) [rowEntry2411] = true := by decide +kernel

/-- Rows and edges at `l = 2417`. -/
def rowEntry2417 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2417,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 0), (11, 425393, 0), (13, 2320321, 0), (17, 265871, 0),
    (19, 9184601, 0), (23, 1, 0), (29, 449563, 0), (31, 1, 0), (37, 135353, 0), (41, 106349, 0),
    (43, 1, 0), (47, 48341, 0), (53, 12529729, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0),
    (71, 87013, 0), (73, 14503, 0), (79, 1, 0), (83, 449563, 0), (89, 1, 0), (97, 1, 0),
    (2417, 1, 0), (14503, 290041, 0), (48341, 14503, 0), (87013, 1, 0), (106349, 1, 0),
    (135353, 1, 0), (265871, 290041, 0), (425393, 1, 0), (449563, 1, 0), (2320321, 1, 0),
    (9184601, 1, 0), (12529729, 14503, 0)],
    [
    (11, 425393), (13, 2320321), (17, 265871), (19, 9184601), (29, 449563), (37, 135353),
    (41, 106349), (47, 48341), (53, 12529729), (71, 87013), (73, 14503), (83, 449563)])

/-- The entry at `l = 2417` passes the row test (kernel evaluation). -/
theorem rowEntry2417_ok : rowTableCheck (2 ^ 50) [rowEntry2417] = true := by decide +kernel

/-- Rows and edges at `l = 2423`. -/
def rowEntry2423 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2423,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 3522707627, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 29077, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 121151, 0), (97, 1, 0), (2423, 29077, 0), (29077, 1, 0)],
    [
    (2423, 29077)])

/-- The entry at `l = 2423` passes the row test (kernel evaluation). -/
theorem rowEntry2423_ok : rowTableCheck (2 ^ 50) [rowEntry2423] = true := by decide +kernel

/-- Rows and edges at `l = 2437`. -/
def rowEntry2437 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2437,
    [
    (3, 24371, 0), (5, 24371, 0), (7, 1, 0), (11, 9749, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 950298403, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 9749, 0), (43, 43867, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 24371, 0), (71, 1, 0), (73, 1, 0),
    (79, 9749, 0), (83, 1, 0), (89, 43867, 0), (97, 24371, 0), (2437, 380142757, 0),
    (9749, 24371, 0)],
    [
    (2437, 9749)])

/-- The entry at `l = 2437` passes the row test (kernel evaluation). -/
theorem rowEntry2437_ok : rowTableCheck (2 ^ 50) [rowEntry2437] = true := by decide +kernel

/-- Rows and edges at `l = 2441`. -/
def rowEntry2441 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2441,
    [
    (3, 1, 2), (5, 6371011, 0), (7, 1, 2), (11, 1, 0), (13, 63467, 0), (17, 1, 0),
    (19, 1835633, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 4716013, 0), (41, 63467, 0),
    (43, 4847827, 0), (47, 6107383, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0),
    (71, 1, 0), (73, 395443, 0), (79, 102523, 0), (83, 209927, 0), (89, 63467, 0), (97, 1, 0),
    (2441, 1, 0), (63467, 1, 0), (102523, 1, 0), (209927, 1, 0), (395443, 1, 0), (1835633, 1, 0),
    (4716013, 1, 0), (4847827, 1, 0), (6107383, 1, 0), (6371011, 1, 0)],
    [
    (5, 6371011), (13, 63467), (19, 1835633), (37, 4716013), (41, 63467), (43, 4847827),
    (47, 6107383), (73, 395443), (79, 102523), (83, 209927), (89, 63467)])

/-- The entry at `l = 2441` passes the row test (kernel evaluation). -/
theorem rowEntry2441_ok : rowTableCheck (2 ^ 50) [rowEntry2441] = true := by decide +kernel

/-- Rows and edges at `l = 2447`. -/
def rowEntry2447 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2447,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 19577, 0), (29, 14683, 0), (31, 19577, 0), (37, 1, 0), (41, 1, 0), (43, 14683, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 14683, 0), (83, 1, 0), (89, 14683, 0), (97, 1, 0), (2447, 19577, 0), (19577, 1, 0)],
    [
    (2447, 19577)])

/-- The entry at `l = 2447` passes the row test (kernel evaluation). -/
theorem rowEntry2447_ok : rowTableCheck (2 ^ 50) [rowEntry2447] = true := by decide +kernel

/-- Rows and edges at `l = 2459`. -/
def rowEntry2459 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2459,
    [
    (3, 4919, 0), (5, 4919, 0), (7, 4919, 0), (11, 4919, 0), (13, 73771, 0), (17, 1, 0),
    (19, 1, 0), (23, 4919, 0), (29, 1, 0), (31, 362879549, 0), (37, 1, 0), (41, 4919, 0),
    (43, 1, 0), (47, 4919, 0), (53, 4919, 0), (59, 1, 0), (61, 4919, 0), (67, 4919, 0),
    (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 4919, 0), (89, 1, 0), (97, 1, 0), (2459, 1, 0),
    (4919, 73771, 0)],
    [
    (3, 4919)])

/-- The entry at `l = 2459` passes the row test (kernel evaluation). -/
theorem rowEntry2459_ok : rowTableCheck (2 ^ 50) [rowEntry2459] = true := by decide +kernel

/-- Rows and edges at `l = 2467`. -/
def rowEntry2467 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2467,
    [
    (3, 1, 0), (5, 1, 0), (7, 2901193, 0), (11, 1, 0), (13, 24671, 0), (17, 1, 0), (19, 1, 0),
    (23, 24671, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 2901193, 0),
    (53, 1, 0), (59, 1, 0), (61, 24671, 0), (67, 1, 0), (71, 1, 0), (73, 340447, 0), (79, 1, 0),
    (83, 1, 0), (89, 340447, 0), (97, 1, 0), (2467, 3345253, 0), (3345253, 1, 0)],
    [
    (2467, 3345253)])

/-- The entry at `l = 2467` passes the row test (kernel evaluation). -/
theorem rowEntry2467_ok : rowTableCheck (2 ^ 50) [rowEntry2467] = true := by decide +kernel

/-- Rows and edges at `l = 2473`. -/
def rowEntry2473 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2473,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 39569, 0), (41, 727063, 0), (43, 39569, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 727063, 0), (71, 1, 0), (73, 39569, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2473, 39569, 0), (39569, 1, 0)],
    [
    (2473, 39569)])

/-- The entry at `l = 2473` passes the row test (kernel evaluation). -/
theorem rowEntry2473_ok : rowTableCheck (2 ^ 50) [rowEntry2473] = true := by decide +kernel

/-- Rows and edges at `l = 2477`. -/
def rowEntry2477 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2477,
    [
    (3, 34679, 0), (5, 34679, 0), (7, 118897, 0), (11, 1, 0), (13, 74311, 0), (17, 614297, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 21303205663, 0), (37, 118897, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 3313304557, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 34679, 0), (83, 1, 0), (89, 44587, 0), (97, 1546232573, 0),
    (2477, 34679, 0), (34679, 1, 0)],
    [
    (3, 34679)])

/-- The entry at `l = 2477` passes the row test (kernel evaluation). -/
theorem rowEntry2477_ok : rowTableCheck (2 ^ 50) [rowEntry2477] = true := by decide +kernel

/-- Rows and edges at `l = 2503`. -/
def rowEntry2503 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2503,
    [
    (3, 1, 0), (5, 1, 0), (7, 25031, 0), (11, 25031, 0), (13, 1, 0), (17, 1, 0), (19, 25031, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 25031, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2503, 6888257, 0), (6888257, 25031, 0)],
    [
    (2503, 6888257)])

/-- The entry at `l = 2503` passes the row test (kernel evaluation). -/
theorem rowEntry2503_ok : rowTableCheck (2 ^ 50) [rowEntry2503] = true := by decide +kernel

/-- Rows and edges at `l = 2521`. -/
def rowEntry2521 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2521,
    [
    (3, 1, 0), (5, 70589, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 30253, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 30253, 0), (43, 30253, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 70589, 0), (73, 1, 0), (79, 1, 0),
    (83, 30253, 0), (89, 1, 0), (97, 70589, 0), (2521, 781511, 0), (781511, 1, 0)],
    [
    (2521, 781511)])

/-- The entry at `l = 2521` passes the row test (kernel evaluation). -/
theorem rowEntry2521_ok : rowTableCheck (2 ^ 50) [rowEntry2521] = true := by decide +kernel

/-- Rows and edges at `l = 2531`. -/
def rowEntry2531 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2531,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 15187, 0), (17, 6765049157, 0), (19, 1, 0),
    (23, 1, 0), (29, 20249, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 15187, 0), (47, 1, 0),
    (53, 1, 0), (59, 15187, 0), (61, 20249, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 20249, 0), (83, 1, 0), (89, 15187, 0), (97, 1, 0), (2531, 334093, 0), (334093, 1, 0)],
    [
    (2531, 334093)])

/-- The entry at `l = 2531` passes the row test (kernel evaluation). -/
theorem rowEntry2531_ok : rowTableCheck (2 ^ 50) [rowEntry2531] = true := by decide +kernel

/-- Rows and edges at `l = 2539`. -/
def rowEntry2539 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2539,
    [
    (3, 1736677, 0), (5, 25391, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 25391, 0), (59, 1, 0), (61, 25391, 0), (67, 1, 0), (71, 25391, 0), (73, 1, 0),
    (79, 1, 0), (83, 974977, 0), (89, 1, 0), (97, 1, 0), (2539, 1, 0), (1736677, 974977, 0)],
    [
    (3, 1736677)])

/-- The entry at `l = 2539` passes the row test (kernel evaluation). -/
theorem rowEntry2539_ok : rowTableCheck (2 ^ 50) [rowEntry2539] = true := by decide +kernel

/-- Rows and edges at `l = 2543`. -/
def rowEntry2543 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2543,
    [
    (3, 5087, 0), (5, 1, 0), (7, 5087, 0), (11, 1, 0), (13, 77622533, 0), (17, 5087, 0),
    (19, 77622533, 0), (23, 35603, 0), (29, 1, 0), (31, 5087, 0), (37, 1, 0), (41, 1, 0),
    (43, 15259, 0), (47, 5087, 0), (53, 5087, 0), (59, 5087, 0), (61, 1, 0), (67, 15259, 0),
    (71, 5087, 0), (73, 5087, 0), (79, 1, 0), (83, 181112461, 0), (89, 1, 0), (97, 5087, 0),
    (2543, 1, 0), (5087, 15259, 0)],
    [
    (3, 5087)])

/-- The entry at `l = 2543` passes the row test (kernel evaluation). -/
theorem rowEntry2543_ok : rowTableCheck (2 ^ 50) [rowEntry2543] = true := by decide +kernel

/-- Rows and edges at `l = 2549`. -/
def rowEntry2549 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2549,
    [
    (3, 5099, 0), (5, 5099, 0), (7, 5099, 0), (11, 5099, 0), (13, 5099, 0), (17, 5099, 0),
    (19, 1, 0), (23, 1, 0), (29, 5099, 0), (31, 5099, 0), (37, 5099, 0), (41, 1, 0), (43, 1, 0),
    (47, 5099, 0), (53, 5099, 0), (59, 1, 0), (61, 5099, 0), (67, 5099, 0), (71, 1, 0),
    (73, 1, 0), (79, 5099, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2549, 5099, 0), (5099, 1, 0)],
    [
    (3, 5099)])

/-- The entry at `l = 2549` passes the row test (kernel evaluation). -/
theorem rowEntry2549_ok : rowTableCheck (2 ^ 50) [rowEntry2549] = true := by decide +kernel

/-- Rows and edges at `l = 2551`. -/
def rowEntry2551 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2551,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 15307, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 15307, 0), (71, 1, 0), (73, 1, 0), (79, 15307, 0),
    (83, 15307, 0), (89, 91837, 0), (97, 1, 0), (2551, 91837, 0), (91837, 1, 0)],
    [
    (2551, 91837)])

/-- The entry at `l = 2551` passes the row test (kernel evaluation). -/
theorem rowEntry2551_ok : rowTableCheck (2 ^ 50) [rowEntry2551] = true := by decide +kernel

/-- Rows and edges at `l = 2557`. -/
def rowEntry2557 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2557,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 71597, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 71597, 0),
    (89, 1, 0), (97, 1, 0), (2557, 6300449, 0), (6300449, 1, 0)],
    [
    (2557, 6300449)])

/-- The entry at `l = 2557` passes the row test (kernel evaluation). -/
theorem rowEntry2557_ok : rowTableCheck (2 ^ 50) [rowEntry2557] = true := by decide +kernel

/-- Rows and edges at `l = 2579`. -/
def rowEntry2579 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2579,
    [
    (3, 1, 2), (5, 1, 2), (7, 309481, 0), (11, 593171, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 6003913, 0), (37, 1, 0), (41, 82529, 0), (43, 51581, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 30949, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 128951, 0), (89, 39133747, 0), (97, 469379, 0), (2579, 1, 0), (30949, 1, 0),
    (51581, 1, 0), (82529, 1, 0), (128951, 1, 0), (309481, 51581, 0), (469379, 1, 0),
    (593171, 1, 0), (6003913, 1, 0), (39133747, 1, 0)],
    [
    (7, 309481), (11, 593171), (31, 6003913), (41, 82529), (43, 51581), (67, 30949),
    (83, 128951), (89, 39133747), (97, 469379)])

/-- The entry at `l = 2579` passes the row test (kernel evaluation). -/
theorem rowEntry2579_ok : rowTableCheck (2 ^ 50) [rowEntry2579] = true := by decide +kernel

/-- Rows and edges at `l = 2591`. -/
def rowEntry2591 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2591,
    [
    (3, 1, 0), (5, 13571659, 0), (7, 575203, 0), (11, 937943, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2591, 1, 0), (575203, 1, 0), (937943, 1, 0),
    (13571659, 1, 0)],
    [
    (5, 13571659), (7, 575203), (11, 937943)])

/-- The entry at `l = 2591` passes the row test (kernel evaluation). -/
theorem rowEntry2591_ok : rowTableCheck (2 ^ 50) [rowEntry2591] = true := by decide +kernel

/-- Rows and edges at `l = 2593`. -/
def rowEntry2593 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2593,
    [
    (3, 1, 0), (5, 15559, 0), (7, 25931, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 25931, 0), (29, 1, 0), (31, 25931, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 15559, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 15559, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2593, 25931, 0), (25931, 1, 0)],
    [
    (2593, 25931)])

/-- The entry at `l = 2593` passes the row test (kernel evaluation). -/
theorem rowEntry2593_ok : rowTableCheck (2 ^ 50) [rowEntry2593] = true := by decide +kernel

/-- Rows and edges at `l = 2609`. -/
def rowEntry2609 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2609,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 20873, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 20873, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2609, 20873, 0), (20873, 1, 0)],
    [
    (2609, 20873)])

/-- The entry at `l = 2609` passes the row test (kernel evaluation). -/
theorem rowEntry2609_ok : rowTableCheck (2 ^ 50) [rowEntry2609] = true := by decide +kernel

/-- Rows and edges at `l = 2617`. -/
def rowEntry2617 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2617,
    [
    (3, 120383, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 26171, 0), (19, 1, 0),
    (23, 183191, 0), (29, 1, 0), (31, 151787, 0), (37, 26171, 0), (41, 1, 0), (43, 26171, 0),
    (47, 26171, 0), (53, 1, 0), (59, 151787, 0), (61, 1, 0), (67, 183191, 0), (71, 298339, 0),
    (73, 1, 0), (79, 120383, 0), (83, 1, 0), (89, 298339, 0), (97, 298339, 0), (2617, 1, 0),
    (120383, 1, 0)],
    [
    (3, 120383)])

/-- The entry at `l = 2617` passes the row test (kernel evaluation). -/
theorem rowEntry2617_ok : rowTableCheck (2 ^ 50) [rowEntry2617] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable11 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry2377, rowEntry2381, rowEntry2383, rowEntry2389, rowEntry2393, rowEntry2399,
    rowEntry2411, rowEntry2417, rowEntry2423, rowEntry2437, rowEntry2441, rowEntry2447,
    rowEntry2459, rowEntry2467, rowEntry2473, rowEntry2477, rowEntry2503, rowEntry2521,
    rowEntry2531, rowEntry2539, rowEntry2543, rowEntry2549, rowEntry2551, rowEntry2557,
    rowEntry2579, rowEntry2591, rowEntry2593, rowEntry2609, rowEntry2617]

/-- Every entry of `rowTable11` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable11_ok : rowTableCheck (2 ^ 50) rowTable11 = true :=
  rowTableCheck_cons_of rowEntry2377_ok
    (rowTableCheck_cons_of rowEntry2381_ok
    (rowTableCheck_cons_of rowEntry2383_ok
    (rowTableCheck_cons_of rowEntry2389_ok
    (rowTableCheck_cons_of rowEntry2393_ok
    (rowTableCheck_cons_of rowEntry2399_ok
    (rowTableCheck_cons_of rowEntry2411_ok
    (rowTableCheck_cons_of rowEntry2417_ok
    (rowTableCheck_cons_of rowEntry2423_ok
    (rowTableCheck_cons_of rowEntry2437_ok
    (rowTableCheck_cons_of rowEntry2441_ok
    (rowTableCheck_cons_of rowEntry2447_ok
    (rowTableCheck_cons_of rowEntry2459_ok
    (rowTableCheck_cons_of rowEntry2467_ok
    (rowTableCheck_cons_of rowEntry2473_ok
    (rowTableCheck_cons_of rowEntry2477_ok
    (rowTableCheck_cons_of rowEntry2503_ok
    (rowTableCheck_cons_of rowEntry2521_ok
    (rowTableCheck_cons_of rowEntry2531_ok
    (rowTableCheck_cons_of rowEntry2539_ok
    (rowTableCheck_cons_of rowEntry2543_ok
    (rowTableCheck_cons_of rowEntry2549_ok
    (rowTableCheck_cons_of rowEntry2551_ok
    (rowTableCheck_cons_of rowEntry2557_ok
    (rowTableCheck_cons_of rowEntry2579_ok
    (rowTableCheck_cons_of rowEntry2591_ok
    (rowTableCheck_cons_of rowEntry2593_ok
    (rowTableCheck_cons_of rowEntry2609_ok
    (rowTableCheck_cons_of rowEntry2617_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))))

end OddPerfect.SixData
