import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 2143 to 2371 (28 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 2143`. -/
def rowEntry2143 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2143,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 244303, 0), (31, 1, 0), (37, 1, 0), (41, 8573, 0), (43, 8573, 0), (47, 1, 0),
    (53, 8573, 0), (59, 244303, 0), (61, 1, 0), (67, 8573, 0), (71, 1, 0), (73, 8573, 0),
    (79, 1, 0), (83, 1, 0), (89, 137153, 0), (97, 1, 0), (2143, 8573, 0), (8573, 137153, 0)],
    [
    (2143, 8573)])

/-- The entry at `l = 2143` passes the row test (kernel evaluation). -/
theorem rowEntry2143_ok : rowTableCheck (2 ^ 50) [rowEntry2143] = true := by decide +kernel

/-- Rows and edges at `l = 2153`. -/
def rowEntry2153 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2153,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1001338771, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 12919, 0), (73, 1, 0), (79, 1, 0),
    (83, 12919, 0), (89, 1, 0), (97, 12919, 0), (2153, 77509, 0), (77509, 1, 0)],
    [
    (2153, 77509)])

/-- The entry at `l = 2153` passes the row test (kernel evaluation). -/
theorem rowEntry2153_ok : rowTableCheck (2 ^ 50) [rowEntry2153] = true := by decide +kernel

/-- Rows and edges at `l = 2161`. -/
def rowEntry2161 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2161,
    [
    (3, 1, 0), (5, 1, 0), (7, 12967, 0), (11, 1, 0), (13, 1, 0), (17, 12967, 0), (19, 1, 0),
    (23, 1, 0), (29, 25933, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 25933, 0), (47, 1, 0),
    (53, 25933, 0), (59, 1, 0), (61, 1, 0), (67, 25933, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 25933, 0), (97, 1, 0), (2161, 12967, 0), (12967, 1, 0)],
    [
    (2161, 12967)])

/-- The entry at `l = 2161` passes the row test (kernel evaluation). -/
theorem rowEntry2161_ok : rowTableCheck (2 ^ 50) [rowEntry2161] = true := by decide +kernel

/-- Rows and edges at `l = 2179`. -/
def rowEntry2179 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2179,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2179, 374789, 0), (374789, 1, 0)],
    [
    (2179, 374789)])

/-- The entry at `l = 2179` passes the row test (kernel evaluation). -/
theorem rowEntry2179_ok : rowTableCheck (2 ^ 50) [rowEntry2179] = true := by decide +kernel

/-- Rows and edges at `l = 2203`. -/
def rowEntry2203 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2203,
    [
    (3, 582433547, 0), (5, 2038515209, 0), (7, 13219, 0), (11, 2038515209, 0), (13, 1, 0),
    (17, 26437, 0), (19, 894419, 0), (23, 1, 0), (29, 19704944989, 0), (31, 22031, 0),
    (37, 1, 0), (41, 26437, 0), (43, 13219, 0), (47, 1, 0), (53, 1, 0), (59, 22031, 0),
    (61, 1, 0), (67, 1, 0), (71, 349470703, 0), (73, 1, 0), (79, 1, 0), (83, 13219, 0),
    (89, 13219, 0), (97, 26437, 0), (2203, 26437, 0), (22031, 1, 0)],
    [
    (3, 22031)])

/-- The entry at `l = 2203` passes the row test (kernel evaluation). -/
theorem rowEntry2203_ok : rowTableCheck (2 ^ 50) [rowEntry2203] = true := by decide +kernel

/-- Rows and edges at `l = 2207`. -/
def rowEntry2207 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2207,
    [
    (3, 1, 2), (5, 4422829, 0), (7, 1249163, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 229529, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 229529, 0), (97, 1, 0), (2207, 1, 0), (1249163, 1, 0), (4422829, 1, 0)],
    [
    (5, 4422829), (7, 1249163)])

/-- The entry at `l = 2207` passes the row test (kernel evaluation). -/
theorem rowEntry2207_ok : rowTableCheck (2 ^ 50) [rowEntry2207] = true := by decide +kernel

/-- Rows and edges at `l = 2213`. -/
def rowEntry2213 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2213,
    [
    (3, 30983, 0), (5, 1, 0), (7, 1, 0), (11, 30983, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 53113, 0), (37, 1, 0), (41, 53113, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 30983, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2213, 1, 0), (30983, 1, 0)],
    [
    (3, 30983)])

/-- The entry at `l = 2213` passes the row test (kernel evaluation). -/
theorem rowEntry2213_ok : rowTableCheck (2 ^ 50) [rowEntry2213] = true := by decide +kernel

/-- Rows and edges at `l = 2221`. -/
def rowEntry2221 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2221,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 13327, 0), (13, 568577, 0), (17, 13327, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 13327, 0), (43, 1, 0), (47, 1, 0),
    (53, 13327, 0), (59, 13327, 0), (61, 1, 0), (67, 13327, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 568577, 0), (97, 1, 0), (2221, 13327, 0), (13327, 1, 0)],
    [
    (2221, 13327)])

/-- The entry at `l = 2221` passes the row test (kernel evaluation). -/
theorem rowEntry2221_ok : rowTableCheck (2 ^ 50) [rowEntry2221] = true := by decide +kernel

/-- Rows and edges at `l = 2237`. -/
def rowEntry2237 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2237,
    [
    (3, 107377, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 107377, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 31319, 0), (97, 31319, 0), (2237, 1, 0), (107377, 1, 0)],
    [
    (3, 107377)])

/-- The entry at `l = 2237` passes the row test (kernel evaluation). -/
theorem rowEntry2237_ok : rowTableCheck (2 ^ 50) [rowEntry2237] = true := by decide +kernel

/-- Rows and edges at `l = 2239`. -/
def rowEntry2239 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2239,
    [
    (3, 1, 2), (5, 1, 2), (7, 22391, 0), (11, 1, 0), (13, 1, 0), (17, 107473, 0), (19, 1, 0),
    (23, 1, 0), (29, 197033, 0), (31, 89561, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 22391, 0), (53, 3116689, 0), (59, 1, 0), (61, 1, 0), (67, 22391, 0), (71, 3291331, 0),
    (73, 1, 0), (79, 26406767, 0), (83, 1, 0), (89, 77294759, 0), (97, 1, 0), (2239, 1, 0),
    (22391, 1, 0), (89561, 1, 0), (107473, 22391, 0), (197033, 1, 0), (3116689, 1, 0),
    (3291331, 22391, 0), (26406767, 1, 0), (77294759, 1, 0)],
    [
    (7, 22391), (17, 107473), (29, 197033), (31, 89561), (47, 22391), (53, 3116689), (67, 22391),
    (71, 3291331), (79, 26406767), (89, 77294759)])

/-- The entry at `l = 2239` passes the row test (kernel evaluation). -/
theorem rowEntry2239_ok : rowTableCheck (2 ^ 50) [rowEntry2239] = true := by decide +kernel

/-- Rows and edges at `l = 2243`. -/
def rowEntry2243 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2243,
    [
    (3, 1, 2), (5, 1493839, 0), (7, 1, 2), (11, 1, 0), (13, 94207, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 3714409, 0), (37, 134581, 0), (41, 1, 0), (43, 919631, 0),
    (47, 139067, 0), (53, 1, 0), (59, 1, 0), (61, 139067, 0), (67, 314021, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 134581, 0), (89, 1, 0), (97, 1, 0), (2243, 1, 0), (94207, 1, 0),
    (134581, 1, 0), (139067, 1, 0), (314021, 80749, 0), (919631, 1, 0), (1493839, 1, 0),
    (3714409, 80749, 0)],
    [
    (5, 1493839), (13, 94207), (31, 3714409), (37, 134581), (43, 919631), (47, 139067),
    (61, 139067), (67, 314021), (83, 134581)])

/-- The entry at `l = 2243` passes the row test (kernel evaluation). -/
theorem rowEntry2243_ok : rowTableCheck (2 ^ 50) [rowEntry2243] = true := by decide +kernel

/-- Rows and edges at `l = 2251`. -/
def rowEntry2251 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2251,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 22511, 0), (43, 22511, 0), (47, 1, 0), (53, 1, 0),
    (59, 22511, 0), (61, 1, 0), (67, 1, 0), (71, 36017, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2251, 1188529, 0), (1188529, 36017, 0)],
    [
    (2251, 1188529)])

/-- The entry at `l = 2251` passes the row test (kernel evaluation). -/
theorem rowEntry2251_ok : rowTableCheck (2 ^ 50) [rowEntry2251] = true := by decide +kernel

/-- Rows and edges at `l = 2267`. -/
def rowEntry2267 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2267,
    [
    (3, 1, 2), (5, 1, 2), (7, 2672534563, 0), (11, 54409, 0), (13, 1, 0), (17, 154157, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 58943, 0), (37, 1, 0), (41, 1, 0), (43, 761713, 0),
    (47, 1, 0), (53, 20062951, 0), (59, 45341, 0), (61, 1, 0), (67, 2672534563, 0),
    (71, 58943, 0), (73, 1, 0), (79, 1, 0), (83, 8387528213, 0), (89, 1, 0), (97, 58943, 0),
    (2267, 1, 0), (45341, 1, 0), (54409, 1, 0), (58943, 1, 0), (154157, 1, 0), (761713, 1, 0),
    (20062951, 1, 0)],
    [
    (7, 45341), (17, 154157), (31, 58943), (43, 761713), (53, 20062951), (59, 45341),
    (67, 45341), (71, 58943), (83, 54409), (97, 58943)])

/-- The entry at `l = 2267` passes the row test (kernel evaluation). -/
theorem rowEntry2267_ok : rowTableCheck (2 ^ 50) [rowEntry2267] = true := by decide +kernel

/-- Rows and edges at `l = 2269`. -/
def rowEntry2269 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2269,
    [
    (3, 1, 0), (5, 22691, 0), (7, 1, 0), (11, 1, 0), (13, 49919, 0), (17, 22691, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 68071, 0), (47, 1, 0),
    (53, 1, 0), (59, 68071, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1544599061, 0),
    (79, 49919, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2269, 4978187, 0), (4978187, 1, 0)],
    [
    (2269, 4978187)])

/-- The entry at `l = 2269` passes the row test (kernel evaluation). -/
theorem rowEntry2269_ok : rowTableCheck (2 ^ 50) [rowEntry2269] = true := by decide +kernel

/-- Rows and edges at `l = 2273`. -/
def rowEntry2273 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2273,
    [
    (3, 4547, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 4547, 0), (17, 4547, 0), (19, 1, 0),
    (23, 1, 0), (29, 4547, 0), (31, 4547, 0), (37, 4547, 0), (41, 4547, 0), (43, 4547, 0),
    (47, 4547, 0), (53, 4547, 0), (59, 1, 0), (61, 1, 0), (67, 4547, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 4547, 0), (97, 4547, 0), (2273, 4547, 0), (4547, 1, 0)],
    [
    (3, 4547)])

/-- The entry at `l = 2273` passes the row test (kernel evaluation). -/
theorem rowEntry2273_ok : rowTableCheck (2 ^ 50) [rowEntry2273] = true := by decide +kernel

/-- Rows and edges at `l = 2281`. -/
def rowEntry2281 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2281,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 22811, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 13687, 0), (31, 1, 0), (37, 1, 0), (41, 141230373191, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 13687, 0), (61, 1067509, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 3017872489, 0), (2281, 36497, 0), (36497, 1, 0)],
    [
    (2281, 36497)])

/-- The entry at `l = 2281` passes the row test (kernel evaluation). -/
theorem rowEntry2281_ok : rowTableCheck (2 ^ 50) [rowEntry2281] = true := by decide +kernel

/-- Rows and edges at `l = 2287`. -/
def rowEntry2287 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2287,
    [
    (3, 1, 2), (5, 1, 2), (7, 13723, 0), (11, 1, 0), (13, 1, 0), (17, 13723, 0), (19, 571751, 0),
    (23, 1, 0), (29, 92458837, 0), (31, 13723, 0), (37, 13723, 0), (41, 1, 0), (43, 1024577, 0),
    (47, 13723, 0), (53, 1, 0), (59, 1, 0), (61, 22871, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 13723, 0), (83, 1, 0), (89, 1, 0), (97, 1646641, 0), (2287, 1, 0), (13723, 22871, 0),
    (22871, 1, 0), (571751, 13723, 0), (1024577, 1, 0), (1646641, 1, 0), (92458837, 1, 0)],
    [
    (7, 13723), (17, 13723), (19, 571751), (29, 92458837), (31, 13723), (37, 13723),
    (43, 1024577), (47, 13723), (61, 22871), (79, 13723), (97, 1646641)])

/-- The entry at `l = 2287` passes the row test (kernel evaluation). -/
theorem rowEntry2287_ok : rowTableCheck (2 ^ 50) [rowEntry2287] = true := by decide +kernel

/-- Rows and edges at `l = 2293`. -/
def rowEntry2293 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2293,
    [
    (3, 1, 0), (5, 13759, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 13759, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 9173, 0), (41, 1, 0), (43, 126211307, 0),
    (47, 9173, 0), (53, 1, 0), (59, 9173, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 9173, 0),
    (79, 9173, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2293, 9173, 0), (9173, 1, 0)],
    [
    (2293, 9173)])

/-- The entry at `l = 2293` passes the row test (kernel evaluation). -/
theorem rowEntry2293_ok : rowTableCheck (2 ^ 50) [rowEntry2293] = true := by decide +kernel

/-- Rows and edges at `l = 2297`. -/
def rowEntry2297 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2297,
    [
    (3, 59723, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2297, 1, 0), (59723, 1, 0)],
    [
    (3, 59723)])

/-- The entry at `l = 2297` passes the row test (kernel evaluation). -/
theorem rowEntry2297_ok : rowTableCheck (2 ^ 50) [rowEntry2297] = true := by decide +kernel

/-- Rows and edges at `l = 2309`. -/
def rowEntry2309 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2309,
    [
    (3, 1, 0), (5, 46181, 0), (7, 1, 0), (11, 1, 0), (13, 32327, 0), (17, 1, 0), (19, 46181, 0),
    (23, 143159, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 32327, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 32327, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2309, 143159, 0), (143159, 1, 0)],
    [
    (2309, 143159)])

/-- The entry at `l = 2309` passes the row test (kernel evaluation). -/
theorem rowEntry2309_ok : rowTableCheck (2 ^ 50) [rowEntry2309] = true := by decide +kernel

/-- Rows and edges at `l = 2311`. -/
def rowEntry2311 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2311,
    [
    (3, 1, 0), (5, 2491259, 0), (7, 1, 2), (11, 1525261, 0), (13, 1, 2), (17, 1, 0),
    (19, 10052851, 0), (23, 1, 0), (29, 161771, 0), (31, 4298461, 0), (37, 64709, 0), (41, 1, 0),
    (43, 27733, 0), (47, 1, 0), (53, 1, 0), (59, 318919, 0), (61, 27733, 0), (67, 64709, 0),
    (71, 161771, 0), (73, 1, 0), (79, 1053817, 0), (83, 1, 0), (89, 1, 0), (97, 91279879, 0),
    (2311, 1, 0), (27733, 1, 0), (64709, 27733, 0), (161771, 1, 0), (318919, 64709, 0),
    (1053817, 1, 0), (1525261, 1, 0), (2491259, 1, 0), (4298461, 1, 0), (10052851, 1, 0),
    (91279879, 27733, 0)],
    [
    (5, 2491259), (11, 1525261), (19, 10052851), (29, 161771), (31, 4298461), (37, 64709),
    (43, 27733), (59, 318919), (61, 27733), (67, 64709), (71, 161771), (79, 1053817),
    (97, 91279879)])

/-- The entry at `l = 2311` passes the row test (kernel evaluation). -/
theorem rowEntry2311_ok : rowTableCheck (2 ^ 50) [rowEntry2311] = true := by decide +kernel

/-- Rows and edges at `l = 2333`. -/
def rowEntry2333 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2333,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 13999, 0),
    (23, 1, 0), (29, 102653, 0), (31, 27997, 0), (37, 27997, 0), (41, 13999, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 242633, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 242633, 0),
    (79, 27997, 0), (83, 1, 0), (89, 1, 0), (97, 102653, 0), (2333, 13999, 0), (13999, 1, 0)],
    [
    (2333, 13999)])

/-- The entry at `l = 2333` passes the row test (kernel evaluation). -/
theorem rowEntry2333_ok : rowTableCheck (2 ^ 50) [rowEntry2333] = true := by decide +kernel

/-- Rows and edges at `l = 2339`. -/
def rowEntry2339 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2339,
    [
    (3, 4679, 0), (5, 4679, 0), (7, 87558127, 0), (11, 1, 0), (13, 4679, 0), (17, 853650797, 0),
    (19, 1, 0), (23, 4679, 0), (29, 1, 0), (31, 87558127, 0), (37, 3414055859, 0),
    (41, 415883557, 0), (43, 1, 0), (47, 4679, 0), (53, 4679, 0), (59, 4679, 0), (61, 28069, 0),
    (67, 88883, 0), (71, 18713, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 28069, 0),
    (97, 28069, 0), (2339, 18713, 0), (4679, 1, 0)],
    [
    (3, 4679)])

/-- The entry at `l = 2339` passes the row test (kernel evaluation). -/
theorem rowEntry2339_ok : rowTableCheck (2 ^ 50) [rowEntry2339] = true := by decide +kernel

/-- Rows and edges at `l = 2341`. -/
def rowEntry2341 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2341,
    [
    (3, 1, 0), (5, 1, 0), (7, 42139, 0), (11, 1, 0), (13, 1, 0), (17, 107687, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 42139, 0), (47, 1, 0),
    (53, 107687, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 42139, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2341, 24819283, 0), (24819283, 1, 0)],
    [
    (2341, 24819283)])

/-- The entry at `l = 2341` passes the row test (kernel evaluation). -/
theorem rowEntry2341_ok : rowTableCheck (2 ^ 50) [rowEntry2341] = true := by decide +kernel

/-- Rows and edges at `l = 2347`. -/
def rowEntry2347 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2347,
    [
    (3, 1, 0), (5, 1, 0), (7, 65717, 0), (11, 1, 0), (13, 14083, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 14083, 0), (59, 1, 0), (61, 1, 0), (67, 14083, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 14083, 0), (97, 14083, 0), (2347, 600833, 0), (600833, 65717, 0)],
    [
    (2347, 600833)])

/-- The entry at `l = 2347` passes the row test (kernel evaluation). -/
theorem rowEntry2347_ok : rowTableCheck (2 ^ 50) [rowEntry2347] = true := by decide +kernel

/-- Rows and edges at `l = 2351`. -/
def rowEntry2351 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2351,
    [
    (3, 4703, 0), (5, 1, 0), (7, 4703, 0), (11, 4703, 0), (13, 4703, 0), (17, 1, 0),
    (19, 4703, 0), (23, 4703, 0), (29, 21524977156019, 0), (31, 1525836617, 0),
    (37, 66345221, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 14107, 0), (59, 66345221, 0),
    (61, 1, 0), (67, 4703, 0), (71, 4703, 0), (73, 1, 0), (79, 1, 0), (83, 4703, 0), (89, 1, 0),
    (97, 4703, 0), (2351, 1, 0), (4703, 1, 0)],
    [
    (3, 4703)])

/-- The entry at `l = 2351` passes the row test (kernel evaluation). -/
theorem rowEntry2351_ok : rowTableCheck (2 ^ 50) [rowEntry2351] = true := by decide +kernel

/-- Rows and edges at `l = 2357`. -/
def rowEntry2357 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2357,
    [
    (3, 1, 0), (5, 1, 0), (7, 14143, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 14143, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 14143, 0), (67, 1, 0), (71, 14143, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2357, 14143, 0), (14143, 1, 0)],
    [
    (2357, 14143)])

/-- The entry at `l = 2357` passes the row test (kernel evaluation). -/
theorem rowEntry2357_ok : rowTableCheck (2 ^ 50) [rowEntry2357] = true := by decide +kernel

/-- Rows and edges at `l = 2371`. -/
def rowEntry2371 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2371,
    [
    (3, 137519, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 137519, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2371, 1, 0), (137519, 1, 0)],
    [
    (3, 137519)])

/-- The entry at `l = 2371` passes the row test (kernel evaluation). -/
theorem rowEntry2371_ok : rowTableCheck (2 ^ 50) [rowEntry2371] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable10 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry2143, rowEntry2153, rowEntry2161, rowEntry2179, rowEntry2203, rowEntry2207,
    rowEntry2213, rowEntry2221, rowEntry2237, rowEntry2239, rowEntry2243, rowEntry2251,
    rowEntry2267, rowEntry2269, rowEntry2273, rowEntry2281, rowEntry2287, rowEntry2293,
    rowEntry2297, rowEntry2309, rowEntry2311, rowEntry2333, rowEntry2339, rowEntry2341,
    rowEntry2347, rowEntry2351, rowEntry2357, rowEntry2371]

/-- Every entry of `rowTable10` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable10_ok : rowTableCheck (2 ^ 50) rowTable10 = true :=
  rowTableCheck_cons_of rowEntry2143_ok
    (rowTableCheck_cons_of rowEntry2153_ok
    (rowTableCheck_cons_of rowEntry2161_ok
    (rowTableCheck_cons_of rowEntry2179_ok
    (rowTableCheck_cons_of rowEntry2203_ok
    (rowTableCheck_cons_of rowEntry2207_ok
    (rowTableCheck_cons_of rowEntry2213_ok
    (rowTableCheck_cons_of rowEntry2221_ok
    (rowTableCheck_cons_of rowEntry2237_ok
    (rowTableCheck_cons_of rowEntry2239_ok
    (rowTableCheck_cons_of rowEntry2243_ok
    (rowTableCheck_cons_of rowEntry2251_ok
    (rowTableCheck_cons_of rowEntry2267_ok
    (rowTableCheck_cons_of rowEntry2269_ok
    (rowTableCheck_cons_of rowEntry2273_ok
    (rowTableCheck_cons_of rowEntry2281_ok
    (rowTableCheck_cons_of rowEntry2287_ok
    (rowTableCheck_cons_of rowEntry2293_ok
    (rowTableCheck_cons_of rowEntry2297_ok
    (rowTableCheck_cons_of rowEntry2309_ok
    (rowTableCheck_cons_of rowEntry2311_ok
    (rowTableCheck_cons_of rowEntry2333_ok
    (rowTableCheck_cons_of rowEntry2339_ok
    (rowTableCheck_cons_of rowEntry2341_ok
    (rowTableCheck_cons_of rowEntry2347_ok
    (rowTableCheck_cons_of rowEntry2351_ok
    (rowTableCheck_cons_of rowEntry2357_ok
    (rowTableCheck_cons_of rowEntry2371_ok
    (rowTableCheck_nil _))))))))))))))))))))))))))))

end OddPerfect.SixData
