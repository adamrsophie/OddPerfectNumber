import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 2803 to 3049 (29 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 2803`. -/
def rowEntry2803 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2803,
    [
    (3, 1, 0), (5, 1, 0), (7, 33637, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 11213, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 11213, 0), (43, 67273, 0),
    (47, 1, 0), (53, 128939, 0), (59, 128939, 0), (61, 1, 0), (67, 11213, 0), (71, 1, 0),
    (73, 12822727133, 0), (79, 67273, 0), (83, 1, 0), (89, 381209, 0), (97, 33637, 0),
    (2803, 11213, 0), (11213, 1, 0)],
    [
    (2803, 11213)])

/-- The entry at `l = 2803` passes the row test (kernel evaluation). -/
theorem rowEntry2803_ok : rowTableCheck (2 ^ 50) [rowEntry2803] = true := by decide +kernel

/-- Rows and edges at `l = 2819`. -/
def rowEntry2819 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2819,
    [
    (3, 190761731, 0), (5, 5639, 0), (7, 1, 0), (11, 5639, 0), (13, 5639, 0), (17, 1, 0),
    (19, 5639, 0), (23, 1, 0), (29, 5639, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 5639, 0), (53, 1, 0), (59, 190761731, 0), (61, 5639, 0), (67, 5639, 0), (71, 1, 0),
    (73, 5639, 0), (79, 5639, 0), (83, 1, 0), (89, 5639, 0), (97, 33829, 0), (2819, 1, 0),
    (5639, 1, 0)],
    [
    (3, 5639)])

/-- The entry at `l = 2819` passes the row test (kernel evaluation). -/
theorem rowEntry2819_ok : rowTableCheck (2 ^ 50) [rowEntry2819] = true := by decide +kernel

/-- Rows and edges at `l = 2833`. -/
def rowEntry2833 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2833,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 84991, 0), (19, 1, 0),
    (23, 1, 0), (29, 33997, 0), (31, 1, 0), (37, 657257, 0), (41, 33997, 0), (43, 1, 0),
    (47, 232307, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 232307, 0),
    (73, 657257, 0), (79, 1, 0), (83, 84991, 0), (89, 1, 0), (97, 33997, 0), (2833, 84991, 0),
    (84991, 1, 0)],
    [
    (2833, 84991)])

/-- The entry at `l = 2833` passes the row test (kernel evaluation). -/
theorem rowEntry2833_ok : rowTableCheck (2 ^ 50) [rowEntry2833] = true := by decide +kernel

/-- Rows and edges at `l = 2837`. -/
def rowEntry2837 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2837,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 22697, 0), (17, 192917, 0), (19, 22697, 0),
    (23, 1, 0), (29, 192917, 0), (31, 22697, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 22697, 0), (97, 1, 0), (2837, 32568761, 0), (32568761, 1, 0)],
    [
    (2837, 32568761)])

/-- The entry at `l = 2837` passes the row test (kernel evaluation). -/
theorem rowEntry2837_ok : rowTableCheck (2 ^ 50) [rowEntry2837] = true := by decide +kernel

/-- Rows and edges at `l = 2843`. -/
def rowEntry2843 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2843,
    [
    (3, 27196139, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2843, 1, 0), (27196139, 1, 0)],
    [
    (3, 27196139)])

/-- The entry at `l = 2843` passes the row test (kernel evaluation). -/
theorem rowEntry2843_ok : rowTableCheck (2 ^ 50) [rowEntry2843] = true := by decide +kernel

/-- Rows and edges at `l = 2851`. -/
def rowEntry2851 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2851,
    [
    (3, 1, 0), (5, 1, 0), (7, 17107, 0), (11, 1, 0), (13, 585281791, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 585281791, 0), (37, 1, 0), (41, 17107, 0), (43, 1, 0),
    (47, 17107, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 17107, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 17107, 0), (2851, 3694897, 0), (3694897, 1, 0)],
    [
    (2851, 3694897)])

/-- The entry at `l = 2851` passes the row test (kernel evaluation). -/
theorem rowEntry2851_ok : rowTableCheck (2 ^ 50) [rowEntry2851] = true := by decide +kernel

/-- Rows and edges at `l = 2857`. -/
def rowEntry2857 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2857,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2857, 91481141, 0), (91481141, 1, 0)],
    [
    (2857, 91481141)])

/-- The entry at `l = 2857` passes the row test (kernel evaluation). -/
theorem rowEntry2857_ok : rowTableCheck (2 ^ 50) [rowEntry2857] = true := by decide +kernel

/-- Rows and edges at `l = 2861`. -/
def rowEntry2861 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2861,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 17167, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 17167, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 17167, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 17167, 0), (2861, 17167, 0), (17167, 1, 0)],
    [
    (2861, 17167)])

/-- The entry at `l = 2861` passes the row test (kernel evaluation). -/
theorem rowEntry2861_ok : rowTableCheck (2 ^ 50) [rowEntry2861] = true := by decide +kernel

/-- Rows and edges at `l = 2879`. -/
def rowEntry2879 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2879,
    [
    (3, 2314717, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 783089, 0),
    (19, 282143, 0), (23, 1, 0), (29, 1, 0), (31, 282143, 0), (37, 783089, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2879, 1, 0), (2314717, 1, 0)],
    [
    (3, 2314717)])

/-- The entry at `l = 2879` passes the row test (kernel evaluation). -/
theorem rowEntry2879_ok : rowTableCheck (2 ^ 50) [rowEntry2879] = true := by decide +kernel

/-- Rows and edges at `l = 2887`. -/
def rowEntry2887 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2887,
    [
    (3, 1, 0), (5, 11549, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 11549, 0),
    (23, 1, 0), (29, 11549, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 11549, 0),
    (47, 11549, 0), (53, 1, 0), (59, 1, 0), (61, 11549, 0), (67, 11549, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 11549, 0), (2887, 11549, 0),
    (11549, 1, 0)],
    [
    (2887, 11549)])

/-- The entry at `l = 2887` passes the row test (kernel evaluation). -/
theorem rowEntry2887_ok : rowTableCheck (2 ^ 50) [rowEntry2887] = true := by decide +kernel

/-- Rows and edges at `l = 2897`. -/
def rowEntry2897 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2897,
    [
    (3, 40559, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 52147, 0), (31, 17383, 0), (37, 17383, 0), (41, 1, 0), (43, 1, 0),
    (47, 40559, 0), (53, 1, 0), (59, 17383, 0), (61, 1, 0), (67, 1, 0), (71, 24775509023, 0),
    (73, 475109, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2897, 705037097, 0),
    (17383, 1, 0)],
    [
    (2897, 17383)])

/-- The entry at `l = 2897` passes the row test (kernel evaluation). -/
theorem rowEntry2897_ok : rowTableCheck (2 ^ 50) [rowEntry2897] = true := by decide +kernel

/-- Rows and edges at `l = 2903`. -/
def rowEntry2903 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2903,
    [
    (3, 5807, 0), (5, 1, 0), (7, 17419, 0), (11, 5807, 0), (13, 5807, 0), (17, 191599, 0),
    (19, 1112615393, 0), (23, 5807, 0), (29, 3978427963, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 5807, 0), (47, 3978427963, 0), (53, 1, 0), (59, 1, 0), (61, 101152133, 0),
    (67, 101152133, 0), (71, 5807, 0), (73, 1, 0), (79, 1, 0), (83, 5807, 0), (89, 5807, 0),
    (97, 1, 0), (2903, 1, 0), (5807, 1, 0)],
    [
    (3, 5807)])

/-- The entry at `l = 2903` passes the row test (kernel evaluation). -/
theorem rowEntry2903_ok : rowTableCheck (2 ^ 50) [rowEntry2903] = true := by decide +kernel

/-- Rows and edges at `l = 2909`. -/
def rowEntry2909 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2909,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 610891, 0), (19, 1, 0),
    (23, 145451, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 610891, 0), (73, 1, 0), (79, 680707, 0),
    (83, 1, 0), (89, 1, 0), (97, 145451, 0), (2909, 87128453879, 0), (127997, 1, 0)],
    [
    (2909, 127997)])

/-- The entry at `l = 2909` passes the row test (kernel evaluation). -/
theorem rowEntry2909_ok : rowTableCheck (2 ^ 50) [rowEntry2909] = true := by decide +kernel

/-- Rows and edges at `l = 2917`. -/
def rowEntry2917 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2917,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (2917, 396713, 0), (396713, 1, 0)],
    [
    (2917, 396713)])

/-- The entry at `l = 2917` passes the row test (kernel evaluation). -/
theorem rowEntry2917_ok : rowTableCheck (2 ^ 50) [rowEntry2917] = true := by decide +kernel

/-- Rows and edges at `l = 2927`. -/
def rowEntry2927 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2927,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 23417, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 23417, 0), (61, 1, 0), (67, 1, 0), (71, 70249, 0), (73, 1, 0),
    (79, 70249, 0), (83, 23417, 0), (89, 1, 0), (97, 1, 0), (2927, 23417, 0), (23417, 1, 0)],
    [
    (2927, 23417)])

/-- The entry at `l = 2927` passes the row test (kernel evaluation). -/
theorem rowEntry2927_ok : rowTableCheck (2 ^ 50) [rowEntry2927] = true := by decide +kernel

/-- Rows and edges at `l = 2939`. -/
def rowEntry2939 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2939,
    [
    (3, 5879, 0), (5, 5879, 0), (7, 5879, 0), (11, 1, 0), (13, 5879, 0), (17, 1, 0),
    (19, 5879, 0), (23, 5879, 0), (29, 1, 0), (31, 1, 0), (37, 5879, 0), (41, 5879, 0),
    (43, 1, 0), (47, 1, 0), (53, 5879, 0), (59, 5879, 0), (61, 1, 0), (67, 5879, 0), (71, 1, 0),
    (73, 1, 0), (79, 5879, 0), (83, 1, 0), (89, 5879, 0), (97, 1, 0), (2939, 70537, 0),
    (5879, 70537, 0)],
    [
    (3, 5879)])

/-- The entry at `l = 2939` passes the row test (kernel evaluation). -/
theorem rowEntry2939_ok : rowTableCheck (2 ^ 50) [rowEntry2939] = true := by decide +kernel

/-- Rows and edges at `l = 2953`. -/
def rowEntry2953 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2953,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 11813, 0), (17, 11813, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1813968841, 0), (37, 35437, 0), (41, 11813, 0), (43, 11813, 0),
    (47, 153557, 0), (53, 1, 0), (59, 1, 0), (61, 35437, 0), (67, 11813, 0), (71, 11813, 0),
    (73, 1, 0), (79, 418617281, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2953, 11813, 0),
    (11813, 1, 0)],
    [
    (2953, 11813)])

/-- The entry at `l = 2953` passes the row test (kernel evaluation). -/
theorem rowEntry2953_ok : rowTableCheck (2 ^ 50) [rowEntry2953] = true := by decide +kernel

/-- Rows and edges at `l = 2957`. -/
def rowEntry2957 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2957,
    [
    (3, 1, 0), (5, 2448378259, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 41399, 0), (31, 218819, 0), (37, 218819, 0), (41, 1, 0), (43, 1, 0),
    (47, 41399, 0), (53, 2448378259, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 41399, 0), (79, 218819, 0), (83, 70969, 0), (89, 1, 0), (97, 70969, 0),
    (2957, 59141, 0), (59141, 1, 0)],
    [
    (2957, 59141)])

/-- The entry at `l = 2957` passes the row test (kernel evaluation). -/
theorem rowEntry2957_ok : rowTableCheck (2 ^ 50) [rowEntry2957] = true := by decide +kernel

/-- Rows and edges at `l = 2963`. -/
def rowEntry2963 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2963,
    [
    (3, 632227163, 0), (5, 1, 0), (7, 5927, 0), (11, 1, 0), (13, 5927, 0), (17, 1, 0),
    (19, 5927, 0), (23, 1, 0), (29, 1, 0), (31, 4249937569, 0), (37, 5927, 0), (41, 5927, 0),
    (43, 1, 0), (47, 5927, 0), (53, 5927, 0), (59, 1, 0), (61, 1, 0), (67, 5927, 0),
    (71, 5927, 0), (73, 717047, 0), (79, 1, 0), (83, 5927, 0), (89, 5927, 0), (97, 1, 0),
    (2963, 106669, 0), (5927, 1, 0)],
    [
    (3, 5927)])

/-- The entry at `l = 2963` passes the row test (kernel evaluation). -/
theorem rowEntry2963_ok : rowTableCheck (2 ^ 50) [rowEntry2963] = true := by decide +kernel

/-- Rows and edges at `l = 2969`. -/
def rowEntry2969 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2969,
    [
    (3, 5939, 0), (5, 5939, 0), (7, 5939, 0), (11, 5939, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 5939, 0), (29, 5939, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 5939, 0),
    (47, 23753, 0), (53, 1, 0), (59, 5939, 0), (61, 13647863573, 0), (67, 141069067, 0),
    (71, 13647863573, 0), (73, 1, 0), (79, 5939, 0), (83, 5939, 0), (89, 1, 0), (97, 5939, 0),
    (2969, 5939, 0), (5939, 1, 0)],
    [
    (3, 5939)])

/-- The entry at `l = 2969` passes the row test (kernel evaluation). -/
theorem rowEntry2969_ok : rowTableCheck (2 ^ 50) [rowEntry2969] = true := by decide +kernel

/-- Rows and edges at `l = 2971`. -/
def rowEntry2971 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2971,
    [
    (3, 1, 0), (5, 5490409, 0), (7, 17827, 0), (11, 94525337, 0), (13, 1, 0), (17, 1, 0),
    (19, 831881, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 17827, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 17827, 0), (71, 1, 0), (73, 1, 0),
    (79, 831881, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (2971, 1, 0), (17827, 1, 0),
    (5490409, 1, 0), (94525337, 17827, 0)],
    [
    (5, 5490409), (7, 17827), (11, 94525337)])

/-- The entry at `l = 2971` passes the row test (kernel evaluation). -/
theorem rowEntry2971_ok : rowTableCheck (2 ^ 50) [rowEntry2971] = true := by decide +kernel

/-- Rows and edges at `l = 2999`. -/
def rowEntry2999 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (2999,
    [
    (3, 1, 0), (5, 1, 0), (7, 23993, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 59981, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 59981, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (2999, 23993, 0), (23993, 1, 0)],
    [
    (2999, 23993)])

/-- The entry at `l = 2999` passes the row test (kernel evaluation). -/
theorem rowEntry2999_ok : rowTableCheck (2 ^ 50) [rowEntry2999] = true := by decide +kernel

/-- Rows and edges at `l = 3001`. -/
def rowEntry3001 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3001,
    [
    (3, 1, 2), (5, 210071, 0), (7, 1, 2), (11, 1, 0), (13, 36013, 0), (17, 1, 0),
    (19, 2430811, 0), (23, 108037, 0), (29, 6500167, 0), (31, 1, 0), (37, 1, 0), (41, 30011, 0),
    (43, 1, 0), (47, 1, 0), (53, 30011, 0), (59, 738247, 0), (61, 5791931, 0), (67, 1326443, 0),
    (71, 1, 0), (73, 30011, 0), (79, 1, 0), (83, 624209, 0), (89, 30011, 0), (97, 1, 0),
    (3001, 1, 0), (30011, 1, 0), (36013, 1, 0), (108037, 30011, 0), (210071, 1, 0),
    (624209, 1, 0), (738247, 1, 0), (1326443, 1, 0), (2430811, 1, 0), (5791931, 1, 0),
    (6500167, 1, 0)],
    [
    (5, 210071), (13, 36013), (19, 2430811), (23, 108037), (29, 6500167), (41, 30011),
    (53, 30011), (59, 738247), (61, 5791931), (67, 1326443), (73, 30011), (83, 624209),
    (89, 30011)])

/-- The entry at `l = 3001` passes the row test (kernel evaluation). -/
theorem rowEntry3001_ok : rowTableCheck (2 ^ 50) [rowEntry3001] = true := by decide +kernel

/-- Rows and edges at `l = 3011`. -/
def rowEntry3011 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3011,
    [
    (3, 1, 2), (5, 7738271, 0), (7, 1, 2), (11, 2348581, 0), (13, 1, 0), (17, 204749, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 114419, 0), (37, 379387, 0), (41, 150551, 0),
    (43, 26472713, 0), (47, 1180313, 0), (53, 1, 0), (59, 831037, 0), (61, 1, 0), (67, 1, 0),
    (71, 150551, 0), (73, 1, 0), (79, 96353, 0), (83, 3944411, 0), (89, 379387, 0), (97, 1, 0),
    (3011, 1, 0), (96353, 1, 0), (114419, 1, 0), (150551, 1, 0), (204749, 1, 0), (379387, 1, 0),
    (831037, 1, 0), (1180313, 1, 0), (2348581, 114419, 0), (3944411, 1, 0), (7738271, 1, 0),
    (26472713, 1, 0)],
    [
    (5, 7738271), (11, 2348581), (17, 204749), (31, 114419), (37, 379387), (41, 150551),
    (43, 26472713), (47, 1180313), (59, 831037), (71, 150551), (79, 96353), (83, 3944411),
    (89, 379387)])

/-- The entry at `l = 3011` passes the row test (kernel evaluation). -/
theorem rowEntry3011_ok : rowTableCheck (2 ^ 50) [rowEntry3011] = true := by decide +kernel

/-- Rows and edges at `l = 3019`. -/
def rowEntry3019 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3019,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 36229, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 36229, 0),
    (89, 1, 0), (97, 1, 0), (3019, 36229, 0), (36229, 1, 0)],
    [
    (3019, 36229)])

/-- The entry at `l = 3019` passes the row test (kernel evaluation). -/
theorem rowEntry3019_ok : rowTableCheck (2 ^ 50) [rowEntry3019] = true := by decide +kernel

/-- Rows and edges at `l = 3023`. -/
def rowEntry3023 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3023,
    [
    (3, 6047, 0), (5, 1, 0), (7, 6047, 0), (11, 6047, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 6047, 0), (29, 1, 0), (31, 1, 0), (37, 6047, 0), (41, 6047, 0), (43, 6047, 0),
    (47, 6047, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 6047, 0),
    (79, 6047, 0), (83, 255927181, 0), (89, 6047, 0), (97, 255927181, 0), (3023, 1, 0),
    (6047, 1, 0)],
    [
    (3, 6047)])

/-- The entry at `l = 3023` passes the row test (kernel evaluation). -/
theorem rowEntry3023_ok : rowTableCheck (2 ^ 50) [rowEntry3023] = true := by decide +kernel

/-- Rows and edges at `l = 3037`. -/
def rowEntry3037 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3037,
    [
    (3, 1, 0), (5, 12149, 0), (7, 1, 0), (11, 1, 0), (13, 18223, 0), (17, 1, 0), (19, 1, 0),
    (23, 18223, 0), (29, 1, 0), (31, 12149, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 18223, 0), (67, 1, 0), (71, 12149, 0), (73, 18223, 0),
    (79, 12149, 0), (83, 12149, 0), (89, 12149, 0), (97, 12149, 0), (3037, 12149, 0),
    (12149, 1, 0)],
    [
    (3037, 12149)])

/-- The entry at `l = 3037` passes the row test (kernel evaluation). -/
theorem rowEntry3037_ok : rowTableCheck (2 ^ 50) [rowEntry3037] = true := by decide +kernel

/-- Rows and edges at `l = 3041`. -/
def rowEntry3041 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3041,
    [
    (3, 5326846717, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 24329, 0),
    (19, 24329, 0), (23, 1, 0), (29, 1, 0), (31, 24329, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 145969, 0), (53, 1, 0), (59, 60821, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 24329, 0), (83, 1, 0), (89, 60821, 0), (97, 1, 0), (3041, 1, 0), (36493, 1, 0)],
    [
    (3, 36493)])

/-- The entry at `l = 3041` passes the row test (kernel evaluation). -/
theorem rowEntry3041_ok : rowTableCheck (2 ^ 50) [rowEntry3041] = true := by decide +kernel

/-- Rows and edges at `l = 3049`. -/
def rowEntry3049 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3049,
    [
    (3, 1, 0), (5, 67079, 0), (7, 1, 0), (11, 12197, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 67079, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 67079, 0),
    (47, 371898727, 0), (53, 12197, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 30491, 0), (3049, 12197, 0),
    (12197, 1, 0)],
    [
    (3049, 12197)])

/-- The entry at `l = 3049` passes the row test (kernel evaluation). -/
theorem rowEntry3049_ok : rowTableCheck (2 ^ 50) [rowEntry3049] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable13 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry2803, rowEntry2819, rowEntry2833, rowEntry2837, rowEntry2843, rowEntry2851,
    rowEntry2857, rowEntry2861, rowEntry2879, rowEntry2887, rowEntry2897, rowEntry2903,
    rowEntry2909, rowEntry2917, rowEntry2927, rowEntry2939, rowEntry2953, rowEntry2957,
    rowEntry2963, rowEntry2969, rowEntry2971, rowEntry2999, rowEntry3001, rowEntry3011,
    rowEntry3019, rowEntry3023, rowEntry3037, rowEntry3041, rowEntry3049]

/-- Every entry of `rowTable13` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable13_ok : rowTableCheck (2 ^ 50) rowTable13 = true :=
  rowTableCheck_cons_of rowEntry2803_ok
    (rowTableCheck_cons_of rowEntry2819_ok
    (rowTableCheck_cons_of rowEntry2833_ok
    (rowTableCheck_cons_of rowEntry2837_ok
    (rowTableCheck_cons_of rowEntry2843_ok
    (rowTableCheck_cons_of rowEntry2851_ok
    (rowTableCheck_cons_of rowEntry2857_ok
    (rowTableCheck_cons_of rowEntry2861_ok
    (rowTableCheck_cons_of rowEntry2879_ok
    (rowTableCheck_cons_of rowEntry2887_ok
    (rowTableCheck_cons_of rowEntry2897_ok
    (rowTableCheck_cons_of rowEntry2903_ok
    (rowTableCheck_cons_of rowEntry2909_ok
    (rowTableCheck_cons_of rowEntry2917_ok
    (rowTableCheck_cons_of rowEntry2927_ok
    (rowTableCheck_cons_of rowEntry2939_ok
    (rowTableCheck_cons_of rowEntry2953_ok
    (rowTableCheck_cons_of rowEntry2957_ok
    (rowTableCheck_cons_of rowEntry2963_ok
    (rowTableCheck_cons_of rowEntry2969_ok
    (rowTableCheck_cons_of rowEntry2971_ok
    (rowTableCheck_cons_of rowEntry2999_ok
    (rowTableCheck_cons_of rowEntry3001_ok
    (rowTableCheck_cons_of rowEntry3011_ok
    (rowTableCheck_cons_of rowEntry3019_ok
    (rowTableCheck_cons_of rowEntry3023_ok
    (rowTableCheck_cons_of rowEntry3037_ok
    (rowTableCheck_cons_of rowEntry3041_ok
    (rowTableCheck_cons_of rowEntry3049_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))))

end OddPerfect.SixData
