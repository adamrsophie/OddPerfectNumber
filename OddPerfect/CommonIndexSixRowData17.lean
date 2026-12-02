import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 3727 to 3943 (28 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 3727`. -/
def rowEntry3727 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3727,
    [
    (3, 49099499, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3727, 1, 0), (49099499, 1, 0)],
    [
    (3, 49099499)])

/-- The entry at `l = 3727` passes the row test (kernel evaluation). -/
theorem rowEntry3727_ok : rowTableCheck (2 ^ 50) [rowEntry3727] = true := by decide +kernel

/-- Rows and edges at `l = 3733`. -/
def rowEntry3733 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3733,
    [
    (3, 1, 0), (5, 1, 0), (7, 44797, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 268777, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 268777, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3733, 59729, 0), (59729, 44797, 0)],
    [
    (3733, 59729)])

/-- The entry at `l = 3733` passes the row test (kernel evaluation). -/
theorem rowEntry3733_ok : rowTableCheck (2 ^ 50) [rowEntry3733] = true := by decide +kernel

/-- Rows and edges at `l = 3739`. -/
def rowEntry3739 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3739,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 14957, 0), (47, 1, 0), (53, 14957, 0),
    (59, 1, 0), (61, 1, 0), (67, 14957, 0), (71, 1, 0), (73, 14957, 0), (79, 14957, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3739, 14957, 0), (14957, 1, 0)],
    [
    (3739, 14957)])

/-- The entry at `l = 3739` passes the row test (kernel evaluation). -/
theorem rowEntry3739_ok : rowTableCheck (2 ^ 50) [rowEntry3739] = true := by decide +kernel

/-- Rows and edges at `l = 3761`. -/
def rowEntry3761 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3761,
    [
    (3, 7523, 0), (5, 1, 0), (7, 169771541, 0), (11, 5108255897149, 0), (13, 7523, 0),
    (17, 177506162636419, 0), (19, 7523, 0), (23, 1, 0), (29, 1, 0), (31, 7523, 0),
    (37, 7523, 0), (41, 7523, 0), (43, 1, 0), (47, 1045559, 0), (53, 1, 0), (59, 7523, 0),
    (61, 226359547, 0), (67, 1, 0), (71, 7523, 0), (73, 7523, 0), (79, 1, 0), (83, 7523, 0),
    (89, 169771541, 0), (97, 7523, 0), (3761, 226359547, 0), (7523, 1, 0)],
    [
    (3, 7523)])

/-- The entry at `l = 3761` passes the row test (kernel evaluation). -/
theorem rowEntry3761_ok : rowTableCheck (2 ^ 50) [rowEntry3761] = true := by decide +kernel

/-- Rows and edges at `l = 3767`. -/
def rowEntry3767 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3767,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 113011, 0), (13, 97943, 0), (17, 1, 0),
    (19, 113011, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 11068636373, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 3405812507, 0),
    (67, 30137, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0),
    (3767, 165749, 0), (165749, 1, 0)],
    [
    (3767, 165749)])

/-- The entry at `l = 3767` passes the row test (kernel evaluation). -/
theorem rowEntry3767_ok : rowTableCheck (2 ^ 50) [rowEntry3767] = true := by decide +kernel

/-- Rows and edges at `l = 3769`. -/
def rowEntry3769 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3769,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 568267207, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 226141, 0), (67, 1, 0), (71, 3409527857, 0), (73, 37691, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3769, 15077, 0), (15077, 37691, 0)],
    [
    (3769, 15077)])

/-- The entry at `l = 3769` passes the row test (kernel evaluation). -/
theorem rowEntry3769_ok : rowTableCheck (2 ^ 50) [rowEntry3769] = true := by decide +kernel

/-- Rows and edges at `l = 3779`. -/
def rowEntry3779 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3779,
    [
    (3, 7559, 0), (5, 7559, 0), (7, 7559, 0), (11, 7559, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 914102311, 0), (29, 1, 0), (31, 7559, 0), (37, 7559, 0), (41, 1, 0), (43, 7559, 0),
    (47, 7559, 0), (53, 120929, 0), (59, 1, 0), (61, 914102311, 0), (67, 113371, 0),
    (71, 7559, 0), (73, 1, 0), (79, 7559, 0), (83, 7559, 0), (89, 1, 0), (97, 1, 0),
    (3779, 1, 0), (7559, 113371, 0)],
    [
    (3, 7559)])

/-- The entry at `l = 3779` passes the row test (kernel evaluation). -/
theorem rowEntry3779_ok : rowTableCheck (2 ^ 50) [rowEntry3779] = true := by decide +kernel

/-- Rows and edges at `l = 3793`. -/
def rowEntry3793 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3793,
    [
    (3, 1, 0), (5, 1, 0), (7, 15173, 0), (11, 15173, 0), (13, 1, 0), (17, 15173, 0),
    (19, 15173, 0), (23, 15173, 0), (29, 15173, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 15173, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 15173, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3793, 15173, 0),
    (15173, 1, 0)],
    [
    (3793, 15173)])

/-- The entry at `l = 3793` passes the row test (kernel evaluation). -/
theorem rowEntry3793_ok : rowTableCheck (2 ^ 50) [rowEntry3793] = true := by decide +kernel

/-- Rows and edges at `l = 3797`. -/
def rowEntry3797 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3797,
    [
    (3, 189851, 0), (5, 531581, 0), (7, 12111009923, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 22783, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3797, 1, 0), (189851, 1, 0)],
    [
    (3, 189851)])

/-- The entry at `l = 3797` passes the row test (kernel evaluation). -/
theorem rowEntry3797_ok : rowTableCheck (2 ^ 50) [rowEntry3797] = true := by decide +kernel

/-- Rows and edges at `l = 3803`. -/
def rowEntry3803 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3803,
    [
    (3, 2430078971, 0), (5, 1, 0), (7, 7607, 0), (11, 7607, 0), (13, 1, 0), (17, 4050126547, 0),
    (19, 1, 0), (23, 7607, 0), (29, 7607, 0), (31, 7607, 0), (37, 1, 0), (41, 1, 0),
    (43, 7607, 0), (47, 7607, 0), (53, 7607, 0), (59, 1793631709, 0), (61, 235787, 0),
    (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 2430078971, 0), (89, 7607, 0),
    (97, 1, 0), (3803, 532421, 0), (7607, 1, 0)],
    [
    (3, 7607)])

/-- The entry at `l = 3803` passes the row test (kernel evaluation). -/
theorem rowEntry3803_ok : rowTableCheck (2 ^ 50) [rowEntry3803] = true := by decide +kernel

/-- Rows and edges at `l = 3821`. -/
def rowEntry3821 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3821,
    [
    (3, 7643, 0), (5, 1, 0), (7, 759309121, 0), (11, 1, 0), (13, 759309121, 0), (17, 1, 0),
    (19, 45853, 0), (23, 7643, 0), (29, 7643, 0), (31, 7643, 0), (37, 350454479, 0), (41, 1, 0),
    (43, 7643, 0), (47, 7643, 0), (53, 7643, 0), (59, 7643, 0), (61, 99347, 0), (67, 7643, 0),
    (71, 7643, 0), (73, 45853, 0), (79, 7643, 0), (83, 1, 0), (89, 7643, 0), (97, 1, 0),
    (3821, 7643, 0), (7643, 45853, 0)],
    [
    (3, 7643)])

/-- The entry at `l = 3821` passes the row test (kernel evaluation). -/
theorem rowEntry3821_ok : rowTableCheck (2 ^ 50) [rowEntry3821] = true := by decide +kernel

/-- Rows and edges at `l = 3823`. -/
def rowEntry3823 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3823,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 38231, 0), (29, 1, 0), (31, 1, 0), (37, 38231, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 38231, 0),
    (83, 61169, 0), (89, 1, 0), (97, 1, 0), (3823, 61169, 0), (61169, 1, 0)],
    [
    (3823, 61169)])

/-- The entry at `l = 3823` passes the row test (kernel evaluation). -/
theorem rowEntry3823_ok : rowTableCheck (2 ^ 50) [rowEntry3823] = true := by decide +kernel

/-- Rows and edges at `l = 3833`. -/
def rowEntry3833 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3833,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 0), (11, 4484611, 0), (13, 24722851, 0), (17, 1, 0),
    (19, 252979, 0), (23, 1, 0), (29, 5297207, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 2813423, 0), (59, 1, 0), (61, 40591471, 0), (67, 7635337, 0),
    (71, 8486263, 0), (73, 927587, 0), (79, 98830073, 0), (83, 1, 0), (89, 1, 0),
    (97, 12878881, 0), (3833, 1, 0), (252979, 1, 0), (927587, 1, 0), (2813423, 1, 0),
    (4484611, 1, 0), (5297207, 1, 0), (7635337, 1, 0), (8486263, 1, 0), (12878881, 1, 0),
    (24722851, 1, 0), (40591471, 1, 0), (98830073, 1, 0)],
    [
    (11, 4484611), (13, 24722851), (19, 252979), (29, 5297207), (53, 2813423), (61, 40591471),
    (67, 7635337), (71, 8486263), (73, 927587), (79, 98830073), (97, 12878881)])

/-- The entry at `l = 3833` passes the row test (kernel evaluation). -/
theorem rowEntry3833_ok : rowTableCheck (2 ^ 50) [rowEntry3833] = true := by decide +kernel

/-- Rows and edges at `l = 3847`. -/
def rowEntry3847 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3847,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (3847, 4493297, 0), (4493297, 1, 0)],
    [
    (3847, 4493297)])

/-- The entry at `l = 3847` passes the row test (kernel evaluation). -/
theorem rowEntry3847_ok : rowTableCheck (2 ^ 50) [rowEntry3847] = true := by decide +kernel

/-- Rows and edges at `l = 3851`. -/
def rowEntry3851 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3851,
    [
    (3, 1067920811, 0), (5, 1, 0), (7, 237321727, 0), (11, 1, 0), (13, 30809, 0), (17, 7703, 0),
    (19, 7703, 0), (23, 7703, 0), (29, 1, 0), (31, 7703, 0), (37, 7703, 0), (41, 7703, 0),
    (43, 1, 0), (47, 1, 0), (53, 30809, 0), (59, 7703, 0), (61, 1, 0), (67, 1, 0), (71, 7703, 0),
    (73, 237321727, 0), (79, 1, 0), (83, 7703, 0), (89, 7703, 0), (97, 1, 0), (3851, 138637, 0),
    (7703, 1, 0)],
    [
    (3, 7703)])

/-- The entry at `l = 3851` passes the row test (kernel evaluation). -/
theorem rowEntry3851_ok : rowTableCheck (2 ^ 50) [rowEntry3851] = true := by decide +kernel

/-- Rows and edges at `l = 3853`. -/
def rowEntry3853 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3853,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 46237, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 15413, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 15413, 0), (59, 1, 0), (61, 15413, 0), (67, 1, 0), (71, 15413, 0), (73, 1, 0),
    (79, 15413, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (3853, 712650881, 0), (15413, 1, 0)],
    [
    (3853, 15413)])

/-- The entry at `l = 3853` passes the row test (kernel evaluation). -/
theorem rowEntry3853_ok : rowTableCheck (2 ^ 50) [rowEntry3853] = true := by decide +kernel

/-- Rows and edges at `l = 3863`. -/
def rowEntry3863 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3863,
    [
    (3, 7727, 0), (5, 1, 0), (7, 7727, 0), (11, 54083, 0), (13, 1, 0), (17, 7727, 0),
    (19, 7727, 0), (23, 7727, 0), (29, 7727, 0), (31, 1, 0), (37, 1, 0), (41, 54083, 0),
    (43, 7727, 0), (47, 7727, 0), (53, 7727, 0), (59, 1, 0), (61, 7727, 0), (67, 1, 0),
    (71, 7727, 0), (73, 1, 0), (79, 1, 0), (83, 7727, 0), (89, 7727, 0), (97, 7727, 0),
    (3863, 1, 0), (7727, 1, 0)],
    [
    (3, 7727)])

/-- The entry at `l = 3863` passes the row test (kernel evaluation). -/
theorem rowEntry3863_ok : rowTableCheck (2 ^ 50) [rowEntry3863] = true := by decide +kernel

/-- Rows and edges at `l = 3877`. -/
def rowEntry3877 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3877,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 9227261, 0), (17, 60892163, 0),
    (19, 3838231, 0), (23, 1, 0), (29, 21765479, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 108557, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 155081, 0), (67, 232621, 0),
    (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 77090269, 0), (97, 69964343, 0),
    (3877, 1, 0), (108557, 1, 0), (155081, 1, 0), (232621, 1, 0), (3838231, 1, 0),
    (9227261, 1, 0), (21765479, 155081, 0), (60892163, 1, 0), (69964343, 1, 0), (77090269, 1, 0)],
    [
    (13, 9227261), (17, 60892163), (19, 3838231), (29, 21765479), (43, 108557), (61, 155081),
    (67, 232621), (89, 77090269), (97, 69964343)])

/-- The entry at `l = 3877` passes the row test (kernel evaluation). -/
theorem rowEntry3877_ok : rowTableCheck (2 ^ 50) [rowEntry3877] = true := by decide +kernel

/-- Rows and edges at `l = 3881`. -/
def rowEntry3881 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3881,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 124193, 0), (13, 1, 0), (17, 124193, 0),
    (19, 124193, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 163003, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 163003, 0), (97, 1, 0), (3881, 46573, 0), (46573, 1, 0)],
    [
    (3881, 46573)])

/-- The entry at `l = 3881` passes the row test (kernel evaluation). -/
theorem rowEntry3881_ok : rowTableCheck (2 ^ 50) [rowEntry3881] = true := by decide +kernel

/-- Rows and edges at `l = 3889`. -/
def rowEntry3889 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3889,
    [
    (3, 38891, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 38891, 0), (37, 38891, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 38891, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3889, 1, 0), (38891, 1, 0)],
    [
    (3, 38891)])

/-- The entry at `l = 3889` passes the row test (kernel evaluation). -/
theorem rowEntry3889_ok : rowTableCheck (2 ^ 50) [rowEntry3889] = true := by decide +kernel

/-- Rows and edges at `l = 3907`. -/
def rowEntry3907 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3907,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 70327, 0), (19, 1, 0),
    (23, 15629, 0), (29, 1, 0), (31, 15629, 0), (37, 1, 0), (41, 1, 0), (43, 70327, 0),
    (47, 15629, 0), (53, 1, 0), (59, 1, 0), (61, 15629, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 70327, 0), (83, 15629, 0), (89, 1, 0), (97, 1, 0), (3907, 15629, 0), (15629, 1, 0)],
    [
    (3907, 15629)])

/-- The entry at `l = 3907` passes the row test (kernel evaluation). -/
theorem rowEntry3907_ok : rowTableCheck (2 ^ 50) [rowEntry3907] = true := by decide +kernel

/-- Rows and edges at `l = 3911`. -/
def rowEntry3911 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3911,
    [
    (3, 7823, 0), (5, 1, 0), (7, 1, 0), (11, 7823, 0), (13, 7823, 0), (17, 1, 0), (19, 7823, 0),
    (23, 1, 0), (29, 7823, 0), (31, 7823, 0), (37, 7823, 0), (41, 7823, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 7823, 0), (67, 7823, 0), (71, 7823, 0),
    (73, 7823, 0), (79, 1, 0), (83, 1, 0), (89, 7823, 0), (97, 1, 0), (3911, 1, 0), (7823, 1, 0)],
    [
    (3, 7823)])

/-- The entry at `l = 3911` passes the row test (kernel evaluation). -/
theorem rowEntry3911_ok : rowTableCheck (2 ^ 50) [rowEntry3911] = true := by decide +kernel

/-- Rows and edges at `l = 3917`. -/
def rowEntry3917 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3917,
    [
    (3, 1, 0), (5, 78341, 0), (7, 1, 0), (11, 31337, 0), (13, 78341, 0), (17, 1, 0),
    (19, 117511, 0), (23, 78341, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 78341, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 31337, 0), (3917, 3682442207, 0), (31337, 1, 0)],
    [
    (3917, 31337)])

/-- The entry at `l = 3917` passes the row test (kernel evaluation). -/
theorem rowEntry3917_ok : rowTableCheck (2 ^ 50) [rowEntry3917] = true := by decide +kernel

/-- Rows and edges at `l = 3919`. -/
def rowEntry3919 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3919,
    [
    (3, 1, 0), (5, 39191, 0), (7, 41776541, 0), (11, 1, 0), (13, 1034617, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 39191, 0), (43, 1, 0),
    (47, 39191, 0), (53, 39191, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 203789, 0), (79, 1, 0), (83, 1, 0), (89, 23959676519, 0), (97, 1, 0), (3919, 1, 0),
    (39191, 1, 0), (1034617, 1, 0), (41776541, 117571, 0)],
    [
    (5, 39191), (7, 41776541), (13, 1034617)])

/-- The entry at `l = 3919` passes the row test (kernel evaluation). -/
theorem rowEntry3919_ok : rowTableCheck (2 ^ 50) [rowEntry3919] = true := by decide +kernel

/-- Rows and edges at `l = 3923`. -/
def rowEntry3923 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3923,
    [
    (3, 1, 0), (5, 42329171, 0), (7, 549221, 0), (11, 1, 0), (13, 23539, 0), (17, 1, 0),
    (19, 1, 0), (23, 101999, 0), (29, 23539, 0), (31, 1, 0), (37, 23539, 0), (41, 1, 0),
    (43, 1, 0), (47, 23539, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 101999, 0), (97, 1, 0), (3923, 1, 0), (23539, 1, 0),
    (549221, 1, 0), (42329171, 1, 0)],
    [
    (5, 42329171), (7, 549221), (13, 23539)])

/-- The entry at `l = 3923` passes the row test (kernel evaluation). -/
theorem rowEntry3923_ok : rowTableCheck (2 ^ 50) [rowEntry3923] = true := by decide +kernel

/-- Rows and edges at `l = 3929`. -/
def rowEntry3929 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3929,
    [
    (3, 895813, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3929, 1, 0), (895813, 1, 0)],
    [
    (3, 895813)])

/-- The entry at `l = 3929` passes the row test (kernel evaluation). -/
theorem rowEntry3929_ok : rowTableCheck (2 ^ 50) [rowEntry3929] = true := by decide +kernel

/-- Rows and edges at `l = 3931`. -/
def rowEntry3931 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3931,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 62897, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (3931, 62897, 0), (62897, 1, 0)],
    [
    (3931, 62897)])

/-- The entry at `l = 3931` passes the row test (kernel evaluation). -/
theorem rowEntry3931_ok : rowTableCheck (2 ^ 50) [rowEntry3931] = true := by decide +kernel

/-- Rows and edges at `l = 3943`. -/
def rowEntry3943 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (3943,
    [
    (3, 1, 0), (5, 1, 0), (7, 15773, 0), (11, 331213, 0), (13, 1, 0), (17, 1, 0),
    (19, 331213, 0), (23, 15773, 0), (29, 1, 0), (31, 15773, 0), (37, 1, 0), (41, 1, 0),
    (43, 15773, 0), (47, 15773, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 15773, 0), (89, 1, 0), (97, 1, 0), (3943, 15773, 0),
    (15773, 1, 0)],
    [
    (3943, 15773)])

/-- The entry at `l = 3943` passes the row test (kernel evaluation). -/
theorem rowEntry3943_ok : rowTableCheck (2 ^ 50) [rowEntry3943] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable17 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry3727, rowEntry3733, rowEntry3739, rowEntry3761, rowEntry3767, rowEntry3769,
    rowEntry3779, rowEntry3793, rowEntry3797, rowEntry3803, rowEntry3821, rowEntry3823,
    rowEntry3833, rowEntry3847, rowEntry3851, rowEntry3853, rowEntry3863, rowEntry3877,
    rowEntry3881, rowEntry3889, rowEntry3907, rowEntry3911, rowEntry3917, rowEntry3919,
    rowEntry3923, rowEntry3929, rowEntry3931, rowEntry3943]

/-- Every entry of `rowTable17` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable17_ok : rowTableCheck (2 ^ 50) rowTable17 = true :=
  rowTableCheck_cons_of rowEntry3727_ok
    (rowTableCheck_cons_of rowEntry3733_ok
    (rowTableCheck_cons_of rowEntry3739_ok
    (rowTableCheck_cons_of rowEntry3761_ok
    (rowTableCheck_cons_of rowEntry3767_ok
    (rowTableCheck_cons_of rowEntry3769_ok
    (rowTableCheck_cons_of rowEntry3779_ok
    (rowTableCheck_cons_of rowEntry3793_ok
    (rowTableCheck_cons_of rowEntry3797_ok
    (rowTableCheck_cons_of rowEntry3803_ok
    (rowTableCheck_cons_of rowEntry3821_ok
    (rowTableCheck_cons_of rowEntry3823_ok
    (rowTableCheck_cons_of rowEntry3833_ok
    (rowTableCheck_cons_of rowEntry3847_ok
    (rowTableCheck_cons_of rowEntry3851_ok
    (rowTableCheck_cons_of rowEntry3853_ok
    (rowTableCheck_cons_of rowEntry3863_ok
    (rowTableCheck_cons_of rowEntry3877_ok
    (rowTableCheck_cons_of rowEntry3881_ok
    (rowTableCheck_cons_of rowEntry3889_ok
    (rowTableCheck_cons_of rowEntry3907_ok
    (rowTableCheck_cons_of rowEntry3911_ok
    (rowTableCheck_cons_of rowEntry3917_ok
    (rowTableCheck_cons_of rowEntry3919_ok
    (rowTableCheck_cons_of rowEntry3923_ok
    (rowTableCheck_cons_of rowEntry3929_ok
    (rowTableCheck_cons_of rowEntry3931_ok
    (rowTableCheck_cons_of rowEntry3943_ok
    (rowTableCheck_nil _))))))))))))))))))))))))))))

end OddPerfect.SixData
