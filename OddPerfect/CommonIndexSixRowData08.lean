import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 1699 to 1931 (29 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 1699`. -/
def rowEntry1699 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1699,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 98543, 0), (41, 1, 0), (43, 81553, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 50971, 0), (71, 1, 0), (73, 81553, 0), (79, 1, 0),
    (83, 98543, 0), (89, 1, 0), (97, 1, 0), (1699, 7543561, 0), (7543561, 50971, 0)],
    [
    (1699, 7543561)])

/-- The entry at `l = 1699` passes the row test (kernel evaluation). -/
theorem rowEntry1699_ok : rowTableCheck (2 ^ 50) [rowEntry1699] = true := by decide +kernel

/-- Rows and edges at `l = 1709`. -/
def rowEntry1709 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1709,
    [
    (3, 123049, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 30763, 0),
    (23, 1, 0), (29, 20509, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 123049, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 30763, 0), (89, 1, 0), (97, 1, 0), (1709, 1, 0), (123049, 20509, 0)],
    [
    (3, 123049)])

/-- The entry at `l = 1709` passes the row test (kernel evaluation). -/
theorem rowEntry1709_ok : rowTableCheck (2 ^ 50) [rowEntry1709] = true := by decide +kernel

/-- Rows and edges at `l = 1721`. -/
def rowEntry1721 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1721,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 468113, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 468113, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1721, 48783467, 0), (48783467, 1, 0)],
    [
    (1721, 48783467)])

/-- The entry at `l = 1721` passes the row test (kernel evaluation). -/
theorem rowEntry1721_ok : rowTableCheck (2 ^ 50) [rowEntry1721] = true := by decide +kernel

/-- Rows and edges at `l = 1723`. -/
def rowEntry1723 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1723,
    [
    (3, 37907, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 37907, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1723, 1, 0), (37907, 1, 0)],
    [
    (3, 37907)])

/-- The entry at `l = 1723` passes the row test (kernel evaluation). -/
theorem rowEntry1723_ok : rowTableCheck (2 ^ 50) [rowEntry1723] = true := by decide +kernel

/-- Rows and edges at `l = 1733`. -/
def rowEntry1733 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1733,
    [
    (3, 793100519, 0), (5, 1, 0), (7, 1, 0), (11, 3467, 0), (13, 36053333, 0), (17, 3467, 0),
    (19, 1, 0), (23, 3467, 0), (29, 3467, 0), (31, 3467, 0), (37, 3467, 0), (41, 3467, 0),
    (43, 3467, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 3467, 0), (71, 3467, 0),
    (73, 3467, 0), (79, 3467, 0), (83, 10399, 0), (89, 3467, 0), (97, 3467, 0), (1733, 3467, 0),
    (3467, 228757, 0)],
    [
    (3, 3467)])

/-- The entry at `l = 1733` passes the row test (kernel evaluation). -/
theorem rowEntry1733_ok : rowTableCheck (2 ^ 50) [rowEntry1733] = true := by decide +kernel

/-- Rows and edges at `l = 1741`. -/
def rowEntry1741 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1741,
    [
    (3, 1, 2), (5, 1, 2), (7, 330791, 0), (11, 487481, 0), (13, 1, 0), (17, 1, 0),
    (19, 1848943, 0), (23, 1, 0), (29, 1, 0), (31, 229813, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 38303, 0), (67, 3467685499, 0),
    (71, 2952737, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 90533, 0), (97, 95890799, 0),
    (1741, 1, 0), (38303, 1, 0), (90533, 1, 0), (229813, 1, 0), (330791, 38303, 0),
    (487481, 1, 0), (1848943, 1, 0), (2952737, 1, 0), (95890799, 1, 0)],
    [
    (7, 330791), (11, 487481), (19, 1848943), (31, 229813), (61, 38303), (67, 38303),
    (71, 2952737), (89, 90533), (97, 95890799)])

/-- The entry at `l = 1741` passes the row test (kernel evaluation). -/
theorem rowEntry1741_ok : rowTableCheck (2 ^ 50) [rowEntry1741] = true := by decide +kernel

/-- Rows and edges at `l = 1747`. -/
def rowEntry1747 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1747,
    [
    (3, 1, 0), (5, 17471, 0), (7, 4810795601662493, 0), (11, 1, 0), (13, 17504941, 0),
    (17, 1, 0), (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 27953, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 27953, 0), (61, 1, 0), (67, 1, 0),
    (71, 103883609, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1747, 1, 0),
    (17471, 1, 0), (17504941, 1, 0), (46309477, 1, 0)],
    [
    (5, 17471), (7, 46309477), (13, 17504941)])

/-- The entry at `l = 1747` passes the row test (kernel evaluation). -/
theorem rowEntry1747_ok : rowTableCheck (2 ^ 50) [rowEntry1747] = true := by decide +kernel

/-- Rows and edges at `l = 1753`. -/
def rowEntry1753 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1753,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 7013, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 7013, 0), (37, 1, 0), (41, 7013, 0), (43, 7013, 0), (47, 1, 0),
    (53, 7013, 0), (59, 7013, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 7013, 0), (97, 1, 0), (1753, 7013, 0), (7013, 1, 0)],
    [
    (1753, 7013)])

/-- The entry at `l = 1753` passes the row test (kernel evaluation). -/
theorem rowEntry1753_ok : rowTableCheck (2 ^ 50) [rowEntry1753] = true := by decide +kernel

/-- Rows and edges at `l = 1759`. -/
def rowEntry1759 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1759,
    [
    (3, 1, 2), (5, 1, 2), (7, 102023, 0), (11, 1, 0), (13, 1, 0), (17, 429197, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 31663, 0), (37, 31663, 0), (41, 1, 0), (43, 38699, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 13298041, 0), (67, 1, 0), (71, 1, 0),
    (73, 207563, 0), (79, 1, 0), (83, 1, 0), (89, 31968067, 0), (97, 1, 0), (1759, 1, 0),
    (31663, 1, 0), (38699, 1, 0), (102023, 1, 0), (207563, 38699, 0), (429197, 1, 0),
    (13298041, 1, 0), (31968067, 1, 0)],
    [
    (7, 102023), (17, 429197), (31, 31663), (37, 31663), (43, 38699), (61, 13298041),
    (73, 207563), (89, 31968067)])

/-- The entry at `l = 1759` passes the row test (kernel evaluation). -/
theorem rowEntry1759_ok : rowTableCheck (2 ^ 50) [rowEntry1759] = true := by decide +kernel

/-- Rows and edges at `l = 1777`. -/
def rowEntry1777 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1777,
    [
    (3, 1, 0), (5, 7109, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 10663, 0), (19, 28433, 0),
    (23, 75803267, 0), (29, 7109, 0), (31, 75803267, 0), (37, 10663, 0), (41, 202130197, 0),
    (43, 37177939709951, 0), (47, 10663, 0), (53, 1849862746148031907, 0), (59, 7109, 0),
    (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 28433, 0), (79, 1, 0), (83, 1, 0), (89, 10663, 0),
    (97, 49757, 0), (1777, 7109, 0), (7109, 1, 0)],
    [
    (1777, 7109)])

/-- The entry at `l = 1777` passes the row test (kernel evaluation). -/
theorem rowEntry1777_ok : rowTableCheck (2 ^ 50) [rowEntry1777] = true := by decide +kernel

/-- Rows and edges at `l = 1783`. -/
def rowEntry1783 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1783,
    [
    (3, 21397, 0), (5, 1, 0), (7, 1, 0), (11, 60623, 0), (13, 21397, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 60623, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 74887, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1783, 1, 0), (21397, 74887, 0)],
    [
    (3, 21397)])

/-- The entry at `l = 1783` passes the row test (kernel evaluation). -/
theorem rowEntry1783_ok : rowTableCheck (2 ^ 50) [rowEntry1783] = true := by decide +kernel

/-- Rows and edges at `l = 1787`. -/
def rowEntry1787 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1787,
    [
    (3, 1, 2), (5, 1, 2), (7, 10723, 0), (11, 53611, 0), (13, 1, 0), (17, 10723, 0), (19, 1, 0),
    (23, 23902913, 0), (29, 1, 0), (31, 1, 0), (37, 10723, 0), (41, 22945081, 0), (43, 1, 0),
    (47, 1, 0), (53, 10723, 0), (59, 574870753, 0), (61, 10723, 0), (67, 1, 0), (71, 1247327, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 89435777, 0), (1787, 1, 0),
    (10723, 1, 0), (1247327, 1, 0), (22945081, 1, 0), (23902913, 10723, 0), (89435777, 1, 0)],
    [
    (7, 10723), (17, 10723), (23, 23902913), (37, 10723), (41, 22945081), (53, 10723),
    (59, 10723), (61, 10723), (71, 1247327), (97, 89435777)])

/-- The entry at `l = 1787` passes the row test (kernel evaluation). -/
theorem rowEntry1787_ok : rowTableCheck (2 ^ 50) [rowEntry1787] = true := by decide +kernel

/-- Rows and edges at `l = 1789`. -/
def rowEntry1789 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1789,
    [
    (3, 1, 2), (5, 39359, 0), (7, 1, 2), (11, 1, 0), (13, 329177, 0), (17, 1, 0), (19, 17891, 0),
    (23, 1, 0), (29, 1, 0), (31, 42937, 0), (37, 4010939, 0), (41, 1, 0), (43, 32203, 0),
    (47, 1, 0), (53, 1, 0), (59, 17891, 0), (61, 1, 0), (67, 125231, 0), (71, 1, 0), (73, 1, 0),
    (79, 17891, 0), (83, 576143873, 0), (89, 39359, 0), (97, 232571, 0), (1789, 1, 0),
    (17891, 1, 0), (32203, 42937, 0), (39359, 1, 0), (42937, 1, 0), (125231, 17891, 0),
    (232571, 1, 0), (329177, 125231, 0), (4010939, 1, 0)],
    [
    (5, 39359), (13, 329177), (19, 17891), (31, 42937), (37, 4010939), (43, 32203), (59, 17891),
    (67, 125231), (79, 17891), (83, 17891), (89, 39359), (97, 232571)])

/-- The entry at `l = 1789` passes the row test (kernel evaluation). -/
theorem rowEntry1789_ok : rowTableCheck (2 ^ 50) [rowEntry1789] = true := by decide +kernel

/-- Rows and edges at `l = 1801`. -/
def rowEntry1801 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1801,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (1801, 7942411, 0), (7942411, 1, 0)],
    [
    (1801, 7942411)])

/-- The entry at `l = 1801` passes the row test (kernel evaluation). -/
theorem rowEntry1801_ok : rowTableCheck (2 ^ 50) [rowEntry1801] = true := by decide +kernel

/-- Rows and edges at `l = 1811`. -/
def rowEntry1811 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1811,
    [
    (3, 3623, 0), (5, 1, 0), (7, 10867, 0), (11, 1, 0), (13, 39371141, 0), (17, 39371141, 0),
    (19, 3623, 0), (23, 1, 0), (29, 1, 0), (31, 3623, 0), (37, 3623, 0), (41, 10867, 0),
    (43, 1, 0), (47, 1, 0), (53, 1, 0), (59, 3623, 0), (61, 1, 0), (67, 3623, 0), (71, 1, 0),
    (73, 3623, 0), (79, 3623, 0), (83, 3623, 0), (89, 10867, 0), (97, 1, 0), (1811, 1, 0),
    (3623, 1, 0)],
    [
    (3, 3623)])

/-- The entry at `l = 1811` passes the row test (kernel evaluation). -/
theorem rowEntry1811_ok : rowTableCheck (2 ^ 50) [rowEntry1811] = true := by decide +kernel

/-- Rows and edges at `l = 1823`. -/
def rowEntry1823 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1823,
    [
    (3, 153133, 0), (5, 1, 0), (7, 10939, 0), (11, 58337, 0), (13, 25523, 0), (17, 10939, 0),
    (19, 10939, 0), (23, 1, 0), (29, 153133, 0), (31, 1, 0), (37, 1, 0), (41, 25523, 0),
    (43, 1, 0), (47, 10939, 0), (53, 58337, 0), (59, 58337, 0), (61, 1, 0), (67, 1, 0),
    (71, 1, 0), (73, 25523, 0), (79, 10939, 0), (83, 25523, 0), (89, 10939, 0), (97, 1, 0),
    (1823, 1, 0), (153133, 10939, 0)],
    [
    (3, 153133)])

/-- The entry at `l = 1823` passes the row test (kernel evaluation). -/
theorem rowEntry1823_ok : rowTableCheck (2 ^ 50) [rowEntry1823] = true := by decide +kernel

/-- Rows and edges at `l = 1831`. -/
def rowEntry1831 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1831,
    [
    (3, 1, 0), (5, 1, 0), (7, 18311, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 29297, 0), (31, 1, 0), (37, 3152983, 0), (41, 29297, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 10987, 0), (61, 1, 0), (67, 10987, 0), (71, 1, 0),
    (73, 18311, 0), (79, 1, 0), (83, 1, 0), (89, 34641824221, 0), (97, 1, 0), (1831, 29297, 0),
    (29297, 1, 0)],
    [
    (1831, 29297)])

/-- The entry at `l = 1831` passes the row test (kernel evaluation). -/
theorem rowEntry1831_ok : rowTableCheck (2 ^ 50) [rowEntry1831] = true := by decide +kernel

/-- Rows and edges at `l = 1847`. -/
def rowEntry1847 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1847,
    [
    (3, 48023, 0), (5, 55411, 0), (7, 1, 0), (11, 48023, 0), (13, 1, 0), (17, 614120113, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 11083, 0), (61, 11083, 0), (67, 11083, 0), (71, 11083, 0),
    (73, 55411, 0), (79, 1, 0), (83, 1, 0), (89, 11083, 0), (97, 11083, 0), (1847, 1, 0),
    (48023, 11083, 0)],
    [
    (3, 48023)])

/-- The entry at `l = 1847` passes the row test (kernel evaluation). -/
theorem rowEntry1847_ok : rowTableCheck (2 ^ 50) [rowEntry1847] = true := by decide +kernel

/-- Rows and edges at `l = 1861`. -/
def rowEntry1861 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1861,
    [
    (3, 89329, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1861, 1, 0), (89329, 1, 0)],
    [
    (3, 89329)])

/-- The entry at `l = 1861` passes the row test (kernel evaluation). -/
theorem rowEntry1861_ok : rowTableCheck (2 ^ 50) [rowEntry1861] = true := by decide +kernel

/-- Rows and edges at `l = 1867`. -/
def rowEntry1867 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1867,
    [
    (3, 18671, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 18671, 0), (17, 29873, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 29873, 0), (47, 29873, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1867, 29873, 0), (18671, 1, 0)],
    [
    (3, 18671)])

/-- The entry at `l = 1867` passes the row test (kernel evaluation). -/
theorem rowEntry1867_ok : rowTableCheck (2 ^ 50) [rowEntry1867] = true := by decide +kernel

/-- Rows and edges at `l = 1871`. -/
def rowEntry1871 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1871,
    [
    (3, 1, 2), (5, 1, 2), (7, 22453, 0), (11, 14969, 0), (13, 1, 0), (17, 1, 0),
    (19, 32671403, 0), (23, 4819697, 0), (29, 1, 0), (31, 1, 0), (37, 329297, 0), (41, 1, 0),
    (43, 36084107, 0), (47, 1, 0), (53, 1687643, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0),
    (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 14969, 0), (97, 1, 0), (1871, 1, 0),
    (14969, 1, 0), (22453, 1, 0), (329297, 1, 0), (1687643, 1, 0), (4819697, 1, 0),
    (32671403, 22453, 0), (36084107, 1, 0)],
    [
    (7, 22453), (11, 14969), (19, 32671403), (23, 4819697), (37, 329297), (43, 36084107),
    (53, 1687643), (89, 14969)])

/-- The entry at `l = 1871` passes the row test (kernel evaluation). -/
theorem rowEntry1871_ok : rowTableCheck (2 ^ 50) [rowEntry1871] = true := by decide +kernel

/-- Rows and edges at `l = 1873`. -/
def rowEntry1873 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1873,
    [
    (3, 1, 0), (5, 11239, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 11239, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (1873, 11239, 0), (11239, 1, 0)],
    [
    (1873, 11239)])

/-- The entry at `l = 1873` passes the row test (kernel evaluation). -/
theorem rowEntry1873_ok : rowTableCheck (2 ^ 50) [rowEntry1873] = true := by decide +kernel

/-- Rows and edges at `l = 1877`. -/
def rowEntry1877 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1877,
    [
    (3, 1, 0), (5, 1, 0), (7, 15017, 0), (11, 859667, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 15017, 0),
    (53, 859667, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 15017, 0), (1877, 93851, 0), (93851, 1, 0)],
    [
    (1877, 93851)])

/-- The entry at `l = 1877` passes the row test (kernel evaluation). -/
theorem rowEntry1877_ok : rowTableCheck (2 ^ 50) [rowEntry1877] = true := by decide +kernel

/-- Rows and edges at `l = 1879`. -/
def rowEntry1879 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1879,
    [
    (3, 1, 0), (5, 22549, 0), (7, 1, 0), (11, 7517, 0), (13, 7517, 0), (17, 157837, 0),
    (19, 638861, 0), (23, 1, 0), (29, 1, 0), (31, 78919, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 7517, 0), (59, 1, 0), (61, 28471528711, 0), (67, 1, 0),
    (71, 56942696653, 0), (73, 7517, 0), (79, 1, 0), (83, 1, 0), (89, 22549, 0), (97, 7517, 0),
    (1879, 7517, 0), (7517, 638861, 0)],
    [
    (1879, 7517)])

/-- The entry at `l = 1879` passes the row test (kernel evaluation). -/
theorem rowEntry1879_ok : rowTableCheck (2 ^ 50) [rowEntry1879] = true := by decide +kernel

/-- Rows and edges at `l = 1889`. -/
def rowEntry1889 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1889,
    [
    (3, 3779, 0), (5, 142774399, 0), (7, 3779, 0), (11, 85666151, 0), (13, 142774399, 0),
    (17, 1, 0), (19, 1, 0), (23, 3779, 0), (29, 3779, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 1, 0), (47, 3779, 0), (53, 3779, 0), (59, 37781, 0), (61, 142774399, 0),
    (67, 85666151, 0), (71, 1, 0), (73, 1, 0), (79, 3779, 0), (83, 1, 0), (89, 1, 0),
    (97, 3779, 0), (1889, 3779, 0), (3779, 1, 0)],
    [
    (3, 3779)])

/-- The entry at `l = 1889` passes the row test (kernel evaluation). -/
theorem rowEntry1889_ok : rowTableCheck (2 ^ 50) [rowEntry1889] = true := by decide +kernel

/-- Rows and edges at `l = 1901`. -/
def rowEntry1901 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1901,
    [
    (3, 3803, 0), (5, 1, 0), (7, 1, 0), (11, 3803, 0), (13, 1, 0), (17, 1, 0), (19, 3803, 0),
    (23, 1, 0), (29, 3803, 0), (31, 3803, 0), (37, 1, 0), (41, 3803, 0), (43, 3803, 0),
    (47, 3803, 0), (53, 3803, 0), (59, 1, 0), (61, 1, 0), (67, 3803, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1901, 3803, 0), (3803, 1, 0)],
    [
    (3, 3803)])

/-- The entry at `l = 1901` passes the row test (kernel evaluation). -/
theorem rowEntry1901_ok : rowTableCheck (2 ^ 50) [rowEntry1901] = true := by decide +kernel

/-- Rows and edges at `l = 1907`. -/
def rowEntry1907 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1907,
    [
    (3, 1, 2), (5, 1, 2), (7, 11443, 0), (11, 1, 0), (13, 11443, 0), (17, 1373041, 0),
    (19, 67889201, 0), (23, 9123089, 0), (29, 8940017, 0), (31, 2669801, 0), (37, 34327, 0),
    (41, 1, 0), (43, 1, 0), (47, 43113457, 0), (53, 1, 0), (59, 1, 0), (61, 11443, 0),
    (67, 1, 0), (71, 72467, 0), (73, 11443, 0), (79, 34327, 0), (83, 11443, 0), (89, 1, 0),
    (97, 72467, 0), (1907, 1, 0), (11443, 1, 0), (34327, 1, 0), (72467, 1, 0), (1373041, 1, 0),
    (2669801, 1, 0), (8940017, 1, 0), (9123089, 11443, 0), (43113457, 1, 0),
    (67889201, 11443, 0)],
    [
    (7, 11443), (17, 1373041), (19, 67889201), (23, 9123089), (29, 8940017), (31, 2669801),
    (37, 34327), (47, 43113457), (61, 11443), (71, 72467), (73, 11443), (79, 34327), (83, 11443),
    (97, 72467)])

/-- The entry at `l = 1907` passes the row test (kernel evaluation). -/
theorem rowEntry1907_ok : rowTableCheck (2 ^ 50) [rowEntry1907] = true := by decide +kernel

/-- Rows and edges at `l = 1913`. -/
def rowEntry1913 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1913,
    [
    (3, 95651, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 979457, 0), (29, 49739, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 26783, 0),
    (47, 1, 0), (53, 979457, 0), (59, 114781, 0), (61, 1, 0), (67, 95651, 0), (71, 1, 0),
    (73, 1, 0), (79, 49739, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (1913, 114781, 0),
    (95651, 26783, 0)],
    [
    (3, 95651)])

/-- The entry at `l = 1913` passes the row test (kernel evaluation). -/
theorem rowEntry1913_ok : rowTableCheck (2 ^ 50) [rowEntry1913] = true := by decide +kernel

/-- Rows and edges at `l = 1931`. -/
def rowEntry1931 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (1931,
    [
    (3, 3863, 0), (5, 1, 0), (7, 3863, 0), (11, 3863, 0), (13, 34759, 0), (17, 3863, 0),
    (19, 34759, 0), (23, 3863, 0), (29, 3863, 0), (31, 11587, 0), (37, 1, 0), (41, 44760581, 0),
    (43, 1, 0), (47, 34759, 0), (53, 3863, 0), (59, 1, 0), (61, 537084479, 0), (67, 3863, 0),
    (71, 1, 0), (73, 537084479, 0), (79, 3863, 0), (83, 3863, 0), (89, 3863, 0),
    (97, 402752533, 0), (1931, 1, 0), (3863, 1, 0)],
    [
    (3, 3863)])

/-- The entry at `l = 1931` passes the row test (kernel evaluation). -/
theorem rowEntry1931_ok : rowTableCheck (2 ^ 50) [rowEntry1931] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable08 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry1699, rowEntry1709, rowEntry1721, rowEntry1723, rowEntry1733, rowEntry1741,
    rowEntry1747, rowEntry1753, rowEntry1759, rowEntry1777, rowEntry1783, rowEntry1787,
    rowEntry1789, rowEntry1801, rowEntry1811, rowEntry1823, rowEntry1831, rowEntry1847,
    rowEntry1861, rowEntry1867, rowEntry1871, rowEntry1873, rowEntry1877, rowEntry1879,
    rowEntry1889, rowEntry1901, rowEntry1907, rowEntry1913, rowEntry1931]

/-- Every entry of `rowTable08` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable08_ok : rowTableCheck (2 ^ 50) rowTable08 = true :=
  rowTableCheck_cons_of rowEntry1699_ok
    (rowTableCheck_cons_of rowEntry1709_ok
    (rowTableCheck_cons_of rowEntry1721_ok
    (rowTableCheck_cons_of rowEntry1723_ok
    (rowTableCheck_cons_of rowEntry1733_ok
    (rowTableCheck_cons_of rowEntry1741_ok
    (rowTableCheck_cons_of rowEntry1747_ok
    (rowTableCheck_cons_of rowEntry1753_ok
    (rowTableCheck_cons_of rowEntry1759_ok
    (rowTableCheck_cons_of rowEntry1777_ok
    (rowTableCheck_cons_of rowEntry1783_ok
    (rowTableCheck_cons_of rowEntry1787_ok
    (rowTableCheck_cons_of rowEntry1789_ok
    (rowTableCheck_cons_of rowEntry1801_ok
    (rowTableCheck_cons_of rowEntry1811_ok
    (rowTableCheck_cons_of rowEntry1823_ok
    (rowTableCheck_cons_of rowEntry1831_ok
    (rowTableCheck_cons_of rowEntry1847_ok
    (rowTableCheck_cons_of rowEntry1861_ok
    (rowTableCheck_cons_of rowEntry1867_ok
    (rowTableCheck_cons_of rowEntry1871_ok
    (rowTableCheck_cons_of rowEntry1873_ok
    (rowTableCheck_cons_of rowEntry1877_ok
    (rowTableCheck_cons_of rowEntry1879_ok
    (rowTableCheck_cons_of rowEntry1889_ok
    (rowTableCheck_cons_of rowEntry1901_ok
    (rowTableCheck_cons_of rowEntry1907_ok
    (rowTableCheck_cons_of rowEntry1913_ok
    (rowTableCheck_cons_of rowEntry1931_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))))

end OddPerfect.SixData
