import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 4651 to 4877 (25 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 4651`. -/
def rowEntry4651 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4651,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 46511, 0), (19, 46511, 0),
    (23, 46511, 0), (29, 1, 0), (31, 195343, 0), (37, 83719, 0), (41, 1, 0), (43, 46511, 0),
    (47, 1, 0), (53, 2985943, 0), (59, 53765561, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1144147, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4651, 1, 0),
    (46511, 1, 0), (83719, 186041, 0), (195343, 186041, 0), (1144147, 1, 0), (2985943, 1, 0),
    (53765561, 1, 0)],
    [
    (17, 46511), (19, 46511), (23, 46511), (31, 195343), (37, 83719), (43, 46511), (53, 2985943),
    (59, 53765561), (73, 1144147)])

/-- The entry at `l = 4651` passes the row test (kernel evaluation). -/
theorem rowEntry4651_ok : rowTableCheck (2 ^ 50) [rowEntry4651] = true := by decide +kernel

/-- Rows and edges at `l = 4657`. -/
def rowEntry4657 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4657,
    [
    (3, 1, 2), (5, 1, 2), (7, 27943, 0), (11, 64629847, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 27943, 0), (29, 1, 0), (31, 493643, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 15163193, 0), (59, 810319, 0), (61, 298049, 0), (67, 1, 0), (71, 1, 0), (73, 27943, 0),
    (79, 1, 0), (83, 27943, 0), (89, 1, 0), (97, 1, 0), (4657, 1, 0), (27943, 1, 0),
    (298049, 1, 0), (493643, 27943, 0), (810319, 1, 0), (15163193, 1, 0), (64629847, 1, 0)],
    [
    (7, 27943), (11, 64629847), (23, 27943), (31, 493643), (53, 15163193), (59, 810319),
    (61, 298049), (73, 27943), (83, 27943)])

/-- The entry at `l = 4657` passes the row test (kernel evaluation). -/
theorem rowEntry4657_ok : rowTableCheck (2 ^ 50) [rowEntry4657] = true := by decide +kernel

/-- Rows and edges at `l = 4663`. -/
def rowEntry4663 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4663,
    [
    (3, 214499, 0), (5, 214499, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 214499, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 214499, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4663, 1, 0), (214499, 1, 0)],
    [
    (3, 214499)])

/-- The entry at `l = 4663` passes the row test (kernel evaluation). -/
theorem rowEntry4663_ok : rowTableCheck (2 ^ 50) [rowEntry4663] = true := by decide +kernel

/-- Rows and edges at `l = 4673`. -/
def rowEntry4673 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4673,
    [
    (3, 289727, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 289727, 0), (17, 1, 0), (19, 1, 0),
    (23, 345803, 0), (29, 345803, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4673, 1, 0), (289727, 1, 0)],
    [
    (3, 289727)])

/-- The entry at `l = 4673` passes the row test (kernel evaluation). -/
theorem rowEntry4673_ok : rowTableCheck (2 ^ 50) [rowEntry4673] = true := by decide +kernel

/-- Rows and edges at `l = 4679`. -/
def rowEntry4679 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4679,
    [
    (3, 1, 2), (5, 1, 2), (7, 2536019, 0), (11, 1, 0), (13, 1, 0), (17, 739283, 0),
    (19, 4729037227, 0), (23, 1, 0), (29, 898369, 0), (31, 1862243, 0), (37, 2002613, 0),
    (41, 879653, 0), (43, 112297, 0), (47, 9457990231, 0), (53, 1, 0), (59, 112297, 0),
    (61, 486617, 0), (67, 711209, 0), (71, 93581, 0), (73, 8407133621, 0), (79, 1, 0),
    (83, 1094887, 0), (89, 1, 0), (97, 40984343591, 0), (4679, 1, 0), (56149, 1, 0),
    (84223, 112297, 0), (93581, 2536019, 0), (112297, 1, 0), (486617, 93581, 0), (711209, 1, 0),
    (739283, 1, 0), (879653, 1, 0), (898369, 84223, 0), (1094887, 1, 0), (1862243, 149729, 0),
    (2002613, 1, 0), (2536019, 93581, 0)],
    [
    (7, 2536019), (17, 739283), (19, 56149), (29, 898369), (31, 1862243), (37, 2002613),
    (41, 879653), (43, 112297), (47, 84223), (59, 112297), (61, 486617), (67, 711209),
    (71, 93581), (73, 56149), (83, 1094887), (97, 84223)])

/-- The entry at `l = 4679` passes the row test (kernel evaluation). -/
theorem rowEntry4679_ok : rowTableCheck (2 ^ 50) [rowEntry4679] = true := by decide +kernel

/-- Rows and edges at `l = 4691`. -/
def rowEntry4691 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4691,
    [
    (3, 1, 0), (5, 1, 0), (7, 121967, 0), (11, 140731, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 37529, 0), (37, 37529, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 9858755713, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 121967, 0), (83, 140731, 0), (89, 1, 0), (97, 1, 0), (4691, 262697, 0), (262697, 1, 0)],
    [
    (4691, 262697)])

/-- The entry at `l = 4691` passes the row test (kernel evaluation). -/
theorem rowEntry4691_ok : rowTableCheck (2 ^ 50) [rowEntry4691] = true := by decide +kernel

/-- Rows and edges at `l = 4703`. -/
def rowEntry4703 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4703,
    [
    (3, 65843, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 65843, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 28219, 0), (41, 1, 0), (43, 1, 0), (47, 28219, 0),
    (53, 65843, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 28219, 0), (89, 65843, 0), (97, 1, 0), (4703, 1, 0), (65843, 1, 0)],
    [
    (3, 65843)])

/-- The entry at `l = 4703` passes the row test (kernel evaluation). -/
theorem rowEntry4703_ok : rowTableCheck (2 ^ 50) [rowEntry4703] = true := by decide +kernel

/-- Rows and edges at `l = 4721`. -/
def rowEntry4721 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4721,
    [
    (3, 566521, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 566521, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4721, 1, 0), (566521, 1, 0)],
    [
    (3, 566521)])

/-- The entry at `l = 4721` passes the row test (kernel evaluation). -/
theorem rowEntry4721_ok : rowTableCheck (2 ^ 50) [rowEntry4721] = true := by decide +kernel

/-- Rows and edges at `l = 4723`. -/
def rowEntry4723 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4723,
    [
    (3, 1, 0), (5, 425071, 0), (7, 340057, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 330611, 0), (37, 1, 0), (41, 1, 0), (43, 112426584827, 0),
    (47, 340057, 0), (53, 1, 0), (59, 1, 0), (61, 170029, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 170029, 0), (97, 1, 0), (4723, 2342609, 0),
    (2342609, 425071, 0)],
    [
    (4723, 2342609)])

/-- The entry at `l = 4723` passes the row test (kernel evaluation). -/
theorem rowEntry4723_ok : rowTableCheck (2 ^ 50) [rowEntry4723] = true := by decide +kernel

/-- Rows and edges at `l = 4729`. -/
def rowEntry4729 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4729,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 141871, 0), (29, 18917, 0), (31, 141871, 0), (37, 18917, 0), (41, 1, 0), (43, 18917, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 870137, 0), (73, 870137, 0),
    (79, 1, 0), (83, 1, 0), (89, 18917, 0), (97, 18917, 0), (4729, 18917, 0), (18917, 1, 0)],
    [
    (4729, 18917)])

/-- The entry at `l = 4729` passes the row test (kernel evaluation). -/
theorem rowEntry4729_ok : rowTableCheck (2 ^ 50) [rowEntry4729] = true := by decide +kernel

/-- Rows and edges at `l = 4733`. -/
def rowEntry4733 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4733,
    [
    (3, 9467, 0), (5, 1, 0), (7, 9467, 0), (11, 9467, 0), (13, 9467, 0), (17, 9467, 0),
    (19, 1, 0), (23, 9467, 0), (29, 9467, 0), (31, 9467, 0), (37, 1, 0), (41, 9467, 0),
    (43, 9467, 0), (47, 9467, 0), (53, 1, 0), (59, 1, 0), (61, 9467, 0), (67, 9467, 0),
    (71, 1, 0), (73, 9467, 0), (79, 9467, 0), (83, 9467, 0), (89, 1, 0), (97, 1, 0),
    (4733, 9467, 0), (9467, 1, 0)],
    [
    (3, 9467)])

/-- The entry at `l = 4733` passes the row test (kernel evaluation). -/
theorem rowEntry4733_ok : rowTableCheck (2 ^ 50) [rowEntry4733] = true := by decide +kernel

/-- Rows and edges at `l = 4751`. -/
def rowEntry4751 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4751,
    [
    (3, 123527, 0), (5, 1, 0), (7, 1, 0), (11, 427591, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 123527, 0), (31, 1, 0), (37, 180539, 0), (41, 427591, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 427591, 0), (61, 1, 0), (67, 123527, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 180539, 0), (4751, 1, 0), (123527, 1, 0)],
    [
    (3, 123527)])

/-- The entry at `l = 4751` passes the row test (kernel evaluation). -/
theorem rowEntry4751_ok : rowTableCheck (2 ^ 50) [rowEntry4751] = true := by decide +kernel

/-- Rows and edges at `l = 4759`. -/
def rowEntry4759 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4759,
    [
    (3, 1, 0), (5, 1, 0), (7, 19037, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 47591, 0),
    (23, 1, 0), (29, 19037, 0), (31, 47591, 0), (37, 47591, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 19037, 0), (59, 47591, 0), (61, 19037, 0), (67, 1, 0), (71, 905989867, 0),
    (73, 1, 0), (79, 1, 0), (83, 905989867, 0), (89, 1, 0), (97, 1, 0), (4759, 19037, 0),
    (19037, 47591, 0)],
    [
    (4759, 19037)])

/-- The entry at `l = 4759` passes the row test (kernel evaluation). -/
theorem rowEntry4759_ok : rowTableCheck (2 ^ 50) [rowEntry4759] = true := by decide +kernel

/-- Rows and edges at `l = 4783`. -/
def rowEntry4783 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4783,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1147921, 0), (19, 1147921, 0),
    (23, 57397, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 57397, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4783, 631357, 0), (631357, 1, 0)],
    [
    (4783, 631357)])

/-- The entry at `l = 4783` passes the row test (kernel evaluation). -/
theorem rowEntry4783_ok : rowTableCheck (2 ^ 50) [rowEntry4783] = true := by decide +kernel

/-- Rows and edges at `l = 4787`. -/
def rowEntry4787 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4787,
    [
    (3, 114889, 0), (5, 114889, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 28723, 0), (29, 1, 0), (31, 28723, 0), (37, 1, 0), (41, 28723, 0), (43, 28723, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 28723, 0), (4787, 1, 0), (114889, 1, 0)],
    [
    (3, 114889)])

/-- The entry at `l = 4787` passes the row test (kernel evaluation). -/
theorem rowEntry4787_ok : rowTableCheck (2 ^ 50) [rowEntry4787] = true := by decide +kernel

/-- Rows and edges at `l = 4789`. -/
def rowEntry4789 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4789,
    [
    (3, 1, 0), (5, 201139, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 19157, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 19157, 0), (41, 19157, 0), (43, 1, 0),
    (47, 19157, 0), (53, 19157, 0), (59, 19157, 0), (61, 19157, 0), (67, 19157, 0),
    (71, 19157, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 19157, 0), (97, 1, 0),
    (4789, 3853219823, 0), (19157, 1, 0)],
    [
    (4789, 19157)])

/-- The entry at `l = 4789` passes the row test (kernel evaluation). -/
theorem rowEntry4789_ok : rowTableCheck (2 ^ 50) [rowEntry4789] = true := by decide +kernel

/-- Rows and edges at `l = 4793`. -/
def rowEntry4793 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4793,
    [
    (3, 9587, 0), (5, 28759, 0), (7, 1, 0), (11, 9587, 0), (13, 1929815177, 0), (17, 9587, 0),
    (19, 1, 0), (23, 1929930209, 0), (29, 1, 0), (31, 28759, 0), (37, 9587, 0), (41, 1, 0),
    (43, 1, 0), (47, 9587, 0), (53, 9587, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 9587, 0), (79, 9587, 0), (83, 643316461, 0), (89, 9587, 0), (97, 275712533, 0),
    (4793, 55502862880631, 0), (9587, 1, 0)],
    [
    (3, 9587)])

/-- The entry at `l = 4793` passes the row test (kernel evaluation). -/
theorem rowEntry4793_ok : rowTableCheck (2 ^ 50) [rowEntry4793] = true := by decide +kernel

/-- Rows and edges at `l = 4799`. -/
def rowEntry4799 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4799,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 38393, 0), (13, 1, 0), (17, 1, 0), (19, 67187, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 230353, 0), (61, 1506887, 0), (67, 547087, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (4799, 1, 0), (38393, 1, 0), (67187, 1, 0),
    (230353, 1, 0), (547087, 1, 0), (1506887, 1, 0)],
    [
    (11, 38393), (19, 67187), (59, 230353), (61, 1506887), (67, 547087)])

/-- The entry at `l = 4799` passes the row test (kernel evaluation). -/
theorem rowEntry4799_ok : rowTableCheck (2 ^ 50) [rowEntry4799] = true := by decide +kernel

/-- Rows and edges at `l = 4801`. -/
def rowEntry4801 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4801,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 28807, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 28807, 0), (43, 1, 0), (47, 28807, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 28807, 0), (73, 1, 0), (79, 1, 0),
    (83, 28807, 0), (89, 1, 0), (97, 1, 0), (4801, 28807, 0), (28807, 1, 0)],
    [
    (4801, 28807)])

/-- The entry at `l = 4801` passes the row test (kernel evaluation). -/
theorem rowEntry4801_ok : rowTableCheck (2 ^ 50) [rowEntry4801] = true := by decide +kernel

/-- Rows and edges at `l = 4813`. -/
def rowEntry4813 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4813,
    [
    (3, 8663401, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1389975149, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 48131, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 28879, 0), (73, 1, 0),
    (79, 1, 0), (83, 48131, 0), (89, 1, 0), (97, 28879, 0), (4813, 1, 0), (8663401, 28879, 0)],
    [
    (3, 8663401)])

/-- The entry at `l = 4813` passes the row test (kernel evaluation). -/
theorem rowEntry4813_ok : rowTableCheck (2 ^ 50) [rowEntry4813] = true := by decide +kernel

/-- Rows and edges at `l = 4817`. -/
def rowEntry4817 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4817,
    [
    (3, 1, 0), (5, 578041, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 125243, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 125243, 0),
    (53, 1, 0), (59, 1, 0), (61, 578041, 0), (67, 1, 0), (71, 1, 0), (73, 529871, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 125243, 0), (4817, 529871, 0), (529871, 1, 0)],
    [
    (4817, 529871)])

/-- The entry at `l = 4817` passes the row test (kernel evaluation). -/
theorem rowEntry4817_ok : rowTableCheck (2 ^ 50) [rowEntry4817] = true := by decide +kernel

/-- Rows and edges at `l = 4831`. -/
def rowEntry4831 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4831,
    [
    (3, 280199, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 57973, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 57973, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 57973, 0), (4831, 1, 0), (280199, 1, 0)],
    [
    (3, 280199)])

/-- The entry at `l = 4831` passes the row test (kernel evaluation). -/
theorem rowEntry4831_ok : rowTableCheck (2 ^ 50) [rowEntry4831] = true := by decide +kernel

/-- Rows and edges at `l = 4861`. -/
def rowEntry4861 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4861,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 29167, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 29167, 0),
    (59, 1, 0), (61, 29167, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (4861, 291661, 0), (291661, 1, 0)],
    [
    (4861, 291661)])

/-- The entry at `l = 4861` passes the row test (kernel evaluation). -/
theorem rowEntry4861_ok : rowTableCheck (2 ^ 50) [rowEntry4861] = true := by decide +kernel

/-- Rows and edges at `l = 4871`. -/
def rowEntry4871 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4871,
    [
    (3, 569507579, 0), (5, 1, 0), (7, 9743, 0), (11, 9743, 0), (13, 1, 0), (17, 9743, 0),
    (19, 9743, 0), (23, 9743, 0), (29, 9743, 0), (31, 1, 0), (37, 9743, 0), (41, 1, 0),
    (43, 11958490099, 0), (47, 272777, 0), (53, 9743, 0), (59, 9743, 0), (61, 1, 0),
    (67, 116511569034557, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 9743, 0),
    (89, 2657666311, 0), (97, 9743, 0), (4871, 1, 0), (9743, 1, 0)],
    [
    (3, 9743)])

/-- The entry at `l = 4871` passes the row test (kernel evaluation). -/
theorem rowEntry4871_ok : rowTableCheck (2 ^ 50) [rowEntry4871] = true := by decide +kernel

/-- Rows and edges at `l = 4877`. -/
def rowEntry4877 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (4877,
    [
    (3, 1, 0), (5, 68279, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 68279, 0), (29, 1, 0), (31, 68279, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (4877, 175573, 0), (175573, 1, 0)],
    [
    (4877, 175573)])

/-- The entry at `l = 4877` passes the row test (kernel evaluation). -/
theorem rowEntry4877_ok : rowTableCheck (2 ^ 50) [rowEntry4877] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable21 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry4651, rowEntry4657, rowEntry4663, rowEntry4673, rowEntry4679, rowEntry4691,
    rowEntry4703, rowEntry4721, rowEntry4723, rowEntry4729, rowEntry4733, rowEntry4751,
    rowEntry4759, rowEntry4783, rowEntry4787, rowEntry4789, rowEntry4793, rowEntry4799,
    rowEntry4801, rowEntry4813, rowEntry4817, rowEntry4831, rowEntry4861, rowEntry4871,
    rowEntry4877]

/-- Every entry of `rowTable21` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable21_ok : rowTableCheck (2 ^ 50) rowTable21 = true :=
  rowTableCheck_cons_of rowEntry4651_ok
    (rowTableCheck_cons_of rowEntry4657_ok
    (rowTableCheck_cons_of rowEntry4663_ok
    (rowTableCheck_cons_of rowEntry4673_ok
    (rowTableCheck_cons_of rowEntry4679_ok
    (rowTableCheck_cons_of rowEntry4691_ok
    (rowTableCheck_cons_of rowEntry4703_ok
    (rowTableCheck_cons_of rowEntry4721_ok
    (rowTableCheck_cons_of rowEntry4723_ok
    (rowTableCheck_cons_of rowEntry4729_ok
    (rowTableCheck_cons_of rowEntry4733_ok
    (rowTableCheck_cons_of rowEntry4751_ok
    (rowTableCheck_cons_of rowEntry4759_ok
    (rowTableCheck_cons_of rowEntry4783_ok
    (rowTableCheck_cons_of rowEntry4787_ok
    (rowTableCheck_cons_of rowEntry4789_ok
    (rowTableCheck_cons_of rowEntry4793_ok
    (rowTableCheck_cons_of rowEntry4799_ok
    (rowTableCheck_cons_of rowEntry4801_ok
    (rowTableCheck_cons_of rowEntry4813_ok
    (rowTableCheck_cons_of rowEntry4817_ok
    (rowTableCheck_cons_of rowEntry4831_ok
    (rowTableCheck_cons_of rowEntry4861_ok
    (rowTableCheck_cons_of rowEntry4871_ok
    (rowTableCheck_cons_of rowEntry4877_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))

end OddPerfect.SixData
