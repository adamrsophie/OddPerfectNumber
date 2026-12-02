import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 5101 to 5309 (23 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 5101`. -/
def rowEntry5101 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5101,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (5101, 3815549, 0), (3815549, 1, 0)],
    [
    (5101, 3815549)])

/-- The entry at `l = 5101` passes the row test (kernel evaluation). -/
theorem rowEntry5101_ok : rowTableCheck (2 ^ 50) [rowEntry5101] = true := by decide +kernel

/-- Rows and edges at `l = 5107`. -/
def rowEntry5107 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5107,
    [
    (3, 1767023, 0), (5, 1, 0), (7, 1, 0), (11, 30643, 0), (13, 1, 0), (17, 30643, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 30643, 0), (37, 30643, 0), (41, 1, 0),
    (43, 30643, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 30643, 0),
    (73, 1, 0), (79, 30643, 0), (83, 1, 0), (89, 1, 0), (97, 30643, 0), (5107, 1, 0),
    (1767023, 1, 0)],
    [
    (3, 1767023)])

/-- The entry at `l = 5107` passes the row test (kernel evaluation). -/
theorem rowEntry5107_ok : rowTableCheck (2 ^ 50) [rowEntry5107] = true := by decide +kernel

/-- Rows and edges at `l = 5113`. -/
def rowEntry5113 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5113,
    [
    (3, 4478989, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 61357, 0), (17, 1, 0), (19, 1, 0),
    (23, 61357, 0), (29, 51131, 0), (31, 51131, 0), (37, 51131, 0), (41, 3137244767, 0),
    (43, 1, 0), (47, 1, 0), (53, 61357, 0), (59, 1, 0), (61, 61357, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5113, 1, 0), (4478989, 1, 0)],
    [
    (3, 4478989)])

/-- The entry at `l = 5113` passes the row test (kernel evaluation). -/
theorem rowEntry5113_ok : rowTableCheck (2 ^ 50) [rowEntry5113] = true := by decide +kernel

/-- Rows and edges at `l = 5119`. -/
def rowEntry5119 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5119,
    [
    (3, 1, 0), (5, 1, 0), (7, 20477, 0), (11, 1, 0), (13, 174047, 0), (17, 20477, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 20477, 0), (41, 1, 0), (43, 1, 0), (47, 20477, 0),
    (53, 1, 0), (59, 20477, 0), (61, 3563960419, 0), (67, 1, 0), (71, 20477, 0), (73, 20477, 0),
    (79, 1, 0), (83, 20477, 0), (89, 1, 0), (97, 1, 0), (5119, 20477, 0), (20477, 1, 0)],
    [
    (5119, 20477)])

/-- The entry at `l = 5119` passes the row test (kernel evaluation). -/
theorem rowEntry5119_ok : rowTableCheck (2 ^ 50) [rowEntry5119] = true := by decide +kernel

/-- Rows and edges at `l = 5147`. -/
def rowEntry5147 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5147,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 41177, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 41177, 0), (37, 41177, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 41177, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5147, 41177, 0), (41177, 1, 0)],
    [
    (5147, 41177)])

/-- The entry at `l = 5147` passes the row test (kernel evaluation). -/
theorem rowEntry5147_ok : rowTableCheck (2 ^ 50) [rowEntry5147] = true := by decide +kernel

/-- Rows and edges at `l = 5153`. -/
def rowEntry5153 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5153,
    [
    (3, 1, 0), (5, 43470709, 0), (7, 1308863, 0), (11, 1, 0), (13, 7853173, 0), (17, 61837, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 61837, 0),
    (79, 1, 0), (83, 1, 0), (89, 154591, 0), (97, 1, 0), (5153, 1, 0), (1308863, 154591, 0),
    (7853173, 1, 0), (43470709, 1, 0)],
    [
    (5, 43470709), (7, 1308863), (13, 7853173)])

/-- The entry at `l = 5153` passes the row test (kernel evaluation). -/
theorem rowEntry5153_ok : rowTableCheck (2 ^ 50) [rowEntry5153] = true := by decide +kernel

/-- Rows and edges at `l = 5167`. -/
def rowEntry5167 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5167,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 2480161, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 310021, 0), (67, 1, 0), (71, 2624837, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 310021, 0), (97, 1, 0), (5167, 1, 0), (310021, 1, 0),
    (2480161, 1, 0), (2624837, 1, 0)],
    [
    (23, 2480161), (61, 310021), (71, 2624837), (89, 310021)])

/-- The entry at `l = 5167` passes the row test (kernel evaluation). -/
theorem rowEntry5167_ok : rowTableCheck (2 ^ 50) [rowEntry5167] = true := by decide +kernel

/-- Rows and edges at `l = 5171`. -/
def rowEntry5171 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5171,
    [
    (3, 10343, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 196499, 0),
    (19, 103421, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 10343, 0), (61, 10343, 0), (67, 1, 0), (71, 103421, 0),
    (73, 10343, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 10343, 0), (5171, 1, 0),
    (10343, 196499, 0)],
    [
    (3, 10343)])

/-- The entry at `l = 5171` passes the row test (kernel evaluation). -/
theorem rowEntry5171_ok : rowTableCheck (2 ^ 50) [rowEntry5171] = true := by decide +kernel

/-- Rows and edges at `l = 5179`. -/
def rowEntry5179 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5179,
    [
    (3, 1, 0), (5, 1, 0), (7, 20717, 0), (11, 1, 0), (13, 1, 0), (17, 155371, 0), (19, 20717, 0),
    (23, 1, 0), (29, 1, 0), (31, 20717, 0), (37, 20717, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 155371, 0), (59, 155371, 0), (61, 155371, 0), (67, 1, 0), (71, 155371, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 20717, 0), (97, 1, 0), (5179, 20717, 0), (20717, 1, 0)],
    [
    (5179, 20717)])

/-- The entry at `l = 5179` passes the row test (kernel evaluation). -/
theorem rowEntry5179_ok : rowTableCheck (2 ^ 50) [rowEntry5179] = true := by decide +kernel

/-- Rows and edges at `l = 5189`. -/
def rowEntry5189 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5189,
    [
    (3, 72647, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 41513, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 72647, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 72647, 0), (61, 1, 0), (67, 155671, 0), (71, 1, 0), (73, 1, 0),
    (79, 41513, 0), (83, 155671, 0), (89, 1, 0), (97, 41513, 0), (5189, 1, 0), (72647, 1, 0)],
    [
    (3, 72647)])

/-- The entry at `l = 5189` passes the row test (kernel evaluation). -/
theorem rowEntry5189_ok : rowTableCheck (2 ^ 50) [rowEntry5189] = true := by decide +kernel

/-- Rows and edges at `l = 5197`. -/
def rowEntry5197 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5197,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 51971, 0), (13, 31183, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 20789, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 648263387, 0), (71, 1, 0), (73, 1, 0),
    (79, 51971, 0), (83, 1, 0), (89, 51971, 0), (97, 20789, 0), (5197, 20789, 0),
    (20789, 51971, 0)],
    [
    (5197, 20789)])

/-- The entry at `l = 5197` passes the row test (kernel evaluation). -/
theorem rowEntry5197_ok : rowTableCheck (2 ^ 50) [rowEntry5197] = true := by decide +kernel

/-- Rows and edges at `l = 5209`. -/
def rowEntry5209 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5209,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 93763, 0), (13, 1, 0), (17, 114599, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 93763, 0),
    (53, 93763, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5209, 114599, 0), (114599, 1, 0)],
    [
    (5209, 114599)])

/-- The entry at `l = 5209` passes the row test (kernel evaluation). -/
theorem rowEntry5209_ok : rowTableCheck (2 ^ 50) [rowEntry5209] = true := by decide +kernel

/-- Rows and edges at `l = 5227`. -/
def rowEntry5227 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5227,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 3376643, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 3376643, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5227, 2718041, 0), (2718041, 1, 0)],
    [
    (5227, 2718041)])

/-- The entry at `l = 5227` passes the row test (kernel evaluation). -/
theorem rowEntry5227_ok : rowTableCheck (2 ^ 50) [rowEntry5227] = true := by decide +kernel

/-- Rows and edges at `l = 5231`. -/
def rowEntry5231 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5231,
    [
    (3, 10463, 0), (5, 1, 0), (7, 10463, 0), (11, 10463, 0), (13, 1, 0), (17, 656793899, 0),
    (19, 27486167879251, 0), (23, 13743302872669, 0), (29, 328402181, 0), (31, 1, 0), (37, 1, 0),
    (41, 10463, 0), (43, 1, 0), (47, 20614790107913, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0),
    (67, 328402181, 0), (71, 10463, 0), (73, 328402181, 0), (79, 328402181, 0),
    (83, 437866087, 0), (89, 10463, 0), (97, 1, 0), (5231, 1, 0), (10463, 1970256151, 0)],
    [
    (3, 10463)])

/-- The entry at `l = 5231` passes the row test (kernel evaluation). -/
theorem rowEntry5231_ok : rowTableCheck (2 ^ 50) [rowEntry5231] = true := by decide +kernel

/-- Rows and edges at `l = 5233`. -/
def rowEntry5233 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5233,
    [
    (3, 1, 2), (5, 345379, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 554699, 0),
    (23, 1, 0), (29, 1, 0), (31, 2564171, 0), (37, 313981, 0), (41, 1, 0), (43, 24490441, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 115127, 0),
    (79, 994271, 0), (83, 66741683, 0), (89, 1, 0), (97, 115127, 0), (5233, 1, 0),
    (115127, 1, 0), (313981, 1, 0), (345379, 1, 0), (554699, 1, 0), (994271, 1, 0),
    (2564171, 1, 0), (24490441, 115127, 0), (66741683, 1, 0)],
    [
    (5, 345379), (19, 554699), (31, 2564171), (37, 313981), (43, 24490441), (73, 115127),
    (79, 994271), (83, 66741683), (97, 115127)])

/-- The entry at `l = 5233` passes the row test (kernel evaluation). -/
theorem rowEntry5233_ok : rowTableCheck (2 ^ 50) [rowEntry5233] = true := by decide +kernel

/-- Rows and edges at `l = 5237`. -/
def rowEntry5237 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5237,
    [
    (3, 1, 2), (5, 1, 2), (7, 41897, 0), (11, 41897, 0), (13, 1, 0), (17, 1, 0), (19, 890291, 0),
    (23, 1413991, 0), (29, 1, 0), (31, 1, 0), (37, 1801529, 0), (41, 418961, 0), (43, 1, 0),
    (47, 1, 0), (53, 136163, 0), (59, 1, 0), (61, 13710467, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 188533, 0), (89, 1885321, 0), (97, 1, 0), (5237, 1, 0),
    (41897, 1, 0), (136163, 1, 0), (188533, 1, 0), (418961, 1, 0), (890291, 136163, 0),
    (1413991, 1, 0), (1801529, 1, 0), (1885321, 41897, 0), (13710467, 41897, 0)],
    [
    (7, 41897), (11, 41897), (19, 890291), (23, 1413991), (37, 1801529), (41, 418961),
    (53, 136163), (61, 13710467), (83, 188533), (89, 1885321)])

/-- The entry at `l = 5237` passes the row test (kernel evaluation). -/
theorem rowEntry5237_ok : rowTableCheck (2 ^ 50) [rowEntry5237] = true := by decide +kernel

/-- Rows and edges at `l = 5261`. -/
def rowEntry5261 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5261,
    [
    (3, 6197459, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 42089, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 42089, 0), (59, 42089, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 42089, 0), (97, 1, 0), (5261, 1, 0), (6197459, 1, 0)],
    [
    (3, 6197459)])

/-- The entry at `l = 5261` passes the row test (kernel evaluation). -/
theorem rowEntry5261_ok : rowTableCheck (2 ^ 50) [rowEntry5261] = true := by decide +kernel

/-- Rows and edges at `l = 5273`. -/
def rowEntry5273 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5273,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 63277, 0), (41, 16578313, 0), (43, 1, 0), (47, 73823, 0),
    (53, 4176217, 0), (59, 63277, 0), (61, 1, 0), (67, 537847, 0), (71, 1, 0), (73, 46455131, 0),
    (79, 1, 0), (83, 759313, 0), (89, 1075693, 0), (97, 47583553, 0), (5273, 1, 0),
    (63277, 1, 0), (73823, 1, 0), (537847, 1, 0), (759313, 63277, 0), (1075693, 1, 0),
    (4176217, 1, 0), (16578313, 1, 0), (46455131, 1, 0), (47583553, 1, 0)],
    [
    (37, 63277), (41, 16578313), (47, 73823), (53, 4176217), (59, 63277), (67, 537847),
    (73, 46455131), (83, 759313), (89, 1075693), (97, 47583553)])

/-- The entry at `l = 5273` passes the row test (kernel evaluation). -/
theorem rowEntry5273_ok : rowTableCheck (2 ^ 50) [rowEntry5273] = true := by decide +kernel

/-- Rows and edges at `l = 5279`. -/
def rowEntry5279 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5279,
    [
    (3, 10559, 0), (5, 10559, 0), (7, 10559, 0), (11, 10559, 0), (13, 10559, 0), (17, 10559, 0),
    (19, 10559, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 10559, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 10559, 0), (73, 1, 0),
    (79, 358973, 0), (83, 10559, 0), (89, 10559, 0), (97, 358973, 0), (5279, 1, 0),
    (10559, 1, 0)],
    [
    (3, 10559)])

/-- The entry at `l = 5279` passes the row test (kernel evaluation). -/
theorem rowEntry5279_ok : rowTableCheck (2 ^ 50) [rowEntry5279] = true := by decide +kernel

/-- Rows and edges at `l = 5281`. -/
def rowEntry5281 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5281,
    [
    (3, 242927, 0), (5, 1, 0), (7, 1, 0), (11, 31687, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 242927, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 31687, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5281, 31687, 0), (31687, 1, 0)],
    [
    (5281, 31687)])

/-- The entry at `l = 5281` passes the row test (kernel evaluation). -/
theorem rowEntry5281_ok : rowTableCheck (2 ^ 50) [rowEntry5281] = true := by decide +kernel

/-- Rows and edges at `l = 5297`. -/
def rowEntry5297 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5297,
    [
    (3, 1, 2), (5, 1, 2), (7, 137723, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 201287, 0), (29, 6080957, 0), (31, 10435091, 0), (37, 413167, 0), (41, 349603, 0),
    (43, 1, 0), (47, 1, 0), (53, 349603, 0), (59, 1, 0), (61, 667423, 0), (67, 11091919, 0),
    (71, 1, 0), (73, 3443051, 0), (79, 233069, 0), (83, 1, 0), (89, 43382431, 0),
    (97, 1239499, 0), (5297, 1, 0), (137723, 1, 0), (201287, 1, 0), (233069, 1, 0),
    (349603, 1, 0), (413167, 1, 0), (667423, 1, 0), (1239499, 1, 0), (3443051, 10435091, 0),
    (6080957, 1, 0), (10435091, 1, 0), (11091919, 1, 0), (43382431, 1, 0)],
    [
    (7, 137723), (23, 201287), (29, 6080957), (31, 10435091), (37, 413167), (41, 349603),
    (53, 349603), (61, 667423), (67, 11091919), (73, 3443051), (79, 233069), (89, 43382431),
    (97, 1239499)])

/-- The entry at `l = 5297` passes the row test (kernel evaluation). -/
theorem rowEntry5297_ok : rowTableCheck (2 ^ 50) [rowEntry5297] = true := by decide +kernel

/-- Rows and edges at `l = 5303`. -/
def rowEntry5303 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5303,
    [
    (3, 10607, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 10607, 0), (17, 10607, 0), (19, 1, 0),
    (23, 265151, 0), (29, 2812456657, 0), (31, 1, 0), (37, 10607, 0), (41, 1, 0), (43, 10607, 0),
    (47, 1, 0), (53, 10607, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 10607, 0), (73, 1, 0),
    (79, 1, 0), (83, 10607, 0), (89, 10607, 0), (97, 1, 0), (5303, 1, 0), (10607, 1, 0)],
    [
    (3, 10607)])

/-- The entry at `l = 5303` passes the row test (kernel evaluation). -/
theorem rowEntry5303_ok : rowTableCheck (2 ^ 50) [rowEntry5303] = true := by decide +kernel

/-- Rows and edges at `l = 5309`. -/
def rowEntry5309 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5309,
    [
    (3, 1, 0), (5, 63709, 0), (7, 42473, 0), (11, 18038983909, 0), (13, 63709, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 106181, 0),
    (47, 1, 0), (53, 1, 0), (59, 169889, 0), (61, 169889, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 63709, 0), (89, 1, 0), (97, 1, 0), (5309, 42473, 0), (42473, 1, 0)],
    [
    (5309, 42473)])

/-- The entry at `l = 5309` passes the row test (kernel evaluation). -/
theorem rowEntry5309_ok : rowTableCheck (2 ^ 50) [rowEntry5309] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable23 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry5101, rowEntry5107, rowEntry5113, rowEntry5119, rowEntry5147, rowEntry5153,
    rowEntry5167, rowEntry5171, rowEntry5179, rowEntry5189, rowEntry5197, rowEntry5209,
    rowEntry5227, rowEntry5231, rowEntry5233, rowEntry5237, rowEntry5261, rowEntry5273,
    rowEntry5279, rowEntry5281, rowEntry5297, rowEntry5303, rowEntry5309]

/-- Every entry of `rowTable23` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable23_ok : rowTableCheck (2 ^ 50) rowTable23 = true :=
  rowTableCheck_cons_of rowEntry5101_ok
    (rowTableCheck_cons_of rowEntry5107_ok
    (rowTableCheck_cons_of rowEntry5113_ok
    (rowTableCheck_cons_of rowEntry5119_ok
    (rowTableCheck_cons_of rowEntry5147_ok
    (rowTableCheck_cons_of rowEntry5153_ok
    (rowTableCheck_cons_of rowEntry5167_ok
    (rowTableCheck_cons_of rowEntry5171_ok
    (rowTableCheck_cons_of rowEntry5179_ok
    (rowTableCheck_cons_of rowEntry5189_ok
    (rowTableCheck_cons_of rowEntry5197_ok
    (rowTableCheck_cons_of rowEntry5209_ok
    (rowTableCheck_cons_of rowEntry5227_ok
    (rowTableCheck_cons_of rowEntry5231_ok
    (rowTableCheck_cons_of rowEntry5233_ok
    (rowTableCheck_cons_of rowEntry5237_ok
    (rowTableCheck_cons_of rowEntry5261_ok
    (rowTableCheck_cons_of rowEntry5273_ok
    (rowTableCheck_cons_of rowEntry5279_ok
    (rowTableCheck_cons_of rowEntry5281_ok
    (rowTableCheck_cons_of rowEntry5297_ok
    (rowTableCheck_cons_of rowEntry5303_ok
    (rowTableCheck_cons_of rowEntry5309_ok
    (rowTableCheck_nil _)))))))))))))))))))))))

end OddPerfect.SixData
