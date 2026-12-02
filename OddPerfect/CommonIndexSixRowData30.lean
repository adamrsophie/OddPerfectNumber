import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 9643 to 9677 (4 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 9643`. -/
def rowEntry9643 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9643,
    [
    (3, 1, 2), (5, 96431, 0), (7, 1, 2), (11, 1, 0), (13, 1, 0), (17, 57859, 0), (19, 1, 0),
    (23, 96431, 0), (29, 289291, 0), (31, 231433, 0), (37, 57859, 0), (41, 57859, 0),
    (43, 16701677, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 13390481947, 0),
    (71, 1, 0), (73, 231433, 0), (79, 1, 0), (83, 57859, 0), (89, 96431, 0), (97, 1, 0),
    (9643, 1, 0), (57859, 289291, 0), (96431, 1, 0), (231433, 57859, 0), (289291, 617153, 0),
    (16701677, 617153, 0)],
    [
    (5, 96431), (17, 57859), (23, 96431), (29, 289291), (31, 231433), (37, 57859), (41, 57859),
    (43, 16701677), (67, 57859), (73, 231433), (83, 57859), (89, 96431)])

/-- The entry at `l = 9643` passes the row test (kernel evaluation). -/
theorem rowEntry9643_ok : rowTableCheck (2 ^ 50) [rowEntry9643] = true := by decide +kernel

/-- Rows and edges at `l = 9649`. -/
def rowEntry9649 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9649,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (9649, 3878899, 0), (3878899, 1, 0)],
    [
    (9649, 3878899)])

/-- The entry at `l = 9649` passes the row test (kernel evaluation). -/
theorem rowEntry9649_ok : rowTableCheck (2 ^ 50) [rowEntry9649] = true := by decide +kernel

/-- Rows and edges at `l = 9661`. -/
def rowEntry9661 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9661,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (9661, 8501681, 0), (8501681, 1, 0)],
    [
    (9661, 8501681)])

/-- The entry at `l = 9661` passes the row test (kernel evaluation). -/
theorem rowEntry9661_ok : rowTableCheck (2 ^ 50) [rowEntry9661] = true := by decide +kernel

/-- Rows and edges at `l = 9677`. -/
def rowEntry9677 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (9677,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 77417, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 77417, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (9677, 77417, 0), (77417, 1, 0)],
    [
    (9677, 77417)])

/-- The entry at `l = 9677` passes the row test (kernel evaluation). -/
theorem rowEntry9677_ok : rowTableCheck (2 ^ 50) [rowEntry9677] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable30 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry9643, rowEntry9649, rowEntry9661, rowEntry9677]

/-- Every entry of `rowTable30` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable30_ok : rowTableCheck (2 ^ 50) rowTable30 = true :=
  rowTableCheck_cons_of rowEntry9643_ok
    (rowTableCheck_cons_of rowEntry9649_ok
    (rowTableCheck_cons_of rowEntry9661_ok
    (rowTableCheck_cons_of rowEntry9677_ok
    (rowTableCheck_nil _))))

end OddPerfect.SixData
