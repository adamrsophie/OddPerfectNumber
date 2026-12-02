import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 5527 to 5783 (29 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 5527`. -/
def rowEntry5527 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5527,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 22109, 0), (19, 1, 0),
    (23, 22109, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 22109, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 22109, 0), (89, 1, 0), (97, 1, 0), (5527, 22109, 0), (22109, 1, 0)],
    [
    (5527, 22109)])

/-- The entry at `l = 5527` passes the row test (kernel evaluation). -/
theorem rowEntry5527_ok : rowTableCheck (2 ^ 50) [rowEntry5527] = true := by decide +kernel

/-- Rows and edges at `l = 5531`. -/
def rowEntry5531 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5531,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 44249, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 66373, 0), (61, 66373, 0), (67, 1, 0), (71, 44249, 0), (73, 1, 0), (79, 1, 0),
    (83, 44249, 0), (89, 44249, 0), (97, 66373, 0), (5531, 1438061, 0), (1438061, 44249, 0)],
    [
    (5531, 1438061)])

/-- The entry at `l = 5531` passes the row test (kernel evaluation). -/
theorem rowEntry5531_ok : rowTableCheck (2 ^ 50) [rowEntry5531] = true := by decide +kernel

/-- Rows and edges at `l = 5557`. -/
def rowEntry5557 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5557,
    [
    (3, 1, 0), (5, 22229, 0), (7, 22229, 0), (11, 1, 0), (13, 4199925031, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 33343, 0),
    (47, 1, 0), (53, 33343, 0), (59, 741181547, 0), (61, 22229, 0), (67, 33343, 0),
    (71, 741181547, 0), (73, 741181547, 0), (79, 1, 0), (83, 33343, 0), (89, 22229, 0),
    (97, 1, 0), (5557, 4199925031, 0), (22229, 1, 0)],
    [
    (5557, 22229)])

/-- The entry at `l = 5557` passes the row test (kernel evaluation). -/
theorem rowEntry5557_ok : rowTableCheck (2 ^ 50) [rowEntry5557] = true := by decide +kernel

/-- Rows and edges at `l = 5563`. -/
def rowEntry5563 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5563,
    [
    (3, 2736997, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 55631, 0), (37, 122387, 0), (41, 1, 0), (43, 1, 0),
    (47, 122387, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 55631, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5563, 1, 0), (2736997, 1, 0)],
    [
    (3, 2736997)])

/-- The entry at `l = 5563` passes the row test (kernel evaluation). -/
theorem rowEntry5563_ok : rowTableCheck (2 ^ 50) [rowEntry5563] = true := by decide +kernel

/-- Rows and edges at `l = 5569`. -/
def rowEntry5569 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5569,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 22277, 0),
    (23, 22277, 0), (29, 22277, 0), (31, 1, 0), (37, 22277, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 22277, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 22277, 0),
    (73, 22277, 0), (79, 1, 0), (83, 22277, 0), (89, 1, 0), (97, 1, 0), (5569, 22277, 0),
    (22277, 1, 0)],
    [
    (5569, 22277)])

/-- The entry at `l = 5569` passes the row test (kernel evaluation). -/
theorem rowEntry5569_ok : rowTableCheck (2 ^ 50) [rowEntry5569] = true := by decide +kernel

/-- Rows and edges at `l = 5573`. -/
def rowEntry5573 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5573,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1839091, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1839091, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5573, 367819, 0), (367819, 1, 0)],
    [
    (5573, 367819)])

/-- The entry at `l = 5573` passes the row test (kernel evaluation). -/
theorem rowEntry5573_ok : rowTableCheck (2 ^ 50) [rowEntry5573] = true := by decide +kernel

/-- Rows and edges at `l = 5581`. -/
def rowEntry5581 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5581,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 33487, 0), (47, 33487, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 33487, 0), (5581, 56044403, 0), (56044403, 1, 0)],
    [
    (5581, 56044403)])

/-- The entry at `l = 5581` passes the row test (kernel evaluation). -/
theorem rowEntry5581_ok : rowTableCheck (2 ^ 50) [rowEntry5581] = true := by decide +kernel

/-- Rows and edges at `l = 5591`. -/
def rowEntry5591 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5591,
    [
    (3, 1, 0), (5, 32137069, 0), (7, 33547, 0), (11, 480827, 0), (13, 44729, 0), (17, 1, 0),
    (19, 3751259087, 0), (23, 1, 0), (29, 1, 0), (31, 111821, 0), (37, 44729, 0),
    (41, 1500523763, 0), (43, 33547, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0),
    (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 33547, 0), (89, 1, 0), (97, 1, 0),
    (5591, 1, 0), (33547, 1, 0), (480827, 1, 0), (32137069, 1, 0)],
    [
    (5, 32137069), (7, 33547), (11, 480827)])

/-- The entry at `l = 5591` passes the row test (kernel evaluation). -/
theorem rowEntry5591_ok : rowTableCheck (2 ^ 50) [rowEntry5591] = true := by decide +kernel

/-- Rows and edges at `l = 5623`. -/
def rowEntry5623 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5623,
    [
    (3, 1, 0), (5, 33739, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 67477, 0), (19, 33739, 0),
    (23, 1, 0), (29, 1, 0), (31, 33739, 0), (37, 1, 0), (41, 33739, 0), (43, 33739, 0),
    (47, 33739, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 67477, 0), (73, 1, 0),
    (79, 1, 0), (83, 236167, 0), (89, 1, 0), (97, 1, 0), (5623, 67477, 0), (67477, 236167, 0)],
    [
    (5623, 67477)])

/-- The entry at `l = 5623` passes the row test (kernel evaluation). -/
theorem rowEntry5623_ok : rowTableCheck (2 ^ 50) [rowEntry5623] = true := by decide +kernel

/-- Rows and edges at `l = 5639`. -/
def rowEntry5639 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5639,
    [
    (3, 11279, 0), (5, 11279, 0), (7, 1, 0), (11, 1, 0), (13, 101503, 0), (17, 11279, 0),
    (19, 11279, 0), (23, 1, 0), (29, 1, 0), (31, 11279, 0), (37, 1, 0), (41, 11279, 0),
    (43, 1, 0), (47, 11279, 0), (53, 11279, 0), (59, 1144852337, 0), (61, 1, 0), (67, 1, 0),
    (71, 11279, 0), (73, 11279, 0), (79, 11279, 0), (83, 11279, 0), (89, 1, 0), (97, 11279, 0),
    (5639, 1, 0), (11279, 101503, 0)],
    [
    (3, 11279)])

/-- The entry at `l = 5639` passes the row test (kernel evaluation). -/
theorem rowEntry5639_ok : rowTableCheck (2 ^ 50) [rowEntry5639] = true := by decide +kernel

/-- Rows and edges at `l = 5641`. -/
def rowEntry5641 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5641,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (5641, 3813317, 0), (3813317, 1, 0)],
    [
    (5641, 3813317)])

/-- The entry at `l = 5641` passes the row test (kernel evaluation). -/
theorem rowEntry5641_ok : rowTableCheck (2 ^ 50) [rowEntry5641] = true := by decide +kernel

/-- Rows and edges at `l = 5647`. -/
def rowEntry5647 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5647,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 90353, 0), (29, 1, 0), (31, 1, 0), (37, 90353, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5647, 203293, 0), (203293, 1, 0)],
    [
    (5647, 203293)])

/-- The entry at `l = 5647` passes the row test (kernel evaluation). -/
theorem rowEntry5647_ok : rowTableCheck (2 ^ 50) [rowEntry5647] = true := by decide +kernel

/-- Rows and edges at `l = 5651`. -/
def rowEntry5651 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5651,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 745933, 0),
    (59, 1, 0), (61, 1, 0), (67, 745933, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (5651, 655517, 0), (655517, 1, 0)],
    [
    (5651, 655517)])

/-- The entry at `l = 5651` passes the row test (kernel evaluation). -/
theorem rowEntry5651_ok : rowTableCheck (2 ^ 50) [rowEntry5651] = true := by decide +kernel

/-- Rows and edges at `l = 5653`. -/
def rowEntry5653 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5653,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 22613, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 22613, 0), (47, 22613, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 124367, 0), (73, 1, 0), (79, 22613, 0),
    (83, 1, 0), (89, 1, 0), (97, 22613, 0), (5653, 2812310971, 0), (22613, 1, 0)],
    [
    (5653, 22613)])

/-- The entry at `l = 5653` passes the row test (kernel evaluation). -/
theorem rowEntry5653_ok : rowTableCheck (2 ^ 50) [rowEntry5653] = true := by decide +kernel

/-- Rows and edges at `l = 5657`. -/
def rowEntry5657 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5657,
    [
    (3, 203653, 0), (5, 1, 0), (7, 94853679617, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 644899, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 147083, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5657, 203653, 0), (203653, 1, 0)],
    [
    (3, 203653)])

/-- The entry at `l = 5657` passes the row test (kernel evaluation). -/
theorem rowEntry5657_ok : rowTableCheck (2 ^ 50) [rowEntry5657] = true := by decide +kernel

/-- Rows and edges at `l = 5659`. -/
def rowEntry5659 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5659,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 22637, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 22637, 0), (37, 22637, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 8198600749, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 362177, 0), (89, 1, 0), (97, 1, 0), (5659, 22637, 0), (22637, 1, 0)],
    [
    (5659, 22637)])

/-- The entry at `l = 5659` passes the row test (kernel evaluation). -/
theorem rowEntry5659_ok : rowTableCheck (2 ^ 50) [rowEntry5659] = true := by decide +kernel

/-- Rows and edges at `l = 5669`. -/
def rowEntry5669 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5669,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 136057, 0),
    (59, 136057, 0), (61, 1, 0), (67, 4693933, 0), (71, 1, 0), (73, 1, 0), (79, 102043, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5669, 102043, 0), (102043, 4693933, 0)],
    [
    (5669, 102043)])

/-- The entry at `l = 5669` passes the row test (kernel evaluation). -/
theorem rowEntry5669_ok : rowTableCheck (2 ^ 50) [rowEntry5669] = true := by decide +kernel

/-- Rows and edges at `l = 5683`. -/
def rowEntry5683 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5683,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 295517, 0), (31, 1, 0), (37, 136393, 0), (41, 1, 0), (43, 136393, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 295517, 0), (89, 1, 0), (97, 1, 0), (5683, 409177, 0), (409177, 1, 0)],
    [
    (5683, 409177)])

/-- The entry at `l = 5683` passes the row test (kernel evaluation). -/
theorem rowEntry5683_ok : rowTableCheck (2 ^ 50) [rowEntry5683] = true := by decide +kernel

/-- Rows and edges at `l = 5689`. -/
def rowEntry5689 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5689,
    [
    (3, 1, 0), (5, 1334856378461, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 238939, 0),
    (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 5586599, 0), (43, 1, 0),
    (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5689, 27443737, 0), (27443737, 1, 0)],
    [
    (5689, 27443737)])

/-- The entry at `l = 5689` passes the row test (kernel evaluation). -/
theorem rowEntry5689_ok : rowTableCheck (2 ^ 50) [rowEntry5689] = true := by decide +kernel

/-- Rows and edges at `l = 5693`. -/
def rowEntry5693 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5693,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 34159, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0), (83, 34159, 0),
    (89, 1, 0), (97, 1, 0), (5693, 34159, 0), (34159, 1, 0)],
    [
    (5693, 34159)])

/-- The entry at `l = 5693` passes the row test (kernel evaluation). -/
theorem rowEntry5693_ok : rowTableCheck (2 ^ 50) [rowEntry5693] = true := by decide +kernel

/-- Rows and edges at `l = 5701`. -/
def rowEntry5701 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5701,
    [
    (3, 205237, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 741131, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 741131, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5701, 205237, 0), (205237, 1, 0)],
    [
    (3, 205237)])

/-- The entry at `l = 5701` passes the row test (kernel evaluation). -/
theorem rowEntry5701_ok : rowTableCheck (2 ^ 50) [rowEntry5701] = true := by decide +kernel

/-- Rows and edges at `l = 5711`. -/
def rowEntry5711 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5711,
    [
    (3, 11423, 0), (5, 1, 0), (7, 1304746483, 0), (11, 34267, 0), (13, 11423, 0), (17, 11423, 0),
    (19, 17612929597, 0), (23, 11423, 0), (29, 1, 0), (31, 391431941, 0), (37, 11423, 0),
    (41, 391431941, 0), (43, 11423, 0), (47, 1, 0), (53, 1304746483, 0), (59, 1, 0),
    (61, 11423, 0), (67, 1, 0), (71, 11423, 0), (73, 1304746483, 0), (79, 391431941, 0),
    (83, 11423, 0), (89, 1, 0), (97, 513991, 0), (5711, 1, 0), (11423, 34267, 0)],
    [
    (3, 11423)])

/-- The entry at `l = 5711` passes the row test (kernel evaluation). -/
theorem rowEntry5711_ok : rowTableCheck (2 ^ 50) [rowEntry5711] = true := by decide +kernel

/-- Rows and edges at `l = 5717`. -/
def rowEntry5717 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5717,
    [
    (3, 1, 0), (5, 1, 0), (7, 34303, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 45737, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 34303, 0),
    (53, 6494513, 0), (59, 1, 0), (61, 45737, 0), (67, 34303, 0), (71, 1, 0), (73, 1, 0),
    (79, 34303, 0), (83, 45737, 0), (89, 45737, 0), (97, 1, 0), (5717, 222781279439, 0),
    (34303, 45737, 0)],
    [
    (5717, 34303)])

/-- The entry at `l = 5717` passes the row test (kernel evaluation). -/
theorem rowEntry5717_ok : rowTableCheck (2 ^ 50) [rowEntry5717] = true := by decide +kernel

/-- Rows and edges at `l = 5737`. -/
def rowEntry5737 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5737,
    [
    (3, 1, 2), (5, 4188011, 0), (7, 6746713, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5737, 1, 0), (4188011, 1, 0), (6746713, 1, 0)],
    [
    (5, 4188011), (7, 6746713)])

/-- The entry at `l = 5737` passes the row test (kernel evaluation). -/
theorem rowEntry5737_ok : rowTableCheck (2 ^ 50) [rowEntry5737] = true := by decide +kernel

/-- Rows and edges at `l = 5741`. -/
def rowEntry5741 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5741,
    [
    (3, 11483, 0), (5, 1, 0), (7, 11483, 0), (11, 11483, 0), (13, 11483, 0), (17, 11483, 0),
    (19, 1, 0), (23, 1, 0), (29, 11483, 0), (31, 11483, 0), (37, 1, 0), (41, 1, 0),
    (43, 11483, 0), (47, 11483, 0), (53, 1, 0), (59, 11483, 0), (61, 11483, 0), (67, 1, 0),
    (71, 11483, 0), (73, 1, 0), (79, 11483, 0), (83, 1, 0), (89, 11483, 0), (97, 1, 0),
    (5741, 11483, 0), (11483, 1, 0)],
    [
    (3, 11483)])

/-- The entry at `l = 5741` passes the row test (kernel evaluation). -/
theorem rowEntry5741_ok : rowTableCheck (2 ^ 50) [rowEntry5741] = true := by decide +kernel

/-- Rows and edges at `l = 5743`. -/
def rowEntry5743 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5743,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 241207, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 22973, 0), (31, 22973, 0), (37, 1, 0), (41, 1, 0), (43, 22973, 0),
    (47, 22973, 0), (53, 1, 0), (59, 22973, 0), (61, 1, 0), (67, 22973, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 22973, 0), (5743, 22973, 0),
    (22973, 241207, 0)],
    [
    (5743, 22973)])

/-- The entry at `l = 5743` passes the row test (kernel evaluation). -/
theorem rowEntry5743_ok : rowTableCheck (2 ^ 50) [rowEntry5743] = true := by decide +kernel

/-- Rows and edges at `l = 5749`. -/
def rowEntry5749 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5749,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 103483, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5749, 103483, 0), (103483, 1, 0)],
    [
    (5749, 103483)])

/-- The entry at `l = 5749` passes the row test (kernel evaluation). -/
theorem rowEntry5749_ok : rowTableCheck (2 ^ 50) [rowEntry5749] = true := by decide +kernel

/-- Rows and edges at `l = 5779`. -/
def rowEntry5779 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5779,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 57791, 0), (13, 1, 0), (17, 57791, 0), (19, 1, 0),
    (23, 1, 0), (29, 1335954547, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 23117, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 23117, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5779, 23117, 0), (23117, 1, 0)],
    [
    (5779, 23117)])

/-- The entry at `l = 5779` passes the row test (kernel evaluation). -/
theorem rowEntry5779_ok : rowTableCheck (2 ^ 50) [rowEntry5779] = true := by decide +kernel

/-- Rows and edges at `l = 5783`. -/
def rowEntry5783 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5783,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 80963, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 312283, 0),
    (83, 1, 0), (89, 312283, 0), (97, 80963, 0), (5783, 208189, 0), (208189, 1, 0)],
    [
    (5783, 208189)])

/-- The entry at `l = 5783` passes the row test (kernel evaluation). -/
theorem rowEntry5783_ok : rowTableCheck (2 ^ 50) [rowEntry5783] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable25 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry5527, rowEntry5531, rowEntry5557, rowEntry5563, rowEntry5569, rowEntry5573,
    rowEntry5581, rowEntry5591, rowEntry5623, rowEntry5639, rowEntry5641, rowEntry5647,
    rowEntry5651, rowEntry5653, rowEntry5657, rowEntry5659, rowEntry5669, rowEntry5683,
    rowEntry5689, rowEntry5693, rowEntry5701, rowEntry5711, rowEntry5717, rowEntry5737,
    rowEntry5741, rowEntry5743, rowEntry5749, rowEntry5779, rowEntry5783]

/-- Every entry of `rowTable25` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable25_ok : rowTableCheck (2 ^ 50) rowTable25 = true :=
  rowTableCheck_cons_of rowEntry5527_ok
    (rowTableCheck_cons_of rowEntry5531_ok
    (rowTableCheck_cons_of rowEntry5557_ok
    (rowTableCheck_cons_of rowEntry5563_ok
    (rowTableCheck_cons_of rowEntry5569_ok
    (rowTableCheck_cons_of rowEntry5573_ok
    (rowTableCheck_cons_of rowEntry5581_ok
    (rowTableCheck_cons_of rowEntry5591_ok
    (rowTableCheck_cons_of rowEntry5623_ok
    (rowTableCheck_cons_of rowEntry5639_ok
    (rowTableCheck_cons_of rowEntry5641_ok
    (rowTableCheck_cons_of rowEntry5647_ok
    (rowTableCheck_cons_of rowEntry5651_ok
    (rowTableCheck_cons_of rowEntry5653_ok
    (rowTableCheck_cons_of rowEntry5657_ok
    (rowTableCheck_cons_of rowEntry5659_ok
    (rowTableCheck_cons_of rowEntry5669_ok
    (rowTableCheck_cons_of rowEntry5683_ok
    (rowTableCheck_cons_of rowEntry5689_ok
    (rowTableCheck_cons_of rowEntry5693_ok
    (rowTableCheck_cons_of rowEntry5701_ok
    (rowTableCheck_cons_of rowEntry5711_ok
    (rowTableCheck_cons_of rowEntry5717_ok
    (rowTableCheck_cons_of rowEntry5737_ok
    (rowTableCheck_cons_of rowEntry5741_ok
    (rowTableCheck_cons_of rowEntry5743_ok
    (rowTableCheck_cons_of rowEntry5749_ok
    (rowTableCheck_cons_of rowEntry5779_ok
    (rowTableCheck_cons_of rowEntry5783_ok
    (rowTableCheck_nil _)))))))))))))))))))))))))))))

end OddPerfect.SixData
