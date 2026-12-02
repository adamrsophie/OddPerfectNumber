import OddPerfect.CommonIndexSixTables

/-! # Row tests for the common index primes 5791 to 5927 (20 primes)

Setting: N = q^a m^2 odd perfect, J the Euler index, l a prime dividing e + 1 for every
ordinary exponent e. A common index prime is not known to exist for an odd perfect number;
nothing is excluded here.

Generated data: entries `(l, rows, edges)` for `rowCheck3F` with `Qb = 2 ^ 50`; rows are
`(head, shared part, witness)`, edges are `(parent, forced prime)`. Each entry is checked by
one kernel evaluation. No published source was checked; novelty not verified. -/

namespace OddPerfect.SixData

/-- Rows and edges at `l = 5791`. -/
def rowEntry5791 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5791,
    [
    (3, 9659389, 0), (5, 1, 0), (7, 1, 0), (11, 451699, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 34747, 0), (31, 34747, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 92657, 0), (59, 34747, 0), (61, 1, 0), (67, 34747, 0), (71, 41853074243, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0), (5791, 1, 0), (9659389, 1, 0)],
    [
    (3, 9659389)])

/-- The entry at `l = 5791` passes the row test (kernel evaluation). -/
theorem rowEntry5791_ok : rowTableCheck (2 ^ 50) [rowEntry5791] = true := by decide +kernel

/-- Rows and edges at `l = 5801`. -/
def rowEntry5801 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5801,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0), (23, 1, 0),
    (29, 34807, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0), (53, 1, 0),
    (59, 1, 0), (61, 1, 0), (67, 34807, 0), (71, 34807, 0), (73, 1, 0), (79, 1, 0), (83, 1, 0),
    (89, 1, 0), (97, 1, 0), (5801, 2958511, 0), (2958511, 1, 0)],
    [
    (5801, 2958511)])

/-- The entry at `l = 5801` passes the row test (kernel evaluation). -/
theorem rowEntry5801_ok : rowTableCheck (2 ^ 50) [rowEntry5801] = true := by decide +kernel

/-- Rows and edges at `l = 5807`. -/
def rowEntry5807 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5807,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1618701251, 0), (13, 1, 0), (17, 46457, 0), (19, 1, 0),
    (23, 1, 0), (29, 5395562437, 0), (31, 1, 0), (37, 1, 0), (41, 46457, 0), (43, 5395562437, 0),
    (47, 1, 0), (53, 348421, 0), (59, 34843, 0), (61, 46457, 0), (67, 1, 0), (71, 34843, 0),
    (73, 348421, 0), (79, 46457, 0), (83, 1, 0), (89, 1618701251, 0), (97, 1, 0),
    (5807, 6619981, 0), (6619981, 1, 0)],
    [
    (5807, 6619981)])

/-- The entry at `l = 5807` passes the row test (kernel evaluation). -/
theorem rowEntry5807_ok : rowTableCheck (2 ^ 50) [rowEntry5807] = true := by decide +kernel

/-- Rows and edges at `l = 5813`. -/
def rowEntry5813 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5813,
    [
    (3, 4127231, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5813, 1, 0), (4127231, 1, 0)],
    [
    (3, 4127231)])

/-- The entry at `l = 5813` passes the row test (kernel evaluation). -/
theorem rowEntry5813_ok : rowTableCheck (2 ^ 50) [rowEntry5813] = true := by decide +kernel

/-- Rows and edges at `l = 5821`. -/
def rowEntry5821 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5821,
    [
    (3, 1, 2), (5, 104779, 0), (7, 1, 2), (11, 826583, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 2200339, 0), (31, 1, 0), (37, 1, 0), (41, 58211, 0), (43, 1, 0), (47, 1, 0),
    (53, 59024941, 0), (59, 442397, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 3667231, 0),
    (79, 1, 0), (83, 1, 0), (89, 1, 0), (97, 58211, 0), (5821, 1, 0), (58211, 1, 0),
    (104779, 1, 0), (442397, 1, 0), (826583, 1, 0), (2200339, 1, 0), (3667231, 1, 0),
    (59024941, 58211, 0)],
    [
    (5, 104779), (11, 826583), (29, 2200339), (41, 58211), (53, 59024941), (59, 442397),
    (73, 3667231), (97, 58211)])

/-- The entry at `l = 5821` passes the row test (kernel evaluation). -/
theorem rowEntry5821_ok : rowTableCheck (2 ^ 50) [rowEntry5821] = true := by decide +kernel

/-- Rows and edges at `l = 5827`. -/
def rowEntry5827 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5827,
    [
    (3, 1, 2), (5, 1, 2), (7, 39367213, 0), (11, 1, 0), (13, 1, 0), (17, 268043, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 58271, 0), (41, 2037328973, 0), (43, 1, 0),
    (47, 58271, 0), (53, 34963, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 34963, 0), (79, 146004458581, 0), (83, 34963, 0), (89, 1, 0), (97, 87603677393, 0),
    (5827, 1, 0), (34963, 58271, 0), (58271, 1, 0), (268043, 1, 0), (39367213, 1, 0)],
    [
    (7, 39367213), (17, 268043), (37, 58271), (41, 34963), (47, 58271), (53, 34963), (73, 34963),
    (79, 58271), (83, 34963), (97, 34963)])

/-- The entry at `l = 5827` passes the row test (kernel evaluation). -/
theorem rowEntry5827_ok : rowTableCheck (2 ^ 50) [rowEntry5827] = true := by decide +kernel

/-- Rows and edges at `l = 5839`. -/
def rowEntry5839 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5839,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 23357, 0), (13, 1, 0), (17, 23357, 0), (19, 1, 0),
    (23, 23357, 0), (29, 2756009, 0), (31, 23357, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0),
    (47, 1, 0), (53, 23357, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 23357, 0),
    (79, 23357, 0), (83, 2756009, 0), (89, 1, 0), (97, 1, 0), (5839, 23357, 0), (23357, 1, 0)],
    [
    (5839, 23357)])

/-- The entry at `l = 5839` passes the row test (kernel evaluation). -/
theorem rowEntry5839_ok : rowTableCheck (2 ^ 50) [rowEntry5839] = true := by decide +kernel

/-- Rows and edges at `l = 5843`. -/
def rowEntry5843 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5843,
    [
    (3, 6252011, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 35059, 0), (29, 1, 0), (31, 35059, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 35059, 0), (61, 1, 0), (67, 35059, 0), (71, 70117, 0), (73, 35059, 0),
    (79, 1, 0), (83, 70117, 0), (89, 1, 0), (97, 1, 0), (5843, 1, 0), (6252011, 1, 0)],
    [
    (3, 6252011)])

/-- The entry at `l = 5843` passes the row test (kernel evaluation). -/
theorem rowEntry5843_ok : rowTableCheck (2 ^ 50) [rowEntry5843] = true := by decide +kernel

/-- Rows and edges at `l = 5849`. -/
def rowEntry5849 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5849,
    [
    (3, 11699, 0), (5, 11699, 0), (7, 1, 0), (11, 11699, 0), (13, 11699, 0), (17, 1, 0),
    (19, 11699, 0), (23, 11699, 0), (29, 1, 0), (31, 11699, 0), (37, 11699, 0), (41, 1, 0),
    (43, 11699, 0), (47, 11699, 0), (53, 1, 0), (59, 1, 0), (61, 11699, 0), (67, 11699, 0),
    (71, 11699, 0), (73, 11699, 0), (79, 11699, 0), (83, 14369776409, 0), (89, 11699, 0),
    (97, 1, 0), (5849, 14369776409, 0), (11699, 1, 0)],
    [
    (3, 11699)])

/-- The entry at `l = 5849` passes the row test (kernel evaluation). -/
theorem rowEntry5849_ok : rowTableCheck (2 ^ 50) [rowEntry5849] = true := by decide +kernel

/-- Rows and edges at `l = 5851`. -/
def rowEntry5851 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5851,
    [
    (3, 1, 2), (5, 1, 2), (7, 2281891, 0), (11, 35107, 0), (13, 1, 0), (17, 1, 0),
    (19, 1053181, 0), (23, 29898611, 0), (29, 5160583, 0), (31, 35107, 0), (37, 3639323, 0),
    (41, 690419, 0), (43, 1, 0), (47, 2054145677, 0), (53, 351061, 0), (59, 1, 0), (61, 1, 0),
    (67, 2054145677, 0), (71, 20540930171, 0), (73, 35107, 0), (79, 32367733, 0), (83, 58511, 0),
    (89, 1, 0), (97, 351061, 0), (5851, 1, 0), (35107, 58511, 0), (58511, 1, 0), (351061, 1, 0),
    (690419, 1, 0), (1053181, 35107, 0), (2281891, 1, 0), (3639323, 58511, 0), (5160583, 1, 0),
    (29898611, 35107, 0), (32367733, 1, 0)],
    [
    (7, 2281891), (11, 35107), (19, 1053181), (23, 29898611), (29, 5160583), (31, 35107),
    (37, 3639323), (41, 690419), (47, 35107), (53, 351061), (67, 35107), (71, 58511),
    (73, 35107), (79, 32367733), (83, 58511), (97, 351061)])

/-- The entry at `l = 5851` passes the row test (kernel evaluation). -/
theorem rowEntry5851_ok : rowTableCheck (2 ^ 50) [rowEntry5851] = true := by decide +kernel

/-- Rows and edges at `l = 5857`. -/
def rowEntry5857 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5857,
    [
    (3, 1, 2), (5, 1, 2), (7, 64649567, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 374849, 0), (31, 65246981, 0), (37, 8574649, 0), (41, 1019119, 0),
    (43, 163997, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0),
    (73, 1, 0), (79, 1, 0), (83, 1, 0), (89, 878551, 0), (97, 23650567, 0), (5857, 1, 0),
    (163997, 1, 0), (374849, 1, 0), (878551, 234281, 0), (1019119, 234281, 0), (8574649, 1, 0),
    (23650567, 374849, 0), (64649567, 1, 0), (65246981, 1, 0)],
    [
    (7, 64649567), (29, 374849), (31, 65246981), (37, 8574649), (41, 1019119), (43, 163997),
    (89, 878551), (97, 23650567)])

/-- The entry at `l = 5857` passes the row test (kernel evaluation). -/
theorem rowEntry5857_ok : rowTableCheck (2 ^ 50) [rowEntry5857] = true := by decide +kernel

/-- Rows and edges at `l = 5861`. -/
def rowEntry5861 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5861,
    [
    (3, 1, 0), (5, 105499, 0), (7, 1, 0), (11, 597823, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 597823, 0), (29, 1, 0), (31, 105499, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 4946742611, 0), (59, 1, 0), (61, 46889, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 1, 0), (89, 105499, 0), (97, 1, 0), (5861, 1160479, 0), (1160479, 1, 0)],
    [
    (5861, 1160479)])

/-- The entry at `l = 5861` passes the row test (kernel evaluation). -/
theorem rowEntry5861_ok : rowTableCheck (2 ^ 50) [rowEntry5861] = true := by decide +kernel

/-- Rows and edges at `l = 5867`. -/
def rowEntry5867 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5867,
    [
    (3, 1, 2), (5, 1, 2), (7, 1, 2), (11, 915253, 0), (13, 1, 0), (17, 750977, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 105607, 0), (43, 1, 0), (47, 105607, 0),
    (53, 82139, 0), (59, 1, 0), (61, 3109511, 0), (67, 211213, 0), (71, 1, 0), (73, 1, 0),
    (79, 1, 0), (83, 15878563768030571, 0), (89, 85587797, 0), (97, 1, 0), (5867, 1, 0),
    (82139, 211213, 0), (105607, 750977, 0), (211213, 1, 0), (750977, 1, 0), (915253, 1, 0),
    (3109511, 1, 0), (85587797, 1, 0)],
    [
    (11, 915253), (17, 750977), (41, 105607), (47, 105607), (53, 82139), (61, 3109511),
    (67, 211213), (83, 82139), (89, 85587797)])

/-- The entry at `l = 5867` passes the row test (kernel evaluation). -/
theorem rowEntry5867_ok : rowTableCheck (2 ^ 50) [rowEntry5867] = true := by decide +kernel

/-- Rows and edges at `l = 5869`. -/
def rowEntry5869 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5869,
    [
    (3, 5481647, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 70429, 0), (37, 1, 0), (41, 70429, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5869, 1, 0), (5481647, 1, 0)],
    [
    (3, 5481647)])

/-- The entry at `l = 5869` passes the row test (kernel evaluation). -/
theorem rowEntry5869_ok : rowTableCheck (2 ^ 50) [rowEntry5869] = true := by decide +kernel

/-- Rows and edges at `l = 5879`. -/
def rowEntry5879 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5879,
    [
    (3, 1, 2), (5, 4879571, 0), (7, 1, 2), (11, 13662797, 0), (13, 1, 0), (17, 1, 0),
    (19, 6043613, 0), (23, 7348751, 0), (29, 928883, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0),
    (43, 2998291, 0), (47, 1, 0), (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 82307, 0),
    (71, 423289, 0), (73, 82307, 0), (79, 73064213, 0), (83, 1, 0), (89, 1, 0), (97, 1, 0),
    (5879, 1, 0), (82307, 1, 0), (423289, 1, 0), (928883, 1, 0), (2998291, 1, 0),
    (4879571, 1, 0), (6043613, 1, 0), (7348751, 1, 0), (13662797, 1, 0), (73064213, 82307, 0)],
    [
    (5, 4879571), (11, 13662797), (19, 6043613), (23, 7348751), (29, 928883), (43, 2998291),
    (67, 82307), (71, 423289), (73, 82307), (79, 73064213)])

/-- The entry at `l = 5879` passes the row test (kernel evaluation). -/
theorem rowEntry5879_ok : rowTableCheck (2 ^ 50) [rowEntry5879] = true := by decide +kernel

/-- Rows and edges at `l = 5881`. -/
def rowEntry5881 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5881,
    [
    (3, 1, 2), (5, 1399679, 0), (7, 1, 2), (11, 1, 0), (13, 458719, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 458719, 0), (59, 70573, 0), (61, 29357953, 0), (67, 1, 0), (71, 176431, 0),
    (73, 9562507, 0), (79, 1870159, 0), (83, 623387, 0), (89, 1, 0), (97, 1, 0), (5881, 1, 0),
    (70573, 1, 0), (176431, 1, 0), (458719, 1, 0), (623387, 1, 0), (1399679, 1, 0),
    (1870159, 1, 0), (9562507, 1, 0), (29357953, 1, 0)],
    [
    (5, 1399679), (13, 458719), (53, 458719), (59, 70573), (61, 29357953), (71, 176431),
    (73, 9562507), (79, 1870159), (83, 623387)])

/-- The entry at `l = 5881` passes the row test (kernel evaluation). -/
theorem rowEntry5881_ok : rowTableCheck (2 ^ 50) [rowEntry5881] = true := by decide +kernel

/-- Rows and edges at `l = 5897`. -/
def rowEntry5897 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5897,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 33105911323, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 400997, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5897, 82559, 0), (82559, 1, 0)],
    [
    (5897, 82559)])

/-- The entry at `l = 5897` passes the row test (kernel evaluation). -/
theorem rowEntry5897_ok : rowTableCheck (2 ^ 50) [rowEntry5897] = true := by decide +kernel

/-- Rows and edges at `l = 5903`. -/
def rowEntry5903 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5903,
    [
    (3, 11807, 0), (5, 1, 0), (7, 418192133, 0), (11, 1, 0), (13, 11807, 0), (17, 11807, 0),
    (19, 11807, 0), (23, 35419, 0), (29, 11807, 0), (31, 11807, 0), (37, 11807, 0),
    (41, 418192133, 0), (43, 1, 0), (47, 11807, 0), (53, 35419, 0), (59, 1, 0),
    (61, 418192133, 0), (67, 1, 0), (71, 418192133, 0), (73, 11807, 0), (79, 35419, 0),
    (83, 1, 0), (89, 1, 0), (97, 11807, 0), (5903, 1, 0), (11807, 1, 0)],
    [
    (3, 11807)])

/-- The entry at `l = 5903` passes the row test (kernel evaluation). -/
theorem rowEntry5903_ok : rowTableCheck (2 ^ 50) [rowEntry5903] = true := by decide +kernel

/-- Rows and edges at `l = 5923`. -/
def rowEntry5923 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5923,
    [
    (3, 1, 0), (5, 1, 0), (7, 1, 0), (11, 1, 0), (13, 213229, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 1, 0), (37, 1, 0), (41, 1, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 213229, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 1, 0), (5923, 379073, 0), (379073, 1, 0)],
    [
    (5923, 379073)])

/-- The entry at `l = 5923` passes the row test (kernel evaluation). -/
theorem rowEntry5923_ok : rowTableCheck (2 ^ 50) [rowEntry5923] = true := by decide +kernel

/-- Rows and edges at `l = 5927`. -/
def rowEntry5927 : ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  (5927,
    [
    (3, 497869, 0), (5, 1, 0), (7, 1, 0), (11, 497869, 0), (13, 1, 0), (17, 1, 0), (19, 1, 0),
    (23, 1, 0), (29, 1, 0), (31, 47417, 0), (37, 1, 0), (41, 47417, 0), (43, 1, 0), (47, 1, 0),
    (53, 1, 0), (59, 1, 0), (61, 1, 0), (67, 1, 0), (71, 1, 0), (73, 1, 0), (79, 1, 0),
    (83, 1, 0), (89, 1, 0), (97, 47417, 0), (5927, 1, 0), (497869, 1, 0)],
    [
    (3, 497869)])

/-- The entry at `l = 5927` passes the row test (kernel evaluation). -/
theorem rowEntry5927_ok : rowTableCheck (2 ^ 50) [rowEntry5927] = true := by decide +kernel

/-- Entries `(l, rows, edges)` of the row test. -/
def rowTable26 : List (ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  [
    rowEntry5791, rowEntry5801, rowEntry5807, rowEntry5813, rowEntry5821, rowEntry5827,
    rowEntry5839, rowEntry5843, rowEntry5849, rowEntry5851, rowEntry5857, rowEntry5861,
    rowEntry5867, rowEntry5869, rowEntry5879, rowEntry5881, rowEntry5897, rowEntry5903,
    rowEntry5923, rowEntry5927]

/-- Every entry of `rowTable26` passes the row test. Counting tool; no published source
was checked; novelty not verified. -/
theorem rowTable26_ok : rowTableCheck (2 ^ 50) rowTable26 = true :=
  rowTableCheck_cons_of rowEntry5791_ok
    (rowTableCheck_cons_of rowEntry5801_ok
    (rowTableCheck_cons_of rowEntry5807_ok
    (rowTableCheck_cons_of rowEntry5813_ok
    (rowTableCheck_cons_of rowEntry5821_ok
    (rowTableCheck_cons_of rowEntry5827_ok
    (rowTableCheck_cons_of rowEntry5839_ok
    (rowTableCheck_cons_of rowEntry5843_ok
    (rowTableCheck_cons_of rowEntry5849_ok
    (rowTableCheck_cons_of rowEntry5851_ok
    (rowTableCheck_cons_of rowEntry5857_ok
    (rowTableCheck_cons_of rowEntry5861_ok
    (rowTableCheck_cons_of rowEntry5867_ok
    (rowTableCheck_cons_of rowEntry5869_ok
    (rowTableCheck_cons_of rowEntry5879_ok
    (rowTableCheck_cons_of rowEntry5881_ok
    (rowTableCheck_cons_of rowEntry5897_ok
    (rowTableCheck_cons_of rowEntry5903_ok
    (rowTableCheck_cons_of rowEntry5923_ok
    (rowTableCheck_cons_of rowEntry5927_ok
    (rowTableCheck_nil _))))))))))))))))))))

end OddPerfect.SixData
