import OddPerfect

/-!
# Statement gate

Restates each headline theorem of the library, as listed on the theorems page of the project
site, in terms of the definitions of mathlib and core and the two project definitions
`OddPerfect` and `OddPerfectConjecture`, and proves each restatement by a direct reference to
the library theorem. Run after `lake build` with

    lake env lean StatementGate.lean

The command fails (nonzero exit status) if a restatement no longer matches its library
theorem up to definitional equality, or if the check at the end of the file finds a
restatement that mentions a project definition outside `allowedDefinitions`, or finds that the
restatements differ from the inventory `expected`.

The restatements of the two exception checker engine (`OddPerfect.TwoExcEngine`) mention its
parameters, family predicates, state meaning and checker; those definitions are in
`allowedDefinitions`, and the `example`s below pin the family predicates `Fam` and `FamV`, the
state meaning `Holds`, the deficient leaf statement `DefSound`, the guard `paramsOK` and the root
state `rootKeysV`, so that a later change of one of these definitions breaks this file.

The restatements about the distance from a prime factor mention `OddPerfect.ball`, the set of
prime factors reached from a prime `r` in a given number of steps, where a step goes from `p`
to the prime factors of `N` that divide the divisor sum of the power of `p` in `N`. It is in
`allowedDefinitions`, and two `example`s below pin its two defining equations.

The restatement of the theorem on the 24 state Turing machine mentions
`OddPerfect.TuringOPN.Halts`. It is in `allowedDefinitions`, and the `example`s of the section
on the Turing machine pin `Halts`, the run function, the initial configuration, the step
function, the head move of each direction and all 48 cells of the transition table, so that
a changed machine breaks this file.

The restatements about the root exponent mention `OddPerfect.rootExponent` and
`OddPerfect.rootModulus`: for a prime `r`, an exponent computed from `q` and a number `D` (in the
theorems the index core), and the product of the powers of the odd primes `r` dividing `q + 1`
with these exponents. Both are in `allowedDefinitions`, and two `example`s below pin their
defining equations.

The file opens no namespace and uses no notation of the library. Every name is written in
full; `_root_` is put in front of `OddPerfect` and `Nat.Prime`, so that a declaration of the
library in another namespace cannot take their place. The `example`s fix the meaning of the
project definitions that the statements mention: `OddPerfect`, `OddPerfectConjecture`, and the
facts and states of the certificate checker. Nothing in the library imports this file.

The check at the end looks at every theorem `StatementGate.*` of the environment: each
constant in its statement must come from a module outside the library (`OddPerfect` and
`OddPerfect.*`) and outside this file, or be one of `allowedDefinitions`. The theorems
`StatementGate.*` must be exactly the names of the inventory `expected`, and each must be
proved by the library theorem paired with it there, as the bare constant; no name occurs twice
in the inventory. Deleting a restatement or adding one without its inventory entry therefore
fails the check.
-/

/-! ## The project definitions -/

example (N : ℕ) : _root_.OddPerfect N ↔ Odd N ∧ Nat.Perfect N := Iff.rfl

example : _root_.OddPerfectConjecture ↔ ∀ N : ℕ, ¬ _root_.OddPerfect N := Iff.rfl

example (n : ℕ) :
    Nat.Perfect n ↔ Finset.sum (Nat.properDivisors n) (fun i => i) = n ∧ 0 < n := Iff.rfl

example (p e N : ℕ) :
    OddPerfect.Cert.Fact.Holds (OddPerfect.Cert.Fact.exact p e) N ↔ Nat.factorization N p = e :=
  Iff.rfl

example (p e N : ℕ) :
    OddPerfect.Cert.Fact.Holds (OddPerfect.Cert.Fact.powDvd p e) N ↔ p ^ e ∣ N := Iff.rfl

example (p N : ℕ) : OddPerfect.Cert.Fact.Holds (OddPerfect.Cert.Fact.notDvd p) N ↔ ¬ p ∣ N :=
  Iff.rfl

example (s : List OddPerfect.Cert.Fact) (N : ℕ) :
    OddPerfect.Cert.State.Holds s N ↔ ∀ f ∈ s, OddPerfect.Cert.Fact.Holds f N := Iff.rfl

example (E N q : ℕ) :
    OddPerfect.TwoExcEngine.Fam E N q ↔
      _root_.OddPerfect N ∧ _root_.Nat.Prime q ∧ Odd (Nat.factorization N q) ∧
        Nat.factorization N 3 = 2 ∧
        (Finset.filter (fun p => p ≠ q ∧ Nat.factorization N p ≠ 2) (Nat.primeFactors N)).card ≤
          E := Iff.rfl

example (P : OddPerfect.TwoExcEngine.Params) (N q : ℕ) :
    OddPerfect.TwoExcEngine.FamV P N q ↔
      _root_.OddPerfect N ∧ _root_.Nat.Prime q ∧ Odd (Nat.factorization N q) ∧
        Nat.factorization N 3 = P.V3 ∧
        (Finset.filter (fun p => p ≠ q ∧ Nat.factorization N p ≠ 2) (Nat.primeFactors N)).card ≤
          P.E ∧ (3 : ℕ) ≠ q ∧
        (P.e4 = true → ∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ 3 → Nat.factorization N p ≠ 2 →
          Nat.factorization N p = 4) := Iff.rfl

example (P : OddPerfect.TwoExcEngine.Params) (N q : ℕ) (ks : List OddPerfect.TwoExcEngine.Key)
    (x : ℕ) :
    OddPerfect.TwoExcEngine.Holds P N q ks x ↔
      OddPerfect.TwoExcEngine.FamV P N q ∧
        (∀ k ∈ ks, OddPerfect.TwoExcEngine.KeyHolds N q ks k) ∧
        (List.map OddPerfect.TwoExcEngine.Key.p ks).Nodup ∧
        ∀ p, _root_.Nat.Prime p → p < x → p ∣ N → p ∈ List.map OddPerfect.TwoExcEngine.Key.p ks :=
  Iff.rfl

example (P : OddPerfect.TwoExcEngine.Params) :
    OddPerfect.TwoExcEngine.DefSound P ↔
      ∀ (ks : List OddPerfect.TwoExcEngine.Key) (x : ℕ) (dd : OddPerfect.TwoExcEngine.DefData)
        (N q : ℕ), OddPerfect.TwoExcEngine.deficientB P ks x dd = true →
          OddPerfect.TwoExcEngine.Holds P N q ks x → False := Iff.rfl

example (P : OddPerfect.TwoExcEngine.Params) :
    OddPerfect.TwoExcEngine.paramsOK P = true ↔ P.V3 = 2 ∨ (P.V3 % 2 = 0 ∧ 4 ≤ P.V3) := by
  simp [OddPerfect.TwoExcEngine.paramsOK, Nat.ble_eq]

example (P : OddPerfect.TwoExcEngine.Params) :
    OddPerfect.TwoExcEngine.rootKeysV P =
      [⟨3, cond (P.V3 == 2) .sq (.fr false (P.V3 + 1) false P.V3 true), []⟩] := rfl

example (N r : ℕ) : OddPerfect.ball N r 0 = {r} := rfl

example (N r i : ℕ) :
    OddPerfect.ball N r (i + 1) = OddPerfect.ball N r i ∪
      Finset.filter (fun t => ∃ p ∈ OddPerfect.ball N r i,
        t ∣ ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p)) (Nat.primeFactors N) := rfl

example (q D r : ℕ) :
    OddPerfect.rootExponent q D r =
      (Nat.factorization D r + 1) *
          q ^ Nat.clog q
            ((Nat.factorization (q + 1) r + Nat.factorization (ArithmeticFunction.sigma 1 D) r +
              Nat.factorization D r + 1) / (Nat.factorization D r + 1)) -
        (Nat.factorization (q + 1) r + Nat.factorization (ArithmeticFunction.sigma 1 D) r + 1) :=
  rfl

example (q D : ℕ) :
    OddPerfect.rootModulus q D =
      ∏ r ∈ Finset.erase (Nat.primeFactors (q + 1)) 2, r ^ OddPerfect.rootExponent q D r := rfl

/-! ## Size and number of prime factors -/

theorem StatementGate.lower_bound :
    ∀ {N : ℕ}, _root_.OddPerfect N → 10 ^ 150 < N :=
  @OddPerfect.LowerBoundTwo.lower_bound

theorem StatementGate.lt_two_pow_four_pow :
    ∀ {N : ℕ}, _root_.OddPerfect N → N < 2 ^ 4 ^ (Nat.primeFactors N).card :=
  @OddPerfect.lt_two_pow_four_pow

theorem StatementGate.five_le_card_primeFactors :
    ∀ {N : ℕ}, _root_.OddPerfect N → 5 ≤ (Nat.primeFactors N).card :=
  @OddPerfect.five_le_card_primeFactors

theorem StatementGate.six_le_card_primeFactors :
    ∀ {N : ℕ}, _root_.OddPerfect N → 6 ≤ (Nat.primeFactors N).card :=
  @OddPerfect.six_le_card_primeFactors

theorem StatementGate.seven_le_card_primeFactors :
    ∀ {N : ℕ}, _root_.OddPerfect N → 7 ≤ (Nat.primeFactors N).card :=
  @OddPerfect.seven_le_card_primeFactors

theorem StatementGate.exists_prime_dvd_of_card_eq_six :
    ∀ {N : ℕ}, _root_.OddPerfect N → (Nat.primeFactors N).card = 6 →
      3 ∣ N ∧ 5 ∣ N ∧ ∃ p : ℕ, _root_.Nat.Prime p ∧ 11 ≤ p ∧ p ≤ 31 ∧ p ∣ N :=
  @OddPerfect.exists_prime_dvd_of_card_eq_six

theorem StatementGate.ten_le_card_primeFactors_of_not_three_dvd :
    ∀ {N : ℕ}, _root_.OddPerfect N → ¬ 3 ∣ N → 10 ≤ (Nat.primeFactors N).card :=
  @OddPerfect.ten_le_card_primeFactors_of_not_three_dvd

theorem StatementGate.fifteen_le_card_primeFactors_of_not_three_dvd_of_not_five_dvd :
    ∀ {N : ℕ}, _root_.OddPerfect N → ¬ 3 ∣ N → ¬ 5 ∣ N → 15 ≤ (Nat.primeFactors N).card :=
  @OddPerfect.fifteen_le_card_primeFactors_of_not_three_dvd_of_not_five_dvd

theorem StatementGate.sixteen_le_card_primeFactors_of_not_three_not_five :
    ∀ {N : ℕ}, _root_.OddPerfect N → ¬ 3 ∣ N → ¬ 5 ∣ N → 16 ≤ (Nat.primeFactors N).card :=
  @OddPerfect.sixteen_le_card_primeFactors_of_not_three_not_five

theorem StatementGate.three_mul_minFac_lt :
    ∀ {N : ℕ}, _root_.OddPerfect N → 3 * Nat.minFac N < 2 * (Nat.primeFactors N).card + 6 :=
  @OddPerfect.three_mul_minFac_lt

theorem StatementGate.card_primeFactors_le_of_equal_exponents :
    ∀ {N q β : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p = 2 * β) →
        (Nat.primeFactors N).card ≤ 4 * β ^ 2 + 2 * β + 3 :=
  @OddPerfect.card_primeFactors_le_of_equal_exponents

theorem StatementGate.lt_two_pow_four_pow_of_equal_exponents :
    ∀ {N q β : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p = 2 * β) →
        N < 2 ^ 4 ^ (4 * β ^ 2 + 2 * β + 3) :=
  @OddPerfect.lt_two_pow_four_pow_of_equal_exponents

theorem StatementGate.finite_setOf_equal_exponents :
    ∀ β : ℕ, Set.Finite {N : ℕ | _root_.OddPerfect N ∧ ∃ q : ℕ, _root_.Nat.Prime q ∧
      Odd (Nat.factorization N q) ∧
      ∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p = 2 * β} :=
  @OddPerfect.finite_setOf_equal_exponents

theorem StatementGate.card_primeFactors_le_of_prime_pow_index :
    ∀ {N q l E : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → ∃ γ : ℕ, 1 ≤ γ ∧ Nat.factorization N p + 1 = l ^ γ) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p ≤ E) →
        (Nat.primeFactors N).card ≤ E ^ 2 + 2 * E + 3 :=
  @OddPerfect.card_primeFactors_le_of_prime_pow_index

theorem StatementGate.lt_two_pow_four_pow_of_prime_pow_index :
    ∀ {N q l E : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → ∃ γ : ℕ, 1 ≤ γ ∧ Nat.factorization N p + 1 = l ^ γ) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p ≤ E) →
        N < 2 ^ 4 ^ (E ^ 2 + 2 * E + 3) :=
  @OddPerfect.lt_two_pow_four_pow_of_prime_pow_index

theorem StatementGate.card_primeFactors_le_of_prime_pow_index_receivers :
    ∀ {N q l B : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → ∃ γ : ℕ, 1 ≤ γ ∧ Nat.factorization N p + 1 = l ^ γ) →
      Nat.factorization N l ≤ B →
      (∀ s ∈ Nat.primeFactors N, s ≠ q → s % l = 1 → Nat.factorization N s ≤ B) →
        (Nat.primeFactors N).card ≤ B ^ 2 + 2 * B + 2 :=
  @OddPerfect.card_primeFactors_le_of_prime_pow_index_receivers

theorem StatementGate.card_primeFactors_le_of_common_index :
    ∀ {N q l E : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → l ≠ 2 → q % l ≠ 1 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ Nat.factorization N p + 1) →
      Nat.factorization N l ≤ E →
      (∀ r ∈ Nat.primeFactors N, r % l = 1 → Nat.factorization N r ≤ E) →
        (Nat.primeFactors N).card ≤ E ^ 2 + 1 :=
  @OddPerfect.card_primeFactors_le_of_common_index

theorem StatementGate.restrained_omega_ge :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        38049 ≤ ArithmeticFunction.cardDistinctFactors N :=
  @OddPerfect.restrained_omega_ge

theorem StatementGate.rad_pow_fourteen_lt :
    ∀ {N : ℕ}, _root_.OddPerfect N →
      (Finset.prod (Nat.primeFactors N) (fun p => p)) ^ 14 < 2 ^ 14 * N ^ 9 :=
  @OddPerfect.rad_pow_fourteen_lt

theorem StatementGate.rad_pow_twentysix_lt :
    ∀ {N : ℕ}, _root_.OddPerfect N →
      (Finset.prod (Nat.primeFactors N) (fun p => p)) ^ 26 < 2 ^ 26 * N ^ 17 :=
  @OddPerfect.rad_pow_twentysix_lt

theorem StatementGate.twentyone_mul_omega_le :
    ∀ {N : ℕ}, _root_.OddPerfect N →
      21 * ArithmeticFunction.cardDistinctFactors N ≤ 8 * ArithmeticFunction.cardFactors N + 39 :=
  @OddPerfect.twentyone_mul_omega_le

theorem StatementGate.eight_mul_omega_le_of_not_three_dvd :
    ∀ {N : ℕ}, _root_.OddPerfect N → ¬ 3 ∣ N →
      8 * ArithmeticFunction.cardDistinctFactors N ≤ 3 * ArithmeticFunction.cardFactors N + 7 :=
  @OddPerfect.eight_mul_omega_le_of_not_three_dvd

theorem StatementGate.ninetynine_mul_omega_le :
    ∀ {N : ℕ}, _root_.OddPerfect N →
      99 * ArithmeticFunction.cardDistinctFactors N ≤
        37 * ArithmeticFunction.cardFactors N + 187 :=
  @OddPerfect.ninetynine_mul_omega_le

theorem StatementGate.fiftyone_mul_omega_le_of_not_three_dvd :
    ∀ {N : ℕ}, _root_.OddPerfect N → ¬ 3 ∣ N →
      51 * ArithmeticFunction.cardDistinctFactors N ≤
        19 * ArithmeticFunction.cardFactors N + 46 :=
  @OddPerfect.fiftyone_mul_omega_le_of_not_three_dvd

/-! ## Form of an odd perfect number and congruences -/

theorem StatementGate.exists_euler_form :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∃ q k m : ℕ,
      _root_.Nat.Prime q ∧ N = q ^ k * m ^ 2 ∧ ¬ q ∣ m ∧ q % 4 = 1 ∧ k % 4 = 1 :=
  @OddPerfect.exists_euler_form

theorem StatementGate.special_pow_lt_sq :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬ q ∣ m →
      Odd k → 3 * q ^ k < 2 * m ^ 2 :=
  @OddPerfect.special_pow_lt_sq

theorem StatementGate.special_lt_or_shape :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬ q ∣ m →
      q < m ∨ (k = 1 ∧ ∃ p : ℕ, _root_.Nat.Prime p ∧ p ∣ m ∧
        2 * m ^ 2 = p ^ Nat.factorization N p * (q + 1) ∧
        ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p) = q ∧
        ArithmeticFunction.sigma 1 ((q + 1) / 2) = p ^ Nat.factorization N p) :=
  @OddPerfect.special_lt_or_shape

theorem StatementGate.even_card_primeFactors_of_special_ge :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬ q ∣ m →
      m ≤ q → Even (Nat.primeFactors N).card :=
  @OddPerfect.even_card_primeFactors_of_special_ge

theorem StatementGate.mod_refined :
    ∀ {N : ℕ}, _root_.OddPerfect N → N % 12 = 1 ∨ N % 468 = 117 ∨ N % 324 = 81 :=
  @OddPerfect.mod_refined

theorem StatementGate.not_105_dvd :
    ∀ {N : ℕ}, _root_.OddPerfect N → ¬ 105 ∣ N :=
  @OddPerfect.not_105_dvd

theorem StatementGate.exists_mutual_quadratic_residues :
    ∀ {N : ℕ}, _root_.OddPerfect N →
      ∃ p ∈ Nat.primeFactors N, ∃ r ∈ Nat.primeFactors N,
        p ≠ r ∧ jacobiSym (p : ℤ) r = 1 ∧ jacobiSym (r : ℤ) p = 1 :=
  @OddPerfect.exists_mutual_quadratic_residues

/-! ## Large prime factors -/

theorem StatementGate.exists_primeFactor_gt_200000 :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∃ p ∈ Nat.primeFactors N, 200000 < p :=
  @OddPerfect.exists_primeFactor_gt_200000

theorem StatementGate.exists_two_primeFactors_gt_72 :
    ∀ {N : ℕ}, _root_.OddPerfect N →
      ∃ p ∈ Nat.primeFactors N, ∃ r ∈ Nat.primeFactors N, p ≠ r ∧ 72 < p ∧ 72 < r :=
  @OddPerfect.exists_two_primeFactors_gt_72

theorem StatementGate.largest_primeFactor_ne_40961 :
    ∀ {N : ℕ}, _root_.OddPerfect N → 40961 ∈ Nat.primeFactors N →
      ∃ r ∈ Nat.primeFactors N, 40961 < r :=
  @OddPerfect.largest_primeFactor_ne_40961

theorem StatementGate.largest_prime_sub_one_ne_two_pow :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P : ℕ}, P ∈ Nat.primeFactors N →
      (∀ r ∈ Nat.primeFactors N, r ≤ P) → ∀ j : ℕ, P - 1 ≠ 2 ^ j :=
  @OddPerfect.largest_prime_sub_one_ne_two_pow

theorem StatementGate.largest_prime_ne_three_mul_four_pow :
    ∀ {N P t : ℕ}, _root_.OddPerfect N → P ∈ Nat.primeFactors N →
      (∀ r ∈ Nat.primeFactors N, r ≤ P) → 2 ≤ t → P ≠ 3 * 4 ^ t + 1 :=
  @OddPerfect.largest_prime_ne_three_mul_four_pow

theorem StatementGate.factorization_largest_le_sum_totient :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a m : ℕ}, P ∈ Nat.primeFactors N →
      (∀ r ∈ Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * m → Odd m →
        Nat.factorization N P ≤
          Finset.sum ((Nat.divisors m).erase 1) (fun d => Nat.totient d * (Nat.totient d - 1)) :=
  @OddPerfect.factorization_largest_le_sum_totient

theorem StatementGate.two_mul_factorization_add_three_le :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {p R : ℕ}, p ∈ Nat.primeFactors N →
      (∀ r ∈ Nat.primeFactors N, r ≤ R) → 2 * Nat.factorization N p + 3 ≤ R :=
  @OddPerfect.two_mul_factorization_add_three_le

/-! ## Reciprocal sums -/

theorem StatementGate.sum_inv_lt_log_two :
    ∀ {N : ℕ}, _root_.OddPerfect N →
      Finset.sum (Nat.primeFactors N) (fun p => (1 : ℝ) / (p : ℝ)) < Real.log 2 :=
  @OddPerfect.sum_inv_lt_log_two

theorem StatementGate.sum_inv_gt_5960631_div_10000000 :
    ∀ {N : ℕ}, _root_.OddPerfect N →
      (5960631 / 10000000 : ℝ) < Finset.sum (Nat.primeFactors N) (fun p => (1 : ℝ) / (p : ℝ)) :=
  @OddPerfect.sum_inv_gt_5960631_div_10000000

theorem StatementGate.sum_inv_lt_677637_of_three_or_five :
    ∀ {N : ℕ}, _root_.OddPerfect N → 3 ∣ N ∨ 5 ∣ N →
      Finset.sum (Nat.primeFactors N) (fun p => (1 : ℝ) / (p : ℝ)) < (677637 / 1000000 : ℝ) :=
  @OddPerfect.sum_inv_lt_677637_of_three_or_five

theorem StatementGate.sum_inv_lt_log_two_sub_of_seven_le :
    ∀ {N p₁ : ℕ}, _root_.OddPerfect N → p₁ ∈ Nat.primeFactors N →
      (∀ p ∈ Nat.primeFactors N, p₁ ≤ p) → 7 ≤ p₁ →
        Finset.sum (Nat.primeFactors N) (fun p => (1 : ℝ) / (p : ℝ)) <
          Real.log 2 - 11 / (50 * (p₁ : ℝ) ^ 2) :=
  @OddPerfect.sum_inv_lt_log_two_sub_of_seven_le

theorem StatementGate.sum_inv_gt_60470764_of_three_not_five :
    ∀ {N : ℕ}, _root_.OddPerfect N → 3 ∣ N → ¬ 5 ∣ N →
      (60470764 / 100000000 : ℝ) < Finset.sum (Nat.primeFactors N) (fun p => (1 : ℝ) / (p : ℝ)) :=
  @OddPerfect.sum_inv_gt_60470764_of_three_not_five

theorem StatementGate.sum_inv_gt_64764966_of_five_not_three :
    ∀ {N : ℕ}, _root_.OddPerfect N → ¬ 3 ∣ N → 5 ∣ N →
      (64764966 / 100000000 : ℝ) < Finset.sum (Nat.primeFactors N) (fun p => (1 : ℝ) / (p : ℝ)) :=
  @OddPerfect.sum_inv_gt_64764966_of_five_not_three

theorem StatementGate.sum_inv_gt_66747288_of_not_three_not_five :
    ∀ {N : ℕ}, _root_.OddPerfect N → ¬ 3 ∣ N → ¬ 5 ∣ N →
      (66747288 / 100000000 : ℝ) < Finset.sum (Nat.primeFactors N) (fun p => (1 : ℝ) / (p : ℝ)) :=
  @OddPerfect.sum_inv_gt_66747288_of_not_three_not_five

theorem StatementGate.prod_div_sub_one_le_two_add_of_seven_le :
    ∀ {N p₁ : ℕ}, _root_.OddPerfect N → p₁ ∈ Nat.primeFactors N →
      (∀ p ∈ Nat.primeFactors N, p₁ ≤ p) → 7 ≤ p₁ →
        Finset.prod (Nat.primeFactors N) (fun p => (p : ℝ) / ((p : ℝ) - 1)) ≤
          2 + 9 / (4 * (p₁ : ℝ) ^ 2) :=
  @OddPerfect.prod_div_sub_one_le_two_add_of_seven_le

/-! ## Exponent patterns: the special prime `q` with odd exponent and the others -/

theorem StatementGate.steuerwald :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p = 2) → False :=
  @OddPerfect.steuerwald

theorem StatementGate.not_all_exponents_four :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p = 4) → False :=
  @OddPerfect.not_all_exponents_four

theorem StatementGate.not_all_exponents_six :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p = 6) → False :=
  @OddPerfect.not_all_exponents_six

theorem StatementGate.not_all_exponents_ten :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p = 10) → False :=
  @OddPerfect.not_all_exponents_ten

theorem StatementGate.not_all_exponents_twelve :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p = 12) → False :=
  @OddPerfect.not_all_exponents_twelve

theorem StatementGate.mcdaniel :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p % 3 = 2) → False :=
  @OddPerfect.mcdaniel

theorem StatementGate.pow_four_dvd_of_dvd_succ :
    ∀ {N q t : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → t ∣ Nat.factorization N p + 1) → t ^ 4 ∣ N :=
  @OddPerfect.pow_four_dvd_of_dvd_succ

theorem StatementGate.pow_five_dvd_of_forall_dvd_succ :
    ∀ {N q t : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → t ∣ Nat.factorization N p + 1) → t ^ 5 ∣ N :=
  @OddPerfect.pow_five_dvd_of_forall_dvd_succ

theorem StatementGate.three_dvd_of_one_exception :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
        (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) → 3 ∣ N :=
  @OddPerfect.three_dvd_of_one_exception

theorem StatementGate.three_dvd_of_two_exceptions :
    ∀ {N q r₁ r₂ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        3 ∣ N :=
  @OddPerfect.three_dvd_of_two_exceptions

theorem StatementGate.three_dvd_of_three_exceptions :
    ∀ {N q r₁ r₂ r₃ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q →
      Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r₁ → p ≠ r₂ → p ≠ r₃ →
        Nat.factorization N p = 2) → 3 ∣ N :=
  @OddPerfect.three_dvd_of_three_exceptions

theorem StatementGate.three_dvd_of_three_mod_exceptions :
    ∀ {N q r₁ r₂ r₃ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q →
      Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r₁ → p ≠ r₂ → p ≠ r₃ →
        3 ∣ Nat.factorization N p + 1) → 3 ∣ N :=
  @OddPerfect.three_dvd_of_three_mod_exceptions

theorem StatementGate.four_le_card_mod_exceptions :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      ¬ 3 ∣ N →
        4 ≤ (Finset.filter (fun p => ¬ 3 ∣ Nat.factorization N p + 1)
          ((Nat.primeFactors N).erase q)).card :=
  @OddPerfect.four_le_card_mod_exceptions

theorem StatementGate.five_le_card_mod_exceptions_of_thirteen :
    ∀ {N : ℕ}, _root_.OddPerfect N → Odd (Nat.factorization N 13) → ¬ 3 ∣ N → 19 ∣ N →
      31 ∣ N →
        5 ≤ (Finset.filter (fun p => ¬ 3 ∣ Nat.factorization N p + 1)
          ((Nat.primeFactors N).erase 13)).card :=
  @OddPerfect.five_le_card_mod_exceptions_of_thirteen

theorem StatementGate.two_exceptions_five_three_cases :
    ∀ {N r₁ r₂ : ℕ}, _root_.OddPerfect N → Odd (Nat.factorization N 5) →
      (∀ p ∈ Nat.primeFactors N, p ≠ 5 → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        Nat.factorization N 3 = 2 ∨ 6 ≤ Nat.factorization N 3 :=
  @OddPerfect.two_exceptions_five_three_cases

theorem StatementGate.two_exceptions_five_six_le_three :
    ∀ {N r₁ r₂ : ℕ}, _root_.OddPerfect N → Odd (Nat.factorization N 5) →
      (∀ p ∈ Nat.primeFactors N, p ≠ 5 → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        6 ≤ Nat.factorization N 3 :=
  @OddPerfect.two_exceptions_five_six_le_three

theorem StatementGate.two_exceptions_five_normal_form :
    ∀ {N r₁ r₂ : ℕ}, _root_.OddPerfect N → Odd (Nat.factorization N 5) →
      (∀ p ∈ Nat.primeFactors N, p ≠ 5 → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        ∃ s : ℕ, _root_.Nat.Prime s ∧ s ∈ Nat.primeFactors N ∧ s % 5 = 1 ∧
          5 ∣ Nat.factorization N s + 1 ∧
          (∀ p ∈ Nat.primeFactors N, p ≠ 5 → p ≠ 3 → p ≠ s → Nat.factorization N p = 2) ∧
          Nat.Coprime (Nat.factorization N 3 + 1) 105 :=
  @OddPerfect.two_exceptions_five_normal_form

theorem StatementGate.two_exceptions_five_thirtysix_le_three :
    ∀ {N r₁ r₂ : ℕ}, _root_.OddPerfect N → Odd (Nat.factorization N 5) →
      (∀ p ∈ Nat.primeFactors N, p ≠ 5 → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        36 ≤ Nat.factorization N 3 :=
  @OddPerfect.two_exceptions_five_thirtysix_le_three

theorem StatementGate.two_exceptions_three_ne_two_of_nine_dvd :
    ∀ {N q r₁ r₂ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      q % 3 = 2 → 9 ∣ ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        Nat.factorization N 3 ≠ 2 :=
  @OddPerfect.two_exceptions_three_ne_two_of_nine_dvd

theorem StatementGate.two_exceptions_three_pow_four :
    ∀ {N q r₁ r₂ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      q ≠ 5 → Nat.factorization N 3 = 4 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        (r₁ = 3 ∧ r₂ = 11 ∨ r₁ = 11 ∧ r₂ = 3) ∧ Even (Nat.factorization N 11) ∧
          6 ≤ Nat.factorization N 11 ∧ ¬ 3 ∣ Nat.factorization N 11 + 1 ∧
          ¬ 5 ∣ Nat.factorization N 11 + 1 :=
  @OddPerfect.two_exceptions_three_pow_four

theorem StatementGate.two_exceptions_three_pow_four_special_mod_twelve :
    ∀ {N q r₁ r₂ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      Nat.factorization N 3 = 4 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        q % 12 = 1 :=
  @OddPerfect.two_exceptions_three_pow_four_special_mod_twelve

theorem StatementGate.two_exceptions_three_ne_four :
    ∀ {N q r₁ r₂ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        Nat.factorization N 3 ≠ 4 :=
  @OddPerfect.two_exceptions_three_ne_four

theorem StatementGate.exists_pow_four_dvd_of_three_sq :
    ∀ {N : ℕ}, _root_.OddPerfect N → Nat.factorization N 3 = 2 →
      ∃ p ∈ ({7, 13, 19, 31, 61, 97, 127, 331} : Finset ℕ), p ^ 4 ∣ N :=
  @OddPerfect.exists_pow_four_dvd_of_three_sq

theorem StatementGate.two_exceptions_three_ne_two :
    ∀ {N q r₁ r₂ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        Nat.factorization N 3 ≠ 2 :=
  @OddPerfect.two_exceptions_three_ne_two

theorem StatementGate.two_exceptions_six_le_three :
    ∀ {N q r₁ r₂ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        6 ≤ Nat.factorization N 3 :=
  @OddPerfect.two_exceptions_six_le_three

theorem StatementGate.two_exceptions_three_exceptional :
    ∀ {N q r₁ r₂ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
        r₁ = 3 ∨ r₂ = 3 :=
  @OddPerfect.two_exceptions_three_exceptional

theorem StatementGate.exists_pow_four_dvd_of_three_pow_four :
    ∀ {N : ℕ}, _root_.OddPerfect N → Nat.factorization N 3 = 4 →
      ∃ p ∈ ({7, 11, 19, 31, 127, 5419} : Finset ℕ),
        p ^ 4 ∣ N ∧ ¬ 3 ∣ Nat.factorization N p + 1 :=
  @OddPerfect.exists_pow_four_dvd_of_three_pow_four

theorem StatementGate.exists_seven_mod_twelve_exception :
    ∀ {N q p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      Nat.factorization N 3 ≤ 2 → p ∈ Nat.primeFactors N → (p % 12 = 5 ∨ p % 12 = 7) →
        3 ∣ Nat.factorization N p + 1 →
          ∃ r ∈ Nat.primeFactors N,
            r % 12 = 7 ∧ 4 ≤ Nat.factorization N r ∧ ¬ 3 ∣ Nat.factorization N r + 1 :=
  @OddPerfect.exists_seven_mod_twelve_exception

theorem StatementGate.special_index_witnesses :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime l → l ≠ 2 →
        2 * padicValNat l (Nat.factorization N q + 1) +
            padicValNat l (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) ≤
          Nat.factorization N l +
            (Finset.filter (fun p => p ≠ q ∧ p % l = 1 ∧ ¬ l ∣ Nat.factorization N p + 1)
              (Nat.primeFactors N)).card :=
  @OddPerfect.special_index_witnesses

theorem StatementGate.four_exceptions_of_three_sq_of_nine_dvd :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      Nat.factorization N 3 = 2 → 9 ∣ Nat.factorization N q + 1 →
        4 ≤ (Finset.filter (fun p => p ≠ q ∧ p % 3 = 1 ∧ 4 ≤ Nat.factorization N p)
          (Nat.primeFactors N)).card :=
  @OddPerfect.four_exceptions_of_three_sq_of_nine_dvd

theorem StatementGate.four_le_excess :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      4 ≤ Finset.sum ((Nat.primeFactors N).erase q) (fun p => Nat.factorization N p / 2 - 1) :=
  @OddPerfect.four_le_excess

theorem StatementGate.four_le_cardFactors_sub :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → ¬ q ∣ m → N = q ^ a * m ^ 2 →
      ArithmeticFunction.cardDistinctFactors m + 4 ≤ ArithmeticFunction.cardFactors m :=
  @OddPerfect.four_le_cardFactors_sub

theorem StatementGate.two_mul_omega_add_special_le_Omega :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      2 * ArithmeticFunction.cardDistinctFactors N + Nat.factorization N q + 6 ≤
        ArithmeticFunction.cardFactors N :=
  @OddPerfect.two_mul_omega_add_special_le_Omega

theorem StatementGate.two_mul_omega_add_seven_le_Omega :
    ∀ {N : ℕ}, _root_.OddPerfect N →
      2 * ArithmeticFunction.cardDistinctFactors N + 7 ≤ ArithmeticFunction.cardFactors N :=
  @OddPerfect.two_mul_omega_add_seven_le_Omega

theorem StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_five :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      q % 3 = 2 →
      (Nat.primeFactors N).card + 2 *
        padicValNat 3 (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) ≤
        5 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 5 :=
  @OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_five

theorem StatementGate.card_primeFactors_le_five_excess_add_three :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      q % 3 = 2 →
      (Nat.primeFactors N).card ≤
        5 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 3 :=
  @OddPerfect.card_primeFactors_le_five_excess_add_three

theorem StatementGate.cardDistinctFactors_le_five_mul_sub_add_three :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → ¬ q ∣ m → N = q ^ a * m ^ 2 →
      q % 3 = 2 →
      ArithmeticFunction.cardDistinctFactors N ≤
        5 * (ArithmeticFunction.cardFactors m - ArithmeticFunction.cardDistinctFactors m) + 3 :=
  @OddPerfect.cardDistinctFactors_le_five_mul_sub_add_three

theorem StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_escape :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (Nat.primeFactors N).card + 2 *
        padicValNat 3 (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) ≤
        5 * Finset.sum ((Nat.primeFactors N).erase q) (fun p => Nat.factorization N p / 2 - 1) + 5 +
          (Finset.filter (fun p : ℕ => ∀ r ∈ (p ^ 2 + p + 1).primeFactors, r = 3 ∨ r = q)
            (Finset.filter (fun p => p ≠ q ∧ Nat.factorization N p = 2)
              (Nat.primeFactors N))).card :=
  @OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_escape

theorem StatementGate.conditional_card_primeFactors_le_five_excess_add_six :
    (∀ p r a : ℕ, _root_.Nat.Prime p → _root_.Nat.Prime r → 1 ≤ a → p ^ 2 + p + 1 = r ^ a → a = 1) →
    (∀ p r a : ℕ, _root_.Nat.Prime p → _root_.Nat.Prime r → 1 ≤ a → p ^ 2 + p + 1 = 3 * r ^ a →
      a ≤ 2) →
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (Nat.primeFactors N).card ≤
        5 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 6 :=
  @OddPerfect.conditional_card_primeFactors_le_five_excess_add_six

theorem StatementGate.conditional_finite_of_excess_le :
    (∀ p r a : ℕ, _root_.Nat.Prime p → _root_.Nat.Prime r → 1 ≤ a → p ^ 2 + p + 1 = r ^ a → a = 1) →
    (∀ p r a : ℕ, _root_.Nat.Prime p → _root_.Nat.Prime r → 1 ≤ a → p ^ 2 + p + 1 = 3 * r ^ a →
      a ≤ 2) →
    ∀ T : ℕ, {N : ℕ | ∃ q, _root_.OddPerfect N ∧ _root_.Nat.Prime q ∧
      Odd (Nat.factorization N q) ∧
      Finset.sum ((Nat.primeFactors N).erase q)
        (fun p => Nat.factorization N p / 2 - 1) ≤ T}.Finite :=
  @OddPerfect.conditional_finite_of_excess_le

theorem StatementGate.not_all_pure_common_index :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ Nat.factorization N p + 1) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q →
        ∃ r w, _root_.Nat.Prime r ∧
          ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p) = r ^ w) → False :=
  @OddPerfect.not_all_pure_common_index

theorem StatementGate.three_cycle_excess_or_outside :
    ∀ {N r s t : ℕ}, _root_.OddPerfect N → r ∈ Nat.primeFactors N → s ∈ Nat.primeFactors N →
      t ∈ Nat.primeFactors N → r ≠ s → s ≠ t → t ≠ r → r % 12 = 7 → s % 12 = 7 → t % 12 = 7 →
      s ∣ r ^ 2 + r + 1 → t ∣ s ^ 2 + s + 1 → r ∣ t ^ 2 + t + 1 →
      (4 ≤ Nat.factorization N r ∨ 4 ≤ Nat.factorization N s ∨ 4 ≤ Nat.factorization N t) ∨
        ∃ u, _root_.Nat.Prime u ∧ u ≠ 3 ∧ u ≠ r ∧ u ≠ s ∧ u ≠ t ∧
          (u ∣ r ^ 2 + r + 1 ∨ u ∣ s ^ 2 + s + 1 ∨ u ∣ t ^ 2 + t + 1) :=
  @OddPerfect.three_cycle_excess_or_outside

theorem StatementGate.card_divisors_filter_three_add_le :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (Finset.filter (fun d => 3 ∣ d) (Nat.divisors (Nat.factorization N q + 1))).card +
          padicValNat 3 (Nat.factorization N q + 1) ≤
        2 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 2 :=
  @OddPerfect.card_divisors_filter_three_add_le

theorem StatementGate.card_divisors_special_index_le_four_mul_excess :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      3 ∣ Nat.factorization N q + 1 →
      (Nat.divisors (Nat.factorization N q + 1)).card ≤
        4 * Finset.sum ((Nat.primeFactors N).erase q) (fun p => Nat.factorization N p / 2 - 1) :=
  @OddPerfect.card_divisors_special_index_le_four_mul_excess

theorem StatementGate.orderOf_eq_of_geom_sum_eq_mul_prime_pow :
    ∀ {w m p k s : ℕ}, _root_.Nat.Prime p → p ≠ 2 → 2 ≤ w → m ≠ 0 → 1 ≤ s → k < p →
      Finset.sum (Finset.range m) (fun i => w ^ i) = k * p ^ s →
      orderOf (w : ZMod p) = m :=
  @OddPerfect.orderOf_eq_of_geom_sum_eq_mul_prime_pow

theorem StatementGate.gcd_phi3_prime_pair :
    ∀ {p q : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime q → 3 < p → 3 < q →
      p ∣ q ^ 2 + q + 1 → q ∣ p ^ 2 + p + 1 →
      ∃ m, Nat.gcd (p ^ 2 + p + 1) (q ^ 2 + q + 1) = 3 * 7 ^ m :=
  @OddPerfect.gcd_phi3_prime_pair

theorem StatementGate.not_dvd_sigma_of_dvd_special_succ :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r % 4 = 3 → r ∣ q + 1 →
      ¬ q ∣ ArithmeticFunction.sigma 1 (r ^ Nat.factorization N r) :=
  @OddPerfect.not_dvd_sigma_of_dvd_special_succ

theorem StatementGate.phi3_eq_mul_prime_pow_unique :
    ∀ {q : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → ∀ {c : ℕ}, c = 1 ∨ c = 3 →
      ∀ {p p' j j' : ℕ}, Odd p → Odd p' → 1 ≤ j → 1 ≤ j' →
      p ^ 2 + p + 1 = c * q ^ j → p' ^ 2 + p' + 1 = c * q ^ j' → p = p' :=
  @OddPerfect.phi3_eq_mul_prime_pow_unique

theorem StatementGate.card_escapeRows_le_two :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (Finset.filter (fun p : ℕ => ∀ r ∈ (p ^ 2 + p + 1).primeFactors, r = 3 ∨ r = q)
        (Finset.filter (fun p => p ≠ q ∧ Nat.factorization N p = 2)
          (Nat.primeFactors N))).card ≤ 2 :=
  @OddPerfect.card_escapeRows_le_two

theorem StatementGate.card_primeFactors_le_five_excess_add_seven :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (Nat.primeFactors N).card ≤
        5 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 7 :=
  @OddPerfect.card_primeFactors_le_five_excess_add_seven

theorem StatementGate.lt_two_pow_four_pow_excess :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      N < 2 ^ 4 ^ (5 * Finset.sum ((Nat.primeFactors N).erase q)
        (fun p => Nat.factorization N p / 2 - 1) + 7) :=
  @OddPerfect.lt_two_pow_four_pow_excess

theorem StatementGate.finite_of_excess_le :
    ∀ T : ℕ, {N : ℕ | ∃ q, _root_.OddPerfect N ∧ _root_.Nat.Prime q ∧
      Odd (Nat.factorization N q) ∧
      Finset.sum ((Nat.primeFactors N).erase q)
        (fun p => Nat.factorization N p / 2 - 1) ≤ T}.Finite :=
  @OddPerfect.finite_of_excess_le

theorem StatementGate.fermat_special_mul_le_excess :
    ∀ {N q k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      q = 2 ^ k + 1 → 5 ≤ q →
      (q - 3) / 2 * Nat.factorization N q ≤
        Finset.sum ((Nat.primeFactors N).erase q) (fun p => Nat.factorization N p / 2 - 1) :=
  @OddPerfect.fermat_special_mul_le_excess

theorem StatementGate.fermat_factor_excess_le :
    ∀ {N q F k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime F → F = 2 ^ k + 1 → 5 ≤ F → F ≠ q → q % F ≠ 1 → q % F ≠ F - 1 → F ∣ N →
      (F - 2) * (Nat.factorization N F / 2 - 1) + (F - 3) ≤
        Finset.sum ((Nat.primeFactors N).erase q) (fun p => Nat.factorization N p / 2 - 1) :=
  @OddPerfect.fermat_factor_excess_le

theorem StatementGate.least_odd_factor_le_excess :
    ∀ {N q L : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ d, _root_.Nat.Prime d → d ≠ 2 → d ∣ q - 1 → L ≤ d) → L ≤ q →
      (L - 3) / 2 ≤
        Finset.sum ((Nat.primeFactors N).erase q) (fun p => Nat.factorization N p / 2 - 1) :=
  @OddPerfect.least_odd_factor_le_excess

theorem StatementGate.seven_mul_minFac_lt :
    ∀ {N : ℕ}, _root_.OddPerfect N → 7 * Nat.minFac N < 3 * (Nat.primeFactors N).card + 21 :=
  @OddPerfect.seven_mul_minFac_lt

theorem StatementGate.special_exponent_add_two_sq_dvd :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime (Nat.factorization N q + 2) → ¬ (Nat.factorization N q + 2) ∣ q - 1 →
      (Nat.factorization N q + 2) ^ 2 ∣ N :=
  @OddPerfect.special_exponent_add_two_sq_dvd

theorem StatementGate.perfect_eq_of_factorization_eq_on_common :
    ∀ {N N' : ℕ}, ArithmeticFunction.sigma 1 N = 2 * N →
      ArithmeticFunction.sigma 1 N' = 2 * N' → N ≠ 0 → N' ≠ 0 →
      (∃ p, _root_.Nat.Prime p ∧ p ∣ N ∧ p ∣ N') →
      (∀ p, _root_.Nat.Prime p → p ∣ N → p ∣ N' →
        Nat.factorization N p = Nat.factorization N' p) → N = N' :=
  @OddPerfect.perfect_eq_of_factorization_eq_on_common

theorem StatementGate.even_card_one_mod_four_iff :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (Even (((Nat.primeFactors N).erase q).filter
        (fun p => p % 4 = 1 ∧ Nat.factorization N p % 4 = 2)).card ↔
        q % 8 = Nat.factorization N q % 8) :=
  @OddPerfect.even_card_one_mod_four_iff

theorem StatementGate.finite_oddPerfect_card_primeFactors_le :
    ∀ k : ℕ, {N : ℕ | _root_.OddPerfect N ∧ (Nat.primeFactors N).card ≤ k}.Finite :=
  @OddPerfect.finite_oddPerfect_card_primeFactors_le

theorem StatementGate.ncard_oddPerfect_card_primeFactors_le :
    ∀ k : ℕ, {N : ℕ | _root_.OddPerfect N ∧ (Nat.primeFactors N).card ≤ k}.ncard ≤
      4 ^ (k ^ 2) :=
  @OddPerfect.ncard_oddPerfect_card_primeFactors_le

theorem StatementGate.ncard_oddPerfect_excess_le :
    ∀ T : ℕ, {N : ℕ | ∃ q, _root_.OddPerfect N ∧ _root_.Nat.Prime q ∧
      Odd (Nat.factorization N q) ∧
      Finset.sum ((Nat.primeFactors N).erase q)
        (fun p => Nat.factorization N p / 2 - 1) ≤ T}.ncard ≤ 4 ^ ((5 * T + 7) ^ 2) :=
  @OddPerfect.ncard_oddPerfect_excess_le

theorem StatementGate.finite_oddPerfect_le :
    ∀ x : ℕ, {N : ℕ | _root_.OddPerfect N ∧ N ≤ x}.Finite :=
  @OddPerfect.finite_oddPerfect_le

theorem StatementGate.ncard_oddPerfect_le_sqrt :
    ∀ x : ℕ, {N : ℕ | _root_.OddPerfect N ∧ N ≤ x}.ncard ≤ Nat.sqrt (x / 5) :=
  @OddPerfect.ncard_oddPerfect_le_sqrt

theorem StatementGate.factorization_mod_three_ne_two_of_not_three_dvd :
    ∀ {N p : ℕ}, _root_.OddPerfect N → ¬ 3 ∣ N → _root_.Nat.Prime p → p ∣ N → p % 3 = 1 →
      Nat.factorization N p % 3 ≠ 2 :=
  @OddPerfect.factorization_mod_three_ne_two_of_not_three_dvd

theorem StatementGate.even_factorization_of_mod_three_eq_two_of_not_three_dvd :
    ∀ {N p : ℕ}, _root_.OddPerfect N → ¬ 3 ∣ N → _root_.Nat.Prime p → p ∣ N → p % 3 = 2 →
      Even (Nat.factorization N p) :=
  @OddPerfect.even_factorization_of_mod_three_eq_two_of_not_three_dvd

theorem StatementGate.odd_card_one_mod_three_of_not_three_dvd :
    ∀ {N : ℕ}, _root_.OddPerfect N → ¬ 3 ∣ N →
      Odd ((Nat.primeFactors N).filter
        (fun p => p % 3 = 1 ∧ Nat.factorization N p % 3 = 1)).card :=
  @OddPerfect.odd_card_one_mod_three_of_not_three_dvd

theorem StatementGate.exists_high_pure_row_of_le_special :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬ q ∣ m →
      m ≤ q →
      ∃ r p w : ℕ, _root_.Nat.Prime r ∧ r ≠ 2 ∧ _root_.Nat.Prime p ∧ r ∣ N ∧ p ∣ N ∧ r ≠ p ∧
        r ≠ q ∧ p ≠ q ∧ Odd w ∧ 3 ≤ w ∧
        ArithmeticFunction.sigma 1 (r ^ Nat.factorization N r) = p ^ w ∧
        ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p) = q :=
  @OddPerfect.exists_high_pure_row_of_le_special

theorem StatementGate.special_lt_of_noHighPureRow :
    (∀ r p g w : ℕ, _root_.Nat.Prime r → r ≠ 2 → _root_.Nat.Prime p → Even g → g ≠ 0 →
      ArithmeticFunction.sigma 1 (r ^ g) = p ^ w → w ≤ 2) →
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬ q ∣ m →
      q < m :=
  @OddPerfect.special_lt_of_noHighPureRow

theorem StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_six :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (Nat.primeFactors N).card +
          2 * padicValNat 3 (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) ≤
        5 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 6 :=
  @OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_six

theorem StatementGate.card_primeFactors_le_five_excess_add_two_of_not_three_dvd :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      ¬ 3 ∣ N →
      (Nat.primeFactors N).card ≤
        5 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 2 :=
  @OddPerfect.card_primeFactors_le_five_excess_add_two_of_not_three_dvd

theorem StatementGate.lt_two_pow_four_pow_excess_add_six :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      N < 2 ^ 4 ^ (5 * Finset.sum ((Nat.primeFactors N).erase q)
        (fun p => Nat.factorization N p / 2 - 1) + 6) :=
  @OddPerfect.lt_two_pow_four_pow_excess_add_six

theorem StatementGate.phi3_both_shapes_mod_eight :
    ∀ {q : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → ∀ {p p' n m : ℕ}, Odd p → Odd p' → 1 ≤ n →
      1 ≤ m → p ^ 2 + p + 1 = q ^ n → p' ^ 2 + p' + 1 = 3 * q ^ m → q % 8 = 5 :=
  @OddPerfect.phi3_both_shapes_mod_eight

theorem StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_five_of_mod_ne :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      q % 24 ≠ 13 →
      (Nat.primeFactors N).card +
          2 * padicValNat 3 (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) ≤
        5 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 5 :=
  @OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_five_of_mod_ne

theorem StatementGate.card_escapeRows_le_one :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      q % 24 ≠ 13 →
      (Finset.filter (fun p : ℕ => ∀ r ∈ (p ^ 2 + p + 1).primeFactors, r = 3 ∨ r = q)
        (Finset.filter (fun p => p ≠ q ∧ Nat.factorization N p = 2)
          (Nat.primeFactors N))).card ≤ 1 :=
  @OddPerfect.card_escapeRows_le_one

theorem StatementGate.two_sq_ne_one_add_sigma_of_lt_sixteen :
    ∀ {p e t : ℕ}, _root_.Nat.Prime p → p ≠ 2 → Odd t → Even e → 0 < e →
      _root_.Nat.Prime (e + 1) → e < 16 → 2 * t ^ 2 ≠ 1 + ArithmeticFunction.sigma 1 (p ^ e) :=
  @OddPerfect.two_sq_ne_one_add_sigma_of_lt_sixteen

theorem StatementGate.sixteen_le_exponent_of_le_special :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬ q ∣ m →
      m ≤ q → ∃ p : ℕ, _root_.Nat.Prime p ∧ p ∣ m ∧
        ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p) = q ∧
        16 ≤ Nat.factorization N p :=
  @OddPerfect.sixteen_le_exponent_of_le_special

theorem StatementGate.nagellPrimePower_of_highPrimeExponent :
    (∀ p y ℓ : ℕ, _root_.Nat.Prime p → _root_.Nat.Prime ℓ → 5 ≤ ℓ → p ^ 2 + p + 1 ≠ y ^ ℓ) →
      ∀ p r a : ℕ, _root_.Nat.Prime p → _root_.Nat.Prime r → 1 ≤ a → p ^ 2 + p + 1 = r ^ a →
        a = 1 :=
  @OddPerfect.nagellPrimePower_of_highPrimeExponent

theorem StatementGate.phi3_prime_pow_exponent :
    ∀ {p r a : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime r → p ^ 2 + p + 1 = r ^ a →
      a = 1 ∨ (5 ≤ a ∧ ∀ ℓ, _root_.Nat.Prime ℓ → ℓ ∣ a → 5 ≤ ℓ) :=
  @OddPerfect.phi3_prime_pow_exponent

theorem StatementGate.orderOf_dvd_weight_of_shape :
    ∀ {N q m p r w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime p → p ∣ m → 2 * m ^ 2 = p ^ Nat.factorization N p * (q + 1) →
      _root_.Nat.Prime r → r ∣ (q + 1) / 2 →
      ArithmeticFunction.sigma 1 (r ^ Nat.factorization N r) = p ^ w →
        orderOf (p : ZMod r) ∣ w ∧ Odd (orderOf (p : ZMod r)) :=
  @OddPerfect.orderOf_dvd_weight_of_shape

theorem StatementGate.three_le_orderOf_of_shape :
    ∀ {N q m p r w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime p → p ∣ m → 2 * m ^ 2 = p ^ Nat.factorization N p * (q + 1) →
      _root_.Nat.Prime r → r ∣ (q + 1) / 2 →
      ArithmeticFunction.sigma 1 (r ^ Nat.factorization N r) = p ^ w → p % r ≠ 1 →
        3 ≤ orderOf (p : ZMod r) ∧ ¬ orderOf (p : ZMod r) ∣ Nat.factorization N p ∧ 3 ≤ w :=
  @OddPerfect.three_le_orderOf_of_shape

theorem StatementGate.not_dvd_weight_of_shape :
    ∀ {N q m p r w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime p → p ∣ m → 2 * m ^ 2 = p ^ Nat.factorization N p * (q + 1) →
      _root_.Nat.Prime r → r ∣ (q + 1) / 2 →
      ArithmeticFunction.sigma 1 (r ^ Nat.factorization N r) = p ^ w → ¬ r ∣ w :=
  @OddPerfect.not_dvd_weight_of_shape

theorem StatementGate.mod_eq_one_of_shape_of_fermat :
    ∀ {N q m p r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime p → p ∣ m → 2 * m ^ 2 = p ^ Nat.factorization N p * (q + 1) →
      _root_.Nat.Prime r → r ∣ (q + 1) / 2 → (∃ k, r = 2 ^ k + 1) →
        p % r = 1 ∧ r ∣ Nat.factorization N p + 2 :=
  @OddPerfect.mod_eq_one_of_shape_of_fermat

theorem StatementGate.prod_dvd_index_add_two_of_shape :
    ∀ {N q m p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime p → p ∣ m → 2 * m ^ 2 = p ^ Nat.factorization N p * (q + 1) →
        Finset.prod (Finset.filter (fun r => p % r = 1) (Nat.primeFactors ((q + 1) / 2)))
          (fun r => r) ∣ Nat.factorization N p + 2 :=
  @OddPerfect.prod_dvd_index_add_two_of_shape

theorem StatementGate.prod_primeFactors_mod_of_shape :
    ∀ {N q m p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime p → p ∣ m → 2 * m ^ 2 = p ^ Nat.factorization N p * (q + 1) →
        Finset.prod (Nat.primeFactors ((q + 1) / 2)) (fun r => r) % p = 1 :=
  @OddPerfect.prod_primeFactors_mod_of_shape

theorem StatementGate.two_mul_add_one_le_prod_primeFactors_of_shape :
    ∀ {N q m p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime p → p ∣ m → 2 * m ^ 2 = p ^ Nat.factorization N p * (q + 1) →
        2 * p + 1 ≤ Finset.prod (Nat.primeFactors ((q + 1) / 2)) (fun r => r) :=
  @OddPerfect.two_mul_add_one_le_prod_primeFactors_of_shape

theorem StatementGate.exists_row_not_mod_one_of_shape :
    ∀ {N q m p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime p → p ∣ m → 2 * m ^ 2 = p ^ Nat.factorization N p * (q + 1) →
        ∃ r w : ℕ, _root_.Nat.Prime r ∧ r ∣ (q + 1) / 2 ∧
          ArithmeticFunction.sigma 1 (r ^ Nat.factorization N r) = p ^ w ∧ p % r ≠ 1 ∧
          3 ≤ orderOf (p : ZMod r) ∧ ¬ orderOf (p : ZMod r) ∣ Nat.factorization N p ∧ 3 ≤ w ∧
          7 ≤ r :=
  @OddPerfect.exists_row_not_mod_one_of_shape

theorem StatementGate.conditional_card_primeFactors_add_two_mul_le_five_excess_add_five :
    (∀ p r a : ℕ, _root_.Nat.Prime p → _root_.Nat.Prime r → 1 ≤ a → p ^ 2 + p + 1 = r ^ a → a = 1) →
    (∀ p r a : ℕ, _root_.Nat.Prime p → _root_.Nat.Prime r → 1 ≤ a → p ^ 2 + p + 1 = 3 * r ^ a →
      a ≤ 2) →
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (Nat.primeFactors N).card +
          2 * padicValNat 3 (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) ≤
        5 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 5 :=
  @OddPerfect.conditional_card_primeFactors_add_two_mul_le_five_excess_add_five

theorem StatementGate.special_lt_of_noOrderPureRow :
    (∀ r p g s u : ℕ, _root_.Nat.Prime r → _root_.Nat.Prime p → _root_.Nat.Prime s → s ≠ 2 →
      s ∣ r - 1 → Even g → g ≠ 0 → 1 ≤ u → ArithmeticFunction.sigma 1 (r ^ g) ≠ p ^ (s * u)) →
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬ q ∣ m →
      q < m :=
  @OddPerfect.special_lt_of_noOrderPureRow

theorem StatementGate.phi3_eq_special_pow_exponent :
    ∀ {q x j : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → _root_.Nat.Prime x → Odd x → 1 ≤ j →
      x ^ 2 + x + 1 = q ^ j → j = 1 :=
  @OddPerfect.phi3_eq_special_pow_exponent

theorem StatementGate.not_phi3_eq_special_and_three_mul_pow :
    ∀ {q : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → ∀ {x x' m : ℕ}, Odd x → Odd x' → 1 ≤ m →
      x ^ 2 + x + 1 = q → x' ^ 2 + x' + 1 = 3 * q ^ m → False :=
  @OddPerfect.not_phi3_eq_special_and_three_mul_pow

theorem StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_five_all :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      Finset.card (Nat.primeFactors N) +
          2 * padicValNat 3 (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) ≤
        5 * (Finset.sum (Finset.erase (Nat.primeFactors N) q)
          (fun p => Nat.factorization N p / 2 - 1)) + 5 :=
  @OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_five_all

theorem StatementGate.special_lt_root :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬ q ∣ m →
      q < m :=
  @OddPerfect.special_lt_root

theorem StatementGate.noSquareCycle :
    ∀ p e t : ℕ, _root_.Nat.Prime p → 1 ≤ e → Odd t →
      ArithmeticFunction.sigma 1 (t ^ 2) = p ^ e →
      2 * t ^ 2 = 1 + ArithmeticFunction.sigma 1 (p ^ e) → False :=
  @OddPerfect.noSquareCycle

theorem StatementGate.repunit_rows_size :
    ∀ (p : ℕ) (I : Finset ℕ) (ℓ : ℕ → ℕ), I.Nonempty →
      (∀ r ∈ I, _root_.Nat.Prime r ∧ r ≠ 2 ∧ _root_.Nat.Prime (ℓ r) ∧ ℓ r ≠ 2 ∧
        ∑ i ∈ Finset.range (ℓ r), r ^ i = p) →
      2 * (∏ r ∈ I, ℓ r) * (∑ r ∈ I, (r - 1)) < p :=
  @OddPerfect.repunit_rows_size

theorem StatementGate.prime_index_of_sigma_prime_pow :
    ∀ {r p g w : ℕ}, _root_.Nat.Prime r → _root_.Nat.Prime p → p ≠ 2 → 1 ≤ g → 1 ≤ w →
      ArithmeticFunction.sigma 1 (r ^ g) = p ^ w →
      _root_.Nat.Prime (g + 1) ∧ g + 1 ∣ p - 1 ∧ r ^ (g + 1) = 1 + (r - 1) * p ^ w :=
  @OddPerfect.prime_index_of_sigma_prime_pow

theorem StatementGate.nagellPrimePower :
    ∀ p r a : ℕ, _root_.Nat.Prime p → _root_.Nat.Prime r → 1 ≤ a → p ^ 2 + p + 1 = r ^ a →
      a = 1 :=
  @OddPerfect.nagellPrimePower

theorem StatementGate.ljunggrenThreePrimePower :
    ∀ p r a : ℕ, _root_.Nat.Prime p → _root_.Nat.Prime r → 1 ≤ a →
      p ^ 2 + p + 1 = 3 * r ^ a → a ≤ 2 :=
  @OddPerfect.ljunggrenThreePrimePower

theorem StatementGate.three_mul_prime_pow_exponent_le_two :
    ∀ {p r a : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime r → p ^ 2 + p + 1 = 3 * r ^ a →
      a ≤ 2 :=
  @OddPerfect.three_mul_prime_pow_exponent_le_two

theorem StatementGate.two_mul_card_primeFactors_add_three_mul_le_seven_excess_add_ten_add_exponent :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      2 * (Nat.primeFactors N).card +
          3 * padicValNat 3 (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) ≤
        7 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 10 + Nat.factorization N q :=
  @OddPerfect.two_mul_card_primeFactors_add_three_mul_le_seven_excess_add_ten_add_exponent

theorem StatementGate.two_mul_card_primeFactors_add_three_mul_le_seven_excess_add_nine :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      q % 3 = 2 →
      2 * (Nat.primeFactors N).card +
          3 * padicValNat 3 (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) ≤
        7 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 9 :=
  @OddPerfect.two_mul_card_primeFactors_add_three_mul_le_seven_excess_add_nine

theorem StatementGate.not_isSquare_eulerIndex :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬ q ∣ m →
      k ≠ 1 → ¬ IsSquare (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k) :=
  @OddPerfect.not_isSquare_eulerIndex

theorem StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_two :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (Nat.primeFactors N).card +
          2 * padicValNat 3 (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) ≤
        5 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 2 :=
  @OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_two

theorem StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_one_of_three_dvd :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      3 ∣ N →
      (Nat.primeFactors N).card +
          2 * padicValNat 3 (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) ≤
        5 * Finset.sum ((Nat.primeFactors N).erase q)
          (fun p => Nat.factorization N p / 2 - 1) + 1 :=
  @OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_one_of_three_dvd

theorem StatementGate.five_le_excess :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      5 ≤ Finset.sum ((Nat.primeFactors N).erase q) (fun p => Nat.factorization N p / 2 - 1) :=
  @OddPerfect.five_le_excess

theorem StatementGate.five_le_cardFactors_sub :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → ¬ q ∣ m → N = q ^ a * m ^ 2 →
      ArithmeticFunction.cardDistinctFactors m + 5 ≤ ArithmeticFunction.cardFactors m :=
  @OddPerfect.five_le_cardFactors_sub

theorem StatementGate.two_mul_omega_add_special_add_eight_le_Omega :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      2 * ArithmeticFunction.cardDistinctFactors N + Nat.factorization N q + 8 ≤
        ArithmeticFunction.cardFactors N :=
  @OddPerfect.two_mul_omega_add_special_add_eight_le_Omega

theorem StatementGate.six_le_excess :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      6 ≤ Finset.sum ((Nat.primeFactors N).erase q) (fun p => Nat.factorization N p / 2 - 1) :=
  @OddPerfect.six_le_excess

theorem StatementGate.six_le_cardFactors_sub :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → ¬ q ∣ m → N = q ^ a * m ^ 2 →
      ArithmeticFunction.cardDistinctFactors m + 6 ≤ ArithmeticFunction.cardFactors m :=
  @OddPerfect.six_le_cardFactors_sub

theorem StatementGate.two_mul_omega_add_special_add_ten_le_Omega :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      2 * ArithmeticFunction.cardDistinctFactors N + Nat.factorization N q + 10 ≤
        ArithmeticFunction.cardFactors N :=
  @OddPerfect.two_mul_omega_add_special_add_ten_le_Omega

theorem StatementGate.seven_le_excess :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      7 ≤ Finset.sum ((Nat.primeFactors N).erase q) (fun p => Nat.factorization N p / 2 - 1) :=
  @OddPerfect.seven_le_excess

theorem StatementGate.seven_le_cardFactors_sub :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → ¬ q ∣ m → N = q ^ a * m ^ 2 →
      ArithmeticFunction.cardDistinctFactors m + 7 ≤ ArithmeticFunction.cardFactors m :=
  @OddPerfect.seven_le_cardFactors_sub

theorem StatementGate.two_mul_omega_add_special_add_twelve_le_Omega :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      2 * ArithmeticFunction.cardDistinctFactors N + Nat.factorization N q + 12 ≤
        ArithmeticFunction.cardFactors N :=
  @OddPerfect.two_mul_omega_add_special_add_twelve_le_Omega

theorem StatementGate.le_succ_of_safe_prime_row :
    ∀ {p s t a : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime s → _root_.Nat.Prime t →
      t = 2 * s + 1 → Even a → t ∣ ArithmeticFunction.sigma 1 (p ^ a) → s ≤ a + 1 :=
  @OddPerfect.le_succ_of_safe_prime_row

theorem StatementGate.fermat_row :
    ∀ {p r e k : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime r → r = 2 ^ k + 1 → Even e →
      r ∣ ArithmeticFunction.sigma 1 (p ^ e) → p % r = 1 ∧ r ∣ e + 1 :=
  @OddPerfect.fermat_row

theorem StatementGate.exists_pow_dvd_of_safe_prime :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {s t : ℕ}, _root_.Nat.Prime s → _root_.Nat.Prime t →
      t = 2 * s + 1 → t ∣ N →
      ∃ p ∈ Nat.primeFactors N, p ≠ t ∧
        ((s ≤ Nat.factorization N p + 1 ∧ p ^ (s - 1) ∣ N) ∨
          (Odd (Nat.factorization N p) ∧ t ∣ p + 1)) :=
  @OddPerfect.exists_pow_dvd_of_safe_prime

theorem StatementGate.size_of_forall_gt_thousand :
    ∀ {N : ℕ}, _root_.OddPerfect N → (∀ p ∈ Nat.primeFactors N, 1000 < p) →
      1499 ≤ (Nat.primeFactors N).card ∧ 1001 ^ 2999 ≤ N :=
  @OddPerfect.size_of_forall_gt_thousand

theorem StatementGate.restrained_one_ninety_eight_le_three :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        198 ≤ Nat.factorization N 3 :=
  @OddPerfect.restrained_one_ninety_eight_le_three

theorem StatementGate.exists_component_gt_of_factorization_five_eq_one :
    ∀ {N : ℕ}, _root_.OddPerfect N → Nat.factorization N 5 = 1 →
      ∃ p ∈ Nat.primeFactors N, 10 ^ 24 < p ^ Nat.factorization N p :=
  @OddPerfect.exists_component_gt_of_factorization_five_eq_one

theorem StatementGate.restrained_omega_le :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        ArithmeticFunction.cardDistinctFactors N ≤ 2 * Nat.factorization N 3 + 3 :=
  @OddPerfect.restrained_omega_le

theorem StatementGate.restrained_nineteen_thousand_le_three :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        19024 ≤ Nat.factorization N 3 :=
  @OddPerfect.restrained_nineteen_thousand_le_three

theorem StatementGate.restrained_omega_ge_sieve :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        275251 ≤ ArithmeticFunction.cardDistinctFactors N :=
  @OddPerfect.restrained_omega_ge_sieve

theorem StatementGate.restrained_sieve_le_three :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        137624 ≤ Nat.factorization N 3 :=
  @OddPerfect.restrained_sieve_le_three

theorem StatementGate.restrained_Omega_ge_sieve :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        688123 ≤ ArithmeticFunction.cardFactors N :=
  @OddPerfect.restrained_Omega_ge_sieve

theorem StatementGate.restrained_two_mod_three_cases :
    ∀ {N q r t : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
      t ∈ Nat.primeFactors N → t % 3 = 2 →
        t ∣ ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q) ∨
          t ∣ Nat.factorization N 3 + 1 ∨ Nat.ModEq (t ^ 2) (3 ^ (t - 1)) 1 :=
  @OddPerfect.restrained_two_mod_three_cases

theorem StatementGate.restrained_clock :
    ∀ {N q r t : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
      _root_.Nat.Prime t → t ≠ 2 → t ≠ 3 → t ≠ q →
      orderOf (3 : ZMod t) ∣ Nat.factorization N 3 + 1 →
        padicValNat t (3 ^ orderOf (3 : ZMod t) - 1) +
          padicValNat t (Nat.factorization N 3 + 1) ≤ 2 :=
  @OddPerfect.restrained_clock

theorem StatementGate.restrained_big_succ_lt :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
      (∀ p ∈ Nat.primeFactors N, 2 * p + 1 ≤ 3 * q) → Nat.factorization N 3 + 1 < q :=
  @OddPerfect.restrained_big_succ_lt

theorem StatementGate.restrained_big_pow_modEq_of_one_lt :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
      (∀ p ∈ Nat.primeFactors N, 2 * p + 1 ≤ 3 * q) → 1 < Nat.factorization N q →
        Nat.ModEq (q ^ 3) (3 ^ (q - 1)) 1 :=
  @OddPerfect.restrained_big_pow_modEq_of_one_lt

theorem StatementGate.lt_two_pow_sq :
    ∀ {N : ℕ}, _root_.OddPerfect N → N < 2 ^ (2 ^ (Nat.primeFactors N).card - 1) ^ 2 :=
  @OddPerfect.lt_two_pow_sq

theorem StatementGate.exists_component_gt_ten_pow_thirty_three_of_factorization_five_eq_one :
    ∀ {N : ℕ}, _root_.OddPerfect N → Nat.factorization N 5 = 1 →
      ∃ p ∈ Nat.primeFactors N, 10 ^ 33 < p ^ Nat.factorization N p :=
  @OddPerfect.exists_component_gt_ten_pow_thirty_three_of_factorization_five_eq_one

theorem StatementGate.no_mutual_rows_five :
    ∀ {p q α β : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime q → 1 ≤ α → 1 ≤ β →
      Finset.sum (Finset.range 5) (fun i => p ^ i) = 5 * q ^ α →
      Finset.sum (Finset.range 5) (fun i => q ^ i) = 5 * p ^ β → False :=
  @OddPerfect.no_mutual_rows_five

theorem StatementGate.factorization_largest_le_eight :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Nat.factorization N q = 1 →
      P ∈ Nat.primeFactors N → P ≠ q → (∀ p ∈ Nat.primeFactors N, p ≤ P) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ P →
        Nat.factorization N p = 2 ∨ Nat.factorization N p = 4) →
        Nat.factorization N P ≤ 8 :=
  @OddPerfect.factorization_largest_le_eight

theorem StatementGate.padicValNat_three_sigma_special_of_equal_exponents :
    ∀ {N q β : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → Nat.factorization N p = 2 * β) → 3 ∣ N →
        padicValNat 3 (ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q)) = 2 * β :=
  @OddPerfect.padicValNat_three_sigma_special_of_equal_exponents

theorem StatementGate.prime_dvd_sigma_special_of_succ_succ :
    ∀ {N q k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Nat.factorization N q = k →
      Odd k → _root_.Nat.Prime (k + 2) → q % (k + 2) ≠ 1 →
        k + 2 ∣ ArithmeticFunction.sigma 1 (q ^ k) ∧ k + 2 ∈ Nat.primeFactors N ∧
          (k + 2) ^ 2 ∣ N :=
  @OddPerfect.prime_dvd_sigma_special_of_succ_succ

theorem StatementGate.five_special_exponent_mod_twelve :
    ∀ {N : ℕ}, _root_.OddPerfect N → Odd (Nat.factorization N 5) →
      Nat.factorization N 5 % 12 = 1 ∨ Nat.factorization N 5 % 12 = 9 :=
  @OddPerfect.five_special_exponent_mod_twelve

theorem StatementGate.restrained_omega_eq :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        ArithmeticFunction.cardDistinctFactors N + padicValNat 3 (Nat.factorization N q + 1) =
          Nat.factorization N 3 + 2 +
            (Finset.filter (fun p => p ≠ 3 ∧ p ≠ q ∧ p % 3 = 2) (Nat.primeFactors N)).card :=
  @OddPerfect.restrained_omega_eq

theorem StatementGate.padicValNat_sigma_prime_pow_row :
    ∀ {p r e : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime r → r ≠ 2 → p ≠ r →
      (¬ orderOf (p : ZMod r) ∣ e + 1 →
          padicValNat r (ArithmeticFunction.sigma 1 (p ^ e)) = 0) ∧
        (orderOf (p : ZMod r) = 1 →
          padicValNat r (ArithmeticFunction.sigma 1 (p ^ e)) = padicValNat r (e + 1)) ∧
        (1 < orderOf (p : ZMod r) → orderOf (p : ZMod r) ∣ e + 1 →
          padicValNat r (ArithmeticFunction.sigma 1 (p ^ e)) =
            padicValNat r (p ^ orderOf (p : ZMod r) - 1) + padicValNat r (e + 1)) :=
  @OddPerfect.padicValNat_sigma_prime_pow_row

theorem StatementGate.restrained_omega_ge_tail :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        360549 ≤ ArithmeticFunction.cardDistinctFactors N :=
  @OddPerfect.restrained_omega_ge_tail

theorem StatementGate.restrained_tail_le_three :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        180274 ≤ Nat.factorization N 3 :=
  @OddPerfect.restrained_tail_le_three

theorem StatementGate.restrained_Omega_ge_tail :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        901369 ≤ ArithmeticFunction.cardFactors N :=
  @OddPerfect.restrained_Omega_ge_tail

theorem StatementGate.restrained_omega_ge_wheel :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        576967 ≤ ArithmeticFunction.cardDistinctFactors N :=
  @OddPerfect.restrained_omega_ge_wheel

theorem StatementGate.restrained_three_ge_wheel :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        288482 ≤ Nat.factorization N 3 :=
  @OddPerfect.restrained_three_ge_wheel

theorem StatementGate.restrained_Omega_ge_wheel :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        1442413 ≤ ArithmeticFunction.cardFactors N :=
  @OddPerfect.restrained_Omega_ge_wheel

theorem StatementGate.restrained_big_special_fermat :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
      (∀ p ∈ Nat.primeFactors N, 2 * p + 1 ≤ 3 * q) →
        Nat.factorization N q ≤ 2 + padicValNat q (3 ^ (q - 1) - 1) :=
  @OddPerfect.restrained_big_special_fermat

theorem StatementGate.saturated_receiver :
    ∀ {N t : ℕ}, _root_.OddPerfect N → 3 ∣ N → _root_.Nat.Prime t → t ≠ 2 → t ≠ 3 →
      orderOf (3 : ZMod t) ∣ Nat.factorization N 3 + 1 →
      padicValNat t (3 ^ orderOf (3 : ZMod t) - 1) + padicValNat t (Nat.factorization N 3 + 1) =
        Nat.factorization N t →
        ∀ p ∈ Nat.primeFactors N, p ≠ 3 →
          ¬ t ∣ ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p) :=
  @OddPerfect.saturated_receiver

theorem StatementGate.sum_factorization_geom_sum_le_primeIndexCap :
    ∀ {P l : ℕ}, _root_.Nat.Prime P → _root_.Nat.Prime l → l ≠ 2 → l ≠ P → ∀ (U : Finset ℕ),
      (∀ u ∈ U, 1 < u ∧ u < P) →
        ∑ u ∈ U, Nat.factorization (∑ i ∈ Finset.range l, u ^ i) P ≤
          ∑ j ∈ Finset.Icc 1 (l - 2), (l - 1) / j :=
  @OddPerfect.sum_factorization_geom_sum_le_primeIndexCap

theorem StatementGate.factorization_largest_le_sum_primeIndexCap :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Nat.factorization N q = 1 →
      P ∈ Nat.primeFactors N → P ≠ q → (∀ p ∈ Nat.primeFactors N, p ≤ P) → ∀ (E : Finset ℕ),
      (∀ e ∈ E, _root_.Nat.Prime (e + 1) ∧ e + 1 ≠ 2 ∧ e + 1 ≠ P) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ P → Nat.factorization N p ∈ E) →
        Nat.factorization N P ≤ ∑ e ∈ E, ∑ j ∈ Finset.Icc 1 (e + 1 - 2), (e + 1 - 1) / j :=
  @OddPerfect.factorization_largest_le_sum_primeIndexCap

theorem StatementGate.factorization_largest_le_twentytwo :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Nat.factorization N q = 1 →
      P ∈ Nat.primeFactors N → P ≠ q → (∀ p ∈ Nat.primeFactors N, p ≤ P) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ P →
        Nat.factorization N p = 2 ∨ Nat.factorization N p = 4 ∨ Nat.factorization N p = 6) →
        Nat.factorization N P ≤ 22 :=
  @OddPerfect.factorization_largest_le_twentytwo

theorem StatementGate.factorization_largest_le_fourteen :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Nat.factorization N q = 1 →
      P ∈ Nat.primeFactors N → P ≠ q → (∀ p ∈ Nat.primeFactors N, p ≤ P) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ P →
        Nat.factorization N p = 2 ∨ Nat.factorization N p = 6) →
        Nat.factorization N P ≤ 14 :=
  @OddPerfect.factorization_largest_le_fourteen

theorem StatementGate.excessS1 :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      Nat.factorization N 3 = 6 → (r ∈ Nat.primeFactors N → Nat.factorization N r = 4) →
        (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ 3 → p ≠ r → Nat.factorization N p = 2) → False :=
  @OddPerfect.excessS1

theorem StatementGate.excessS2a :
    ∀ {N q r₁ r₂ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      Nat.factorization N 3 = 4 → (r₁ ∈ Nat.primeFactors N → Nat.factorization N r₁ = 4) →
        (r₂ ∈ Nat.primeFactors N → Nat.factorization N r₂ = 4) →
          (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ 3 → p ≠ r₁ → p ≠ r₂ →
            Nat.factorization N p = 2) → False :=
  @OddPerfect.excessS2a

theorem StatementGate.excessS2b :
    ∀ {N q r₁ r₂ r₃ : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q →
      Odd (Nat.factorization N q) → Nat.factorization N 3 = 2 →
        (r₁ ∈ Nat.primeFactors N → Nat.factorization N r₁ = 4) →
          (r₂ ∈ Nat.primeFactors N → Nat.factorization N r₂ = 4) →
            (r₃ ∈ Nat.primeFactors N → Nat.factorization N r₃ = 4) →
              (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r₁ → p ≠ r₂ → p ≠ r₃ →
                Nat.factorization N p = 2) → False :=
  @OddPerfect.excessS2b

theorem StatementGate.two_exceptions_five_three_sq_thirteen_ne_two :
    ∀ {N r₁ r₂ : ℕ}, _root_.OddPerfect N → Odd (Nat.factorization N 5) →
      (∀ p ∈ Nat.primeFactors N, p ≠ 5 → p ≠ r₁ → p ≠ r₂ → Nat.factorization N p = 2) →
      Nat.factorization N 3 = 2 → Nat.factorization N 13 ≠ 2 :=
  @OddPerfect.two_exceptions_five_three_sq_thirteen_ne_two

theorem StatementGate.not_mixed_index_three_five_seven :
    ∀ {N : ℕ}, _root_.OddPerfect N → Nat.factorization N 3 = 2 → Nat.factorization N 5 = 1 →
      (∀ p ∈ Nat.primeFactors N, p ≠ 5 →
        3 ∣ Nat.factorization N p + 1 ∨ 5 ∣ Nat.factorization N p + 1 ∨
          7 ∣ Nat.factorization N p + 1) → False :=
  @OddPerfect.not_mixed_index_three_five_seven

theorem StatementGate.not_mixed_index_special_five :
    ∀ {N : ℕ}, _root_.OddPerfect N → Odd (Nat.factorization N 5) →
      (∀ p ∈ Nat.primeFactors N, p ≠ 5 →
        3 ∣ Nat.factorization N p + 1 ∨ 5 ∣ Nat.factorization N p + 1 ∨
          7 ∣ Nat.factorization N p + 1) → False :=
  @OddPerfect.MixedIndexThree.not_mixed_index_special_five

theorem StatementGate.not_mixed_index_special_five_of_three :
    ∀ {N : ℕ}, _root_.OddPerfect N → Odd (Nat.factorization N 5) →
      (∀ p ∈ Nat.primeFactors N, p ≠ 5 →
        3 ∣ Nat.factorization N p + 1 ∨ 5 ∣ Nat.factorization N p + 1 ∨
          7 ∣ Nat.factorization N p + 1) →
      (3 ∣ Nat.factorization N 3 + 1 ∨ 5 ∣ Nat.factorization N 3 + 1) → False :=
  @OddPerfect.MixedIndexTwo.not_mixed_index_special_five_of_three

theorem StatementGate.exists_index_coprime_105 :
    ∀ {N : ℕ}, _root_.OddPerfect N → Odd (Nat.factorization N 5) →
      ∃ p ∈ Nat.primeFactors N, p ≠ 5 ∧ Nat.Coprime (Nat.factorization N p + 1) 105 :=
  @OddPerfect.MixedIndexThree.exists_index_coprime_105

theorem StatementGate.three_mul_card_le :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {q : ℕ}, _root_.Nat.Prime q →
      Odd (Nat.factorization N q) →
        3 * (Nat.primeFactors N).card ≤
          2 * (Finset.filter
            (fun x : ℕ × ℕ => x.2 ∣ ArithmeticFunction.sigma 1 (x.1 ^ Nat.factorization N x.1))
            (Nat.primeFactors N ×ˢ Nat.primeFactors N)).card + 3 :=
  @OddPerfect.three_mul_card_le

theorem StatementGate.exceptSmall_three :
    ∀ {N : ℕ}, _root_.OddPerfect N → 3 ∣ N →
      ∃ p ∈ Nat.primeFactors N, Even (Nat.factorization N p) ∧ 4 ≤ Nat.factorization N p ∧
        p ≤ 331 :=
  @OddPerfect.exceptSmall_three

theorem StatementGate.exceptSmall_bound :
    ∀ {N : ℕ}, _root_.OddPerfect N →
      ∃ p ∈ Nat.primeFactors N, Even (Nat.factorization N p) ∧ 4 ≤ Nat.factorization N p ∧
        p ≤ max 331 (9 * (Finset.filter (fun p => Even (Nat.factorization N p) ∧
          4 ≤ Nat.factorization N p) (Nat.primeFactors N)).card ^ 2) :=
  @OddPerfect.exceptSmall_bound

theorem StatementGate.exceptSmall_bound_of_card_le_six :
    ∀ {N : ℕ}, _root_.OddPerfect N →
      (Finset.filter (fun p => Even (Nat.factorization N p) ∧
        4 ≤ Nat.factorization N p) (Nat.primeFactors N)).card ≤ 6 →
      ∃ p ∈ Nat.primeFactors N, Even (Nat.factorization N p) ∧ 4 ≤ Nat.factorization N p ∧
        p ≤ 331 :=
  @OddPerfect.exceptSmall_bound_of_card_le_six

theorem StatementGate.sum_factorization_geom_sum_five_le_six_of_primes :
    ∀ {P : ℕ}, _root_.Nat.Prime P → P ≠ 5 → ∀ (U : Finset ℕ),
      (∀ u ∈ U, _root_.Nat.Prime u ∧ u < P) →
        ∑ u ∈ U, Nat.factorization (∑ i ∈ Finset.range 5, u ^ i) P ≤ 6 :=
  @OddPerfect.sum_factorization_geom_sum_five_le_six_of_primes

theorem StatementGate.sum_factorization_geom_sum_seven_le_eleven_of_primes :
    ∀ {P : ℕ}, _root_.Nat.Prime P → P ≠ 7 → ∀ (U : Finset ℕ),
      (∀ u ∈ U, _root_.Nat.Prime u ∧ u < P) →
        ∑ u ∈ U, Nat.factorization (∑ i ∈ Finset.range 7, u ^ i) P ≤ 11 :=
  @OddPerfect.sum_factorization_geom_sum_seven_le_eleven_of_primes

theorem StatementGate.sum_factorization_geom_sum_eleven_le_nineteen_of_primes :
    ∀ {P : ℕ}, _root_.Nat.Prime P → P ≠ 11 → ∀ (U : Finset ℕ),
      (∀ u ∈ U, _root_.Nat.Prime u ∧ u < P) →
        ∑ u ∈ U, Nat.factorization (∑ i ∈ Finset.range 11, u ^ i) P ≤ 19 :=
  @OddPerfect.sum_factorization_geom_sum_eleven_le_nineteen_of_primes

theorem StatementGate.factorization_largest_le_eighteen :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Nat.factorization N q = 1 →
      P ∈ Nat.primeFactors N → P ≠ q → (∀ p ∈ Nat.primeFactors N, p ≤ P) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ P →
        Nat.factorization N p = 2 ∨ Nat.factorization N p = 4 ∨ Nat.factorization N p = 6) →
        Nat.factorization N P ≤ 18 :=
  @OddPerfect.factorization_largest_le_eighteen

theorem StatementGate.factorization_largest_le_twelve :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Nat.factorization N q = 1 →
      P ∈ Nat.primeFactors N → P ≠ q → (∀ p ∈ Nat.primeFactors N, p ≤ P) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ P →
        Nat.factorization N p = 2 ∨ Nat.factorization N p = 6) →
        Nat.factorization N P ≤ 12 :=
  @OddPerfect.factorization_largest_le_twelve

theorem StatementGate.special_exponent_eq_one_or_five :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≤ q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q →
        Nat.factorization N p = 2 ∨ Nat.factorization N p = 4) →
        Nat.factorization N q = 1 ∨ Nat.factorization N q = 5 :=
  @OddPerfect.special_exponent_eq_one_or_five

theorem StatementGate.special_exponent_eq_one_of_not_three_dvd :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≤ q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q →
        Nat.factorization N p = 2 ∨ Nat.factorization N p = 4) → ¬ 3 ∣ N →
        Nat.factorization N q = 1 :=
  @OddPerfect.special_exponent_eq_one_of_not_three_dvd

theorem StatementGate.special_mod_five_of_eq_five :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≤ q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q →
        Nat.factorization N p = 2 ∨ Nat.factorization N p = 4) →
        Nat.factorization N q = 5 → q % 5 = 1 :=
  @OddPerfect.special_mod_five_of_eq_five

theorem StatementGate.special_mod_three_or_mod_five :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≤ q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q →
        Nat.factorization N p = 2 ∨ Nat.factorization N p = 4) →
        q % 3 = 1 ∨ q % 5 = 1 :=
  @OddPerfect.special_mod_three_or_mod_five

theorem StatementGate.lt_pow_mul_sigma_sub :
    ∀ {q M a b : ℕ}, _root_.Nat.Prime q → q ≠ 2 → ArithmeticFunction.sigma 1 M < 2 * M →
      b < a → q ^ (a - b) * M ∣ ArithmeticFunction.sigma 1 (q ^ a) * ArithmeticFunction.sigma 1 M →
        M < q ^ (b + 1) * (ArithmeticFunction.sigma 1 M - M) :=
  @OddPerfect.lt_pow_mul_sigma_sub

theorem StatementGate.special_exponent_le_rank_two :
    ∀ {N q P D β : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q →
      Odd (Nat.factorization N q) → P ∈ Nat.primeFactors N → q < P →
      (∀ p ∈ Nat.primeFactors N, p ≠ P → p ≤ q) →
      (∀ p ∈ Nat.primeFactors N, p < q → Nat.factorization N p ≤ D) →
      ∑ p ∈ Finset.filter (fun p => p < q) (Nat.primeFactors N),
        Nat.factorization (ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p)) q ≤ β →
        Nat.factorization N q ≤ max (β + Nat.factorization N P * D - 1)
          ((Nat.factorization N P + 1) * β + Nat.factorization N P - 1) :=
  @OddPerfect.special_exponent_le_rank_two

theorem StatementGate.special_exponent_le_41 :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      P ∈ Nat.primeFactors N → q < P → (∀ p ∈ Nat.primeFactors N, p ≠ P → p ≤ q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q →
        Nat.factorization N p = 2 ∨ Nat.factorization N p = 4) →
        Nat.factorization N q ≤ 41 :=
  @OddPerfect.special_exponent_le_41

theorem StatementGate.special_exponent_le_37_of_not_three_dvd :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      P ∈ Nat.primeFactors N → q < P → (∀ p ∈ Nat.primeFactors N, p ≠ P → p ≤ q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q →
        Nat.factorization N p = 2 ∨ Nat.factorization N p = 4) → ¬ 3 ∣ N →
        Nat.factorization N q ≤ 37 :=
  @OddPerfect.special_exponent_le_37_of_not_three_dvd

theorem StatementGate.not_three_dvd_succ_special_exponent :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      ¬ 3 ∣ N → ¬ 3 ∣ Nat.factorization N q + 1 :=
  @OddPerfect.not_three_dvd_succ_special_exponent

theorem StatementGate.not_dvd_phi3_of_dvd_succ :
    ∀ {q t : ℕ}, 7 < q → t ∣ q + 1 → ¬ q ∣ t ^ 2 + t + 1 :=
  @OddPerfect.not_dvd_phi3_of_dvd_succ

theorem StatementGate.exists_sends_into :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {U : Finset ℕ}, U ⊆ Nat.primeFactors N → U.Nonempty →
      U ≠ Nat.primeFactors N →
        ∃ p ∈ Nat.primeFactors N, p ∉ U ∧
          ∃ t ∈ U, t ∣ ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p) :=
  @OddPerfect.exists_sends_into

theorem StatementGate.exists_ball_eq :
    ∀ {N r : ℕ}, _root_.OddPerfect N → r ∈ Nat.primeFactors N →
      OddPerfect.ball N r (Nat.primeFactors N).card = Nat.primeFactors N :=
  @OddPerfect.exists_ball_eq

theorem StatementGate.restrained_three_lt :
    ∀ {N q r d : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Nat.factorization N q = 1 →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
      OddPerfect.ball N 3 d = Nat.primeFactors N →
        Nat.factorization N 3 < 3 ^ (2 ^ d + 1) :=
  @OddPerfect.restrained_three_lt

theorem StatementGate.restrained_exists_far :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Nat.factorization N q = 1 →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
        ∃ p ∈ Nat.primeFactors N, p ∉ OddPerfect.ball N 3 3 :=
  @OddPerfect.restrained_exists_far

/-! ## Divisor sums of prime powers -/

theorem StatementGate.isSquare_sigma_prime_pow_iff :
    ∀ {p e : ℕ}, _root_.Nat.Prime p → p ≠ 2 → Even e → e ≠ 0 →
      (IsSquare (ArithmeticFunction.sigma 1 (p ^ e)) ↔ p = 3 ∧ e = 4) :=
  @OddPerfect.isSquare_sigma_prime_pow_iff

theorem StatementGate.three_dvd_of_thirtyone_exceptional_mod_three :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (Finset.filter (fun p => ¬ 3 ∣ Nat.factorization N p + 1)
        ((Nat.primeFactors N).erase q)).card ≤ 31 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → ¬ 3 ∣ Nat.factorization N p + 1 → p % 3 = 2) →
        3 ∣ N :=
  @OddPerfect.three_dvd_of_thirtyone_exceptional_mod_three

theorem StatementGate.card_nine_dvd_le :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ q : ℕ,
      (Finset.filter (fun x => 9 ∣ Nat.factorization N x + 1)
        ((Nat.primeFactors N).erase q)).card ≤
      Finset.sum (Finset.filter (fun t => t % 3 = 1) ((Nat.primeFactors N).erase q))
        (fun t => Nat.factorization N t) :=
  @OddPerfect.card_nine_dvd_le

theorem StatementGate.five_le_card_exponents_of_sigma_prime :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q →
        _root_.Nat.Prime (ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p))) →
      5 ≤ (Finset.image (fun p => Nat.factorization N p) ((Nat.primeFactors N).erase q)).card :=
  @OddPerfect.five_le_card_exponents_of_sigma_prime

theorem StatementGate.eleven_le_card_exponents_of_sigma_prime :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q →
        _root_.Nat.Prime (ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p))) →
      11 ≤ (Finset.image (fun p => Nat.factorization N p) ((Nat.primeFactors N).erase q)).card :=
  @OddPerfect.eleven_le_card_exponents_of_sigma_prime

theorem StatementGate.exists_prime_sigma_collision :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q →
        _root_.Nat.Prime (ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p))) →
      ∃ s p r : ℕ, s ∈ Nat.primeFactors N ∧ s ≠ q ∧
        ArithmeticFunction.sigma 1 (s ^ Nat.factorization N s) = q ∧
        ¬ s ∣ ArithmeticFunction.sigma 1 (q ^ Nat.factorization N q) ∧
        Even (Nat.factorization N s) ∧ 2 ≤ Nat.factorization N s ∧
        p ∈ Nat.primeFactors N ∧ p ≠ q ∧ r ∈ Nat.primeFactors N ∧ r ≠ q ∧ p ≠ r ∧
        ArithmeticFunction.sigma 1 (p ^ Nat.factorization N p) = s ∧
        ArithmeticFunction.sigma 1 (r ^ Nat.factorization N r) = s ∧
        Nat.factorization N p ≠ Nat.factorization N r :=
  @OddPerfect.exists_prime_sigma_collision

theorem StatementGate.restrained_not_dvd_of_lt :
    ∀ {N q r p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (Nat.factorization N q) →
      _root_.Nat.Prime r → r ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → Nat.factorization N p = 2) →
      _root_.Nat.Prime p → 5 ≤ p → p < 132257 → ¬ p ∣ N :=
  @OddPerfect.restrained_not_dvd_of_lt

/-! ## The certificate checker -/

theorem StatementGate.cert_check_sound :
    ∀ {s : List OddPerfect.Cert.Fact} {c : OddPerfect.Cert.Cert},
      OddPerfect.Cert.check s c = true →
      ∀ N : ℕ, _root_.OddPerfect N → OddPerfect.Cert.State.Holds s N → False :=
  @OddPerfect.Cert.check_sound

theorem StatementGate.famV_of_fam :
    ∀ {P : OddPerfect.TwoExcEngine.Params} {N q : ℕ}, P.V3 = 2 ∧ P.e4 = false →
      OddPerfect.TwoExcEngine.Fam P.E N q → OddPerfect.TwoExcEngine.FamV P N q :=
  @OddPerfect.TwoExcEngine.famV_of_fam

theorem StatementGate.holds_rootV :
    ∀ {P : OddPerfect.TwoExcEngine.Params} {N q : ℕ}, OddPerfect.TwoExcEngine.paramsOK P = true →
      OddPerfect.TwoExcEngine.FamV P N q →
        OddPerfect.TwoExcEngine.Holds P N q (OddPerfect.TwoExcEngine.rootKeysV P) 5 :=
  @OddPerfect.TwoExcEngine.holds_rootV

theorem StatementGate.checkV_sound :
    ∀ {P : OddPerfect.TwoExcEngine.Params} {pr : ℕ → Bool}
      {done : List OddPerfect.TwoExcEngine.Key → ℕ → Bool},
      OddPerfect.TwoExcEngine.DefSound P → (∀ n : ℕ, pr n = true → _root_.Nat.Prime n) →
      (∀ (ks : List OddPerfect.TwoExcEngine.Key) (x N q : ℕ), done ks x = true →
        OddPerfect.TwoExcEngine.Holds P N q ks x → False) →
      (P.landed = true → P.E ≤ 2) → ∀ {c : OddPerfect.TwoExcEngine.Cert},
      OddPerfect.TwoExcEngine.checkV P pr done c = true → ∀ {N q : ℕ},
      OddPerfect.TwoExcEngine.FamV P N q → False :=
  @OddPerfect.TwoExcEngine.checkV_sound

theorem StatementGate.famV_of_named :
    ∀ {P : OddPerfect.TwoExcEngine.Params} {N q : ℕ} (rs : List ℕ),
      rs.length + (if P.V3 = 2 then 0 else 1) ≤ P.E → P.V3 % 2 = 0 → _root_.OddPerfect N →
      _root_.Nat.Prime q → Odd (Nat.factorization N q) → Nat.factorization N 3 = P.V3 →
      (∀ r ∈ rs, r ∈ Nat.primeFactors N → Nat.factorization N r = 4) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ 3 → p ∉ rs → Nat.factorization N p = 2) →
        OddPerfect.TwoExcEngine.FamV P N q :=
  @OddPerfect.TwoExcEngine.famV_of_named

/-! ## Exceptional primes, capacities, the index and the restrained family: further results -/

theorem StatementGate.exceptRoots_three :
    ∀ {N : ℕ}, _root_.OddPerfect N → 3 ∣ N → ∃ p ∈ ({3, 7, 13, 19, 31, 61, 97, 127, 331} : Finset
    ℕ), p ∈ Nat.primeFactors N ∧ Even ((Nat.factorization N) p) ∧ 4 ≤ (Nat.factorization N) p :=
  @OddPerfect.exceptRoots_three

theorem StatementGate.not_three_dvd_of_exceptions_mod_three :
    ∀ {N : ℕ}, _root_.OddPerfect N → (∀ p ∈ Nat.primeFactors N, Even ((Nat.factorization N) p) → 4
    ≤ (Nat.factorization N) p → p % 3 = 2) → ¬3 ∣ N :=
  @OddPerfect.not_three_dvd_of_exceptions_mod_three

theorem StatementGate.thirtytwo_le_card_exceptions_of_mod_three :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, Even ((Nat.factorization N) p) → 4 ≤ (Nat.factorization N) p → p % 3 = 2)
    → 32 ≤ Finset.card ({p ∈ Finset.erase (Nat.primeFactors N) q | 4 ≤ (Nat.factorization N) p}) ∧
    33 ≤ ArithmeticFunction.cardDistinctFactors N ∧ 2 * ArithmeticFunction.cardDistinctFactors N +
    63 ≤ ArithmeticFunction.cardFactors N :=
  @OddPerfect.thirtytwo_le_card_exceptions_of_mod_three

theorem StatementGate.lt_pow_mul_sigma_sub_sharp :
    ∀ {q M a b : ℕ}, _root_.Nat.Prime q → q ≠ 2 → (ArithmeticFunction.sigma 1) M < 2 * M → b < a →
    q ^ (a - b) * M ∣ (ArithmeticFunction.sigma 1) (q ^ a) * (ArithmeticFunction.sigma 1) M → (q -
    2) * M < q ^ (b + 1) * ((ArithmeticFunction.sigma 1) M - M) :=
  @OddPerfect.lt_pow_mul_sigma_sub_sharp

theorem StatementGate.eulerIndex_ne_prime_pow_of_exponent_one :
    ∀ {N q m r b : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → 0 < b → (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1) ≠ r ^ b :=
  @OddPerfect.eulerIndex_ne_prime_pow_of_exponent_one

theorem StatementGate.two_mul_le_eulerIndex_of_exponent_one :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m → 2 * m ≤
    (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1) :=
  @OddPerfect.two_mul_le_eulerIndex_of_exponent_one

theorem StatementGate.not_squarefree_eulerIndex_of_exponent_one :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m → ¬Squarefree
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) :=
  @OddPerfect.not_squarefree_eulerIndex_of_exponent_one

theorem StatementGate.not_isSquare_half_cube_succ :
    ∀ {U : ℕ}, 1 < U → U % 4 = 1 → ¬IsSquare ((U ^ 3 + 1) / 2) :=
  @OddPerfect.not_isSquare_half_cube_succ

theorem StatementGate.not_isSquare_half_fifth_succ :
    ∀ {U : ℕ}, 1 < U → U % 4 = 1 → ¬IsSquare ((U ^ 5 + 1) / 2) :=
  @OddPerfect.not_isSquare_half_fifth_succ

theorem StatementGate.exists_two_odd_valuation_of_mod_eight_eq_five :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬q ∣ m → k ≠ 1
    → q % 8 = 5 → (∃ p₁ p₂, _root_.Nat.Prime p₁ ∧ _root_.Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₁) ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₂)) ∧ 2 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) :=
  @OddPerfect.exists_two_odd_valuation_of_mod_eight_eq_five

theorem StatementGate.exists_two_odd_valuation_of_exponent_mod_twelve :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬q ∣ m → k %
    12 = 5 → (∃ p₁ p₂, _root_.Nat.Prime p₁ ∧ _root_.Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₁) ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₂)) ∧ 2 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) :=
  @OddPerfect.exists_two_odd_valuation_of_exponent_mod_twelve

theorem StatementGate.exists_two_odd_valuation_of_exponent_mod_twenty :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬q ∣ m → k %
    20 = 9 → (∃ p₁ p₂, _root_.Nat.Prime p₁ ∧ _root_.Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₁) ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₂)) ∧ 2 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) :=
  @OddPerfect.exists_two_odd_valuation_of_exponent_mod_twenty

theorem StatementGate.two_le_card_primeFactors_eulerIndex_of_cases :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬q ∣ m → k = 1
    ∨ q % 8 = 5 ∨ k % 12 = 5 ∨ k % 20 = 9 → 2 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) :=
  @OddPerfect.two_le_card_primeFactors_eulerIndex_of_cases

theorem StatementGate.eulerIndex_pair_not_both_odd :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors ((ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ¬(Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) r) ∧ Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) s)) :=
  @OddPerfect.eulerIndex_pair_not_both_odd

theorem StatementGate.eulerIndex_pair_not_both_three_mod_four :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors ((ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ¬(r % 4 = 3 ∧ s % 4 = 3) :=
  @OddPerfect.eulerIndex_pair_not_both_three_mod_four

theorem StatementGate.restrained_two_mul_omega_le :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization N)
    p = 2) → 2 * ArithmeticFunction.cardDistinctFactors N ≤ 3 * (Nat.factorization N) 3 + 2 *
    (Nat.factorization N) q + 4 :=
  @OddPerfect.restrained_two_mul_omega_le

theorem StatementGate.restrained_eight_mul_omega_le :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization N)
    p = 2) → 8 * ArithmeticFunction.cardDistinctFactors N ≤ 3 * ArithmeticFunction.cardFactors N +
    15 :=
  @OddPerfect.restrained_eight_mul_omega_le

theorem StatementGate.restrained_omega_ge_wheel_res :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization N)
    p = 2) → 1338852 ≤ ArithmeticFunction.cardDistinctFactors N :=
  @OddPerfect.restrained_omega_ge_wheel_res

theorem StatementGate.restrained_three_ge_wheel_res :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization N)
    p = 2) → 669426 ≤ (Nat.factorization N) 3 :=
  @OddPerfect.restrained_three_ge_wheel_res

theorem StatementGate.restrained_bigOmega_ge_wheel_res :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization N)
    p = 2) → 3570267 ≤ ArithmeticFunction.cardFactors N :=
  @OddPerfect.restrained_bigOmega_ge_wheel_res

theorem StatementGate.restrained_three_ge_wheel_res_of_exponent_one :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization N)
    p = 2) → (Nat.factorization N) q = 1 → 892566 ≤ (Nat.factorization N) 3 :=
  @OddPerfect.restrained_three_ge_wheel_res_of_exponent_one

theorem StatementGate.factorization_largest_le_six_of_odd_part_five :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈ Nat.primeFactors
    N, r ≤ P) → P - 1 = 2 ^ a * 5 → (Nat.factorization N) P ≤ 6 :=
  @OddPerfect.factorization_largest_le_six_of_odd_part_five

theorem StatementGate.factorization_largest_le_eleven_of_odd_part_seven :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈ Nat.primeFactors
    N, r ≤ P) → P - 1 = 2 ^ a * 7 → (Nat.factorization N) P ≤ 11 :=
  @OddPerfect.factorization_largest_le_eleven_of_odd_part_seven

theorem StatementGate.factorization_largest_le_thirteen_of_odd_part_nine :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈ Nat.primeFactors
    N, r ≤ P) → P - 1 = 2 ^ a * 9 → (Nat.factorization N) P ≤ 13 :=
  @OddPerfect.factorization_largest_le_thirteen_of_odd_part_nine

theorem StatementGate.factorization_largest_le_nineteen_of_odd_part_eleven :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈ Nat.primeFactors
    N, r ≤ P) → P - 1 = 2 ^ a * 11 → (Nat.factorization N) P ≤ 19 :=
  @OddPerfect.factorization_largest_le_nineteen_of_odd_part_eleven

theorem StatementGate.sum_factorization_geom_sum_thirteen_le_of_primes :
    ∀ {P : ℕ}, _root_.Nat.Prime P → P ≠ 13 → ∀ (U : Finset ℕ), (∀ u ∈ U, _root_.Nat.Prime u ∧ u <
    P) → ∑ u ∈ U, (Nat.factorization (∑ i ∈ Finset.range 13, u ^ i)) P ≤ 25 :=
  @OddPerfect.sum_factorization_geom_sum_thirteen_le_of_primes

theorem StatementGate.sum_factorization_geom_sum_seventeen_le_of_primes :
    ∀ {P : ℕ}, _root_.Nat.Prime P → P ≠ 17 → ∀ (U : Finset ℕ), (∀ u ∈ U, _root_.Nat.Prime u ∧ u <
    P) → ∑ u ∈ U, (Nat.factorization (∑ i ∈ Finset.range 17, u ^ i)) P ≤ 33 :=
  @OddPerfect.sum_factorization_geom_sum_seventeen_le_of_primes

theorem StatementGate.sum_factorization_geom_sum_nineteen_le_of_primes :
    ∀ {P : ℕ}, _root_.Nat.Prime P → P ≠ 19 → ∀ (U : Finset ℕ), (∀ u ∈ U, _root_.Nat.Prime u ∧ u <
    P) → ∑ u ∈ U, (Nat.factorization (∑ i ∈ Finset.range 19, u ^ i)) P ≤ 38 :=
  @OddPerfect.sum_factorization_geom_sum_nineteen_le_of_primes

theorem StatementGate.sum_factorization_geom_sum_twentythree_le_of_primes :
    ∀ {P : ℕ}, _root_.Nat.Prime P → P ≠ 23 → ∀ (U : Finset ℕ), (∀ u ∈ U, _root_.Nat.Prime u ∧ u <
    P) → ∑ u ∈ U, (Nat.factorization (∑ i ∈ Finset.range 23, u ^ i)) P ≤ 47 :=
  @OddPerfect.sum_factorization_geom_sum_twentythree_le_of_primes

theorem StatementGate.padicValNat_geom_sum_eq_ite_gcd :
    ∀ {P u d : ℕ}, _root_.Nat.Prime P → P ≠ 2 → 1 < u → u < P → 1 ≤ d → padicValNat P (∑ i ∈
    Finset.range d, u ^ i) = if P ∣ ∑ i ∈ Finset.range (Nat.gcd d (P - 1)), u ^ i then padicValNat
    P (∑ i ∈ Finset.range (Nat.gcd d (P - 1)), u ^ i) + padicValNat P d else 0 :=
  @OddPerfect.padicValNat_geom_sum_eq_ite_gcd

theorem StatementGate.factorization_largest_le_seventyeight :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → (Nat.factorization N) q = 1 → P ∈
    Nat.primeFactors N → P ≠ q → (∀ p ∈ Nat.primeFactors N, p ≤ P) → (∀ p ∈ Nat.primeFactors N, p
    ≠ q → p ≠ P → (Nat.factorization N) p ∈ ({2, 4, 6, 8, 10, 12} : Finset ℕ)) →
    (Nat.factorization N) P ≤ 78 :=
  @OddPerfect.factorization_largest_le_seventyeight

theorem StatementGate.largest_not_dvd_succ_factorization :
    ∀ {N P u : ℕ}, _root_.OddPerfect N → P ∈ Nat.primeFactors N → (∀ p ∈ Nat.primeFactors N, p ≤
    P) → u ∈ Nat.primeFactors N → ¬P ∣ (Nat.factorization N) u + 1 :=
  @OddPerfect.largest_not_dvd_succ_factorization

theorem StatementGate.factorization_largest_le_eighteen_of_gcd :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    Nat.gcd ((Nat.factorization N) q + 1) (P - 1) ≤ 2 → P ∈ Nat.primeFactors N → P ≠ q → (∀ p ∈
    Nat.primeFactors N, p ≤ P) → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ P → (Nat.factorization N)
    p = 2 ∨ (Nat.factorization N) p = 4 ∨ (Nat.factorization N) p = 6) → (Nat.factorization N) P ≤
    18 :=
  @OddPerfect.factorization_largest_le_eighteen_of_gcd

theorem StatementGate.factorization_largest_le_twelve_of_gcd :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    Nat.gcd ((Nat.factorization N) q + 1) (P - 1) ≤ 2 → P ∈ Nat.primeFactors N → P ≠ q → (∀ p ∈
    Nat.primeFactors N, p ≤ P) → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ P → (Nat.factorization N)
    p = 2 ∨ (Nat.factorization N) p = 6) → (Nat.factorization N) P ≤ 12 :=
  @OddPerfect.factorization_largest_le_twelve_of_gcd

theorem StatementGate.factorization_largest_le_eight_of_primeSenderCap_of_gcd :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Nat.gcd ((Nat.factorization N) q +
    1) (P - 1) ≤ 2 → P ∈ Nat.primeFactors N → P ≠ q → (∀ p ∈ Nat.primeFactors N, p ≤ P) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → p ≠ P → (Nat.factorization N) p = 2 ∨ (Nat.factorization N) p = 4)
    → (Nat.factorization N) P ≤ 8 :=
  @OddPerfect.factorization_largest_le_eight_of_primeSenderCap_of_gcd

theorem StatementGate.exceptSmallTwo_bound :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∃ p ∈ Nat.primeFactors N, Even ((Nat.factorization N) p) ∧ 4
    ≤ (Nat.factorization N) p ∧ p ≤ Max.max 331 (2 * Finset.card ({p ∈ Nat.primeFactors N | Even
    ((Nat.factorization N) p) ∧ 4 ≤ (Nat.factorization N) p}) ^ 2) :=
  @OddPerfect.exceptSmallTwo_bound

theorem StatementGate.exceptSmallTwo_bound_of_card_le_twelve :
    ∀ {N : ℕ}, _root_.OddPerfect N → Finset.card ({p ∈ Nat.primeFactors N | Even
    ((Nat.factorization N) p) ∧ 4 ≤ (Nat.factorization N) p}) ≤ 12 → ∃ p ∈ Nat.primeFactors N,
    Even ((Nat.factorization N) p) ∧ 4 ≤ (Nat.factorization N) p ∧ p ≤ 331 :=
  @OddPerfect.exceptSmallTwo_bound_of_card_le_twelve

theorem StatementGate.special_exponent_eq_one_five_nine_or_thirteen :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → P ∈
    Nat.primeFactors N → q < P → (∀ p ∈ Nat.primeFactors N, p ≠ P → p ≤ q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨ (Nat.factorization N) p = 4) →
    (Nat.factorization N) q = 1 ∨ (Nat.factorization N) q = 5 ∨ (Nat.factorization N) q = 9 ∨
    (Nat.factorization N) q = 13 :=
  @OddPerfect.special_exponent_eq_one_five_nine_or_thirteen

theorem StatementGate.special_exponent_eq_one_nine_or_thirteen_of_not_three_dvd :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → P ∈
    Nat.primeFactors N → q < P → (∀ p ∈ Nat.primeFactors N, p ≠ P → p ≤ q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨ (Nat.factorization N) p = 4) → ¬3 ∣
    N → (Nat.factorization N) q = 1 ∨ (Nat.factorization N) q = 9 ∨ (Nat.factorization N) q = 13 :=
  @OddPerfect.special_exponent_eq_one_nine_or_thirteen_of_not_three_dvd

/-! ## Signed capacity for more odd parts, the rows of a two prime index, two primes above
the special prime -/

theorem StatementGate.card_le_of_two_signed_primes :
    ∀ {P m j u v : ℕ}, _root_.Nat.Prime P → ¬P ∣ 2 * m → 1 ≤ j → _root_.Nat.Prime u ∧ u % 2 = 1 ∧
    u < P ∧ u ^ (2 * m) ≡ 1 [MOD P ^ j] → _root_.Nat.Prime v ∧ v % 2 = 1 ∧ v < P ∧ v ^ (2 * m) ≡ 1
    [MOD P ^ j] → u ≠ v → ∀ (V : Finset (ℕ × ℕ × ℕ × ℕ)), (∀ x ∈ V, Prod.fst x + Prod.fst
    (Prod.snd x) ≤ j / 2 ∧ Prod.fst (Prod.snd (Prod.snd x)) + Prod.snd (Prod.snd (Prod.snd x)) ≤
    (j + 1) / 2 ∧ Prod.fst x * Prod.fst (Prod.snd (Prod.snd x)) = 0 ∧ Prod.fst (Prod.snd x) *
    Prod.snd (Prod.snd (Prod.snd x)) = 0) → Finset.card V ≤ m :=
  @OddPerfect.card_le_of_two_signed_primes

theorem StatementGate.card_le_one_of_signed_primes_four :
    ∀ {P m : ℕ}, _root_.Nat.Prime P → ¬P ∣ 2 * m → m ≤ 18 → ∀ (s : Finset ℕ), (∀ u ∈ s,
    _root_.Nat.Prime u ∧ u % 2 = 1 ∧ u < P ∧ u ^ (2 * m) ≡ 1 [MOD P ^ 4]) → Finset.card s ≤ 1 :=
  @OddPerfect.card_le_one_of_signed_primes_four

theorem StatementGate.card_le_one_of_signed_primes_five :
    ∀ {P m : ℕ}, _root_.Nat.Prime P → ¬P ∣ 2 * m → m ≤ 26 → ∀ (s : Finset ℕ), (∀ u ∈ s,
    _root_.Nat.Prime u ∧ u % 2 = 1 ∧ u < P ∧ u ^ (2 * m) ≡ 1 [MOD P ^ 5]) → Finset.card s ≤ 1 :=
  @OddPerfect.card_le_one_of_signed_primes_five

theorem StatementGate.card_le_two_of_signed_primes_cube :
    ∀ {P m : ℕ}, _root_.Nat.Prime P → ¬P ∣ 2 * m → m ≤ 27 → ∀ (s : Finset ℕ), (∀ u ∈ s,
    _root_.Nat.Prime u ∧ u % 2 = 1 ∧ u < P ∧ u ^ (2 * m) ≡ 1 [MOD P ^ 3]) → Finset.card s ≤ 2 :=
  @OddPerfect.card_le_two_of_signed_primes_cube

theorem StatementGate.factorization_largest_le_twentyfive_of_odd_part_thirteen :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈ Nat.primeFactors
    N, r ≤ P) → P - 1 = 2 ^ a * 13 → (Nat.factorization N) P ≤ 25 :=
  @OddPerfect.factorization_largest_le_twentyfive_of_odd_part_thirteen

theorem StatementGate.factorization_largest_le_twentythree_of_odd_part_fifteen :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈ Nat.primeFactors
    N, r ≤ P) → P - 1 = 2 ^ a * 15 → (Nat.factorization N) P ≤ 23 :=
  @OddPerfect.factorization_largest_le_twentythree_of_odd_part_fifteen

theorem StatementGate.factorization_largest_le_thirtyfive_of_odd_part_twentyone :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈ Nat.primeFactors
    N, r ≤ P) → P - 1 = 2 ^ a * 21 → (Nat.factorization N) P ≤ 35 :=
  @OddPerfect.factorization_largest_le_thirtyfive_of_odd_part_twentyone

theorem StatementGate.factorization_largest_le_fortyseven_of_odd_part_twentyfive :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈ Nat.primeFactors
    N, r ≤ P) → P - 1 = 2 ^ a * 25 → (Nat.factorization N) P ≤ 47 :=
  @OddPerfect.factorization_largest_le_fortyseven_of_odd_part_twentyfive

theorem StatementGate.sigma_prime_pow_eq_prime_pow_row :
    ∀ {u f t j : ℕ}, _root_.Nat.Prime u → u ≠ 2 → _root_.Nat.Prime t → t ≠ 2 → f ≠ 0 →
    (ArithmeticFunction.sigma 1) (u ^ f) = t ^ j → Even f ∧ _root_.Nat.Prime (f + 1) ∧ orderOf (u
    : ZMod t) = f + 1 ∧ t % (2 * (f + 1)) = 1 :=
  @OddPerfect.sigma_prime_pow_eq_prime_pow_row

theorem StatementGate.succ_prime_or_prime_sq_of_sigma_eq_mul_prime_pow :
    ∀ {t e q u v : ℕ}, _root_.Nat.Prime t → 3 ≤ t → Even e → 2 ≤ e → _root_.Nat.Prime q →
    _root_.Nat.Prime u → (ArithmeticFunction.sigma 1) (t ^ e) = q * u ^ v → (_root_.Nat.Prime (e +
    1) ∨ ∃ p, _root_.Nat.Prime p ∧ e + 1 = p ^ 2) ∧ (v = 0 → _root_.Nat.Prime (e + 1)) :=
  @OddPerfect.succ_prime_or_prime_sq_of_sigma_eq_mul_prime_pow

theorem StatementGate.eulerIndex_pair_rows :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors ((ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} : Finset ℕ) = ({r, s} : Finset ℕ) ∧
    t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u ^ v) ∧ (∃ j,
    0 < j ∧ (ArithmeticFunction.sigma 1) (u ^ (Nat.factorization N) u) = t ^ j) ∧ ¬t ∣ q + 1 ∧
    (Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) t = (Nat.factorization N) t
    ∧ _root_.Nat.Prime ((Nat.factorization N) u + 1) ∧ orderOf (u : ZMod t) = (Nat.factorization
    N) u + 1 ∧ t % (2 * ((Nat.factorization N) u + 1)) = 1 ∧ (_root_.Nat.Prime ((Nat.factorization
    N) t + 1) ∨ ∃ p, _root_.Nat.Prime p ∧ (Nat.factorization N) t + 1 = p ^ 2) :=
  @OddPerfect.eulerIndex_pair_rows

theorem StatementGate.sub_two_mul_cyclotomic_eval_le :
    ∀ {n : ℕ} {x : ℝ}, 0 < n → 2 < x → (x - 2) * Polynomial.eval x (Polynomial.cyclotomic n ℝ) ≤
    (x - 1) * x ^ Nat.totient n :=
  @OddPerfect.sub_two_mul_cyclotomic_eval_le

theorem StatementGate.special_exponent_le_eight_or_succ_le_pow_nine :
    ∀ {N q L R : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → L
    ∈ Nat.primeFactors N → R ∈ Nat.primeFactors N → q < L → L < R → (∀ p ∈ Nat.primeFactors N, p ≠
    L → p ≠ R → p ≤ q) → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨
    (Nat.factorization N) p = 4) → (Nat.factorization N) q ≤ 8 ∨ L + 1 ≤ q ^ 9 :=
  @OddPerfect.special_exponent_le_eight_or_succ_le_pow_nine

theorem StatementGate.special_exponent_le_113_or_eq_of_two_above :
    ∀ {N q L R : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → L
    ∈ Nat.primeFactors N → R ∈ Nat.primeFactors N → q < L → L < R → (∀ p ∈ Nat.primeFactors N, p ≠
    L → p ≠ R → p ≤ q) → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨
    (Nat.factorization N) p = 4) → (Nat.factorization N) q ≤ 113 ∨ (Nat.factorization N) q = 117 ∨
    (Nat.factorization N) q = 121 :=
  @OddPerfect.special_exponent_le_113_or_eq_of_two_above

theorem StatementGate.special_exponent_le_121_of_two_above :
    ∀ {N q L R : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → L
    ∈ Nat.primeFactors N → R ∈ Nat.primeFactors N → q < L → L < R → (∀ p ∈ Nat.primeFactors N, p ≠
    L → p ≠ R → p ≤ q) → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨
    (Nat.factorization N) p = 4) → (Nat.factorization N) q ≤ 121 :=
  @OddPerfect.special_exponent_le_121_of_two_above

/-! ## More half sums and all rows of a two prime index -/

theorem StatementGate.not_isSquare_half_seventh_succ :
    ∀ {U : ℕ}, 1 < U → U % 4 = 1 → ¬IsSquare ((U ^ 7 + 1) / 2) :=
  @OddPerfect.not_isSquare_half_seventh_succ

theorem StatementGate.not_isSquare_half_eleventh_succ :
    ∀ {U : ℕ}, 1 < U → U % 4 = 1 → ¬IsSquare ((U ^ 11 + 1) / 2) :=
  @OddPerfect.not_isSquare_half_eleventh_succ

theorem StatementGate.not_isSquare_half_thirteenth_succ :
    ∀ {U : ℕ}, 1 < U → U % 4 = 1 → ¬IsSquare ((U ^ 13 + 1) / 2) :=
  @OddPerfect.not_isSquare_half_thirteenth_succ

theorem StatementGate.exists_two_odd_valuation_of_exponent_mod_twentyeight :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬q ∣ m → k %
    28 = 13 → (∃ p₁ p₂, _root_.Nat.Prime p₁ ∧ _root_.Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₁) ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₂)) ∧ 2 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) :=
  @OddPerfect.exists_two_odd_valuation_of_exponent_mod_twentyeight

theorem StatementGate.exists_two_odd_valuation_of_exponent_mod_fortyfour :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬q ∣ m → k %
    44 = 21 → (∃ p₁ p₂, _root_.Nat.Prime p₁ ∧ _root_.Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₁) ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₂)) ∧ 2 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) :=
  @OddPerfect.exists_two_odd_valuation_of_exponent_mod_fortyfour

theorem StatementGate.exists_two_odd_valuation_of_exponent_mod_fiftytwo :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬q ∣ m → k %
    52 = 25 → (∃ p₁ p₂, _root_.Nat.Prime p₁ ∧ _root_.Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₁) ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₂)) ∧ 2 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) :=
  @OddPerfect.exists_two_odd_valuation_of_exponent_mod_fiftytwo

theorem StatementGate.two_le_card_primeFactors_eulerIndex_of_cases_more :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬q ∣ m → k = 1
    ∨ q % 8 = 5 ∨ k % 12 = 5 ∨ k % 20 = 9 ∨ k % 28 = 13 ∨ k % 44 = 21 ∨ k % 52 = 25 → 2 ≤
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) :=
  @OddPerfect.two_le_card_primeFactors_eulerIndex_of_cases_more

theorem StatementGate.succ_prime_or_prime_sq_of_sigma_eq_prime_pow_mul_prime_pow :
    ∀ {p g t u x y : ℕ}, _root_.Nat.Prime p → 3 ≤ p → Even g → 2 ≤ g → _root_.Nat.Prime t →
    _root_.Nat.Prime u → (ArithmeticFunction.sigma 1) (p ^ g) = t ^ x * u ^ y → _root_.Nat.Prime
    (g + 1) ∨ ∃ P, _root_.Nat.Prime P ∧ g + 1 = P ^ 2 :=
  @OddPerfect.succ_prime_or_prime_sq_of_sigma_eq_prime_pow_mul_prime_pow

theorem StatementGate.eulerIndex_pair_rows_all :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors ((ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} : Finset ℕ) = ({r, s} : Finset ℕ) ∧
    t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u ^ v) ∧ (∃ j,
    0 < j ∧ (ArithmeticFunction.sigma 1) (u ^ (Nat.factorization N) u) = t ^ j) ∧ ¬t ∣ q + 1 ∧
    (Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) t = (Nat.factorization N) t
    ∧ _root_.Nat.Prime ((Nat.factorization N) u + 1) ∧ orderOf (u : ZMod t) = (Nat.factorization
    N) u + 1 ∧ t % (2 * ((Nat.factorization N) u + 1)) = 1 ∧ (_root_.Nat.Prime ((Nat.factorization
    N) t + 1) ∨ ∃ p, _root_.Nat.Prime p ∧ (Nat.factorization N) t + 1 = p ^ 2) ∧ (orderOf (q :
    ZMod t) = 1 ∨ orderOf (q : ZMod t) = (Nat.factorization N) u + 1) ∧ ∀ p ∈ Nat.primeFactors N,
    p ≠ q → p ≠ t → p ≠ u → (∃ x y, (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = t
    ^ x * u ^ y) ∧ p ^ (Nat.factorization N) p ∣ q + 1 ∧ (_root_.Nat.Prime ((Nat.factorization N)
    p + 1) ∨ ∃ P, _root_.Nat.Prime P ∧ (Nat.factorization N) p + 1 = P ^ 2) :=
  @OddPerfect.eulerIndex_pair_rows_all

theorem StatementGate.geom_sum_prime_pow_ne_sq :
    ∀ {q h n y : ℕ}, _root_.Nat.Prime q → 5 ≤ q → Odd h → Odd n → 3 ≤ n → ∑ i ∈ Finset.range n,
    (q ^ h) ^ i ≠ y ^ 2 :=
  @OddPerfect.geom_sum_prime_pow_ne_sq

theorem StatementGate.alternating_sum_prime_pow_ne_sq :
    ∀ {q h n y : ℕ}, _root_.Nat.Prime q → 5 ≤ q → h ≠ 0 → q ^ h % 4 = 1 → Odd n → 3 ≤ n → (q ^
    h) ^ n + 1 ≠ (q ^ h + 1) * y ^ 2 :=
  @OddPerfect.alternating_sum_prime_pow_ne_sq

theorem StatementGate.half_pow_succ_sq_necessary :
    ∀ {q L y : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → Odd L → 3 ≤ L → q ^ L + 1 = 2 * y ^ 2 → q %
    16 = 1 ∧ (∀ (p : ℕ), _root_.Nat.Prime p → p ∣ L → p % 8 = 1) ∧ Nat.minFac L ∣ q + 1 :=
  @OddPerfect.half_pow_succ_sq_necessary

theorem StatementGate.exists_two_odd_valuation_of_half_residue :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬q ∣ m → k ≠
    1 → q % 16 ≠ 1 ∨ (∃ p, _root_.Nat.Prime p ∧ p ∣ (k + 1) / 2 ∧ p % 8 ≠ 1) ∨ ¬Nat.minFac ((k +
    1) / 2) ∣ q + 1 → (∃ p₁ p₂, _root_.Nat.Prime p₁ ∧ _root_.Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₁) ∧ Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) p₂)) ∧ 2 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) :=
  @OddPerfect.exists_two_odd_valuation_of_half_residue

theorem StatementGate.cardFactors_half_succ_le_card_odd_valuation_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    ArithmeticFunction.cardFactors ((a + 1) / 2) ≤ Finset.card ({t ∈ Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) | Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) t)}) :=
  @OddPerfect.cardFactors_half_succ_le_card_odd_valuation_eulerIndex

theorem StatementGate.cardFactors_half_succ_le_card_primeFactors_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    ArithmeticFunction.cardFactors ((a + 1) / 2) ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.cardFactors_half_succ_le_card_primeFactors_eulerIndex

theorem StatementGate.cardFactors_half_succ_le_two_of_eulerIndex_pair :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) = 2 →
    ArithmeticFunction.cardFactors ((a + 1) / 2) ≤ 2 :=
  @OddPerfect.cardFactors_half_succ_le_two_of_eulerIndex_pair

theorem StatementGate.special_exponent_le_85_of_two_above :
    ∀ {N q L R : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    L ∈ Nat.primeFactors N → R ∈ Nat.primeFactors N → q < L → L < R → (∀ p ∈ Nat.primeFactors N,
    p ≠ L → p ≠ R → p ≤ q) → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨
    (Nat.factorization N) p = 4) → (Nat.factorization N) q ≤ 85 :=
  @OddPerfect.special_exponent_le_85_of_two_above

theorem StatementGate.sigma_prime_fourth_succ_ne_two_mul_sq :
    ∀ {p z : ℕ}, _root_.Nat.Prime p → p ≠ 2 → (ArithmeticFunction.sigma 1) (p ^ 4) + 1 ≠ 2 * z ^
    2 :=
  @OddPerfect.sigma_prime_fourth_succ_ne_two_mul_sq

theorem StatementGate.eq_five_of_sigma_prime_sq_succ_eq_two_mul_sq :
    ∀ {p z : ℕ}, _root_.Nat.Prime p → p ≠ 2 → (ArithmeticFunction.sigma 1) (p ^ 2) + 1 = 2 * z ^
    2 → p = 5 :=
  @OddPerfect.eq_five_of_sigma_prime_sq_succ_eq_two_mul_sq

theorem StatementGate.eulerIndex_pair_pure_exponent_odd :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^
    (Nat.factorization N) t) = q * u ^ v) ∧ (∃ j, 0 < j ∧ Odd j ∧ (ArithmeticFunction.sigma 1)
    (u ^ (Nat.factorization N) u) = t ^ j) ∧ ¬t ∣ q + 1 ∧ (Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) t = (Nat.factorization N) t ∧
    _root_.Nat.Prime ((Nat.factorization N) u + 1) ∧ orderOf (u : ZMod t) = (Nat.factorization
    N) u + 1 ∧ t % (2 * ((Nat.factorization N) u + 1)) = 1 ∧ (_root_.Nat.Prime
    ((Nat.factorization N) t + 1) ∨ ∃ p, _root_.Nat.Prime p ∧ (Nat.factorization N) t + 1 = p ^
    2) ∧ (orderOf (q : ZMod t) = 1 ∨ orderOf (q : ZMod t) = (Nat.factorization N) u + 1) ∧ ∀ p ∈
    Nat.primeFactors N, p ≠ q → p ≠ t → p ≠ u → (∃ x y, (ArithmeticFunction.sigma 1) (p ^
    (Nat.factorization N) p) = t ^ x * u ^ y) ∧ p ^ (Nat.factorization N) p ∣ q + 1 ∧
    (_root_.Nat.Prime ((Nat.factorization N) p + 1) ∨ ∃ P, _root_.Nat.Prime P ∧
    (Nat.factorization N) p + 1 = P ^ 2) :=
  @OddPerfect.eulerIndex_pair_pure_exponent_odd

theorem StatementGate.eulerIndex_pair_palette :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → (∀ p ∈ ({r, s} :
    Finset ℕ), (Nat.factorization N) p = 2 ∨ (Nat.factorization N) p = 4) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^
    (Nat.factorization N) t) = q * u ^ v) ∧ ¬t ∣ q + 1 ∧ (Nat.factorization N) u = 4 ∧ ∃ j, 3 ≤
    j ∧ Odd j ∧ (ArithmeticFunction.sigma 1) (u ^ 4) = t ^ j :=
  @OddPerfect.eulerIndex_pair_palette

theorem StatementGate.eulerIndex_pair_outside_prod_dvd :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → 2 * ∏ p ∈
    Nat.primeFactors N \ ({q, r, s} : Finset ℕ), p ^ (Nat.factorization N) p ∣ q + 1 :=
  @OddPerfect.eulerIndex_pair_outside_prod_dvd

theorem StatementGate.eulerIndex_pair_special_ge :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → 2668049 ≤ q :=
  @OddPerfect.eulerIndex_pair_special_ge

theorem StatementGate.restrained_two_mul_omega_add_le :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization
    N) p = 2) → 2 * ArithmeticFunction.cardDistinctFactors N + 3 * padicValNat 3
    ((Nat.factorization N) q + 1) ≤ 3 * (Nat.factorization N) 3 + 2 * (Nat.factorization N) q +
    4 :=
  @OddPerfect.restrained_two_mul_omega_add_le

theorem StatementGate.restrained_eight_mul_omega_add_le :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization
    N) p = 2) → 8 * ArithmeticFunction.cardDistinctFactors N + (Nat.factorization N) q + 3 *
    padicValNat 3 ((Nat.factorization N) q + 1) ≤ 3 * ArithmeticFunction.cardFactors N + 16 :=
  @OddPerfect.restrained_eight_mul_omega_add_le

theorem StatementGate.restrained_three_mul_bigOmega_ge :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization
    N) p = 2) → 10710800 + (Nat.factorization N) q + 3 * padicValNat 3 ((Nat.factorization N) q
    + 1) ≤ 3 * ArithmeticFunction.cardFactors N :=
  @OddPerfect.restrained_three_mul_bigOmega_ge

theorem StatementGate.restrained_three_mul_three_ge :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization
    N) p = 2) → 2677700 + 3 * padicValNat 3 ((Nat.factorization N) q + 1) ≤ 3 *
    (Nat.factorization N) 3 + 2 * (Nat.factorization N) q :=
  @OddPerfect.restrained_three_mul_three_ge

theorem StatementGate.exceptRoots_three_cases :
    ∀ {N q : ℕ}, _root_.OddPerfect N → 3 ∣ N → _root_.Nat.Prime q → Odd ((Nat.factorization N)
    q) → ∃ p ∈ if q = 13 then ({3, 7, 19, 127} : Finset ℕ) else if q = 61 then ({3, 13, 31, 331}
    : Finset ℕ) else if q = 97 then ({3, 7, 13, 61} : Finset ℕ) else ({3, 13, 61, 97} : Finset
    ℕ), p ∈ Nat.primeFactors N ∧ Even ((Nat.factorization N) p) ∧ 4 ≤ (Nat.factorization N) p :=
  @OddPerfect.exceptRoots_three_cases

theorem StatementGate.exceptRoots_le_97_of_special_ne :
    ∀ {N q : ℕ}, _root_.OddPerfect N → 3 ∣ N → _root_.Nat.Prime q → Odd ((Nat.factorization N)
    q) → q ≠ 13 → q ≠ 61 → ∃ p ∈ Nat.primeFactors N, Even ((Nat.factorization N) p) ∧ 4 ≤
    (Nat.factorization N) p ∧ p ≤ 97 :=
  @OddPerfect.exceptRoots_le_97_of_special_ne

theorem StatementGate.exceptRoots_le_127_of_special_ne :
    ∀ {N q : ℕ}, _root_.OddPerfect N → 3 ∣ N → _root_.Nat.Prime q → Odd ((Nat.factorization N)
    q) → q ≠ 61 → ∃ p ∈ Nat.primeFactors N, Even ((Nat.factorization N) p) ∧ 4 ≤
    (Nat.factorization N) p ∧ p ≤ 127 :=
  @OddPerfect.exceptRoots_le_127_of_special_ne

theorem StatementGate.factorization_mod_four_ne_three :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ (p : ℕ), (Nat.factorization N) p % 4 ≠ 3 :=
  @OddPerfect.factorization_mod_four_ne_three

theorem StatementGate.eulerIndex_pair_outside_succ_sq_le :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∀ p ∈
    Nat.primeFactors N \ ({q, r, s} : Finset ℕ), 2 * p ^ (Nat.factorization N) p ≤ q + 1 ∧ (p +
    1) ^ 2 ≤ q :=
  @OddPerfect.eulerIndex_pair_outside_succ_sq_le

theorem StatementGate.factorization_largest_le_fortyeight_of_odd_part_twentyseven :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈
    Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * 27 → (Nat.factorization N) P ≤ 48 :=
  @OddPerfect.factorization_largest_le_fortyeight_of_odd_part_twentyseven

theorem StatementGate.factorization_largest_le_sixtyone_of_odd_part_twentynine :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈
    Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * 29 → (Nat.factorization N) P ≤ 61 :=
  @OddPerfect.factorization_largest_le_sixtyone_of_odd_part_twentynine

theorem StatementGate.factorization_largest_le_sixtysix_of_odd_part_thirtyone :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈
    Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * 31 → (Nat.factorization N) P ≤ 66 :=
  @OddPerfect.factorization_largest_le_sixtysix_of_odd_part_thirtyone

theorem StatementGate.factorization_largest_le_fiftyeight_of_odd_part_thirtythree :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈
    Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * 33 → (Nat.factorization N) P ≤ 58 :=
  @OddPerfect.factorization_largest_le_fiftyeight_of_odd_part_thirtythree

theorem StatementGate.factorization_largest_le_sixtyfour_of_odd_part_thirtyfive :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈
    Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * 35 → (Nat.factorization N) P ≤ 64 :=
  @OddPerfect.factorization_largest_le_sixtyfour_of_odd_part_thirtyfive

theorem StatementGate.factorization_largest_le_seventyeight_of_odd_part_thirtyseven :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈
    Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * 37 → (Nat.factorization N) P ≤ 78 :=
  @OddPerfect.factorization_largest_le_seventyeight_of_odd_part_thirtyseven

theorem StatementGate.factorization_largest_le_sixtynine_of_odd_part_thirtynine :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈
    Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * 39 → (Nat.factorization N) P ≤ 69 :=
  @OddPerfect.factorization_largest_le_sixtynine_of_odd_part_thirtynine

theorem StatementGate.factorization_largest_le_eightysix_of_odd_part_fortyone :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈
    Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * 41 → (Nat.factorization N) P ≤ 86 :=
  @OddPerfect.factorization_largest_le_eightysix_of_odd_part_fortyone

theorem StatementGate.factorization_largest_le_seventysix_of_odd_part_fortyfive :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈
    Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * 45 → (Nat.factorization N) P ≤ 76 :=
  @OddPerfect.factorization_largest_le_seventysix_of_odd_part_fortyfive

theorem StatementGate.factorization_largest_le_onehundredten_of_odd_part_sixtythree :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈
    Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * 63 → (Nat.factorization N) P ≤ 110 :=
  @OddPerfect.factorization_largest_le_onehundredten_of_odd_part_sixtythree

theorem StatementGate.factorization_largest_le_twohundredeighteen_of_odd_part_onehundredone :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {P a : ℕ}, P ∈ Nat.primeFactors N → (∀ r ∈
    Nat.primeFactors N, r ≤ P) → P - 1 = 2 ^ a * 101 → (Nat.factorization N) P ≤ 218 :=
  @OddPerfect.factorization_largest_le_twohundredeighteen_of_odd_part_onehundredone

theorem StatementGate.mixed_square_prime_mod_three :
    ∀ {N p : ℕ}, _root_.OddPerfect N → p ∈ Nat.primeFactors N → (Nat.factorization N) p = 2 → ¬3
    ∣ N → p % 3 = 2 :=
  @OddPerfect.mixed_square_prime_mod_three

theorem StatementGate.mixed_quartic_prime_mod_five :
    ∀ {N p : ℕ}, _root_.OddPerfect N → p ∈ Nat.primeFactors N → (Nat.factorization N) p = 4 → ¬5
    ∣ N → p % 5 ≠ 1 :=
  @OddPerfect.mixed_quartic_prime_mod_five

theorem StatementGate.mixed_square_row_target_exponent_four :
    ∀ {N q p r : ℕ}, _root_.OddPerfect N → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization
    N) p = 2 ∨ (Nat.factorization N) p = 4) → ¬3 ∣ N → p ∈ Nat.primeFactors N →
    (Nat.factorization N) p = 2 → _root_.Nat.Prime r → r ∣ (ArithmeticFunction.sigma 1) (p ^ 2)
    → r ≠ q → (Nat.factorization N) r = 4 :=
  @OddPerfect.mixed_square_row_target_exponent_four

theorem StatementGate.mixed_quartic_row_target_exponent_two :
    ∀ {N q p r : ℕ}, _root_.OddPerfect N → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization
    N) p = 2 ∨ (Nat.factorization N) p = 4) → ¬5 ∣ N → p ∈ Nat.primeFactors N →
    (Nat.factorization N) p = 4 → _root_.Nat.Prime r → r ∣ (ArithmeticFunction.sigma 1) (p ^ 4)
    → r ≠ q → (Nat.factorization N) r = 2 :=
  @OddPerfect.mixed_quartic_row_target_exponent_two

theorem StatementGate.restrained_five_mod_twelve_sq_dvd :
    ∀ {N q r p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization
    N) p = 2) → p ∈ Nat.primeFactors N → p % 12 = 5 → p ^ 2 ∣ (ArithmeticFunction.sigma 1) (q ^
    (Nat.factorization N) q) / 2 :=
  @OddPerfect.restrained_five_mod_twelve_sq_dvd

theorem StatementGate.restrained_five_mod_twelve_prod_sq_dvd :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization
    N) p = 2) → ∏ p ∈ Nat.primeFactors N with p ≠ 3 ∧ p ≠ q ∧ p % 12 = 5, p ^ 2 ∣
    (ArithmeticFunction.sigma 1) (q ^ (Nat.factorization N) q) / 2 :=
  @OddPerfect.restrained_five_mod_twelve_prod_sq_dvd

theorem StatementGate.restrained_five_mod_twelve_prod_sq_dvd_succ :
    ∀ {N q r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization
    N) p = 2) → (Nat.factorization N) q = 1 → 2 * ∏ p ∈ Nat.primeFactors N with p ≠ 3 ∧ p ≠ q ∧
    p % 12 = 5, p ^ 2 ∣ q + 1 :=
  @OddPerfect.restrained_five_mod_twelve_prod_sq_dvd_succ

theorem StatementGate.eulerIndex_pair_cofactor :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^
    (Nat.factorization N) t) = q * u ^ v) ∧ (∃ j, 0 < j ∧ Odd j ∧ (ArithmeticFunction.sigma 1)
    (u ^ (Nat.factorization N) u) = t ^ j) ∧ ¬t ∣ q + 1 ∧ (Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) t = (Nat.factorization N) t ∧
    _root_.Nat.Prime ((Nat.factorization N) u + 1) ∧ orderOf (u : ZMod t) = (Nat.factorization
    N) u + 1 ∧ t % (2 * ((Nat.factorization N) u + 1)) = 1 ∧ (_root_.Nat.Prime
    ((Nat.factorization N) t + 1) ∨ ∃ p, _root_.Nat.Prime p ∧ (Nat.factorization N) t + 1 = p ^
    2) ∧ (orderOf (q : ZMod t) = 1 ∨ orderOf (q : ZMod t) = (Nat.factorization N) u + 1) ∧ (∀ p
    ∈ Nat.primeFactors N, p ≠ q → p ≠ t → p ≠ u → (∃ x y, (ArithmeticFunction.sigma 1) (p ^
    (Nat.factorization N) p) = t ^ x * u ^ y) ∧ p ^ (Nat.factorization N) p ∣ q + 1 ∧
    (_root_.Nat.Prime ((Nat.factorization N) p + 1) ∨ ∃ P, _root_.Nat.Prime P ∧
    (Nat.factorization N) p + 1 = P ^ 2)) ∧ ∃ d, q + 1 = 2 * u ^ d * (∏ p ∈ Nat.primeFactors N \
    ({q, r, s} : Finset ℕ), p ^ ((Nat.factorization N) p / 2)) ^ 2 :=
  @OddPerfect.eulerIndex_pair_cofactor

theorem StatementGate.eulerIndex_pair_t_count :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^
    (Nat.factorization N) t) = q * u ^ v) ∧ ¬t ∣ q + 1 ∧ orderOf (u : ZMod t) =
    (Nat.factorization N) u + 1 ∧ ∃ j, 0 < j ∧ Odd j ∧ (ArithmeticFunction.sigma 1) (u ^
    (Nat.factorization N) u) = t ^ j ∧ (Nat.factorization N) t = j + ∑ p ∈ Nat.primeFactors N \
    ({q, r, s} : Finset ℕ), (Nat.factorization ((ArithmeticFunction.sigma 1) (p ^
    (Nat.factorization N) p))) t ∧ Odd (∑ p ∈ Nat.primeFactors N \ ({q, r, s} : Finset ℕ),
    (Nat.factorization ((ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p))) t) ∧ (∃ p ∈
    Nat.primeFactors N \ ({q, r, s} : Finset ℕ), t ∣ (ArithmeticFunction.sigma 1) (p ^
    (Nat.factorization N) p)) ∧ t ∣ (ArithmeticFunction.sigma 1) ((∏ p ∈ Nat.primeFactors N \
    ({q, r, s} : Finset ℕ), p ^ ((Nat.factorization N) p / 2)) ^ 2) ∧ ∃ b,
    (ArithmeticFunction.sigma 1) ((∏ p ∈ Nat.primeFactors N \ ({q, r, s} : Finset ℕ), p ^
    ((Nat.factorization N) p / 2)) ^ 2) = (t ^ ∑ p ∈ Nat.primeFactors N \ ({q, r, s} : Finset
    ℕ), (Nat.factorization ((ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p))) t) * u
    ^ b :=
  @OddPerfect.eulerIndex_pair_t_count

theorem StatementGate.eulerIndex_pair_character :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ ¬t ∣ q + 1 ∧ (∃ j, 0 < j ∧ Odd j ∧
    (ArithmeticFunction.sigma 1) (u ^ (Nat.factorization N) u) = t ^ j) ∧ ∃ v,
    (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u ^ v ∧ ((q * u ^ v : ℕ) :
    ZMod t) = 1 ∧ IsSquare ((2 * (1 + u ^ v) : ℕ) : ZMod t) ∧ ((2 * (1 + u ^ v) : ℕ) : ZMod t) ≠
    0 :=
  @OddPerfect.eulerIndex_pair_character

theorem StatementGate.special_exponent_eq_one_or_thirteen_of_not_three_five_dvd :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → P
    ∈ Nat.primeFactors N → q < P → (∀ p ∈ Nat.primeFactors N, p ≠ P → p ≤ q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨ (Nat.factorization N) p = 4) → ¬3
    ∣ N → ¬5 ∣ N → (Nat.factorization N) q = 1 ∨ (Nat.factorization N) q = 13 ∧ q % 60 = 1 :=
  @OddPerfect.special_exponent_eq_one_or_thirteen_of_not_three_five_dvd

theorem StatementGate.special_exponent_le_73_of_two_above_of_not_three_dvd :
    ∀ {N q L R : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    L ∈ Nat.primeFactors N → R ∈ Nat.primeFactors N → q < L → L < R → (∀ p ∈ Nat.primeFactors N,
    p ≠ L → p ≠ R → p ≤ q) → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨
    (Nat.factorization N) p = 4) → ¬3 ∣ N → (Nat.factorization N) q ≤ 73 :=
  @OddPerfect.special_exponent_le_73_of_two_above_of_not_three_dvd

/-! ## Two prime index: small first labels and the exponent of the sender row -/

theorem StatementGate.geom_sum_eq_pow_mod_four :
    ∀ {u ℓ t j : ℕ}, Odd u → Odd ℓ → t % 4 = 3 → Odd j → ∑ i ∈ Finset.range ℓ, u ^ i = t ^ j → u
    % 4 = 1 ∧ ℓ % 4 = 3 :=
  @OddPerfect.geom_sum_eq_pow_mod_four

theorem StatementGate.geom_sum_seven_ne_twentynine_pow :
    ∀ (u : ℕ) {j : ℕ}, Odd j → ∑ i ∈ Finset.range 7, u ^ i ≠ 29 ^ j :=
  @OddPerfect.geom_sum_seven_ne_twentynine_pow

theorem StatementGate.geom_sum_five_ne_fortyone_pow :
    ∀ (u : ℕ) {j : ℕ}, Odd j → ∑ i ∈ Finset.range 5, u ^ i ≠ 41 ^ j :=
  @OddPerfect.geom_sum_five_ne_fortyone_pow

theorem StatementGate.geom_sum_eleven_ne_twentythree_pow :
    ∀ (u : ℕ) {j : ℕ}, Odd j → ∑ i ∈ Finset.range 11, u ^ i ≠ 23 ^ j :=
  @OddPerfect.geom_sum_eleven_ne_twentythree_pow

theorem StatementGate.geom_sum_twentythree_ne_fortyseven_pow :
    ∀ (u : ℕ) {j : ℕ}, Odd j → ∑ i ∈ Finset.range 23, u ^ i ≠ 47 ^ j :=
  @OddPerfect.geom_sum_twentythree_ne_fortyseven_pow

theorem StatementGate.sigma_prime_pow_eq_pow_mul_pow_mod_four :
    ∀ {p g t u x y : ℕ}, _root_.Nat.Prime p → p ≠ 2 → Even g → t % 4 = 3 → u % 4 = 1 → Odd x →
    (ArithmeticFunction.sigma 1) (p ^ g) = t ^ x * u ^ y → p % 4 = 1 ∧ g % 4 = 2 :=
  @OddPerfect.sigma_prime_pow_eq_pow_mul_pow_mod_four

theorem StatementGate.eulerIndex_pair_emitter_ge :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^
    (Nat.factorization N) t) = q * u ^ v) ∧ (∃ j, 0 < j ∧ Odd j ∧ (ArithmeticFunction.sigma 1)
    (u ^ (Nat.factorization N) u) = t ^ j) ∧ ¬t ∣ q + 1 ∧ _root_.Nat.Prime ((Nat.factorization
    N) u + 1) ∧ t % (2 * ((Nat.factorization N) u + 1)) = 1 ∧ (t = 43 ∧ (Nat.factorization N) u
    = 6 ∨ 53 ≤ t) :=
  @OddPerfect.eulerIndex_pair_emitter_ge

theorem StatementGate.sigma_row_split :
    ∀ {t u q e v j : ℕ}, _root_.Nat.Prime t → t ≠ 2 → _root_.Nat.Prime u → u ≠ 2 →
    _root_.Nat.Prime q → t ≠ u → u ≠ q → Even e → (ArithmeticFunction.sigma 1) (t ^ e) = q * u ^
    v → 0 < j → j < e + 1 → (t : ZMod u) ^ j = 1 → (_root_.Nat.Prime (e + 1) → v = 0 ∨ v = 1 ∧ u
    = e + 1 ∧ t % u = 1) ∧ ∀ (P : ℕ), _root_.Nat.Prime P → e + 1 = P ^ 2 → v = 2 ∧ u = P ∧ t % u
    = 1 ∨ 0 < v ∧ P ∣ j ∧ orderOf (t : ZMod u) = P :=
  @OddPerfect.sigma_row_split

theorem StatementGate.eulerIndex_pair_split :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ ∃ v j, (ArithmeticFunction.sigma 1) (t ^
    (Nat.factorization N) t) = q * u ^ v ∧ 0 < j ∧ Odd j ∧ (ArithmeticFunction.sigma 1) (u ^
    (Nat.factorization N) u) = t ^ j ∧ j < (Nat.factorization N) t ∧ (_root_.Nat.Prime
    ((Nat.factorization N) t + 1) → v = 0 ∧ (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization
    N) t) = q ∨ v = 1 ∧ u = (Nat.factorization N) t + 1 ∧ t % u = 1) ∧ ∀ (P : ℕ),
    _root_.Nat.Prime P → (Nat.factorization N) t + 1 = P ^ 2 → v = 2 ∧ u = P ∧ t % u = 1 ∨ 0 < v
    ∧ P ∣ j ∧ orderOf (t : ZMod u) = P :=
  @OddPerfect.eulerIndex_pair_split

/-! ## Two prime index: row length and largest prime; index support; special row residues -/

theorem StatementGate.sigma_row_not_prime_sq :
    ∀ {t u q e v f j : ℕ}, _root_.Nat.Prime t → t ≠ 2 → _root_.Nat.Prime u → u ≠ 2 →
    _root_.Nat.Prime q → t ≠ u → u ≠ q → Even e → (ArithmeticFunction.sigma 1) (t ^ e) = q * u ^
    v → 0 < j → j < e + 1 → f ≠ 0 → (ArithmeticFunction.sigma 1) (u ^ f) = t ^ j → orderOf (u :
    ZMod t) ≠ 1 → ¬∃ P, _root_.Nat.Prime P ∧ e + 1 = P ^ 2 :=
  @OddPerfect.sigma_row_not_prime_sq

theorem StatementGate.sigma_row_special_mod_of_one :
    ∀ {t u q e : ℕ}, _root_.Nat.Prime t → _root_.Nat.Prime u → u ≠ 2 → (ArithmeticFunction.sigma
    1) (t ^ e) = q * u → u = e + 1 → t % u = 1 → q % u = 1 :=
  @OddPerfect.sigma_row_special_mod_of_one

theorem StatementGate.eulerIndex_pair_prime_length :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ ∃ v j, (ArithmeticFunction.sigma 1) (t ^
    (Nat.factorization N) t) = q * u ^ v ∧ 0 < j ∧ Odd j ∧ (ArithmeticFunction.sigma 1) (u ^
    (Nat.factorization N) u) = t ^ j ∧ j < (Nat.factorization N) t ∧ _root_.Nat.Prime
    ((Nat.factorization N) t + 1) ∧ (v = 0 ∧ (ArithmeticFunction.sigma 1) (t ^
    (Nat.factorization N) t) = q ∨ v = 1 ∧ u = (Nat.factorization N) t + 1 ∧ t % u = 1 ∧ q % u =
    1 ∧ q + 1 = 2 * (∏ p ∈ Nat.primeFactors N \ ({q, r, s} : Finset ℕ), p ^ ((Nat.factorization
    N) p / 2)) ^ 2) :=
  @OddPerfect.eulerIndex_pair_prime_length

theorem StatementGate.eulerIndex_pair_special_largest :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∀ p ∈
    Nat.primeFactors N, p ≤ q :=
  @OddPerfect.eulerIndex_pair_special_largest

theorem StatementGate.three_le_card_primeFactors_eulerIndex_of_special_lt :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m → ∀ {p :
    ℕ}, p ∈ Nat.primeFactors N → q < p → 3 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) :=
  @OddPerfect.three_le_card_primeFactors_eulerIndex_of_special_lt

theorem StatementGate.sigma_prime_sq_row_eq_thirtyone :
    ∀ {t u q d w f : ℕ}, _root_.Nat.Prime t → t ≠ 2 → _root_.Nat.Prime u → u ≠ 2 →
    (ArithmeticFunction.sigma 1) (t ^ 2) = q → q + 1 = 2 * u ^ d * w ^ 2 →
    (ArithmeticFunction.sigma 1) (u ^ f) = t → q = 31 :=
  @OddPerfect.sigma_prime_sq_row_eq_thirtyone

theorem StatementGate.sigma_prime_fourth_row_false :
    ∀ {t u q d w j f : ℕ}, _root_.Nat.Prime t → t ≠ 2 → _root_.Nat.Prime u → u ≠ 2 →
    (ArithmeticFunction.sigma 1) (t ^ 4) = q → q + 1 = 2 * u ^ d * w ^ 2 → ¬u ∣ w → j = 1 ∨ j =
    3 → 2 ≤ f → Even f → (ArithmeticFunction.sigma 1) (u ^ f) = t ^ j → False :=
  @OddPerfect.sigma_prime_fourth_row_false

theorem StatementGate.sigma_outsider_row_three_false :
    ∀ {t p q g y : ℕ}, _root_.Nat.Prime t → t ≠ 3 → _root_.Nat.Prime p → p ≠ 2 → p ≠ 3 → Even g
    → 2 ≤ g → (_root_.Nat.Prime (g + 1) ∨ ∃ P, _root_.Nat.Prime P ∧ g + 1 = P ^ 2) →
    (ArithmeticFunction.sigma 1) (p ^ g) = t * 3 ^ y → p ∣ q + 1 → (ArithmeticFunction.sigma 1)
    (t ^ 2) = q * 3 → False :=
  @OddPerfect.sigma_outsider_row_three_false

theorem StatementGate.eulerIndex_pair_short_rows :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ ∃ v j, (ArithmeticFunction.sigma 1) (t ^
    (Nat.factorization N) t) = q * u ^ v ∧ 0 < j ∧ Odd j ∧ (ArithmeticFunction.sigma 1) (u ^
    (Nat.factorization N) u) = t ^ j ∧ j < (Nat.factorization N) t ∧ _root_.Nat.Prime
    ((Nat.factorization N) t + 1) ∧ (v = 0 ∧ (ArithmeticFunction.sigma 1) (t ^
    (Nat.factorization N) t) = q ∧ 6 ≤ (Nat.factorization N) t ∨ v = 1 ∧ u = (Nat.factorization
    N) t + 1 ∧ 5 ≤ u ∧ t % u = 1 ∧ q % u = 1 ∧ q + 1 = 2 * (∏ p ∈ Nat.primeFactors N \ ({q, r,
    s} : Finset ℕ), p ^ ((Nat.factorization N) p / 2)) ^ 2) :=
  @OddPerfect.eulerIndex_pair_short_rows

theorem StatementGate.mixed_largest_cube_dvd_sigma_special :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization
    N) p = 2 ∨ (Nat.factorization N) p = 4) → ¬3 ∣ N → ¬5 ∣ N → P ∈ Nat.primeFactors N → (∀ p ∈
    Nat.primeFactors N, p ≤ P) → P ≠ q → (Nat.factorization N) P = 4 → P ^ 3 ∣
    (ArithmeticFunction.sigma 1) (q ^ (Nat.factorization N) q) :=
  @OddPerfect.mixed_largest_cube_dvd_sigma_special

theorem StatementGate.mixed_largest_exponent_two_of_special_exponent_one :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization
    N) p = 2 ∨ (Nat.factorization N) p = 4) → ¬3 ∣ N → ¬5 ∣ N → P ∈ Nat.primeFactors N → (∀ p ∈
    Nat.primeFactors N, p ≤ P) → P ≠ q → (Nat.factorization N) q = 1 → (Nat.factorization N) P =
    2 ∧ P % 15 = 11 :=
  @OddPerfect.mixed_largest_exponent_two_of_special_exponent_one

theorem StatementGate.cardFactors_add_free_le_card_odd_valuation_half_sigma :
    ∀ {q L : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → Odd L → (∀ (h n y : ℕ), Odd h → Odd n → 3 ≤ n
    → ∑ i ∈ Finset.range n, (q ^ h) ^ i ≠ y ^ 2) → (∀ (h n y : ℕ), h ≠ 0 → q ^ h % 4 = 1 → Odd n
    → 3 ≤ n → (q ^ h) ^ n + 1 ≠ (q ^ h + 1) * y ^ 2) → ArithmeticFunction.cardFactors L + ∑ p ∈
    Nat.primeFactors L with ¬p ∣ q ^ 2 - 1, (Nat.factorization L) p ≤ Finset.card ({t ∈
    Nat.primeFactors ((ArithmeticFunction.sigma 1) (q ^ (2 * L - 1)) / 2) | Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1) (q ^ (2 * L - 1)) / 2)) t)}) :=
  @OddPerfect.cardFactors_add_free_le_card_odd_valuation_half_sigma

theorem StatementGate.cardFactors_add_free_le_card_odd_valuation_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    ArithmeticFunction.cardFactors ((a + 1) / 2) + ∑ p ∈ Nat.primeFactors ((a + 1) / 2) with ¬p
    ∣ q ^ 2 - 1, (Nat.factorization ((a + 1) / 2)) p ≤ Finset.card ({t ∈ Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) | Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) t)}) :=
  @OddPerfect.cardFactors_add_free_le_card_odd_valuation_eulerIndex

theorem StatementGate.isSquare_of_dvd_geom_sum_of_mod_four :
    ∀ {q a p : ℕ} [inst : Fact (_root_.Nat.Prime p)], a % 4 = 1 → p % 4 = 1 → p ∣ ∑ i ∈
    Finset.range (a + 1), q ^ i → IsSquare (q : ZMod p) :=
  @OddPerfect.isSquare_of_dvd_geom_sum_of_mod_four

theorem StatementGate.isSquare_of_dvd_sigma_special :
    ∀ {N q p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime p → p % 4 = 1 → p ∣ (ArithmeticFunction.sigma 1) (q ^ (Nat.factorization N)
    q) → IsSquare (q : ZMod p) ∧ IsSquare (p : ZMod q) :=
  @OddPerfect.isSquare_of_dvd_sigma_special

theorem StatementGate.restrained_five_mod_twelve_isSquare :
    ∀ {N q r p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime r → r ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ r → (Nat.factorization
    N) p = 2) → p ∈ Nat.primeFactors N → p % 12 = 5 → IsSquare (q : ZMod p) ∧ IsSquare (p : ZMod
    q) :=
  @OddPerfect.restrained_five_mod_twelve_isSquare

theorem StatementGate.alternating_sum_ne_prime_mul_sq :
    ∀ {X p y : ℕ}, X % 4 = 1 → _root_.Nat.Prime p → p ≠ 2 → X ^ p + 1 ≠ (X + 1) * (p * y ^ 2) :=
  @OddPerfect.alternating_sum_ne_prime_mul_sq

theorem StatementGate.halfPowerNotSquare :
    ∀ (q ℓ : ℕ), _root_.Nat.Prime q → q % 4 = 1 → Odd ℓ → 3 ≤ ℓ → ¬IsSquare ((q ^ ℓ + 1) / 2) :=
  @OddPerfect.halfPowerNotSquare

theorem StatementGate.two_le_card_primeFactors_eulerIndex :
    ∀ {N q k m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬q ∣ m → 2 ≤
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k))) :=
  @OddPerfect.two_le_card_primeFactors_eulerIndex

/-! ## Odd valuations; index pair above exponent 1; one prime above q; largest prime 2R + 1 -/

theorem StatementGate.cardFactors_add_signed_le_card_odd_valuation_half_sigma :
    ∀ {q L : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → Odd L → (∀ (h n y : ℕ), Odd h → Odd n → 3 ≤ n
    → ∑ i ∈ Finset.range n, (q ^ h) ^ i ≠ y ^ 2) → (∀ (h n y : ℕ), h ≠ 0 → q ^ h % 4 = 1 → Odd n
    → 3 ≤ n → (q ^ h) ^ n + 1 ≠ (q ^ h + 1) * y ^ 2) → ArithmeticFunction.cardFactors L + ∑ p ∈
    Nat.primeFactors L with ¬p ∣ q - 1, (Nat.factorization L) p ≤ Finset.card ({t ∈
    Nat.primeFactors ((ArithmeticFunction.sigma 1) (q ^ (2 * L - 1)) / 2) | Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1) (q ^ (2 * L - 1)) / 2)) t)}) :=
  @OddPerfect.cardFactors_add_signed_le_card_odd_valuation_half_sigma

theorem StatementGate.cardFactors_add_one_le_card_odd_valuation_half_sigma :
    ∀ {q L : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → Odd L → 3 ≤ L → (∀ (h n y : ℕ), Odd h → Odd n
    → 3 ≤ n → ∑ i ∈ Finset.range n, (q ^ h) ^ i ≠ y ^ 2) → (∀ (h n y : ℕ), h ≠ 0 → q ^ h % 4 = 1
    → Odd n → 3 ≤ n → (q ^ h) ^ n + 1 ≠ (q ^ h + 1) * y ^ 2) → ArithmeticFunction.cardFactors L
    + 1 ≤ Finset.card ({t ∈ Nat.primeFactors ((ArithmeticFunction.sigma 1) (q ^ (2 * L - 1)) /
    2) | Odd ((Nat.factorization ((ArithmeticFunction.sigma 1) (q ^ (2 * L - 1)) / 2)) t)}) :=
  @OddPerfect.cardFactors_add_one_le_card_odd_valuation_half_sigma

theorem StatementGate.cardFactors_add_signed_le_card_odd_valuation_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    ArithmeticFunction.cardFactors ((a + 1) / 2) + ∑ p ∈ Nat.primeFactors ((a + 1) / 2) with ¬p
    ∣ q - 1, (Nat.factorization ((a + 1) / 2)) p ≤ Finset.card ({t ∈ Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) | Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) t)}) :=
  @OddPerfect.cardFactors_add_signed_le_card_odd_valuation_eulerIndex

theorem StatementGate.cardFactors_add_one_le_card_odd_valuation_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≠
    1 → ArithmeticFunction.cardFactors ((a + 1) / 2) + 1 ≤ Finset.card ({t ∈ Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) | Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) t)}) :=
  @OddPerfect.cardFactors_add_one_le_card_odd_valuation_eulerIndex

theorem StatementGate.exists_two_odd_valuation_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≠
    1 → ∃ p₁ p₂, _root_.Nat.Prime p₁ ∧ _root_.Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧ Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) p₁) ∧ Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) p₂) :=
  @OddPerfect.exists_two_odd_valuation_eulerIndex

theorem StatementGate.prime_half_succ_of_eulerIndex_pair :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≠
    1 → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) = 2 →
    _root_.Nat.Prime ((a + 1) / 2) :=
  @OddPerfect.prime_half_succ_of_eulerIndex_pair

theorem StatementGate.eulerIndex_pair_higher :
    ∀ {N q a m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    a ≠ 1 → r ≠ s → Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) = ({r, s} :
    Finset ℕ) → _root_.Nat.Prime ((a + 1) / 2) ∧ ∃ t u, ({t, u} : Finset ℕ) = ({r, s} : Finset
    ℕ) ∧ t ≠ u ∧ Odd ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) t) ∧
    Odd ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) u) ∧ ∃ x w z, ∑ i ∈
    Finset.range ((a + 1) / 2), q ^ i = t * x ^ 2 ∧ (t = (a + 1) / 2 ∨ t % (2 * ((a + 1) / 2)) =
    1) ∧ u ≠ (a + 1) / 2 ∧ u % (2 * ((a + 1) / 2)) = 1 ∧ (q + 1 = 2 * z ^ 2 ∧ q ^ ((a + 1) / 2)
    + 1 = (q + 1) * (u * w ^ 2) ∨ q + 1 = 2 * ((a + 1) / 2 * z ^ 2) ∧ q ^ ((a + 1) / 2) + 1 = (q
    + 1) * ((a + 1) / 2 * (u * w ^ 2))) :=
  @OddPerfect.eulerIndex_pair_higher

theorem StatementGate.mixed_special_exponent_ne_thirteen_of_not_three_five_dvd :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → P
    ∈ Nat.primeFactors N → q < P → (∀ p ∈ Nat.primeFactors N, p ≠ P → p ≤ q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨ (Nat.factorization N) p = 4) → ¬3
    ∣ N → ¬5 ∣ N → (Nat.factorization N) q ≠ 13 :=
  @OddPerfect.mixed_special_exponent_ne_thirteen_of_not_three_five_dvd

theorem StatementGate.mixed_one_above :
    ∀ {N q P : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → P
    ∈ Nat.primeFactors N → q < P → (∀ p ∈ Nat.primeFactors N, p ≠ P → p ≤ q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨ (Nat.factorization N) p = 4) → ¬3
    ∣ N → ¬5 ∣ N → (Nat.factorization N) q = 1 ∧ (Nat.factorization N) P = 2 ∧ P % 15 = 11 ∧ P <
    q ^ 2 :=
  @OddPerfect.mixed_one_above

theorem StatementGate.three_pow_sub_one_eq_two_mul_sq :
    ∀ {n y : ℕ}, Odd n → 3 ^ n - 1 = 2 * y ^ 2 → n = 1 ∨ n = 5 :=
  @OddPerfect.three_pow_sub_one_eq_two_mul_sq

theorem StatementGate.largest_primeFactor_ne_two_mul_prime_add_one :
    ∀ {N P R : ℕ}, _root_.OddPerfect N → P ∈ Nat.primeFactors N → (∀ r ∈ Nat.primeFactors N, r ≤
    P) → _root_.Nat.Prime R → R ≠ 2 → P ≠ 2 * R + 1 :=
  @OddPerfect.largest_primeFactor_ne_two_mul_prime_add_one

/-! ## Largest prime 4R + 1 -/

theorem StatementGate.largest_four_special :
    ∀ {N P R : ℕ}, _root_.OddPerfect N → P ∈ Nat.primeFactors N → (∀ r ∈ Nat.primeFactors N, r ≤
    P) → _root_.Nat.Prime R → 3 < R → P = 4 * R + 1 → Odd ((Nat.factorization N) P) ∧
    (Nat.factorization N) P % 4 = 1 ∧ 5 ≤ (Nat.factorization N) P ∧ (Nat.factorization N) P < R
    ∧ ∃ u ∈ Nat.primeFactors N, u ≠ P ∧ (Nat.factorization N) u = R - 1 ∧ ∑ i ∈ Finset.range R,
    u ^ i = P ^ (Nat.factorization N) P :=
  @OddPerfect.largest_four_special

/-! ## Special exponent ladder; capacity below q; largest prime never 4R + 1; emitter exponent -/

theorem StatementGate.sum_sigmaWeight_below_le_cube :
    ∀ {N q E : ℕ}, _root_.Nat.Prime q → (∀ p ∈ Nat.primeFactors N, p < q → (Nat.factorization N)
    p ≤ E) → ∑ p ∈ Nat.primeFactors N with p < q, (Nat.factorization (ArithmeticFunction.sigma 1
    (p ^ (Nat.factorization N) p))) q ≤ E ^ 3 :=
  @OddPerfect.sum_sigmaWeight_below_le_cube

theorem StatementGate.sum_sigmaWeight_below_special_le_cube :
    ∀ {N q E : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → (∀ p ∈ Nat.primeFactors N, p < q →
    (Nat.factorization N) p ≤ E) → ∑ p ∈ Nat.primeFactors N with p < q, (Nat.factorization
    (ArithmeticFunction.sigma 1 (p ^ (Nat.factorization N) p))) q ≤ E ^ 3 :=
  @OddPerfect.sum_sigmaWeight_below_special_le_cube

theorem StatementGate.sigma_sub_mul_pred_lt_card_mul :
    ∀ {T : Finset ℕ} {R : ℕ} {e : ℕ → ℕ}, (∀ p ∈ T, _root_.Nat.Prime p) → 2 ≤ R → (∀ p ∈ T, R ≤
    p) → Finset.Nonempty T → ((ArithmeticFunction.sigma 1) (∏ p ∈ T, p ^ e p) - ∏ p ∈ T, p ^ e
    p) * (R - 1) < Finset.card T * ∏ p ∈ T, p ^ e p :=
  @OddPerfect.sigma_sub_mul_pred_lt_card_mul

theorem StatementGate.special_exponent_ladder :
    ∀ {N q E β t k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N)
    q) → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p ≤ E) → ∑ p ∈
    Nat.primeFactors N with p < q, (Nat.factorization (ArithmeticFunction.sigma 1 (p ^
    (Nat.factorization N) p))) q ≤ β → E ≤ β + 1 → Finset.card ({x ∈ Nat.primeFactors N | q <
    x}) = k → k ≤ (q - 2) * q ^ t → E * (Nat.factorization N) q + E * t + E - 1 ≤ (E + 1) ^ k *
    (E * β + E * t + E - 1) :=
  @OddPerfect.special_exponent_ladder

theorem StatementGate.special_exponent_ladder_palette :
    ∀ {N q t k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨ (Nat.factorization N) p =
    4) → Finset.card ({x ∈ Nat.primeFactors N | q < x}) = k → k ≤ (q - 2) * q ^ t → 4 *
    (Nat.factorization N) q + 4 * t + 3 ≤ 5 ^ k * (4 * t + 35) :=
  @OddPerfect.special_exponent_ladder_palette

theorem StatementGate.special_exponent_ladder_palette_card :
    ∀ {N q k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀
    p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨ (Nat.factorization N) p = 4) →
    Finset.card ({x ∈ Nat.primeFactors N | q < x}) = k → 4 * (Nat.factorization N) q + 4 * k + 3
    ≤ 5 ^ k * (4 * k + 35) :=
  @OddPerfect.special_exponent_ladder_palette_card

theorem StatementGate.special_exponent_le_1093_of_three_above :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨ (Nat.factorization N) p = 4) →
    Finset.card ({x ∈ Nat.primeFactors N | q < x}) ≤ 3 → (Nat.factorization N) q ≤ 1093 :=
  @OddPerfect.special_exponent_le_1093_of_three_above

theorem StatementGate.special_exponent_ladder_cube :
    ∀ {N q E t k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q)
    → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p ≤ E) → Finset.card ({x ∈
    Nat.primeFactors N | q < x}) = k → k ≤ (q - 2) * q ^ t → E * (Nat.factorization N) q + E * t
    + E - 1 ≤ (E + 1) ^ k * (E * E ^ 3 + E * t + E - 1) :=
  @OddPerfect.special_exponent_ladder_cube

theorem StatementGate.special_exponent_ladder_cube_card :
    ∀ {N q E k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p ≤ E) → Finset.card ({x ∈
    Nat.primeFactors N | q < x}) = k → E * (Nat.factorization N) q + E * k + E - 1 ≤ (E + 1) ^ k
    * (E * E ^ 3 + E * k + E - 1) :=
  @OddPerfect.special_exponent_ladder_cube_card

theorem StatementGate.geom_sum_mod_three_of_mod_six :
    ∀ (u : ℕ) {R : ℕ}, R % 6 = 1 → (∑ i ∈ Finset.range R, u ^ i) % 3 = 1 :=
  @OddPerfect.geom_sum_mod_three_of_mod_six

theorem StatementGate.largest_primeFactor_ne_four_mul_prime_add_one :
    ∀ {N P R : ℕ}, _root_.OddPerfect N → P ∈ Nat.primeFactors N → (∀ r ∈ Nat.primeFactors N, r ≤
    P) → _root_.Nat.Prime R → P ≠ 4 * R + 1 :=
  @OddPerfect.largest_primeFactor_ne_four_mul_prime_add_one

theorem StatementGate.sigma_prime_pow_ne_five_pow :
    ∀ {p g w : ℕ}, _root_.Nat.Prime p → p ≠ 2 → 2 ≤ g → (ArithmeticFunction.sigma 1) (p ^ g) ≠ 5
    ^ w :=
  @OddPerfect.sigma_prime_pow_ne_five_pow

theorem StatementGate.eulerIndex_pair_emitter_six :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ ∃ v j, (ArithmeticFunction.sigma 1) (t ^
    (Nat.factorization N) t) = q * u ^ v ∧ 0 < j ∧ Odd j ∧ (ArithmeticFunction.sigma 1) (u ^
    (Nat.factorization N) u) = t ^ j ∧ j < (Nat.factorization N) t ∧ _root_.Nat.Prime
    ((Nat.factorization N) t + 1) ∧ 6 ≤ (Nat.factorization N) t ∧ (v = 0 ∧
    (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q ∧ 6 ≤ (Nat.factorization N) t
    ∨ v = 1 ∧ u = (Nat.factorization N) t + 1 ∧ 5 ≤ u ∧ t % u = 1 ∧ q % u = 1 ∧ q + 1 = 2 * (∏ p
    ∈ Nat.primeFactors N \ ({q, r, s} : Finset ℕ), p ^ ((Nat.factorization N) p / 2)) ^ 2) :=
  @OddPerfect.eulerIndex_pair_emitter_six

theorem StatementGate.eulerIndex_pair_not_palette :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ¬(((Nat.factorization
    N) r = 2 ∨ (Nat.factorization N) r = 4) ∧ ((Nat.factorization N) s = 2 ∨ (Nat.factorization
    N) s = 4)) :=
  @OddPerfect.eulerIndex_pair_not_palette

/-! ## Two prime index: the sender row of length 7; half sum at exponent 6 -/

theorem StatementGate.prime_pow_six_poly_ne_two_mul_sq :
    ∀ {p z : ℕ}, _root_.Nat.Prime p → p ≠ 2 → p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 2 ≠ 2
    * z ^ 2 :=
  @OddPerfect.prime_pow_six_poly_ne_two_mul_sq

theorem StatementGate.sigma_prime_pow_six_add_one_ne_two_mul_sq :
    ∀ {p z : ℕ}, _root_.Nat.Prime p → p ≠ 2 → (ArithmeticFunction.sigma 1) (p ^ 6) + 1 ≠ 2 * z ^
    2 :=
  @OddPerfect.sigma_prime_pow_six_add_one_ne_two_mul_sq

theorem StatementGate.sigma_prime_sixth_row_even :
    ∀ {t u q d w j f : ℕ}, _root_.Nat.Prime t → _root_.Nat.Prime u → u ≠ 2 →
    (ArithmeticFunction.sigma 1) (t ^ 6) = q → q + 1 = 2 * u ^ d * w ^ 2 → ¬u ∣ w → j = 1 ∨ j =
    3 ∨ j = 5 → 2 ≤ f → (ArithmeticFunction.sigma 1) (u ^ f) = t ^ j → Even d :=
  @OddPerfect.sigma_prime_sixth_row_even

theorem StatementGate.eulerIndex_pair_six_half_square :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ _root_.Nat.Prime t ∧ t ≠ 2 ∧ ∃ v j,
    (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u ^ v ∧ 0 < j ∧ Odd j ∧
    (ArithmeticFunction.sigma 1) (u ^ (Nat.factorization N) u) = t ^ j ∧ j < (Nat.factorization
    N) t ∧ _root_.Nat.Prime ((Nat.factorization N) t + 1) ∧ (v = 0 ∧ (ArithmeticFunction.sigma
    1) (t ^ (Nat.factorization N) t) = q ∧ 6 ≤ (Nat.factorization N) t ∧ ((Nat.factorization N)
    t = 6 → ∃ z, (ArithmeticFunction.sigma 1) (t ^ 6) + 1 = 2 * z ^ 2) ∨ v = 1 ∧ u =
    (Nat.factorization N) t + 1 ∧ 5 ≤ u ∧ t % u = 1 ∧ q % u = 1 ∧ q + 1 = 2 * (∏ p ∈
    Nat.primeFactors N \ ({q, r, s} : Finset ℕ), p ^ ((Nat.factorization N) p / 2)) ^ 2) :=
  @OddPerfect.eulerIndex_pair_six_half_square

theorem StatementGate.eulerIndex_pair_emitter_ten :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ _root_.Nat.Prime t ∧ t ≠ 2 ∧ ∃ v j,
    (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u ^ v ∧ 0 < j ∧ Odd j ∧
    (ArithmeticFunction.sigma 1) (u ^ (Nat.factorization N) u) = t ^ j ∧ j < (Nat.factorization
    N) t ∧ _root_.Nat.Prime ((Nat.factorization N) t + 1) ∧ (v = 0 ∧ (ArithmeticFunction.sigma
    1) (t ^ (Nat.factorization N) t) = q ∧ 10 ≤ (Nat.factorization N) t ∨ v = 1 ∧ u =
    (Nat.factorization N) t + 1 ∧ 7 ≤ u ∧ t % u = 1 ∧ q % u = 1 ∧ q + 1 = 2 * (∏ p ∈
    Nat.primeFactors N \ ({q, r, s} : Finset ℕ), p ^ ((Nat.factorization N) p / 2)) ^ 2) :=
  @OddPerfect.eulerIndex_pair_emitter_ten

/-! ## Two prime index: emitter exponent 10 in both branches; palette index of three primes -/

theorem StatementGate.three_le_card_primeFactors_eulerIndex_of_palette :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 2 ∨ (Nat.factorization N) p = 4) → 3 ≤
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) :=
  @OddPerfect.three_le_card_primeFactors_eulerIndex_of_palette

theorem StatementGate.three_pow_ne_seven_pow_add_two :
    ∀ {X Y : ℕ}, 2 ≤ Y → 3 ^ X ≠ 7 ^ Y + 2 :=
  @OddPerfect.three_pow_ne_seven_pow_add_two

theorem StatementGate.sigma_prime_pow_ne_seven_pow :
    ∀ {p g w : ℕ}, _root_.Nat.Prime p → p ≠ 2 → 2 ≤ g → (ArithmeticFunction.sigma 1) (p ^ g) ≠ 7
    ^ w :=
  @OddPerfect.sigma_prime_pow_ne_seven_pow

theorem StatementGate.eulerIndex_pair_emitter_ten_all :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} :
    Finset ℕ) = ({r, s} : Finset ℕ) ∧ t ≠ u ∧ _root_.Nat.Prime t ∧ t ≠ 2 ∧ ∃ v j,
    (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u ^ v ∧ 0 < j ∧ Odd j ∧
    (ArithmeticFunction.sigma 1) (u ^ (Nat.factorization N) u) = t ^ j ∧ j < (Nat.factorization
    N) t ∧ _root_.Nat.Prime ((Nat.factorization N) t + 1) ∧ 10 ≤ (Nat.factorization N) t ∧ (v =
    0 ∧ (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q ∧ 10 ≤ (Nat.factorization
    N) t ∨ v = 1 ∧ u = (Nat.factorization N) t + 1 ∧ 11 ≤ u ∧ t % u = 1 ∧ q % u = 1 ∧ q + 1 = 2
    * (∏ p ∈ Nat.primeFactors N \ ({q, r, s} : Finset ℕ), p ^ ((Nat.factorization N) p / 2)) ^
    2) :=
  @OddPerfect.eulerIndex_pair_emitter_ten_all

/-! ## Equal exponents: the prime l is ordinary; l = 47, 53, 59, 67 -/

theorem StatementGate.ordinary_of_all_exponents_eq_pred :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → l ∈ Nat.primeFactors N ∧ l ≠ q :=
  @OddPerfect.ordinary_of_all_exponents_eq_pred

theorem StatementGate.card_mod_one_le_of_all_exponents_eq_pred :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → Finset.card ({p ∈ Nat.primeFactors N | p % l = 1}) ≤ l :=
  @OddPerfect.card_mod_one_le_of_all_exponents_eq_pred

theorem StatementGate.sigma_pred_dvd_of_ordinary :
    ∀ {N q l p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → p
    ∈ Nat.primeFactors N → p ≠ q → (Nat.factorization N) p = l - 1 → (ArithmeticFunction.sigma 1)
    (p ^ (l - 1)) ∣ N :=
  @OddPerfect.sigma_pred_dvd_of_ordinary

theorem StatementGate.not_all_exponents_eq_forty_six :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 46) → False :=
  @OddPerfect.not_all_exponents_eq_forty_six

theorem StatementGate.not_all_exponents_eq_fifty_two :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 52) → False :=
  @OddPerfect.not_all_exponents_eq_fifty_two

theorem StatementGate.not_all_exponents_eq_fifty_eight :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 58) → False :=
  @OddPerfect.not_all_exponents_eq_fifty_eight

theorem StatementGate.not_all_exponents_eq_sixty_six :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 66) → False :=
  @OddPerfect.not_all_exponents_eq_sixty_six

/-! ## Equal exponents by the counting checker: l = 61, 71, 73, 79 -/

theorem StatementGate.not_all_exponents_eq_sixty :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 60) → False :=
  @OddPerfect.not_all_exponents_eq_sixty

theorem StatementGate.not_all_exponents_eq_seventy :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 70) → False :=
  @OddPerfect.not_all_exponents_eq_seventy

theorem StatementGate.not_all_exponents_eq_seventy_two :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 72) → False :=
  @OddPerfect.not_all_exponents_eq_seventy_two

theorem StatementGate.not_all_exponents_eq_seventy_eight :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 78) → False :=
  @OddPerfect.not_all_exponents_eq_seventy_eight

/-! ## Counting certificates to l = 101, floors, exceptions at 97, pair family bounds -/

theorem StatementGate.not_all_exponents_eq_eighty_two :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 82) → False :=
  @OddPerfect.not_all_exponents_eq_eighty_two

theorem StatementGate.not_all_exponents_eq_eighty_eight :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 88) → False :=
  @OddPerfect.not_all_exponents_eq_eighty_eight

theorem StatementGate.not_all_exponents_eq_ninety_six :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 96) → False :=
  @OddPerfect.not_all_exponents_eq_ninety_six

theorem StatementGate.not_all_exponents_eq_one_hundred :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 100) → False :=
  @OddPerfect.not_all_exponents_eq_one_hundred

theorem StatementGate.exponent_floor_sixty_one :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → 61 ∣ (Nat.factorization N) p + 1) → 61 ∣ N → 61 ≠ q → 3 * 61 - 1 ≤
    (Nat.factorization N) 61 :=
  @OddPerfect.exponent_floor_sixty_one

theorem StatementGate.exponent_floor_seventy_one :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → 71 ∣ (Nat.factorization N) p + 1) → 71 ∣ N → 3 * 71 - 1 ≤
    (Nat.factorization N) 71 :=
  @OddPerfect.exponent_floor_seventy_one

theorem StatementGate.exponent_floor_seventy_three :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → 73 ∣ (Nat.factorization N) p + 1) → 73 ∣ N → 73 ≠ q → 3 * 73 - 1 ≤
    (Nat.factorization N) 73 :=
  @OddPerfect.exponent_floor_seventy_three

theorem StatementGate.exponent_floor_seventy_nine :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → 79 ∣ (Nat.factorization N) p + 1) → 79 ∣ N → 3 * 79 - 1 ≤
    (Nat.factorization N) 79 :=
  @OddPerfect.exponent_floor_seventy_nine

theorem StatementGate.exponent_floor_eighty_three :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → 83 ∣ (Nat.factorization N) p + 1) → 83 ∣ N → 3 * 83 - 1 ≤
    (Nat.factorization N) 83 :=
  @OddPerfect.exponent_floor_eighty_three

theorem StatementGate.exponent_floor_eighty_nine :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → 89 ∣ (Nat.factorization N) p + 1) → 89 ∣ N → 89 ≠ q → 3 * 89 - 1 ≤
    (Nat.factorization N) 89 :=
  @OddPerfect.exponent_floor_eighty_nine

theorem StatementGate.exponent_floor_ninety_seven :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → 97 ∣ (Nat.factorization N) p + 1) → 97 ∣ N → 97 ≠ q → 3 * 97 - 1 ≤
    (Nat.factorization N) 97 :=
  @OddPerfect.exponent_floor_ninety_seven

theorem StatementGate.ninetyseven_dvd_of_two_exceptions :
    ∀ {N a b : ℕ}, _root_.OddPerfect N → (∀ p ∈ Nat.primeFactors N, p ≠ a → p ≠ b → 97 ∣
    (Nat.factorization N) p + 1) → 97 ∣ N :=
  @OddPerfect.ninetyseven_dvd_of_two_exceptions

theorem StatementGate.card_filter_pow_dvd_geom_sum_le :
    ∀ {l r k a : ℕ}, _root_.Nat.Prime l → _root_.Nat.Prime r → r ≠ l → 0 < k → Finset.card ({x ∈
    Finset.Ioc a (a + r ^ k) | r ^ k ∣ ∑ i ∈ Finset.range l, x ^ i}) ≤ l - 1 :=
  @OddPerfect.card_filter_pow_dvd_geom_sum_le

theorem StatementGate.pow_lt_of_geom_sum_eq_prime_pow :
    ∀ {l r p₁ p₂ b₁ b₂ : ℕ}, _root_.Nat.Prime l → _root_.Nat.Prime r → r ≠ l → _root_.Nat.Prime p₁
    → _root_.Nat.Prime p₂ → p₁ < p₂ → ∑ i ∈ Finset.range l, p₁ ^ i = r ^ b₁ → ∑ i ∈ Finset.range
    l, p₂ ^ i = r ^ b₂ → p₁ ^ (l - 1) < p₂ :=
  @OddPerfect.pow_lt_of_geom_sum_eq_prime_pow

theorem StatementGate.card_divisors_filter_dvd_eq :
    ∀ {n l : ℕ}, n ≠ 0 → _root_.Nat.Prime l → Finset.card ({x ∈ Nat.divisors n | l ∣ x}) =
    padicValNat l n * Finset.card (Nat.divisors (n / l ^ padicValNat l n)) :=
  @OddPerfect.card_divisors_filter_dvd_eq

theorem StatementGate.padicValNat_mul_succ_card_divisors_le :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → padicValNat l ((Nat.factorization N) q + 1) * (Finset.card (Nat.divisors
    (((Nat.factorization N) q + 1) / l ^ padicValNat l ((Nat.factorization N) q + 1))) + 1) ≤ l -
    1 :=
  @OddPerfect.padicValNat_mul_succ_card_divisors_le

theorem StatementGate.three_mul_padicValNat_le :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → 3 * padicValNat l ((Nat.factorization N) q + 1) ≤ l - 1 :=
  @OddPerfect.three_mul_padicValNat_le

theorem StatementGate.padicValNat_mul_two_mul_add_three_le :
    ∀ {N q l w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → w ∈ Nat.primeFactors N → w ≠ l → padicValNat l ((Nat.factorization N) q + 1) * (2 *
    padicValNat w ((Nat.factorization N) q + 1) + 3) ≤ l - 1 :=
  @OddPerfect.padicValNat_mul_two_mul_add_three_le

theorem StatementGate.exists_two_fifth_order_receivers :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {j : ℕ}, 1 ≤ j → 5 ^ j ∣ (Nat.factorization N) 5 + 1 → ∃ r₁
    r₂, r₁ ≠ r₂ ∧ r₁ ∈ Nat.primeFactors N ∧ r₂ ∈ Nat.primeFactors N ∧ r₁ % 4 = 3 ∧ r₂ % 4 = 3 ∧
    orderOf (5 : ZMod r₁) = 5 ^ j ∧ orderOf (5 : ZMod r₂) = 5 ^ j :=
  @OddPerfect.exists_two_fifth_order_receivers

theorem StatementGate.two_mul_padicValNat_le_card_mod_four_eq_three :
    ∀ {N : ℕ}, _root_.OddPerfect N → 2 * padicValNat 5 ((Nat.factorization N) 5 + 1) ≤ Finset.card
    ({p ∈ Nat.primeFactors N | p % 4 = 3}) :=
  @OddPerfect.two_mul_padicValNat_le_card_mod_four_eq_three

theorem StatementGate.eulerIndex_pair_not_five_dvd_succ :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors ((ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ¬5 ∣ (Nat.factorization N) 5 + 1 :=
  @OddPerfect.eulerIndex_pair_not_five_dvd_succ

theorem StatementGate.three_le_card_primeFactors_eulerIndex_of_exponent_le_eight :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p ≤ 8) → 3 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) :=
  @OddPerfect.three_le_card_primeFactors_eulerIndex_of_exponent_le_eight

theorem StatementGate.eulerIndex_pair_receiver_ge :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors ((ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} : Finset ℕ) = ({r, s} : Finset ℕ) ∧
    t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u ^ v) ∧
    ((ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u → ¬3 ∣ N ∧ 43 ≤ u ∧ u ≠
    47) :=
  @OddPerfect.eulerIndex_pair_receiver_ge

theorem StatementGate.eulerIndex_pair_exponent_twelve :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors ((ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} : Finset ℕ) = ({r, s} : Finset ℕ) ∧
    t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u ^ v) ∧ 12 ≤
    (Nat.factorization N) t :=
  @OddPerfect.eulerIndex_pair_exponent_twelve

theorem StatementGate.sigma_prime_pow_ten_add_one_ne_two_mul_sq :
    ∀ {p z : ℕ}, _root_.Nat.Prime p → p ≠ 2 → (ArithmeticFunction.sigma 1) (p ^ 10) + 1 ≠ 2 * z ^
    2 :=
  @OddPerfect.sigma_prime_pow_ten_add_one_ne_two_mul_sq

/-! ## Counting certificates at 103 and 107, exceptions at 67 and 89, impure row counts -/

theorem StatementGate.not_all_exponents_eq_one_hundred_two :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 102) → False :=
  @OddPerfect.not_all_exponents_eq_one_hundred_two

theorem StatementGate.not_all_exponents_eq_one_hundred_six :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 106) → False :=
  @OddPerfect.not_all_exponents_eq_one_hundred_six

theorem StatementGate.sixtyseven_dvd_of_two_exceptions :
    ∀ {N a b : ℕ}, _root_.OddPerfect N → (∀ p ∈ Nat.primeFactors N, p ≠ a → p ≠ b → 67 ∣
    (Nat.factorization N) p + 1) → 67 ∣ N :=
  @OddPerfect.sixtyseven_dvd_of_two_exceptions

theorem StatementGate.eightynine_dvd_of_two_exceptions :
    ∀ {N a b : ℕ}, _root_.OddPerfect N → (∀ p ∈ Nat.primeFactors N, p ≠ a → p ≠ b → 89 ∣
    (Nat.factorization N) p + 1) → 89 ∣ N :=
  @OddPerfect.eightynine_dvd_of_two_exceptions

theorem StatementGate.two_le_card_of_pure_outside :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → 7 ≤ l → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p +
    1) → ∀ (M : Finset ℕ), (∀ p ∈ Nat.primeFactors N, p ≠ q → p ∉ M → ∃ r w, _root_.Nat.Prime r ∧
    (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = r ^ w) → 2 ≤ Finset.card M :=
  @OddPerfect.two_le_card_of_pure_outside

theorem StatementGate.three_le_card_of_pure_outside :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → 31 ≤ l → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p +
    1) → ∀ (M : Finset ℕ), (∀ p ∈ Nat.primeFactors N, p ≠ q → p ∉ M → ∃ r w, _root_.Nat.Prime r ∧
    (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = r ^ w) → 3 ≤ Finset.card M :=
  @OddPerfect.three_le_card_of_pure_outside

theorem StatementGate.four_le_card_of_pure_outside :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → 523 ≤ l → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p
    + 1) → ∀ (M : Finset ℕ), (∀ p ∈ Nat.primeFactors N, p ≠ q → p ∉ M → ∃ r w, _root_.Nat.Prime r
    ∧ (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = r ^ w) → 4 ≤ Finset.card M :=
  @OddPerfect.four_le_card_of_pure_outside

theorem StatementGate.not_all_pure_common_index_one_hole :
    ∀ {N q l d : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → 13 ≤ l → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ d → l ∣
    (Nat.factorization N) p + 1) → (∀ p ∈ Nat.primeFactors N, p ≠ q → p ≠ d → ∃ r w,
    _root_.Nat.Prime r ∧ (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = r ^ w) →
    False :=
  @OddPerfect.not_all_pure_common_index_one_hole

theorem StatementGate.exists_centers_of_pure_cover :
    ∀ {l K : ℕ} {S X : Finset ℕ}, _root_.Nat.Prime l → l ≠ 2 →
    (∀ p ∈ S, _root_.Nat.Prime p ∧ p ≠ 2) → Finset.card X ≤ K → K + 1 < 3 ^ (l - 1) →
    (∀ p ∈ S, p ∉ X → ∃ r ∈ X, ∃ w, _root_.Nat.Prime r ∧
      ∑ i ∈ Finset.range l, p ^ i = r ^ w) →
    ∃ C : Finset ℕ, C ⊆ S ∧ Finset.card C ≤ K ∧
      (∀ p ∈ S, p % l ≠ 1 → p ≤ 3 ^ (l - 1) → p ∈ C) ∧
      ∏ p ∈ S \ C, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        (∏ j ∈ Finset.range K,
            (((2 * (j + 1) * l + 1 : ℕ) : ℚ) / ((2 * (j + 1) * l : ℕ) : ℚ))) *
          (((3 : ℚ) ^ (l - 1) - 1) / ((3 : ℚ) ^ (l - 1) - 1 - (K : ℚ))) :=
  @OddPerfect.exists_centers_of_pure_cover

/-! ## Counting certificates at 109 and 113, four impure rows for every odd prime -/

theorem StatementGate.not_all_exponents_eq_one_hundred_eight :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 108) → False :=
  @OddPerfect.not_all_exponents_eq_one_hundred_eight

theorem StatementGate.not_all_exponents_eq_one_hundred_twelve :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 112) → False :=
  @OddPerfect.not_all_exponents_eq_one_hundred_twelve

theorem StatementGate.four_le_card_of_pure_outside_small :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → 5 ≤ l → l ≤ 521 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → ∀ (M : Finset ℕ), (∀ p ∈ Nat.primeFactors N, p ≠ q → p ∉ M → ∃
    r w, _root_.Nat.Prime r ∧ (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = r ^ w)
    → 4 ≤ Finset.card M :=
  @OddPerfect.four_le_card_of_pure_outside_small

theorem StatementGate.four_le_card_of_pure_outside_all :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p +
    1) → ∀ (M : Finset ℕ), (∀ p ∈ Nat.primeFactors N, p ≠ q → p ∉ M → ∃ r w, _root_.Nat.Prime r ∧
    (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = r ^ w) → 4 ≤ Finset.card M :=
  @OddPerfect.four_le_card_of_pure_outside_all

/-! ## Impure rows unbounded, three component gap, uniform two and three exceptions -/

theorem StatementGate.exists_abundancy_gap :
    ∀ (K : ℕ), ∃ B : ℕ, ∃ ε : ℚ, 0 < ε ∧
      ∀ (C : Finset ℕ) (e : ℕ → ℕ) (q : ℕ), Finset.card C ≤ K →
        (∀ c ∈ C, _root_.Nat.Prime c ∧ c ≠ 2) → (∀ c ∈ C, c ≠ q → B ≤ e c) →
        (q ∈ C → q % 4 = 1 ∧ e q % 4 = 1) →
        ∏ c ∈ C, (((ArithmeticFunction.sigma 1) (c ^ e c) : ℚ) / ((c : ℚ) ^ e c)) ≤ 2 →
        ∏ c ∈ C, (((ArithmeticFunction.sigma 1) (c ^ e c) : ℚ) / ((c : ℚ) ^ e c)) < 2 - ε :=
  @OddPerfect.exists_abundancy_gap

theorem StatementGate.exists_index_bound_of_impure_rows :
    ∀ (K : ℕ), ∃ L : ℕ, ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q →
      Odd ((Nat.factorization N) q) → _root_.Nat.Prime l → L ≤ l →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) →
      ∀ M : Finset ℕ, (∀ p ∈ Nat.primeFactors N, p ≠ q → p ∉ M →
        ∃ r w, _root_.Nat.Prime r ∧
          (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = r ^ w) →
      K ≤ Finset.card M :=
  @OddPerfect.exists_index_bound_of_impure_rows

theorem StatementGate.abundancy_three_components_le :
    ∀ {N : ℕ}, _root_.OddPerfect N → ∀ {C : Finset ℕ}, C ⊆ Nat.primeFactors N →
      Finset.card C ≤ 3 →
      ∏ c ∈ C, (((ArithmeticFunction.sigma 1) (c ^ (Nat.factorization N) c) : ℚ) /
        ((c : ℚ) ^ (Nat.factorization N) c)) ≤ 52514 / 26325 :=
  @OddPerfect.abundancy_three_components_le

theorem StatementGate.pow_lt_of_common_receiver_power :
    ∀ {l d x x' p p' A G : ℕ}, _root_.Nat.Prime l → _root_.Nat.Prime d → d ≠ l → _root_.Nat.Prime
    p → _root_.Nat.Prime p' → p < p' → d ^ x ∣ ∑ i ∈ Finset.range l, p ^ i → d ^ x' ∣ ∑ i ∈
    Finset.range l, p' ^ i → p ^ A < d ^ x → p ^ A < d ^ x' → l < ∑ j ∈ Finset.range (A / G + 1),
    (A - G * j + 1) → p ^ G < p' :=
  @OddPerfect.pow_lt_of_common_receiver_power

theorem StatementGate.dvd_of_two_exceptions_uniform :
    ∀ {N l a b : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → 23 ≤ l → (∀ p ∈ Nat.primeFactors
    N, p ≠ a → p ≠ b → l ∣ (Nat.factorization N) p + 1) → l ∣ N :=
  @OddPerfect.dvd_of_two_exceptions_uniform

theorem StatementGate.dvd_of_three_exceptions_uniform :
    ∀ {N l a b c : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → 359 ≤ l → (∀ p ∈
    Nat.primeFactors N, p ≠ a → p ≠ b → p ≠ c → l ∣ (Nat.factorization N) p + 1) → l ∣ N :=
  @OddPerfect.dvd_of_three_exceptions_uniform

/-! ## Any bounded number of exceptions for a large common index prime -/

theorem StatementGate.exists_abundancy_gap_general :
    ∀ (s : ℕ), ∃ ε : ℚ, 0 < ε ∧
      ∀ (C : Finset ℕ) (e : ℕ → ℕ) (q : ℕ), Finset.card C ≤ s →
        (∀ c ∈ C, _root_.Nat.Prime c ∧ c ≠ 2) → (∀ c ∈ C, c ≠ q → Even (e c)) →
        (q ∈ C → q % 4 = 1 ∧ e q % 4 = 1) →
        ∏ c ∈ C, (((ArithmeticFunction.sigma 1) (c ^ e c) : ℚ) / ((c : ℚ) ^ e c)) < 2 →
        ∏ c ∈ C, (((ArithmeticFunction.sigma 1) (c ^ e c) : ℚ) / ((c : ℚ) ^ e c)) < 2 - ε :=
  @OddPerfect.exists_abundancy_gap_general

theorem StatementGate.exists_index_bound_of_exceptions :
    ∀ (s : ℕ), ∃ L : ℕ, ∀ {N l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → L ≤ l →
      ∀ E : Finset ℕ, Finset.card E ≤ s → (∃ p ∈ Nat.primeFactors N, p ∉ E) →
        (∀ p ∈ Nat.primeFactors N, p ∉ E → l ∣ (Nat.factorization N) p + 1) → l ∣ N :=
  @OddPerfect.exists_index_bound_of_exceptions

theorem StatementGate.exists_index_bound_of_six_exceptions :
    ∃ L : ℕ, ∀ {N l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → L ≤ l →
      ∀ E : Finset ℕ, Finset.card E ≤ 6 →
        (∀ p ∈ Nat.primeFactors N, p ∉ E → l ∣ (Nat.factorization N) p + 1) → l ∣ N :=
  @OddPerfect.exists_index_bound_of_six_exceptions

/-! ## Explicit bounds for impure rows and exceptions -/

theorem StatementGate.index_pred_lt_sixteen_pow_of_pure_outside :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
      _root_.Nat.Prime l →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) →
      ∀ M : Finset ℕ, (∀ p ∈ Nat.primeFactors N, p ≠ q → p ∉ M →
        ∃ r w, _root_.Nat.Prime r ∧
          (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = r ^ w) →
      l - 1 < 16 ^ (Finset.card M + 1) :=
  @OddPerfect.index_pred_lt_sixteen_pow_of_pure_outside

theorem StatementGate.card_le_of_pure_outside_of_sixteen_pow_lt :
    ∀ {N q l K : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
      _root_.Nat.Prime l → 16 ^ K < l →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) →
      ∀ M : Finset ℕ, (∀ p ∈ Nat.primeFactors N, p ≠ q → p ∉ M →
        ∃ r w, _root_.Nat.Prime r ∧
          (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = r ^ w) →
      K ≤ Finset.card M :=
  @OddPerfect.card_le_of_pure_outside_of_sixteen_pow_lt

theorem StatementGate.dvd_of_exceptions_of_sixteen_pow_lt :
    ∀ {N l s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → 16 ^ s < l →
      ∀ E : Finset ℕ, Finset.card E ≤ s → (∃ p ∈ Nat.primeFactors N, p ∉ E) →
        (∀ p ∈ Nat.primeFactors N, p ∉ E → l ∣ (Nat.factorization N) p + 1) → l ∣ N :=
  @OddPerfect.dvd_of_exceptions_of_sixteen_pow_lt

theorem StatementGate.dvd_of_six_exceptions_of_lt :
    ∀ {N l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → 16 ^ 6 < l →
      ∀ E : Finset ℕ, Finset.card E ≤ 6 →
        (∀ p ∈ Nat.primeFactors N, p ∉ E → l ∣ (Nat.factorization N) p + 1) → l ∣ N :=
  @OddPerfect.dvd_of_six_exceptions_of_lt

/-! ## Index columns, divisor rich exceptions and receiver counts -/

theorem StatementGate.two_mul_index_pred_le_of_no_outside_feeder :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
      _root_.Nat.Prime l → l ≠ 2 → l ≠ q →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) →
      (∀ p ∈ Nat.primeFactors N, p % l ≠ 1 →
        ¬ l ∣ (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p)) →
      2 * (l - 1) ≤
        2 * Finset.card (Finset.filter (fun p => p ≠ q ∧ p % l = 1) (Nat.primeFactors N)) ^ 2 +
        Finset.card (Finset.filter (fun p => p ≠ q ∧ p % l = 1) (Nat.primeFactors N)) :=
  @OddPerfect.two_mul_index_pred_le_of_no_outside_feeder

theorem StatementGate.two_mul_index_pred_le_of_prime_pow_index :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
      _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → ∃ γ, 1 ≤ γ ∧ (Nat.factorization N) p + 1 = l ^ γ) →
      2 * (l - 1) ≤
        2 * Finset.card (Finset.filter (fun p => p ≠ q ∧ p % l = 1) (Nat.primeFactors N)) ^ 2 +
        Finset.card (Finset.filter (fun p => p ≠ q ∧ p % l = 1) (Nat.primeFactors N)) :=
  @OddPerfect.two_mul_index_pred_le_of_prime_pow_index

theorem StatementGate.two_mul_index_pred_le_of_fermat :
    ∀ {N q l k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
      _root_.Nat.Prime l → l ≠ 2 → l = 2 ^ k + 1 → l ≠ q → ¬ l ∣ q + 1 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) →
      2 * (l - 1) ≤
        2 * Finset.card (Finset.filter (fun p => p ≠ q ∧ p % l = 1) (Nat.primeFactors N)) ^ 2 +
        Finset.card (Finset.filter (fun p => p ≠ q ∧ p % l = 1) (Nat.primeFactors N)) :=
  @OddPerfect.two_mul_index_pred_le_of_fermat

theorem StatementGate.two_mul_index_pred_le_three_mul_card_of_equal_exponents :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
      _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) →
      2 * (l - 1) ≤
        3 * Finset.card (Finset.filter (fun p => p ≠ q ∧ p % l = 1) (Nat.primeFactors N)) :=
  @OddPerfect.two_mul_index_pred_le_three_mul_card_of_equal_exponents

theorem StatementGate.two_mul_index_add_four_le_of_equal_exponents :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
      _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) →
      2 * l + 4 ≤ 3 * Finset.card (Nat.primeFactors N) :=
  @OddPerfect.two_mul_index_add_four_le_of_equal_exponents

theorem StatementGate.padicValNat_mul_card_sub_le_factorization :
    ∀ {N l D s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → l ≠ 2 →
      ∀ E : Finset ℕ, Finset.card E ≤ s → (∃ p ∈ Nat.primeFactors N, p ∉ E) →
        (∀ p ∈ Nat.primeFactors N, p ∉ E → D ∣ (Nat.factorization N) p + 1) →
        padicValNat l D * (Finset.card (Finset.filter (fun d => l ∣ d) (Nat.divisors D)) - s) ≤
          (Nat.factorization N) l :=
  @OddPerfect.padicValNat_mul_card_sub_le_factorization

theorem StatementGate.dvd_of_divisor_rich :
    ∀ {N l D s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → l ≠ 2 →
      ∀ E : Finset ℕ, Finset.card E ≤ s → (∃ p ∈ Nat.primeFactors N, p ∉ E) →
        (∀ p ∈ Nat.primeFactors N, p ∉ E → D ∣ (Nat.factorization N) p + 1) →
        l ∣ D → s < Finset.card (Finset.filter (fun d => l ∣ d) (Nat.divisors D)) → l ∣ N :=
  @OddPerfect.dvd_of_divisor_rich

theorem StatementGate.dvd_of_two_mul_lt_card_divisors :
    ∀ {N l D s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → l ≠ 2 →
      ∀ E : Finset ℕ, Finset.card E ≤ s → (∃ p ∈ Nat.primeFactors N, p ∉ E) →
        (∀ p ∈ Nat.primeFactors N, p ∉ E → D ∣ (Nat.factorization N) p + 1) →
        l ∣ D → 2 * s < Finset.card (Nat.divisors D) → l ∣ N :=
  @OddPerfect.dvd_of_two_mul_lt_card_divisors

theorem StatementGate.mul_sub_le_factorization_of_pow_dvd :
    ∀ {N l b s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → l ≠ 2 →
      ∀ E : Finset ℕ, Finset.card E ≤ s → (∃ p ∈ Nat.primeFactors N, p ∉ E) →
        (∀ p ∈ Nat.primeFactors N, p ∉ E → l ^ b ∣ (Nat.factorization N) p + 1) →
        b * (b - s) ≤ (Nat.factorization N) l :=
  @OddPerfect.mul_sub_le_factorization_of_pow_dvd

theorem StatementGate.dvd_of_exceptions_of_pow_dvd :
    ∀ {N l b s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → l ≠ 2 →
      ∀ E : Finset ℕ, Finset.card E ≤ s → (∃ p ∈ Nat.primeFactors N, p ∉ E) →
        (∀ p ∈ Nat.primeFactors N, p ∉ E → l ^ b ∣ (Nat.factorization N) p + 1) →
        s < b → l ∣ N :=
  @OddPerfect.dvd_of_exceptions_of_pow_dvd

theorem StatementGate.eulerIndex_pair_no_common_index :
    ∀ {N q m r s l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s →
      Nat.primeFactors (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1) = {r, s} → _root_.Nat.Prime l →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → False :=
  @OddPerfect.eulerIndex_pair_no_common_index

theorem StatementGate.false_of_few_receivers :
    ∀ {N l b c : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → 1 ≤ b →
      ∀ X T : Finset ℕ, Finset.card X ≤ b → T ⊆ Nat.primeFactors N → T.Nonempty →
        Finset.card (Nat.primeFactors N \ T) ≤ c →
        (∀ p ∈ T, l ∣ (Nat.factorization N) p + 1) →
        (∀ p ∈ T, ∀ r, _root_.Nat.Prime r → r ∣ ∑ i ∈ Finset.range l, p ^ i → r = l ∨ r ∈ X) →
        4 ^ (c + b) < l → 16 * b ^ 2 * 4 ^ b < l → False :=
  @OddPerfect.false_of_few_receivers

theorem StatementGate.index_le_of_common_index_receivers :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) →
      l ≤ 16 * Finset.card (Finset.filter (fun r => r % l = 1) (Nat.primeFactors N)) ^ 2 *
        4 ^ Finset.card (Finset.filter (fun r => r % l = 1) (Nat.primeFactors N)) :=
  @OddPerfect.index_le_of_common_index_receivers

theorem StatementGate.index_le_of_common_index_eulerIndex :
    ∀ {N q k m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ k * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime l →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) →
      l ≤ 16 *
          (Finset.card (Nat.primeFactors (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k)) + 1) ^ 2 *
        4 ^ (Finset.card (Nat.primeFactors (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ k)) + 1) :=
  @OddPerfect.index_le_of_common_index_eulerIndex

/-! ## Equal exponents 126 -/

theorem StatementGate.not_all_exponents_eq_one_hundred_twenty_six :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 126) → False :=
  @OddPerfect.not_all_exponents_eq_one_hundred_twenty_six

/-! ## Receiver packing, impure rows, exponent cap 10 -/

theorem StatementGate.exists_center_of_common_receiver :
    ∀ {d u B : ℕ} {S : Finset ℕ}, _root_.Nat.Prime d → 3 ≤ d → _root_.Nat.Prime u → u ≠ d →
      3 ≤ B →
      (∀ p ∈ S, _root_.Nat.Prime p ∧ B ≤ p ∧ ∃ w, ∑ i ∈ Finset.range d, p ^ i = u ^ w) →
      ∃ C ⊆ S, Finset.card C ≤ 1 ∧
        ∏ p ∈ S \ C, ((p : ℚ) / ((p : ℚ) - 1)) ≤
          ((B : ℚ) ^ (d - 1) - 1) / ((B : ℚ) ^ (d - 1) - 2) :=
  @OddPerfect.exists_center_of_common_receiver

theorem StatementGate.eulerIndex_pair_receiver_ge_packing :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors ((ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} : Finset ℕ) = ({r, s} : Finset ℕ) ∧
    t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u ^ v) ∧
    ((ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u → ¬3 ∣ N ∧ 173 ≤ u ∧
    172 ≤ (Nat.factorization N) t) :=
  @OddPerfect.eulerIndex_pair_receiver_ge_packing

theorem StatementGate.not_sigma_pow_pred_eq_prime_pow_of_mod_eq_one :
    ∀ {l p : ℕ}, _root_.Nat.Prime l → l ≠ 2 → _root_.Nat.Prime p → p % l = 1 →
      ¬∃ r w, _root_.Nat.Prime r ∧ (ArithmeticFunction.sigma 1) (p ^ (l - 1)) = r ^ w :=
  @OddPerfect.not_sigma_pow_pred_eq_prime_pow_of_mod_eq_one

theorem StatementGate.two_mul_index_pred_le_three_mul_card_impure :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
      _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) →
      ∀ (M : Finset ℕ), (∀ p ∈ Nat.primeFactors N, p ≠ q → p ∉ M → ∃ r w, _root_.Nat.Prime r ∧
        (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = r ^ w) →
      2 * (l - 1) ≤ 3 * Finset.card M :=
  @OddPerfect.two_mul_index_pred_le_three_mul_card_impure

theorem StatementGate.index_pred_le_card_impure_of_not_dvd_special_index :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
      _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) →
      ¬l ∣ (Nat.factorization N) q + 1 →
      ∀ (M : Finset ℕ), (∀ p ∈ Nat.primeFactors N, p ≠ q → p ∉ M → ∃ r w, _root_.Nat.Prime r ∧
        (ArithmeticFunction.sigma 1) (p ^ (Nat.factorization N) p) = r ^ w) →
      l - 1 ≤ Finset.card M :=
  @OddPerfect.index_pred_le_card_impure_of_not_dvd_special_index

theorem StatementGate.three_le_card_primeFactors_eulerIndex_of_exponent_le_ten :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p ≤ 10) → 3 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) :=
  @OddPerfect.three_le_card_primeFactors_eulerIndex_of_exponent_le_ten

/-! ## Receiver bound 401, row capacity, Euler index of equal exponents -/

theorem StatementGate.eulerIndex_pair_receiver_ge_wide :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors ((ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} : Finset ℕ) = ({r, s} : Finset ℕ) ∧
    t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u ^ v) ∧
    ((ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u → ¬3 ∣ N ∧ 401 ≤ u ∧
    400 ≤ (Nat.factorization N) t) :=
  @OddPerfect.eulerIndex_pair_receiver_ge_wide

theorem StatementGate.weighted_row_capacity :
    ∀ {q w T r : ℕ} {P V : Finset ℕ}, 0 < w → q ∉ P → Finset.card P ≤ r →
      (∀ n ∈ V, 1 < n ∧ ∀ p ∈ Nat.primeFactors n, p = q ∨ p ∈ P) →
      T * Finset.card V ≤
        ∑ n ∈ V, (w * (Nat.factorization n) q + ∑ p ∈ P, (Nat.factorization n) p) +
          ∑ i ∈ Finset.range T, ∑ j ∈ Finset.range T,
            if (i = 0 ∧ j = 0) ∨ T ≤ w * i + j then 0
            else (T - (w * i + j)) * Nat.choose (j + r - 1) j :=
  @OddPerfect.weighted_row_capacity

theorem StatementGate.not_all_exponents_eq_pred_of_lt_131 :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
      _root_.Nat.Prime l → l ≠ 2 → l < 131 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) → False :=
  @OddPerfect.not_all_exponents_eq_pred_of_lt_131

theorem StatementGate.equal_exponents_row_capacity :
    ∀ {N q a m l w T r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
      ¬q ∣ m → _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) → 0 < w →
      Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ r + 1 →
      T * (l - padicValNat l (a + 1)) ≤ w * a + r * (l - 1) +
        ∑ i ∈ Finset.range T, ∑ j ∈ Finset.range T,
          if (i = 0 ∧ j = 0) ∨ T ≤ w * i + j then 0
          else (T - (w * i + j)) * Nat.choose (j + r - 1) j :=
  @OddPerfect.equal_exponents_row_capacity

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_equal_exponents :
    ∀ {N q m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
      _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) →
      6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_equal_exponents

theorem StatementGate.six_le_card_primeFactors_eulerIndex_or_eq_of_special_le_five :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
      ¬q ∣ m → a ≤ 5 → _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) →
      6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ∨
        l = 131 :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_or_eq_of_special_le_five

theorem StatementGate.index_le_of_card_primeFactors_eulerIndex_le_six :
    ∀ {N q m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
      _root_.Nat.Prime l → l ≠ 2 →
      (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) →
      Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 1))) ≤ 6 →
      l ≤ 457 :=
  @OddPerfect.index_le_of_card_primeFactors_eulerIndex_le_six

/-! ## Receiver bound 557 -/

theorem StatementGate.eulerIndex_pair_receiver_ge_far :
    ∀ {N q m r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → Nat.primeFactors ((ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ 1)) = ({r, s} : Finset ℕ) → ∃ t u, ({t, u} : Finset ℕ) = ({r, s} : Finset ℕ) ∧
    t ≠ u ∧ (∃ v, (ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u ^ v) ∧
    ((ArithmeticFunction.sigma 1) (t ^ (Nat.factorization N) t) = q * u → ¬3 ∣ N ∧ 557 ≤ u ∧
    556 ≤ (Nat.factorization N) t) :=
  @OddPerfect.eulerIndex_pair_receiver_ge_far

/-! ## Component bound, Euler index bounds, row budget, support certificates, l = 131 -/

theorem StatementGate.component_lt_three_mul :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → Even ((Nat.factorization N) p) → p ^ (Nat.factorization N) p < 3 * (p - 1) * (N / (q ^
    (Nat.factorization N) q * p ^ (Nat.factorization N) p)) * (ArithmeticFunction.sigma 1) (N / (q
    ^ (Nat.factorization N) q * p ^ (Nat.factorization N) p)) :=
  @OddPerfect.component_lt_three_mul

theorem StatementGate.component_lt_thirty_six_mul_pow_four :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → Even ((Nat.factorization N) p) → p ^ (Nat.factorization N) p < 36 * (N / (q ^
    (Nat.factorization N) q * p ^ (Nat.factorization N) p)) ^ 4 :=
  @OddPerfect.component_lt_thirty_six_mul_pow_four

theorem StatementGate.lt_mul_complement_pow_ten :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → Even ((Nat.factorization N) p) → N < 2592 * (N / (q ^ (Nat.factorization N) q * p ^
    (Nat.factorization N) p)) ^ 10 :=
  @OddPerfect.lt_mul_complement_pow_ten

theorem StatementGate.lt_mul_complement_pow_ten_of_ne :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → N < 2592 * (N / (q ^ (Nat.factorization N) q * p ^ (Nat.factorization N) p)) ^ 10 :=
  @OddPerfect.lt_mul_complement_pow_ten_of_ne

theorem StatementGate.exists_congrPrime_pow_dvd_sigma_special :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → ¬l ∣ a + 1 → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^
    a))) < l - 1 → ∃ p, _root_.Nat.Prime p ∧ 2 * l + 1 ≤ p ∧ p ^ (l - 1) ∣
    (ArithmeticFunction.sigma 1) (q ^ a) :=
  @OddPerfect.exists_congrPrime_pow_dvd_sigma_special

theorem StatementGate.special_gt_of_small_eulerIndex :
    ∀ {N q a m l A B : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → ¬l ∣ a + 1 → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^
    a))) < l - 1 → a ≤ A → ∑ j ∈ Finset.range (A + 1), B ^ j < (2 * l + 1) ^ (l - 1) → B < q :=
  @OddPerfect.special_gt_of_small_eulerIndex

theorem StatementGate.card_odd_valuation_eulerIndex_le_of_equal_exponents :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → Finset.card ({t ∈ Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) | Odd
    ((Nat.factorization ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) t)}) ≤ l - 1 :=
  @OddPerfect.card_odd_valuation_eulerIndex_le_of_equal_exponents

theorem StatementGate.not_dvd_special_pred_of_mem_otherPrimes :
    ∀ {N q a m l w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → w ∈ (Finset.filter (fun p => p ≠ q ∧ p ≠ l ∧ p % l ≠ 1) (Nat.primeFactors N)) → ¬w ∣ q -
    1 :=
  @OddPerfect.not_dvd_special_pred_of_mem_otherPrimes

theorem StatementGate.two_mul_sum_padicValNat_otherPrimes_le :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → 2 * ∑ w ∈ (Finset.filter (fun p => p ≠ q ∧ p ≠ l ∧ p % l ≠ 1) (Nat.primeFactors N)),
    padicValNat w ((a + 1) / 2) ≤ l - 1 :=
  @OddPerfect.two_mul_sum_padicValNat_otherPrimes_le

theorem StatementGate.pow_half_dvd_pow_pred_sub_one_of_mem_otherPrimes :
    ∀ {N q a m l w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → w ∈ (Finset.filter (fun p => p ≠ q ∧ p ≠ l ∧ p % l ≠ 1) (Nat.primeFactors N)) → w ^ ((l -
    1) / 2) ∣ q ^ (w - 1) - 1 :=
  @OddPerfect.pow_half_dvd_pow_pred_sub_one_of_mem_otherPrimes

theorem StatementGate.card_primeFactors_le_of_eulerIndex_exponents :
    ∀ {N q a m k E : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ k → (∀ r ∈
    Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)), (Nat.factorization N) r ≤ E)
    → Finset.card (Nat.primeFactors N) ≤ 1 + k * (E + 1) + k / 2 :=
  @OddPerfect.card_primeFactors_le_of_eulerIndex_exponents

theorem StatementGate.factorization_succ_le_pow_of_mem_eulerIndex :
    ∀ {N q a m r T : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → r
    ∈ Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) → (∀ d ∈ Nat.primeFactors
    ((Nat.factorization N) r + 1), d ≤ T) → (Nat.factorization N) r + 1 ≤ T ^ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.factorization_succ_le_pow_of_mem_eulerIndex

theorem StatementGate.card_primeFactors_le_of_eulerIndex_index_primes :
    ∀ {N q a m T : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀
    r ∈ Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)), ∀ d ∈ Nat.primeFactors
    ((Nat.factorization N) r + 1), d ≤ T) → Finset.card (Nat.primeFactors N) ≤ 1 + Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) * T ^ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) + Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) / 2 :=
  @OddPerfect.card_primeFactors_le_of_eulerIndex_index_primes

theorem StatementGate.lt_two_pow_four_pow_of_eulerIndex_index_primes :
    ∀ {N q a m T : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀
    r ∈ Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)), ∀ d ∈ Nat.primeFactors
    ((Nat.factorization N) r + 1), d ≤ T) → N < 2 ^ 4 ^ (1 + Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) * T ^ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) + Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) / 2) :=
  @OddPerfect.lt_two_pow_four_pow_of_eulerIndex_index_primes

theorem StatementGate.card_primeFactors_le_of_prime_pow_index_eulerIndex :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → (∀ p ∈ Nat.primeFactors N, p ≠ q → ∃ γ, 1 ≤ γ ∧ (Nat.factorization N) p +
    1 = l ^ γ) → Finset.card (Nat.primeFactors N) ≤ 1 + Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) * (16 * (Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) + 1) ^ 2 * 4 ^ (Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) + 1)) ^ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) + Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) / 2 :=
  @OddPerfect.card_primeFactors_le_of_prime_pow_index_eulerIndex

theorem StatementGate.padicValNat_eulerIndex_index_add :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → padicValNat l ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) + padicValNat l (a + 1) = l
    - 1 :=
  @OddPerfect.padicValNat_eulerIndex_index_add

theorem StatementGate.equal_exponents_row_budget :
    ∀ {N q a m l w T r : ℕ} {H : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a *
    m ^ 2 → ¬q ∣ m → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q →
    (Nat.factorization N) p = l - 1) → 0 < w → Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ r + 1 → (∀ s ∈ H, _root_.Nat.Prime s ∧ s ∣ m
    ∧ s < l) → T * (l - padicValNat l (a + 1) + Finset.card H) + Finset.card ({t ∈ Finset.erase
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) l | Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) t)}) ≤ w * a + r * (l - 1) + (∑ i ∈
    Finset.range T, ∑ j ∈ Finset.range T, if (i = 0 ∧ j = 0) ∨ T ≤ w * i + j then 0 else (T - (w *
    i + j)) * Nat.choose (j + r - 1) j) :=
  @OddPerfect.equal_exponents_row_budget

theorem StatementGate.equal_exponents_row_budget_two :
    ∀ {N q a m l w T r : ℕ} {H : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a *
    m ^ 2 → ¬q ∣ m → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q →
    (Nat.factorization N) p = l - 1) → a ≠ 1 → ¬l ∣ a + 1 → 0 < w → Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ r + 1 → (∀ s ∈ H, _root_.Nat.Prime s ∧ s ∣ m
    ∧ s < l) → T * (l + Finset.card H) + 2 ≤ w * a + r * (l - 1) + (∑ i ∈ Finset.range T, ∑ j ∈
    Finset.range T, if (i = 0 ∧ j = 0) ∨ T ≤ w * i + j then 0 else (T - (w * i + j)) * Nat.choose
    (j + r - 1) j) :=
  @OddPerfect.equal_exponents_row_budget_two

theorem StatementGate.index_le_of_special_eq_five :
    ∀ {N q m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 5 * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 7 ≤ l → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 5))) ≤ 5 → l ≤
    130 :=
  @OddPerfect.index_le_of_special_eq_five

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_special_le_five :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≤
    5 → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p =
    l - 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_le_five

theorem StatementGate.six_le_card_primeFactors_eulerIndex_or_of_special_le_forty_nine :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≤
    49 → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p =
    l - 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ∨ l
    = 179 ∨ l = 197 :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_or_of_special_le_forty_nine

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_special_le_twenty_nine :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≤
    29 → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p =
    l - 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_le_twenty_nine

theorem StatementGate.not_all_exponents_eq_one_hundred_thirty :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 130) → False :=
  @OddPerfect.not_all_exponents_eq_one_hundred_thirty

theorem StatementGate.not_all_exponents_eq_pred_of_lt_137 :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → l ≠ 2 → l < 137 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization
    N) p = l - 1) → False :=
  @OddPerfect.not_all_exponents_eq_pred_of_lt_137

/-! ## Support certificate for the index prime 197 with a wider source bound -/

theorem StatementGate.six_le_card_primeFactors_eulerIndex_or_eq_of_special_le_forty_nine :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≤
    49 → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p =
    l - 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ∨ l
    = 179 ∧ 33 ≤ a :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_or_eq_of_special_le_forty_nine

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_special_le_forty_nine_of_ne :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≤
    49 → _root_.Nat.Prime l → l ≠ 2 → l ≠ 179 → (∀ p ∈ Nat.primeFactors N, p ≠ q →
    (Nat.factorization N) p = l - 1) → 6 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_le_forty_nine_of_ne

/-! ## Support certificates over a range of special exponents -/

theorem StatementGate.congrPrimes_pow_le_sigma_special :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → (2 * l + 1) ^ ((l - 1) * (l - 1 - padicValNat l (a + 1) - Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))))) ≤ (ArithmeticFunction.sigma 1) (q ^ a) :=
  @OddPerfect.congrPrimes_pow_le_sigma_special

theorem StatementGate.special_gt_of_small_eulerIndex_pow :
    ∀ {N q a m l A B t : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m
    → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l
    - 1) → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) +
    padicValNat l (a + 1) + t ≤ l - 1 → a ≤ A → ∑ j ∈ Finset.range (A + 1), B ^ j < (2 * l + 1) ^
    ((l - 1) * t) → B < q :=
  @OddPerfect.special_gt_of_small_eulerIndex_pow

theorem StatementGate.ten_pow_ten_lt_special_of_small_eulerIndex :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≤
    4000 → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p
    = l - 1) → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ 5 →
    10 ^ 10 < q :=
  @OddPerfect.ten_pow_ten_lt_special_of_small_eulerIndex

theorem StatementGate.ten_pow_eight_hundred_lt_special_of_special_le_forty_nine :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≤
    49 → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p =
    l - 1) → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ 5 →
    10 ^ 800 < q :=
  @OddPerfect.ten_pow_eight_hundred_lt_special_of_special_le_forty_nine

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_special_le_four_thousand :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≤
    4000 → _root_.Nat.Prime l → l ≠ 2 → l ≤ 331 → l ≠ 179 ∧ l ≠ 223 ∧ l ≠ 263 ∧ l ≠ 271 → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_le_four_thousand

theorem StatementGate.six_le_card_primeFactors_eulerIndex_or_of_special_le_221 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≤
    221 → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p
    = l - 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ∨
    l = 179 ∨ l = 223 ∨ l = 263 ∨ l = 271 :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_or_of_special_le_221

theorem StatementGate.six_le_card_primeFactors_eulerIndex_or_of_special_le_sixty_nine :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≤
    69 → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p =
    l - 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ∨ l
    = 179 :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_or_of_special_le_sixty_nine

/-! ## Six prime factors in the Euler index for every special exponent -/

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_index_mem :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [137, 149, 157, 173, 181, 193, 197, 233, 241, 269, 281, 293, 313, 317] → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_index_mem

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_index_mod_four :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l % 4 = 1 → l ≤ 197 → (∀ p ∈ Nat.primeFactors N, p ≠ q →
    (Nat.factorization N) p = l - 1) → 6 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_index_mod_four

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_split_mem :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [139, 151, 163, 167, 191, 199, 211, 227, 229, 239, 251, 257, 277, 283, 307, 311, 331] → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_split_mem

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_index_le_331 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → l ≤ 331 → l ≠ 179 ∧ l ≠ 223 ∧ l ≠ 263 ∧ l ≠ 271 → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_index_le_331

theorem StatementGate.component_pair_lt_normalized :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → q ^ (Nat.factorization N) q * p ^ (Nat.factorization N) p < 54 * (2 * (N / (q ^
    (Nat.factorization N) q * p ^ (Nat.factorization N) p)) / Nat.gcd (2 * (N / (q ^
    (Nat.factorization N) q * p ^ (Nat.factorization N) p))) ((ArithmeticFunction.sigma 1) (N / (q
    ^ (Nat.factorization N) q * p ^ (Nat.factorization N) p)))) ^ 4 :=
  @OddPerfect.component_pair_lt_normalized

theorem StatementGate.lt_mul_complement_normalized :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → N < 54 * (N / (q ^ (Nat.factorization N) q * p ^ (Nat.factorization N) p)) * (2 * (N /
    (q ^ (Nat.factorization N) q * p ^ (Nat.factorization N) p)) / Nat.gcd (2 * (N / (q ^
    (Nat.factorization N) q * p ^ (Nat.factorization N) p))) ((ArithmeticFunction.sigma 1) (N / (q
    ^ (Nat.factorization N) q * p ^ (Nat.factorization N) p)))) ^ 4 :=
  @OddPerfect.lt_mul_complement_normalized

theorem StatementGate.lt_mul_complement_pow_five_of_ne :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → N < 864 * (N / (q ^ (Nat.factorization N) q * p ^ (Nat.factorization N) p)) ^ 5 :=
  @OddPerfect.lt_mul_complement_pow_five_of_ne

theorem StatementGate.le_mul_complement_sq_of_square_pair :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → (Nat.factorization N) p = 2 → (Nat.factorization N) q = 2 → N ≤ N / (q ^
    (Nat.factorization N) q * p ^ (Nat.factorization N) p) * ((ArithmeticFunction.sigma 1) (N / (q
    ^ (Nat.factorization N) q * p ^ (Nat.factorization N) p)) / Nat.gcd (2 * (N / (q ^
    (Nat.factorization N) q * p ^ (Nat.factorization N) p))) ((ArithmeticFunction.sigma 1) (N / (q
    ^ (Nat.factorization N) q * p ^ (Nat.factorization N) p)))) ^ 2 :=
  @OddPerfect.le_mul_complement_sq_of_square_pair

theorem StatementGate.lt_mul_complement_cube_of_square_pair :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → (Nat.factorization N) p = 2 → (Nat.factorization N) q = 2 → N < 4 * (N / (q ^
    (Nat.factorization N) q * p ^ (Nat.factorization N) p)) ^ 3 :=
  @OddPerfect.lt_mul_complement_cube_of_square_pair

theorem StatementGate.card_primeFactors_le_cardFactors_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    Finset.card (Nat.primeFactors N) ≤ 1 + ArithmeticFunction.cardFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) + min a (Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) + Finset.card ({t ∈ Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) | Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) t)}) / 2) :=
  @OddPerfect.card_primeFactors_le_cardFactors_eulerIndex

theorem StatementGate.card_primeFactors_le_of_squarefree_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    Squarefree ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) → Finset.card (Nat.primeFactors N) ≤
    1 + 2 * Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) +
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) / 2 :=
  @OddPerfect.card_primeFactors_le_of_squarefree_eulerIndex

theorem StatementGate.sum_divisors_card_pred_le_of_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → ∑ p ∈
    Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)), (Finset.card (Nat.divisors
    ((Nat.factorization N) p + 1)) - 1) + Finset.card ({p ∈ Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) | p % 4 = 3}) * (Finset.card ({p ∈
    Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) | p % 4 = 3}) - 1) / 2 ≤
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) * (Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) - 1) + min a (Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)))) :=
  @OddPerfect.sum_divisors_card_pred_le_of_eulerIndex

theorem StatementGate.sum_divisors_card_pred_le_four_of_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a = 1
    → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) = 3 → (∀ p ∈
    Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)), p % 4 = 3) → ∑ p ∈
    Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)), (Finset.card (Nat.divisors
    ((Nat.factorization N) p + 1)) - 1) ≤ 4 :=
  @OddPerfect.sum_divisors_card_pred_le_four_of_eulerIndex

theorem StatementGate.factorization_five_eq_one_of_rows_thirteen :
    ∀ {N : ℕ}, _root_.OddPerfect N → 3 ∣ (Nat.factorization N) 13 + 1 → 5 ∣ (Nat.factorization N)
    131 + 1 → (Nat.factorization N) 5 = 1 :=
  @OddPerfect.factorization_five_eq_one_of_rows_thirteen

theorem StatementGate.even_factorization_of_rows_thirteen :
    ∀ {N : ℕ}, _root_.OddPerfect N → 3 ∣ (Nat.factorization N) 13 + 1 → 5 ∣ (Nat.factorization N)
    131 + 1 → ∀ (p : ℕ), _root_.Nat.Prime p → p ≠ 5 → Even ((Nat.factorization N) p) :=
  @OddPerfect.even_factorization_of_rows_thirteen

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 137 ≤ l → l ≤ 331 → l ≠ 179 ∧ l ≠ 223 ∧ l ≠ 263 ∧ l ≠ 271 → l ≠ q → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_mod_four :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l % 4 = 3 → 137 ≤ l → l ≤ 331 → l ≠ 179 ∧ l ≠ 223 ∧ l ≠ 263 ∧ l ≠ 271 →
    (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_mod_four

theorem StatementGate.card_filter_pow_modEq_one_le :
    ∀ {l r k : ℕ}, _root_.Nat.Prime l → _root_.Nat.Prime r → r ≠ l → 0 < k → Finset.card ({x ∈
    Finset.range (r ^ k) | x ^ l ≡ 1 [MOD r ^ k]}) ≤ l :=
  @OddPerfect.card_filter_pow_modEq_one_le

theorem StatementGate.choose_le_of_prime_roots :
    ∀ {l r k D H : ℕ}, _root_.Nat.Prime l → _root_.Nat.Prime r → r ≠ l → 0 < k → ∀ (P : Finset ℕ),
    (∀ p ∈ P, _root_.Nat.Prime p ∧ p ≤ H ∧ p ^ l ≡ 1 [MOD r ^ k]) → H ^ D < r ^ k → Nat.choose
    (Finset.card P + D) D ≤ l :=
  @OddPerfect.choose_le_of_prime_roots

theorem StatementGate.card_shell_le :
    ∀ {l w D t T : ℕ}, _root_.Nat.Prime l → l ≠ 2 → ∀ (R P : Finset ℕ), (∀ r ∈ R, _root_.Nat.Prime
    r ∧ r ≠ l) → Finset.card R ≤ w → 1 ≤ w → 1 ≤ D → 2 * D * w ≤ l - 2 → l < Nat.choose (t + 1 +
    D) D → l ≤ T → (∀ p ∈ P, _root_.Nat.Prime p ∧ T < p ∧ p ≤ T ^ 2 ∧ ∀ (s : ℕ), _root_.Nat.Prime
    s → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) → Finset.card P ≤ w * t :=
  @OddPerfect.card_shell_le

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_special_le_221 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → a ≤
    221 → _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p
    = l - 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_le_221

theorem StatementGate.prime_dvd_seed_mod_four :
    ∀ {l r : ℕ}, _root_.Nat.Prime l → l % 4 = 3 → _root_.Nat.Prime r → r ∣ ∑ i ∈ Finset.range l, l
    ^ i → r % 4 = 1 :=
  @OddPerfect.prime_dvd_seed_mod_four

theorem StatementGate.ordinary_mod_four_of_free_seed :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → l % 4 = 3 → ¬l ∣ a + 1 → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^
    2) / q ^ a))) ≤ 5 → 2 ≤ Finset.card (Nat.primeFactors (∑ i ∈ Finset.range l, l ^ i)) → ∑ i ∈
    Finset.range l, l ^ i < q → ∀ p ∈ Nat.primeFactors N, p ≠ q → p % 4 = 3 ∨ p % (4 * l) = 1 :=
  @OddPerfect.ordinary_mod_four_of_free_seed

theorem StatementGate.card_primeFactors_le_of_small_eulerIndex :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ 5 → 5 *
    (Finset.card (Nat.primeFactors N) - 1) ≤ a + 5 * (l - 1) + 325 :=
  @OddPerfect.card_primeFactors_le_of_small_eulerIndex

theorem StatementGate.false_of_allowed_list :
    ∀ {N q a m X : ℕ} {ok : ℕ → Prop} {H : List ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N =
    q ^ a * m ^ 2 → ¬q ∣ m → 100 < q → (∀ p ∈ Nat.primeFactors N, p ≠ q → ok p) → (List.Nodup H ∧
    ∀ x ∈ H, 2 ≤ x ∧ x ≤ X) → (∀ (p : ℕ), _root_.Nat.Prime p → p ≤ X → ok p → p ∈ H) → Finset.card
    (Nat.primeFactors N) - 1 ≤ List.length H → 100 * List.prod H < 2 * 99 * List.prod (List.map
    (fun x => x - 1) H) → False :=
  @OddPerfect.false_of_allowed_list

theorem StatementGate.false_of_two_small :
    ∀ {N q a m X c s1 s2 : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣
    m → 100 < q → 2 ≤ s1 → s1 < s2 → s2 < X → (∀ p ∈ Nat.primeFactors N, p ≠ q → p = s1 ∨ p = s2 ∨
    X ≤ p) → Finset.card (Nat.primeFactors N) - 1 ≤ c + 2 → 100 * s1 * s2 * X ^ c < 2 * 99 * (s1 -
    1) * (s2 - 1) * (X - 1) ^ c → False :=
  @OddPerfect.false_of_two_small

theorem StatementGate.false_of_index_271 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime 271 → 271 ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p =
    271 - 1) → ¬271 ∣ a + 1 → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) /
    q ^ a))) ≤ 5 → 10 ^ 1000 < q → False :=
  @OddPerfect.false_of_index_271

theorem StatementGate.ordinary_small_of_index_223_three :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime 223 → 223 ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p =
    223 - 1) → ¬223 ∣ a + 1 → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) /
    q ^ a))) ≤ 5 → 10 ^ 900 < q → 3 ∣ N → ∀ p ∈ Nat.primeFactors N, p ≠ q → p = 3 ∨ p = 223 ∨ 2000
    ≤ p :=
  @OddPerfect.ordinary_small_of_index_223_three

theorem StatementGate.exists_receivers_of_common_index :
    ∀ {N q a m l k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p +
    1) → 1 ≤ k → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ k
    → ∃ R, Finset.card R ≤ k ∧ (∀ r ∈ R, _root_.Nat.Prime r ∧ r ≠ l) ∧ ∀ p ∈ Nat.primeFactors N, p
    ≠ q → ∀ (s : ℕ), _root_.Nat.Prime s → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R :=
  @OddPerfect.exists_receivers_of_common_index

theorem StatementGate.prod_ordinary_tail_le_of_common_index :
    ∀ {N q a m l k B : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → l ≠ q → l < 286 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 1 ≤ k → Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ k → 20 * k ≤ l - 2 → l ≤ B → k * 2 < B - 1 →
    ∏ p ∈ Nat.primeFactors N with p ≠ q ∧ B < p, (p : ℚ) / ((p : ℚ) - 1) ≤
      1 / (1 - ((k * 2 : ℕ) : ℚ) / ((B : ℚ) - 1)) :=
  @OddPerfect.prod_ordinary_tail_le_of_common_index

theorem StatementGate.exists_receivers_of_common_index_of_special_mod_ne_one :
    ∀ {N q a m l k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → l ≠ q → q % l ≠ 1 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^
    2) / q ^ a))) ≤ k → ∃ R, Finset.card R + 1 ≤ k ∧ (∀ r ∈ R, _root_.Nat.Prime r ∧ r ≠ l) ∧ ∀ p ∈
    Nat.primeFactors N, p ≠ q → ∀ (s : ℕ), _root_.Nat.Prime s → s ∣ ∑ i ∈ Finset.range l, p ^ i →
    s = l ∨ s ∈ R :=
  @OddPerfect.exists_receivers_of_common_index_of_special_mod_ne_one

theorem StatementGate.two_mul_add_one_le_special_of_mod_one :
    ∀ {N q l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime l → l ≠ 2 → q % l = 1 → 2 * l + 1 ≤ q :=
  @OddPerfect.two_mul_add_one_le_special_of_mod_one

theorem StatementGate.three_mem_primeFactors_of_special_five :
    ∀ {N : ℕ}, _root_.OddPerfect N → Odd ((Nat.factorization N) 5) → 3 ∈ Nat.primeFactors N :=
  @OddPerfect.three_mem_primeFactors_of_special_five

theorem StatementGate.thirteen_le_special_of_ne_five :
    ∀ {N q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) → q ≠ 5
    → 13 ≤ q :=
  @OddPerfect.thirteen_le_special_of_ne_five

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_179 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 179 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_179

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_223 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 223 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_223

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_263 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 263 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_263

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_271 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 271 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_271

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_range :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 137 ≤ l → l ≤ 331 → l ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_range

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l =
    179 ∨ l = 263 ∨ l = 271 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1)
    → 8 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_223 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = 223 - 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_223

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_equal_exponents_of_index_le_331 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → l ≤ 331 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization
    N) p = l - 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^
    a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_equal_exponents_of_index_le_331

theorem StatementGate.index_gt_and_special_gt_of_small_eulerIndex :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → (∀ p ∈ Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l -
    1) → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ 5 → 331 <
    l ∧ 221 < a :=
  @OddPerfect.index_gt_and_special_gt_of_small_eulerIndex

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_127 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 127 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_127

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_131 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 131 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_131

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_139 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 139 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_139

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_151 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 151 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_151

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_163 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 163 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_163

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_167 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 167 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_167

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_191 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 191 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_191

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_199 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 199 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_199

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_227 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 227 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_227

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_239 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 239 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_239

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_251 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 251 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_251

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_283 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 283 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_283

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_mem :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [127, 139, 151, 163, 167, 179, 191, 199, 223, 227, 239, 251, 263, 271, 283] → (∀ p ∈
    Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_mem

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [167, 179, 191, 239, 251, 263, 271] → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 8 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_mod_four :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l % 4 = 3 → 127 ≤ l → l ≤ 283 → l ≠ 131 ∧ l ≠ 211 → (∀ p ∈
    Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_mod_four

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_127 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 127 ≤ l → l ≤ 331 → l ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_127

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [127, 139, 151, 163, 167, 179, 191, 199, 223, 227, 239, 251, 263, 271, 283] → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem

/-! ## Common index primes from 23 to 331, component bound for two even exponents -/

theorem StatementGate.exists_receivers_of_common_index_of_special_eq :
    ∀ {N q a m l k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l = q → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p +
    1) → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ k → ∃ R,
    Finset.card R ≤ k ∧ (∀ r ∈ R, _root_.Nat.Prime r ∧ r ≠ l) ∧ ∀ p ∈ Nat.primeFactors N, p ≠ q →
    ∀ (s : ℕ), _root_.Nat.Prime s → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R :=
  @OddPerfect.exists_receivers_of_common_index_of_special_eq

theorem StatementGate.mem_primeFactors_of_dvd_special_succ :
    ∀ {N q p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd ((Nat.factorization N) q) →
    _root_.Nat.Prime p → p ≠ 2 → p ∣ q + 1 → p ∈ Nat.primeFactors N ∧ p ≠ q :=
  @OddPerfect.mem_primeFactors_of_dvd_special_succ

theorem StatementGate.ne_special_of_mod_four_eq_three :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l %
    4 = 3 → l ≠ q :=
  @OddPerfect.ne_special_of_mod_four_eq_three

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_23 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 23 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_23

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 29 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 29 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_ne

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 29 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 29 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_29 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 29 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_29

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_31 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 31 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_31

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 37 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 37 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 37 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 37 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_37 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 37 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_37

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 41 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 41 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 41 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 41 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_41 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 41 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_41

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_43 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 43 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_43

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_47 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 47 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_47

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 53 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 53 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 53 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 53 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_53 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 53 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_53

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_59 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 59 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_59

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_61_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 61 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 61 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_61_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_61_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 61 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 61 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_61_of_eq

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_61 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 61 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_61

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_67 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 67 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_67

theorem StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_71 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 71 ∣ (Nat.factorization N) p + 1) → 5 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_71

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_73_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 73 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 73 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_73_of_ne

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_73_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 73 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 73 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_73_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_73 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 73 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_73

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_79 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 79 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_79

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_83 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 83 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_83

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 89 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 89 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 89 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 89 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_89 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 89 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_89

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_97_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 97 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 97 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_97_of_ne

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 97 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 97 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_97 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 97 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_97

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 101 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 101 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 101 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 101 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_101 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 101 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_101

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_103 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 103 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_103

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_107 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 107 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_107

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_109_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 109 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 109 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_109_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_109_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 109 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 109 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_109_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_109 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 109 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_109

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 113 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 113 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 113 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 113 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_113 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 113 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_113

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 137 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 137 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 137 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 137 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_137 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 137 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_137

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 149 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 149 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne

theorem StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 149 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 149 ∣ (Nat.factorization N) p + 1) → 5 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq

theorem StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_149 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 149 ∣ (Nat.factorization N) p + 1) → 5 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_149

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_151 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 151 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_151

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_157_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 157 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 157 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_157_of_ne

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_157_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 157 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 157 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_157_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_157 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 157 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_157

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 173 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 173 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 173 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 173 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_eq

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_173 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 173 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_173

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_181_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 181 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 181 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_181_of_ne

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_181_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 181 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 181 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_181_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_181 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 181 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_181

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_193_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 193 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 193 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_193_of_ne

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_193_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 193 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 193 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_193_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_193 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 193 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_193

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_197_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 197 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 197 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_197_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_197_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 197 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 197 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_197_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_197 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 197 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_197

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 229 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 229 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 229 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 229 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_229 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 229 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_229

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 233 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 233 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 233 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 233 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_233 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 233 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_233

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_241_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 241 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 241 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_241_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_241_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 241 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 241 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_241_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_241 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 241 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_241

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_257_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 257 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 257 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_257_of_ne

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_257_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 257 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 257 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_257_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_257 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 257 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_257

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_269_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 269 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 269 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_269_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_269_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 269 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 269 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_269_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_269 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 269 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_269

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_277_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 277 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 277 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_277_of_ne

theorem StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_277_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 277 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 277 ∣ (Nat.factorization N) p + 1) → 9 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_277_of_eq

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_277 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 277 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_277

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 281 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 281 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne

theorem StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 281 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 281 ∣ (Nat.factorization N) p + 1) → 9 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_eq

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_281 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 281 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_281

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 293 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 293 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 293 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 293 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_293 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 293 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_293

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_307 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 307 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_307

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_311 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 311 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_311

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 313 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 313 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 313 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 313 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_313 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 313 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_313

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_317_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 317 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 317 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_317_of_ne

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_317_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 317 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 317 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_317_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_317 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 317 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_317

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_331 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 331 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_331

theorem StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 23 ≤ l → l ≤ 331 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 5 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 23 ≤ l → l ≤ 331 → l ∉ [71, 149] → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_ne :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 23 ≤ l → l ≤ 331 → l ∉ [71] → l ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q →
    l ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 37 ≤ l → l ≤ 331 → l ∉ [53, 61, 71, 97, 131, 149, 211, 293] → (∀ p ∈
    Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 29 ≤ l → l ≤ 331 → l ∉ [31, 61, 71, 131, 211] → l ≠ q → (∀ p ∈
    Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [67, 79, 151, 167, 173, 179, 191, 239, 251, 263, 271, 277, 281, 307, 311, 331] → (∀ p ∈
    Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail_of_ne :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [67, 79, 89, 109, 151, 167, 173, 179, 191, 197, 233, 239, 241, 251, 263, 269, 271, 277, 281,
    307, 311, 331] → l ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) →
    8 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_ge_37 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 37 ≤ l → l ≤ 331 → l ∉ [53, 61, 71, 97, 131, 149, 211, 293] → (∀ p ∈
    Nat.primeFactors N, p ≠ q → (Nat.factorization N) p = l - 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_ge_37

theorem StatementGate.component_lt_mul_of_even_pair :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → Even ((Nat.factorization N) p) → Even ((Nat.factorization N) q) → p ^
    (Nat.factorization N) p < (p - 1) * (N / (q ^ (Nat.factorization N) q * p ^ (Nat.factorization
    N) p)) * (ArithmeticFunction.sigma 1) (N / (q ^ (Nat.factorization N) q * p ^
    (Nat.factorization N) p)) :=
  @OddPerfect.component_lt_mul_of_even_pair

theorem StatementGate.component_lt_four_mul_pow_four_of_even_pair :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → Even ((Nat.factorization N) p) → Even ((Nat.factorization N) q) → p ^
    (Nat.factorization N) p < 4 * (N / (q ^ (Nat.factorization N) q * p ^ (Nat.factorization N)
    p)) ^ 4 :=
  @OddPerfect.component_lt_four_mul_pow_four_of_even_pair

/-! ## Support transfer, common index six without exception, receiver count, component cut -/

theorem StatementGate.pow_factorization_dvd_half_sigma_special :
    ∀ {N q a m p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime p → p ∣ m → ¬p ∣ (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → p ^
    (Nat.factorization N) p ∣ (ArithmeticFunction.sigma 1) (q ^ a) / 2 :=
  @OddPerfect.pow_factorization_dvd_half_sigma_special

theorem StatementGate.prod_pow_factorization_dvd_half_sigma_special :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → ∏ p ∈
    Nat.primeFactors m \ Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)), p ^
    (Nat.factorization N) p ∣ (ArithmeticFunction.sigma 1) (q ^ a) / 2 :=
  @OddPerfect.prod_pow_factorization_dvd_half_sigma_special

theorem StatementGate.card_primeFactors_le_eulerIndex_add_half_sigma :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    Finset.card (Nat.primeFactors N) ≤ 1 + Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) + Finset.card ({p ∈ Nat.primeFactors
    ((ArithmeticFunction.sigma 1) (q ^ a) / 2) | Even ((Nat.factorization
    ((ArithmeticFunction.sigma 1) (q ^ a) / 2)) p)}) :=
  @OddPerfect.card_primeFactors_le_eulerIndex_add_half_sigma

theorem StatementGate.primeFactors_eulerIndex_eq_of_half_sigma_lt :
    ∀ {N q a m E : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀
    p ∈ Nat.primeFactors N, p ≠ q → E ≤ (Nat.factorization N) p) → (ArithmeticFunction.sigma 1) (q
    ^ a) / 2 < 3 ^ E → Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) =
    Nat.primeFactors m :=
  @OddPerfect.primeFactors_eulerIndex_eq_of_half_sigma_lt

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_half_sigma_lt :
    ∀ {N q a m E : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀
    p ∈ Nat.primeFactors N, p ≠ q → E ≤ (Nat.factorization N) p) → (ArithmeticFunction.sigma 1) (q
    ^ a) / 2 < 3 ^ E → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q
    ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_half_sigma_lt

theorem StatementGate.primeFactors_eulerIndex_eq_of_special_five_one :
    ∀ {N m : ℕ}, _root_.OddPerfect N → N = 5 ^ 1 * m ^ 2 → ¬5 ∣ m → Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / 5 ^ 1)) = Nat.primeFactors m :=
  @OddPerfect.primeFactors_eulerIndex_eq_of_special_five_one

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_special_five_one :
    ∀ {N m : ℕ}, _root_.OddPerfect N → N = 5 ^ 1 * m ^ 2 → ¬5 ∣ m → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / 5 ^ 1))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_five_one

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_rows_thirteen :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 3 ∣
    (Nat.factorization N) 13 + 1 → 5 ∣ (Nat.factorization N) 131 + 1 → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_rows_thirteen

theorem StatementGate.seventeen_not_mem_primeFactors_of_common_index_71 :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 5 ^ a * m ^ 2 → ¬5 ∣ m → a ≠ 1 → (∀ p ∈
    Nat.primeFactors N, p ≠ 5 → 71 ∣ (Nat.factorization N) p + 1) → 17 ∉ Nat.primeFactors N :=
  @OddPerfect.seventeen_not_mem_primeFactors_of_common_index_71

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_71 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 71 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_71

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 149 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 149 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_149 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 149 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_149

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_le_331 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 23 ≤ l → l ≤ 331 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_le_331

theorem StatementGate.succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [61, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] → l ≠ q → (∀ p ∈
    Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → l + 1 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne

theorem StatementGate.succ_le_card_primeFactors_eulerIndex_of_common_index_of_count :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [71, 79, 83, 103, 107, 127, 131] → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization
    N) p + 1) → l + 1 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^
    a))) :=
  @OddPerfect.succ_le_card_primeFactors_eulerIndex_of_common_index_of_count

theorem StatementGate.lt_cube_of_coprime_cut :
    ∀ {N A X Y : ℕ}, _root_.OddPerfect N → N = A * (X * Y) → Nat.Coprime A (X * Y) → Nat.Coprime X
    Y → 1 < X → 1 < Y → Even ((ArithmeticFunction.sigma 1) A) → Nat.Coprime X
    ((ArithmeticFunction.sigma 1) X) → Nat.Coprime Y ((ArithmeticFunction.sigma 1) Y) →
    Nat.Coprime X ((ArithmeticFunction.sigma 1) Y) → N < A ^ 3 :=
  @OddPerfect.lt_cube_of_coprime_cut

theorem StatementGate.lt_complement_cube_of_mod_four_eq_three_pair :
    ∀ {N p r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime r → p ∣ N → r ∣ N →
    p ≠ r → p % 4 = 3 → r % 4 = 3 → N < (N / (r ^ (Nat.factorization N) r * p ^ (Nat.factorization
    N) p)) ^ 3 :=
  @OddPerfect.lt_complement_cube_of_mod_four_eq_three_pair

theorem StatementGate.lt_fifty_four_mul_pow_five_of_even_pair :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → Even ((Nat.factorization N) p) → Even ((Nat.factorization N) q) → N < 54 * (N / (q ^
    (Nat.factorization N) q * p ^ (Nat.factorization N) p)) ^ 5 :=
  @OddPerfect.lt_fifty_four_mul_pow_five_of_even_pair

theorem StatementGate.lt_complement_cube_of_square_pair :
    ∀ {N p q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → _root_.Nat.Prime q → p ∣ N → q ∣ N →
    p ≠ q → (Nat.factorization N) p = 2 → (Nat.factorization N) q = 2 → N < (N / (q ^
    (Nat.factorization N) q * p ^ (Nat.factorization N) p)) ^ 3 :=
  @OddPerfect.lt_complement_cube_of_square_pair

/-! ## Three prime Euler index, common index summaries from the count, ordinary cut -/

theorem StatementGate.not_two_rows_supported_of_mod_four :
    ∀ {x y z ex ey : ℕ}, _root_.Nat.Prime x → _root_.Nat.Prime y → _root_.Nat.Prime z → x ≠ y → x
    % 4 = 3 → y % 4 = 3 → z % 4 = 3 → Even ex → ex ≠ 0 → Even ey → ey ≠ 0 → (∀ (r : ℕ),
    _root_.Nat.Prime r → r ∣ (ArithmeticFunction.sigma 1) (x ^ ex) → r = x ∨ r = y ∨ r = z) → (∀
    (r : ℕ), _root_.Nat.Prime r → r ∣ (ArithmeticFunction.sigma 1) (y ^ ey) → r = x ∨ r = y ∨ r =
    z) → False :=
  @OddPerfect.not_two_rows_supported_of_mod_four

theorem StatementGate.five_le_special_exponent_of_three_primeFactors_mod_four :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) = 3 → (∀ p ∈
    Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)), p % 4 = 3) → 5 ≤ a :=
  @OddPerfect.five_le_special_exponent_of_three_primeFactors_mod_four

theorem StatementGate.exists_mod_four_eq_one_of_three_primeFactors :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) = 3 → a < 5 → ∃
    p ∈ Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)), p % 4 = 1 :=
  @OddPerfect.exists_mod_four_eq_one_of_three_primeFactors

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37_of_count :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 37 ≤ l → l ≤ 331 → l ∉ [53, 97, 149, 211, 293] → (∀ p ∈ Nat.primeFactors
    N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37_of_count

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_of_count
    : ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 29 ≤ l → l ≤ 331 → l ∉ [31, 211] → l ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠
    q → l ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_of_count

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_count :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [67, 71, 73, 79, 83, 103, 107, 127, 131, 151, 167, 173, 179, 191, 239, 251, 263, 271, 277,
    281, 307, 311, 331] → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 8
    ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_count

theorem StatementGate.pow_le_of_common_index_of_count_of_ne :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [61, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] → l ≠ q → (∀ p ∈
    Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) →
    (2 * l + 1) ^ (l * (l - 1)) ≤ N :=
  @OddPerfect.pow_le_of_common_index_of_count_of_ne

theorem StatementGate.not_coprime_sigma_of_special_five_one :
    ∀ {N m U V : ℕ}, _root_.OddPerfect N → N = 5 ^ 1 * m ^ 2 → ¬5 ∣ m → m ^ 2 = U * V →
    Nat.Coprime U V → 1 < U → 1 < V → ¬Nat.Coprime U ((ArithmeticFunction.sigma 1) V) :=
  @OddPerfect.not_coprime_sigma_of_special_five_one

/-! ## Large common index primes without a table, valuation debit, odd valuations -/

theorem StatementGate.primeFactors_eulerIndex_eq_of_odd_factorization_half_sigma :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors ((ArithmeticFunction.sigma 1) (q ^ a) / 2), Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1) (q ^ a) / 2)) p)) → Nat.primeFactors ((ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ a)) = Nat.primeFactors m :=
  @OddPerfect.primeFactors_eulerIndex_eq_of_odd_factorization_half_sigma

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_odd_factorization_half_sigma :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors ((ArithmeticFunction.sigma 1) (q ^ a) / 2), Odd ((Nat.factorization
    ((ArithmeticFunction.sigma 1) (q ^ a) / 2)) p)) → 6 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_odd_factorization_half_sigma

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_squarefree_half_sigma :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    Squarefree ((ArithmeticFunction.sigma 1) (q ^ a) / 2) → 6 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_squarefree_half_sigma

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_special_exponent_one_of_squarefree :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 1 * m ^ 2 → ¬q ∣ m →
    Squarefree ((q + 1) / 2) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^
    2) / q ^ 1))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_exponent_one_of_squarefree

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_special_thirteen_one :
    ∀ {N m : ℕ}, _root_.OddPerfect N → N = 13 ^ 1 * m ^ 2 → ¬13 ∣ m → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / 13 ^ 1))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_thirteen_one

theorem StatementGate.le_of_prime_dvd_row :
    ∀ {l p : ℕ}, _root_.Nat.Prime l → _root_.Nat.Prime p → l ∣ ∑ i ∈ Finset.range l, p ^ i →
    l ≤ p :=
  @OddPerfect.le_of_prime_dvd_row

theorem StatementGate.card_shell_le_general :
    ∀ {l w D t T : ℕ}, _root_.Nat.Prime l → l ≠ 2 → ∀ (R P : Finset ℕ), (∀ r ∈ R, _root_.Nat.Prime
    r ∧ r ≠ l) → Finset.card R ≤ w → 1 ≤ w → 1 ≤ D → 2 * D * w ≤ l - 2 → l < Nat.choose (t + 1 +
    D) D → 1 ≤ T → (∀ p ∈ P, _root_.Nat.Prime p ∧ T < p ∧ p ≤ T ^ 2 ∧ ∀ (s : ℕ), _root_.Nat.Prime
    s → s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) → Finset.card P ≤ w * t :=
  @OddPerfect.card_shell_le_general

theorem StatementGate.card_head_le :
    ∀ {l w D t B : ℕ}, _root_.Nat.Prime l → l ≠ 2 → ∀ (R P : Finset ℕ), (∀ r ∈ R, _root_.Nat.Prime
    r ∧ r ≠ l) → Finset.card R ≤ w → 1 ≤ w → 1 ≤ D → B ^ (D * w) ≤ 3 ^ (l - 2) → l < Nat.choose (t
    + 1 + D) D → (∀ p ∈ P, _root_.Nat.Prime p ∧ 3 ≤ p ∧ p ≤ B ∧ ∀ (s : ℕ), _root_.Nat.Prime s → s
    ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) → Finset.card P ≤ w * t :=
  @OddPerfect.card_head_le

theorem StatementGate.false_of_receivers_of_head_tail :
    ∀ {N q a m l w D : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → l ≠ 2 → ∀ (R : Finset ℕ), (∀ r ∈ R, _root_.Nat.Prime r ∧ r ≠ l) →
    Finset.card R ≤ w → 1 ≤ w → w ≤ 2 → 1 ≤ D → 4 * D * w ≤ l - 2 → l < Nat.choose (1 + 1 + D) D →
    (∀ p ∈ Nat.primeFactors N, p ≠ q → ∀ (s : ℕ), _root_.Nat.Prime s → s ∣ ∑ i ∈ Finset.range l, p
    ^ i → s = l ∨ s ∈ R) → (w = 2 → 27 ≤ q) → False :=
  @OddPerfect.false_of_receivers_of_head_tail

theorem StatementGate.dvd_eulerIndex_of_common_index :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 37 ≤ l → l ≠ q → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → l ∣ (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) :=
  @OddPerfect.dvd_eulerIndex_of_common_index

theorem StatementGate.three_le_card_primeFactors_eulerIndex_of_common_index_of_ge_137 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 137 ≤ l → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p
    + 1) → 3 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.three_le_card_primeFactors_eulerIndex_of_common_index_of_ge_137

theorem StatementGate.four_le_card_primeFactors_eulerIndex_of_common_index_of_special_mod_ne_one :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 137 ≤ l → l ≠ q → q % l ≠ 1 → 29 ≤ q → (∀ p ∈ Nat.primeFactors N, p ≠ q →
    l ∣ (Nat.factorization N) p + 1) → 4 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.four_le_card_primeFactors_eulerIndex_of_common_index_of_special_mod_ne_one

theorem StatementGate.factorization_pow_sub_one_le :
    ∀ {p q n : ℕ}, _root_.Nat.Prime p → p ≠ 2 → ¬p ∣ q → n ≠ 0 → (Nat.factorization (q ^ n - 1)) p
    ≤ (Nat.factorization (q ^ (p - 1) - 1)) p + (Nat.factorization n) p :=
  @OddPerfect.factorization_pow_sub_one_le

theorem StatementGate.pow_dvd_special_pow_pred_sub_one_of_not_dvd_eulerIndex :
    ∀ {N q a m p k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime p → p ∣ m → ¬p ∣ (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ k → p ^
    ((Nat.factorization N) p - k) ∣ q ^ (p - 1) - 1 :=
  @OddPerfect.pow_dvd_special_pow_pred_sub_one_of_not_dvd_eulerIndex

theorem StatementGate.pow_lt_special_pow_pred_of_not_dvd_eulerIndex :
    ∀ {N q a m p k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime p → p ∣ m → ¬p ∣ (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ k → p ^
    ((Nat.factorization N) p - k) < q ^ (p - 1) :=
  @OddPerfect.pow_lt_special_pow_pred_of_not_dvd_eulerIndex

theorem StatementGate.dvd_eulerIndex_of_special_pow_pred_le :
    ∀ {N q a m p k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime p → p ∣ m → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^
    2) / q ^ a))) ≤ k → q ^ (p - 1) ≤ p ^ ((Nat.factorization N) p - k) → p ∣
    (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) :=
  @OddPerfect.dvd_eulerIndex_of_special_pow_pred_le

theorem StatementGate.four_le_card_primeFactors_eulerIndex_of_common_index_of_mod_ne_one :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 137 ≤ l → l ≠ q → q % l ≠ 1 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 4 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.four_le_card_primeFactors_eulerIndex_of_common_index_of_mod_ne_one

theorem StatementGate.four_le_card_primeFactors_eulerIndex_of_common_index_of_special_lt :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 137 ≤ l → q < l → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 4 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.four_le_card_primeFactors_eulerIndex_of_common_index_of_special_lt

/-! ## Common index primes from 337: bound six under a size condition on q -/

theorem StatementGate.card_head_le_of_receivers :
    ∀ {N q l w D : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → l ≠ 2 → ∀ (R : Finset ℕ), (∀ r ∈
    R, _root_.Nat.Prime r ∧ r ≠ l) → Finset.card R ≤ w → 1 ≤ w → 1 ≤ D → 4 * D * w ≤ l - 2 → l <
    Nat.choose (1 + 1 + D) D → (∀ p ∈ Nat.primeFactors N, p ≠ q → ∀ (s : ℕ), _root_.Nat.Prime s →
    s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) → Finset.card ({p ∈ Nat.primeFactors N | p ≠
    q ∧ p ≤ 81}) ≤ w :=
  @OddPerfect.card_head_le_of_receivers

theorem StatementGate.pow_le_pow_of_ge_337 :
    ∀ {l : ℕ}, 337 ≤ l → l ^ 78 ≤ 79 ^ (l - 6) :=
  @OddPerfect.pow_le_pow_of_ge_337

theorem StatementGate.dvd_eulerIndex_of_common_index_of_le_81 :
    ∀ {N q a m l p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p
    + 1) → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ 5 → q ^
    78 ≤ 79 ^ (l - 6) → p ∈ Nat.primeFactors N → p ≠ q → p ≤ 81 → p ∣ (ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a) :=
  @OddPerfect.dvd_eulerIndex_of_common_index_of_le_81

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_small :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → q ^ 78 ≤ 79 ^ (l - 6) → q ≠ 5 → q ≠ 17 → (∀ p ∈
    Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_small

theorem StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_of_special_small :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → q ^ 78 ≤ 79 ^ (l - 6) → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 5 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_of_special_small

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_eq_of_ge_337 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → l = q → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_eq_of_ge_337

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → q < l → q ≠ 5 → q ≠ 17 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337

theorem StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → q < l → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 5 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337

theorem StatementGate.pow_lt_special_pow_of_card_le_five :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → q ≠ 5 → q ≠ 17 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^
    2) / q ^ a))) ≤ 5 → 79 ^ (l - 6) < q ^ 78 :=
  @OddPerfect.pow_lt_special_pow_of_card_le_five

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_five :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → q = 5 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_five

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_seventeen :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → q = 17 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_seventeen

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_small :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → q ^ 78 ≤ 79 ^ (l - 6) → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_small

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_lt :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → q < l → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_lt

theorem StatementGate.pow_lt_special_pow_of_common_index_of_card_le_five :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p
    + 1) → Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) ≤ 5 → 79
    ^ (l - 6) < q ^ 78 :=
  @OddPerfect.pow_lt_special_pow_of_common_index_of_card_le_five

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_small_of_ge_23 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 23 ≤ l → q ^ 78 ≤ 79 ^ (l - 6) ∨ l ≤ 331 → (∀ p ∈ Nat.primeFactors N, p ≠
    q → l ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_small_of_ge_23

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_le :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 23 ≤ l → q ≤ l → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 6 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_le

/-! ## Common index primes: bounds from forced mandatory primes -/

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_211 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 211 ∣ (Nat.factorization N) p + 1) → 6 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_211

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 29 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 29 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_29 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 29 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_29

theorem StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 37 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 37 ∣ (Nat.factorization N) p + 1) → 9 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 41 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 41 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 41 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 41 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_41 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 41 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_41

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 53 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 53 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 53 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 53 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_53 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 53 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_53

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 89 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 89 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_89 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 89 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_89

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 97 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 97 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_97 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 97 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_97

theorem StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 113 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 113 ∣ (Nat.factorization N) p + 1) → 9 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq

theorem StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_113 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 113 ∣ (Nat.factorization N) p + 1) → 9 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_113

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_139 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 139 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_139

theorem StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 173 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 173 ∣ (Nat.factorization N) p + 1) → 9 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_211 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 211 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_211

theorem StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 233 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 233 ∣ (Nat.factorization N) p + 1) → 9 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 233 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 233 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_233 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 233 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_233

theorem StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 281 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 281 ∣ (Nat.factorization N) p + 1) → 9 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne

theorem StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_281 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 281 ∣ (Nat.factorization N) p + 1) → 9 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_281

theorem StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 293 ≠
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 293 ∣ (Nat.factorization N) p + 1) → 9 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → 293 =
    q → (∀ p ∈ Nat.primeFactors N, p ≠ q → 293 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_293 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 293 ∣ (Nat.factorization N) p + 1) → 8 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_293

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_le_331 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 29 ≤ l → l ≤ 331 → l ≠ 31 → (l = 149 → q ≠ 149) → (∀ p ∈ Nat.primeFactors
    N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_le_331

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_forced :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [41, 67, 71, 73, 79, 83, 89, 97, 103, 107, 113, 127, 131, 139, 151, 167, 173, 179, 191, 233,
    239, 251, 263, 271, 277, 281, 293, 307, 311, 331] → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 8 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_forced

/-! ## Roots of q + 1: cost of absence, counting certificates; component layers -/

theorem StatementGate.factorization_pow_two_mul_sub_one_of_dvd_succ :
    ∀ {q r n : ℕ}, _root_.Nat.Prime r → r ≠ 2 → r ∣ q + 1 → n ≠ 0 → (Nat.factorization (q ^ (2 *
    n) - 1)) r = (Nat.factorization (q + 1)) r + (Nat.factorization n) r :=
  @OddPerfect.factorization_pow_two_mul_sub_one_of_dvd_succ

theorem StatementGate.sum_two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex :
    ∀ {N q a m : ℕ} {T : Finset ℕ} {c : ℕ → ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^
    a * m ^ 2 → ¬q ∣ m → (∀ r ∈ T, _root_.Nat.Prime r ∧ r ≠ 2 ∧ r ∣ q + 1 ∧ ¬r ^ (c r + 1) ∣ q + 1
    ∧ ¬r ∣ (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) → ∑ r ∈ T, 2 * ((Nat.factorization N) r -
    c r) ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.sum_two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex

theorem StatementGate.two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex :
    ∀ {N q a m r c : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → r ≠ 2 → r ∣ q + 1 → ¬r ^ (c + 1) ∣ q + 1 → ¬r ∣ (ArithmeticFunction.sigma
    1 (m ^ 2) / q ^ a) → 2 * ((Nat.factorization N) r - c) ≤ Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex

theorem StatementGate.sum_two_mul_sub_le_card_of_not_dvd_eulerIndex :
    ∀ {N q a m : ℕ} {T : Finset ℕ} {c : ℕ → ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^
    a * m ^ 2 → ¬q ∣ m → (∀ p ∈ T, _root_.Nat.Prime p ∧ p ∣ m ∧ ¬p ∣ q - 1 ∧ ¬p ^ (c p + 1) ∣ q ^
    (p - 1) - 1 ∧ ¬p ∣ (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) → ∑ p ∈ T, 2 *
    ((Nat.factorization N) p - c p) ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.sum_two_mul_sub_le_card_of_not_dvd_eulerIndex

theorem StatementGate.dvd_eulerIndex_of_dvd_succ_of_card_lt :
    ∀ {N q a m r c : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → r ≠ 2 → r ∣ q + 1 → ¬r ^ (c + 1) ∣ q + 1 → Finset.card (Nat.primeFactors
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) < 2 * ((Nat.factorization N) r - c) → r ∣
    (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) :=
  @OddPerfect.dvd_eulerIndex_of_dvd_succ_of_card_lt

theorem StatementGate.add_card_le_card_primeFactors_eulerIndex_of_roots :
    ∀ {N q a m B : ℕ} {S T : Finset ℕ} {c : ℕ → ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N =
    q ^ a * m ^ 2 → ¬q ∣ m → S ⊆ Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) →
    B ≤ Finset.card S → Disjoint S T → (∀ r ∈ T, _root_.Nat.Prime r ∧ r ≠ 2 ∧ r ∣ q + 1 ∧ ¬r ^ (c
    r + 1) ∣ q + 1 ∧ B + Finset.card T ≤ 2 * ((Nat.factorization N) r - c r)) → B + Finset.card T
    ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.add_card_le_card_primeFactors_eulerIndex_of_roots

theorem StatementGate.two_mul_sub_le_card_of_common_index_of_dvd_succ :
    ∀ {N q a m l r c : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → r ≠ 2 → r ∣ q + 1 → ¬r ^ (c + 1) ∣ q + 1 → l ∣ (Nat.factorization N) r +
    1 → ¬r ∣ (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → 2 * (l - 1 - c) ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.two_mul_sub_le_card_of_common_index_of_dvd_succ

theorem StatementGate.add_card_le_card_primeFactors_eulerIndex_of_common_index_of_roots :
    ∀ {N q a m l B : ℕ} {S T : Finset ℕ} {c : ℕ → ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N
    = q ^ a * m ^ 2 → ¬q ∣ m → S ⊆ Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))
    → B ≤ Finset.card S → Disjoint S T → (∀ r ∈ T, _root_.Nat.Prime r ∧ r ≠ 2 ∧ r ∣ q + 1 ∧ ¬r ^
    (c r + 1) ∣ q + 1 ∧ l ∣ (Nat.factorization N) r + 1 ∧ B + Finset.card T ≤ 2 * (l - 1 - c r)) →
    B + Finset.card T ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^
    a))) :=
  @OddPerfect.add_card_le_card_primeFactors_eulerIndex_of_common_index_of_roots

theorem StatementGate.card_filter_eulerIndex_le_special_exponent_of_common_index :
    ∀ {l N q a m : ℕ}, _root_.Nat.Prime l → _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a *
    m ^ 2 → ¬q ∣ m → l = q → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) →
    Finset.card ({r ∈ Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) | r % l =
    1}) ≤ a :=
  @OddPerfect.card_filter_eulerIndex_le_special_exponent_of_common_index

theorem StatementGate.le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem :
    ∀ {N q a m l K : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    (l, K) ∈ [(61, 64), (73, 11), (89, 77), (97, 101), (101, 107), (109, 101), (113, 118), (149,
    8)] → l = q → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → K ≤
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem

theorem StatementGate.le_special_exponent_of_common_index_of_special_of_mem :
    ∀ {N q a m l A : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    (l, A) ∈ [(61, 65), (73, 13), (89, 77), (97, 101), (101, 105), (109, 101), (113, 117), (149,
    9)] → l = q → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → A ≤ a :=
  @OddPerfect.le_special_exponent_of_common_index_of_special_of_mem

theorem StatementGate.le_card_primeFactors_eulerIndex_of_common_index_113_of_ne :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → q ≠
    113 → (∀ p ∈ Nat.primeFactors N, p ≠ q → 113 ∣ (Nat.factorization N) p + 1) → 115 ≤
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.le_card_primeFactors_eulerIndex_of_common_index_113_of_ne

theorem StatementGate.add_two_le_card_primeFactors_eulerIndex_of_count_of_special_five :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [61, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] → q = 5 → (∀ p ∈
    Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → l + 2 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.add_two_le_card_primeFactors_eulerIndex_of_count_of_special_five

theorem StatementGate.le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots :
    ∀ {N q a m l K : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    (l, K) ∈ [(61, 62), (73, 11), (89, 77), (97, 98), (101, 102), (109, 101), (113, 115)] → (∀ p ∈
    Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → K ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_149 :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → (∀ p
    ∈ Nat.primeFactors N, p ≠ q → 149 ∣ (Nat.factorization N) p + 1) → 7 ≤ Finset.card
    (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_149

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_31 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 29 ≤ l → l ≤ 331 → l ≠ 31 → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣
    (Nat.factorization N) p + 1) → 7 ≤ Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1
    (m ^ 2) / q ^ a))) :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_31

theorem StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m → l ∈
    [61, 101, 109] → (∀ p ∈ Nat.primeFactors N, p ≠ q → l ∣ (Nat.factorization N) p + 1) → 8 ≤
    Finset.card (Nat.primeFactors ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a))) :=
  @OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots

theorem StatementGate.lt_mul_gcd_sigma_of_layers :
    ∀ {N A : ℕ} {Bs : List ℕ}, _root_.OddPerfect N → N = A * List.prod Bs → (∀ B ∈ Bs, Nat.Coprime
    A B) → List.Pairwise Nat.Coprime Bs → (∀ B ∈ Bs, 1 < B) → Even ((ArithmeticFunction.sigma 1)
    A) → List.Pairwise (fun X Y => Nat.Coprime X ((ArithmeticFunction.sigma 1) Y)) Bs → ∀ B ∈ Bs,
    B < A * Nat.gcd B ((ArithmeticFunction.sigma 1) B) :=
  @OddPerfect.lt_mul_gcd_sigma_of_layers

theorem StatementGate.lt_pow_succ_length_mul_prod_gcd_of_layers :
    ∀ {N A : ℕ} {Bs : List ℕ}, _root_.OddPerfect N → N = A * List.prod Bs → Bs ≠ [] → (∀ B ∈ Bs,
    Nat.Coprime A B) → List.Pairwise Nat.Coprime Bs → (∀ B ∈ Bs, 1 < B) → Even
    ((ArithmeticFunction.sigma 1) A) → List.Pairwise (fun X Y => Nat.Coprime X
    ((ArithmeticFunction.sigma 1) Y)) Bs → N < A ^ (List.length Bs + 1) * List.prod (List.map (fun
    B => Nat.gcd B ((ArithmeticFunction.sigma 1) B)) Bs) :=
  @OddPerfect.lt_pow_succ_length_mul_prod_gcd_of_layers

theorem StatementGate.lt_of_coprime_layers :
    ∀ {N A : ℕ} {Bs : List ℕ}, _root_.OddPerfect N → N = A * List.prod Bs → (∀ B ∈ Bs, Nat.Coprime
    A B) → List.Pairwise Nat.Coprime Bs → (∀ B ∈ Bs, 1 < B) → Even ((ArithmeticFunction.sigma 1)
    A) → (∀ B ∈ Bs, Nat.Coprime B ((ArithmeticFunction.sigma 1) B)) → List.Pairwise (fun X Y =>
    Nat.Coprime X ((ArithmeticFunction.sigma 1) Y)) Bs → ∀ B ∈ Bs, B < A :=
  @OddPerfect.lt_of_coprime_layers

theorem StatementGate.lt_pow_succ_length_of_coprime_layers :
    ∀ {N A : ℕ} {Bs : List ℕ}, _root_.OddPerfect N → N = A * List.prod Bs → Bs ≠ [] → (∀ B ∈ Bs,
    Nat.Coprime A B) → List.Pairwise Nat.Coprime Bs → (∀ B ∈ Bs, 1 < B) → Even
    ((ArithmeticFunction.sigma 1) A) → (∀ B ∈ Bs, Nat.Coprime B ((ArithmeticFunction.sigma 1) B))
    → List.Pairwise (fun X Y => Nat.Coprime X ((ArithmeticFunction.sigma 1) Y)) Bs → N < A ^
    (List.length Bs + 1) :=
  @OddPerfect.lt_pow_succ_length_of_coprime_layers

/-! ## Residual cuts; common index: six prime factors without a size condition -/

theorem StatementGate.exists_residual_cut_scaled :
    ∀ {N A U V g H Q b : ℕ}, _root_.OddPerfect N → N = A * U * V → A.Coprime U → A.Coprime V →
    U.Coprime V → 1 < U → 1 < V → (ArithmeticFunction.sigma 1) A = g * H → 2 * A = g * Q → 0 < b →
    U.gcd ((ArithmeticFunction.sigma 1) V) ∣ b → ∃ t, b * H < t ∧ t < b * Q ∧ b * H *
    (ArithmeticFunction.sigma 1) U = t * U ∧ t * (ArithmeticFunction.sigma 1) V = b * Q * V :=
  @OddPerfect.exists_residual_cut_scaled

theorem StatementGate.exists_residual_cut_of_coprime :
    ∀ {N A U V g H Q : ℕ}, _root_.OddPerfect N → N = A * U * V → A.Coprime U → A.Coprime V →
    U.Coprime V → 1 < U → 1 < V → (ArithmeticFunction.sigma 1) A = g * H → 2 * A = g * Q →
    U.Coprime ((ArithmeticFunction.sigma 1) V) → ∃ t, H < t ∧ t < Q ∧ H *
    (ArithmeticFunction.sigma 1) U = t * U ∧ t * (ArithmeticFunction.sigma 1) V = Q * V ∧ ∀ (n :
    ℕ), t.gcd ((2 * A) ^ n) ∣ Q :=
  @OddPerfect.exists_residual_cut_of_coprime

theorem StatementGate.not_coprime_sigma_of_exact_core_45 :
    ∀ {N U V : ℕ}, _root_.OddPerfect N → N = 45 * U * V → Nat.Coprime 45 U → Nat.Coprime 45 V →
    U.Coprime V → 1 < U → 1 < V → ¬U.Coprime ((ArithmeticFunction.sigma 1) V) :=
  @OddPerfect.not_coprime_sigma_of_exact_core_45

theorem StatementGate.not_coprime_sigma_of_exact_core_7605 :
    ∀ {N U V : ℕ}, _root_.OddPerfect N → N = 7605 * U * V → Nat.Coprime 7605 U → Nat.Coprime 7605
    V → U.Coprime V → 1 < U → 1 < V → ¬U.Coprime ((ArithmeticFunction.sigma 1) V) :=
  @OddPerfect.not_coprime_sigma_of_exact_core_7605

theorem StatementGate.gcd_sigma_eq_three_iff_of_special_five_one :
    ∀ {N m U V : ℕ}, _root_.OddPerfect N → N = 5 ^ 1 * m ^ 2 → ¬5 ∣ m → m ^ 2 = U * V → U.Coprime
    V → 1 < U → 1 < V → (U.gcd ((ArithmeticFunction.sigma 1) V) = 3 ↔ U = 9) :=
  @OddPerfect.gcd_sigma_eq_three_iff_of_special_five_one

theorem StatementGate.coprime_sigma_iff_of_special_seventeen_one :
    ∀ {N m U V : ℕ}, _root_.OddPerfect N → N = 17 ^ 1 * m ^ 2 → ¬17 ∣ m → m ^ 2 = U * V →
    U.Coprime V → 1 < U → 1 < V → (U.Coprime ((ArithmeticFunction.sigma 1) V) ↔ U = 9) :=
  @OddPerfect.coprime_sigma_iff_of_special_seventeen_one

theorem StatementGate.exists_receivers_of_common_index_of_card_le_five :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) →
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)).primeFactors.card ≤ 5 →
    ∃ R : Finset ℕ, R.card ≤ 5 ∧ (∀ r ∈ R, _root_.Nat.Prime r ∧ r ≠ l) ∧
    l ∈ N.primeFactors.erase q ∧ 2 ∉ N.primeFactors.erase q ∧
    (∀ p ∈ N.primeFactors.erase q, _root_.Nat.Prime p ∧ ∀ (s : ℕ), _root_.Nat.Prime s → s ∣ ∑ i ∈
    Finset.range l, p ^ i → s = l ∨ s ∈ R) ∧ ∀ p ∈ N.primeFactors.erase q, ∀ (r : ℕ),
    _root_.Nat.Prime r → r ≠ l → r < q → r ∣ ∑ i ∈ Finset.range l, p ^ i → r ∈
    N.primeFactors.erase q :=
  @OddPerfect.exists_receivers_of_common_index_of_card_le_five

theorem StatementGate.lt_prod_head_of_common_index_of_card_le_five :
    ∀ {N q a m l B D Qb : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣
    m → _root_.Nat.Prime l → 337 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) →
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)).primeFactors.card ≤ 5 → 7 ≤ B → 1 ≤ D → 10 * D
    ≤ l - 2 → l < (D + 2).choose D → 2 ≤ Qb → Qb ^ 78 ≤ 79 ^ (l - 6) →
    ((2 * (B - 6) * (Qb - 1) : ℕ) : ℚ) / (((B - 1) * Qb : ℕ) : ℚ) <
    ∏ p ∈ (N.primeFactors.erase q).filter (fun p => p ≤ B), ((p : ℚ) / ((p : ℚ) - 1)) :=
  @OddPerfect.lt_prod_head_of_common_index_of_card_le_five

theorem StatementGate.prod_div_pred_le_of_common_index_of_card_le_six :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) →
    ∀ (T : Finset ℕ), T ⊆ N.primeFactors.erase q → T.card ≤ 6 →
    ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ((2 * 2 ^ 540 : ℕ) : ℚ) / (((2 ^ 90 - 1) ^ 6 : ℕ) : ℚ) :=
  @OddPerfect.prod_div_pred_le_of_common_index_of_card_le_six

theorem StatementGate.card_head_le_five_of_common_index_of_card_le_five :
    ∀ {N q a m l B D : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) →
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)).primeFactors.card ≤ 5 → 1 ≤ D → B ^ (5 * D) ≤ 3
    ^ (l - 2) → l < (D + 2).choose D → {p ∈ N.primeFactors.erase q | p ≤ B}.card ≤ 5 :=
  @OddPerfect.card_head_le_five_of_common_index_of_card_le_five

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_24092 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 24092 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) → 6
    ≤ ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)).primeFactors.card :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_24092

theorem StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_unrestricted :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 23 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) → 6 ≤
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)).primeFactors.card :=
  @OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_unrestricted

/-! ## Common index: seven prime factors from 8000 -/

theorem StatementGate.exists_receivers_of_common_index_of_card_le_six :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 37 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) →
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)).primeFactors.card ≤ 6 →
    ∃ R : Finset ℕ, R.card ≤ 6 ∧ (∀ r ∈ R, _root_.Nat.Prime r ∧ l < r) ∧
    (∀ p ∈ N.primeFactors.erase q, _root_.Nat.Prime p ∧ 3 ≤ p ∧ ∀ (s : ℕ), _root_.Nat.Prime s →
    s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) ∧
    ∀ (P : Finset ℕ), (∀ p ∈ P, p < l ∧ p ∣ ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a ∧
    _root_.Nat.Prime p) → P.card + R.card ≤ 6 :=
  @OddPerfect.exists_receivers_of_common_index_of_card_le_six

theorem StatementGate.card_le_card_of_receiver_powers :
    ∀ {l f G B : ℕ}, _root_.Nat.Prime l → l ≠ 2 → ∀ (R P : Finset ℕ),
    (∀ r ∈ R, _root_.Nat.Prime r ∧ r ≠ l) → f * R.card ≤ l - 2 →
    l < ∑ j ∈ Finset.range (f / G + 1), (f - G * j + 1) → B ≤ 3 ^ G →
    (∀ p ∈ P, _root_.Nat.Prime p ∧ 3 ≤ p ∧ p ≤ B ∧ ∀ (s : ℕ), _root_.Nat.Prime s →
    s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) → P.card ≤ R.card :=
  @OddPerfect.card_le_card_of_receiver_powers

theorem StatementGate.lt_special_mul_prod_head_of_supported :
    ∀ {N q a m l w D B : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
    ¬q ∣ m → _root_.Nat.Prime l → l ≠ 2 → ∀ (R : Finset ℕ),
    (∀ r ∈ R, _root_.Nat.Prime r ∧ r ≠ l) → R.card ≤ w → 1 ≤ w → 1 ≤ D → 2 * D * w ≤ l - 2 →
    l < (1 + 1 + D).choose D → w + 2 ≤ B →
    (∀ p ∈ N.primeFactors.erase q, _root_.Nat.Prime p ∧ 3 ≤ p ∧ ∀ (s : ℕ), _root_.Nat.Prime s →
    s ∣ ∑ i ∈ Finset.range l, p ^ i → s = l ∨ s ∈ R) →
    ((2 * (B - 1 - w) : ℕ) : ℚ) / ((B - 1 : ℕ) : ℚ) <
    ((ArithmeticFunction.sigma 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
    ∏ p ∈ (N.primeFactors.erase q).filter (fun p => p ≤ B), ((p : ℚ) / ((p : ℚ) - 1)) :=
  @OddPerfect.lt_special_mul_prod_head_of_supported

theorem StatementGate.special_mul_prod_div_pred_le_of_common_index :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 337 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) →
    ∀ (T : Finset ℕ), T ⊆ N.primeFactors.erase q → T.card ≤ 6 →
    ((ArithmeticFunction.sigma 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
    ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) ≤
    ((2 * 2 ^ 540 : ℕ) : ℚ) / (((2 ^ 90 - 1) ^ 6 : ℕ) : ℚ) :=
  @OddPerfect.special_mul_prod_div_pred_le_of_common_index

theorem StatementGate.dvd_eulerIndex_of_common_index_of_le_1100 :
    ∀ {N q a m l p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 8000 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) →
    ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)).primeFactors.card ≤ 6 → q ≤ 10 ^ 20 →
    p ∈ N.primeFactors.erase q → p ≤ 1100 → p ∣ ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a :=
  @OddPerfect.dvd_eulerIndex_of_common_index_of_le_1100

theorem StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_8000 :
    ∀ {N q a m l : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime l → 8000 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) →
    7 ≤ ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)).primeFactors.card :=
  @OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_8000

/-! ## Index core, terminal primes, the cut at 29, mixed indices -/

theorem StatementGate.special_lt_indexCore :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    q < ∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1) :=
  @OddPerfect.special_lt_indexCore

theorem StatementGate.ordCompl_sigma_indexCore_modEq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) /
      q ^ (ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1))
      ).factorization q ≡
    2 * ∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1) [MOD q] :=
  @OddPerfect.ordCompl_sigma_indexCore_modEq

theorem StatementGate.factorization_eulerIndex_eq_sigma_indexCore :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → r ≠ q → r % q ≠ 1 →
    (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).factorization r =
    (ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1))
      ).factorization r :=
  @OddPerfect.factorization_eulerIndex_eq_sigma_indexCore

theorem StatementGate.special_exponent_eq_add_sum :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    a = (ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1))
      ).factorization q +
    ∑ p ∈ (N.primeFactors.erase q).filter (fun p =>
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q) % q = 1),
      (N.factorization p + 1).factorization q :=
  @OddPerfect.special_exponent_eq_add_sum

theorem StatementGate.indexCore_mul_pow_le_sq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) *
    (2 * q + 1) ^ ((q - 1) * (a - (ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1))
      ).factorization q)) ≤ m ^ 2 :=
  @OddPerfect.indexCore_mul_pow_le_sq

theorem StatementGate.special_pow_lt_of_not_dvd_sigma_indexCore :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    ¬q ∣ ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) →
    q ^ a < m :=
  @OddPerfect.special_pow_lt_of_not_dvd_sigma_indexCore

theorem StatementGate.special_exponent_le_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a →
    (q - 3) * a ≤ (q - 2) * (ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1))
      ).factorization q :=
  @OddPerfect.special_exponent_le_of_le_special_pow

theorem StatementGate.exists_odd_valuation_half_sigma_ge_of_prime_pow_dvd :
    ∀ {q L s j : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → Odd L → _root_.Nat.Prime s → 1 ≤ j →
    s ^ j ∣ L →
    ∃ r, _root_.Nat.Prime r ∧
      Odd (padicValNat r (ArithmeticFunction.sigma 1 (q ^ (2 * L - 1)) / 2)) ∧
      2 * s ^ j + 1 ≤ r :=
  @OddPerfect.exists_odd_valuation_half_sigma_ge_of_prime_pow_dvd

theorem StatementGate.exists_odd_valuation_eulerIndex_ge_of_prime_pow_dvd :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    ∀ {s j : ℕ}, _root_.Nat.Prime s → 1 ≤ j → s ^ j ∣ (a + 1) / 2 →
    ∃ r, _root_.Nat.Prime r ∧
      Odd ((ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).factorization r) ∧ 2 * s ^ j + 1 ≤ r :=
  @OddPerfect.exists_odd_valuation_eulerIndex_ge_of_prime_pow_dvd

theorem StatementGate.two_mul_prime_pow_add_one_le_of_forall_le_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    ∀ {s j P : ℕ}, _root_.Nat.Prime s → 1 ≤ j → s ^ j ∣ (a + 1) / 2 →
    (∀ r ∈ (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).primeFactors, r ≤ P) →
    2 * s ^ j + 1 ≤ P :=
  @OddPerfect.two_mul_prime_pow_add_one_le_of_forall_le_eulerIndex

theorem StatementGate.not_coprime_sigma_of_special_twenty_nine_one :
    ∀ {N m U V : ℕ}, _root_.OddPerfect N → N = 29 ^ 1 * m ^ 2 → ¬29 ∣ m → m ^ 2 = U * V →
    Nat.Coprime U V → 1 < U → 1 < V → ¬Nat.Coprime U ((ArithmeticFunction.sigma 1) V) :=
  @OddPerfect.not_coprime_sigma_of_special_twenty_nine_one

theorem StatementGate.not_dvd_sigma_indexCore_of_pred_two_pow :
    ∀ {N q a m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
    ¬q ∣ m → q - 1 = 2 ^ k →
    ¬q ∣ ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) :=
  @OddPerfect.not_dvd_sigma_indexCore_of_pred_two_pow

theorem StatementGate.special_pow_lt_of_pred_two_pow :
    ∀ {N q a m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
    ¬q ∣ m → q - 1 = 2 ^ k → q ^ a < m :=
  @OddPerfect.special_pow_lt_of_pred_two_pow

theorem StatementGate.five_pow_lt_of_special_five :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 5 ^ a * m ^ 2 → ¬5 ∣ m → 5 ^ a < m :=
  @OddPerfect.five_pow_lt_of_special_five

theorem StatementGate.thirteen_le_special_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a → 13 ≤ q :=
  @OddPerfect.thirteen_le_special_of_le_special_pow

theorem StatementGate.pred_pred_mul_sub_lt_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a →
    (q - 2) * (a - (ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1))
      ).factorization q) < a :=
  @OddPerfect.pred_pred_mul_sub_lt_of_le_special_pow

theorem StatementGate.thirteen_mul_lt_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a →
    13 * a < 14 * (ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1))
      ).factorization q :=
  @OddPerfect.thirteen_mul_lt_of_le_special_pow

theorem StatementGate.pow_thirteen_lt_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a →
    N ^ 13 < (2 * (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1))) ^ 42 :=
  @OddPerfect.pow_thirteen_lt_of_le_special_pow

theorem StatementGate.special_pow_dvd_sigma_indexCore_of_le :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a → a ≤ q - 2 →
    q ^ a ∣ ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) :=
  @OddPerfect.special_pow_dvd_sigma_indexCore_of_le

theorem StatementGate.mul_card_add_lt_card_primeFactors_of_common_receiver :
    ∀ {N l b t c d : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime l → 1 ≤ b →
      4 ^ c ≤ 16 * b ^ 2 → 16 * b ^ 2 * 4 ^ t < l →
      ∀ C : Finset ℕ, C ⊆ Nat.primeFactors N → C.Nonempty →
        (∀ p ∈ C, l ∣ (Nat.factorization N) p + 1) →
        (∀ p ∈ C, p ^ ((l - 1) / (2 * b)) <
          d ^ (Nat.factorization (∑ i ∈ Finset.range l, p ^ i)) d) →
        t * Finset.card C + c < Finset.card (Nat.primeFactors N) :=
  @OddPerfect.mul_card_add_lt_card_primeFactors_of_common_receiver

theorem StatementGate.card_le_sum_receivers_mul_of_selected_indices :
    ∀ {N b : ℕ}, _root_.OddPerfect N → 1 ≤ b →
      ∀ (X T : Finset ℕ) (sel t : ℕ → ℕ), Finset.card X ≤ b → T ⊆ Nat.primeFactors N →
        (∀ p ∈ T, _root_.Nat.Prime (sel p) ∧ sel p ∣ (Nat.factorization N) p + 1) →
        (∀ p ∈ T, ∀ r, _root_.Nat.Prime r → r ∣ ∑ i ∈ Finset.range (sel p), p ^ i →
          r = sel p ∨ r ∈ X) →
        (∀ l ∈ Finset.image sel T, 1 ≤ t l ∧ 16 * b ^ 2 * 4 ^ t l < l) →
        Finset.card T ≤ ∑ l ∈ Finset.image sel T,
          Finset.card (Finset.filter (fun r => r % l = 1) X) *
            ((Finset.card (Nat.primeFactors N) - 3) / t l) :=
  @OddPerfect.card_le_sum_receivers_mul_of_selected_indices

theorem StatementGate.exists_selected_index_le_of_card_image_le :
    ∀ {N b s : ℕ}, _root_.OddPerfect N → 1 ≤ b → 1 ≤ s →
      ∀ (X T : Finset ℕ) (sel : ℕ → ℕ), Finset.card X ≤ b → T ⊆ Nat.primeFactors N →
        T.Nonempty → Finset.card (Nat.primeFactors N \ T) ≤ 2 →
        (∀ p ∈ T, _root_.Nat.Prime (sel p) ∧ sel p ∣ (Nat.factorization N) p + 1) →
        (∀ p ∈ T, ∀ r, _root_.Nat.Prime r → r ∣ ∑ i ∈ Finset.range (sel p), p ^ i →
          r = sel p ∨ r ∈ X) →
        Finset.card (Finset.image sel T) ≤ s →
        ∃ p ∈ T, sel p ≤ 16 * b ^ 2 * 4 ^ (s * b) :=
  @OddPerfect.exists_selected_index_le_of_card_image_le

theorem StatementGate.exists_selected_index_le_of_eulerIndex :
    ∀ {N q a m s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
      ¬q ∣ m → 1 ≤ s → ∀ sel : ℕ → ℕ,
      (∀ p ∈ Nat.primeFactors N, p ≠ q →
        _root_.Nat.Prime (sel p) ∧ sel p ∣ (Nat.factorization N) p + 1) →
      Finset.card (Finset.image sel ((Nat.primeFactors N).erase q)) ≤ s →
      ∃ p ∈ Nat.primeFactors N, p ≠ q ∧
        sel p ≤ 16 *
            (Finset.card (Nat.primeFactors (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) + 1) ^ 2 *
          4 ^ (s *
            (Finset.card (Nat.primeFactors (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) + 1)) :=
  @OddPerfect.exists_selected_index_le_of_eulerIndex

theorem StatementGate.exists_injOn_odd_valuation_half_sigma_of_prime_pow_dvd :
    ∀ {q L s t : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → Odd L → _root_.Nat.Prime s → s ^ t ∣ L →
    ∃ f : ℕ → ℕ, Set.InjOn f ↑(Finset.Icc 1 t) ∧ ∀ j ∈ Finset.Icc 1 t,
      _root_.Nat.Prime (f j) ∧
      Odd (padicValNat (f j) (ArithmeticFunction.sigma 1 (q ^ (2 * L - 1)) / 2)) ∧
      2 * s ^ j + 1 ≤ f j :=
  @OddPerfect.exists_injOn_odd_valuation_half_sigma_of_prime_pow_dvd

theorem StatementGate.prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_half_sigma :
    ∀ {q L s t : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → Odd L → _root_.Nat.Prime s → s ^ t ∣ L →
    ∏ j ∈ Finset.Icc 1 t, (2 * s ^ j + 1) ≤
      ∏ r ∈ Finset.filter
          (fun r => Odd (padicValNat r (ArithmeticFunction.sigma 1 (q ^ (2 * L - 1)) / 2)))
        (Nat.primeFactors (ArithmeticFunction.sigma 1 (q ^ (2 * L - 1)) / 2)), r :=
  @OddPerfect.prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_half_sigma

theorem StatementGate.prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_eulerIndex :
    ∀ {N q a m s t : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
    ¬q ∣ m → _root_.Nat.Prime s → s ^ t ∣ (a + 1) / 2 →
    ∏ j ∈ Finset.Icc 1 t, (2 * s ^ j + 1) ≤
      ∏ r ∈ Finset.filter
          (fun r => Odd ((Nat.factorization (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) r))
        (Nat.primeFactors (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)), r :=
  @OddPerfect.prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_eulerIndex

theorem StatementGate.prod_two_mul_prime_pow_add_one_le_eulerIndex :
    ∀ {N q a m s t : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
    ¬q ∣ m → _root_.Nat.Prime s → s ^ t ∣ (a + 1) / 2 →
    ∏ j ∈ Finset.Icc 1 t, (2 * s ^ j + 1) ≤ ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a :=
  @OddPerfect.prod_two_mul_prime_pow_add_one_le_eulerIndex

/-! ## Relay primes, the even order identity, short rows -/

theorem StatementGate.exists_prime_dvd_indexCore_mul_sigma_orderOf :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → r ≠ 2 → r ∣ q + 1 → r ∣ (a + 1) / 2 →
    ∃ s, _root_.Nat.Prime s ∧ s ≠ q ∧ s % q ≠ 1 ∧
      s ∣
        (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) *
          ArithmeticFunction.sigma 1
            (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) ∧
      2 * r ^ ((a + 1) / 2).factorization r ∣ orderOf (q : ZMod s) :=
  @OddPerfect.exists_prime_dvd_indexCore_mul_sigma_orderOf

theorem StatementGate.two_mul_prime_pow_lt_sigma_indexCore :
    ∀ {N q a m r i : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → r ≠ 2 → r ∣ q + 1 → r ^ i ∣ (a + 1) / 2 →
    2 * r ^ i <
      ArithmeticFunction.sigma 1
        (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) :=
  @OddPerfect.two_mul_prime_pow_lt_sigma_indexCore

theorem StatementGate.special_mul_succ_lt_indexCore_of_dvd_sigma :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    q ∣
      ArithmeticFunction.sigma 1
        (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) →
    q * (q + 1) <
      (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) :=
  @OddPerfect.special_mul_succ_lt_indexCore_of_dvd_sigma

theorem StatementGate.special_mul_succ_lt_indexCore_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a →
    q * (q + 1) <
      (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) :=
  @OddPerfect.special_mul_succ_lt_indexCore_of_le_special_pow

theorem StatementGate.ten_pow_lt_two_mul_indexCore_of_le_special_pow_of_le :
    ∀ {N q a m B k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a → 10 ^ B ≤ N → 42 * k ≤ 13 * B →
    10 ^ k <
      2 *
        (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) :=
  @OddPerfect.ten_pow_lt_two_mul_indexCore_of_le_special_pow_of_le

theorem StatementGate.ten_pow_lt_two_mul_indexCore_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a →
    10 ^ 46 <
      2 *
        (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) :=
  @OddPerfect.ten_pow_lt_two_mul_indexCore_of_le_special_pow

theorem StatementGate.zmod_pow_factorization_indexCore_eq :
    ∀ {N q a m s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime s → s ≠ q →
    (s : ZMod q) ^
        (Nat.factorization
          (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1))) s =
      (s : ZMod q) ^ (Nat.factorization (ArithmeticFunction.sigma 1 (q ^ a) / 2)) s *
        (s : ZMod q) ^
          (Nat.factorization
            (ArithmeticFunction.sigma 1
              (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)))) s :=
  @OddPerfect.zmod_pow_factorization_indexCore_eq

theorem StatementGate.two_mul_prod_even_order_indexCore :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    (2 : ZMod q) *
        ∏ s ∈ (Finset.filter (fun s => Even (orderOf (q : ZMod s)))
        ((Nat.primeFactors
          ((∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) *
            ArithmeticFunction.sigma 1
              (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)))).erase q)),
          (s : ZMod q) ^
            (Nat.factorization
              (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1))) s =
      ∏ s ∈ (Finset.filter (fun s => Even (orderOf (q : ZMod s)))
        ((Nat.primeFactors
          ((∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) *
            ArithmeticFunction.sigma 1
              (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)))).erase q)),
        (s : ZMod q) ^
          (Nat.factorization
            (ArithmeticFunction.sigma 1
              (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)))) s :=
  @OddPerfect.two_mul_prod_even_order_indexCore

theorem StatementGate.exists_prime_even_order_dvd_indexCore_mul_sigma :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    ∃ s, _root_.Nat.Prime s ∧ s ≠ q ∧
      s ∣
        (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) *
          ArithmeticFunction.sigma 1
            (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) ∧
      Even (orderOf (q : ZMod s)) :=
  @OddPerfect.exists_prime_even_order_dvd_indexCore_mul_sigma

theorem StatementGate.pow_two_mul_factorization_sigma_prime_pow_lt :
    ∀ {p q e : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime q → p ≠ 2 → q ≠ 2 → p ≠ q → Even e →
    0 < e → orderOf (p : ZMod q) ≠ e + 1 →
    q ^ (2 * (Nat.factorization (ArithmeticFunction.sigma 1 (p ^ e))) q) < p ^ e :=
  @OddPerfect.pow_two_mul_factorization_sigma_prime_pow_lt

theorem StatementGate.exists_row_index_eq_orderOf_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a →
    ∃ p ∈ N.primeFactors, p ≠ q ∧ orderOf (p : ZMod q) = N.factorization p + 1 ∧
      p ^ N.factorization p <
        q ^ (2 * (Nat.factorization (ArithmeticFunction.sigma 1 (p ^ N.factorization p))) q) :=
  @OddPerfect.exists_row_index_eq_orderOf_of_le_special_pow

theorem StatementGate.exists_row_four_mul_index_dvd_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a →
    ∃ p ∈ N.primeFactors, p ≠ q ∧ 4 * (N.factorization p + 1) ∣ q - 1 :=
  @OddPerfect.exists_row_four_mul_index_dvd_of_le_special_pow

/-! ## Level primes, the core at 5, gaps around 2, the height bound -/

theorem StatementGate.exists_prime_orderOf_factorization_eq_of_level :
    ∀ {N q a m r i : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → r ≠ 2 → r % q ≠ 1 → r ∣ q ^ (a + 1) - 1 → 0 < i →
    r ^ i ∣ (a + 1) / 2 →
    ∃ s, _root_.Nat.Prime s ∧ s ≠ q ∧ s % q ≠ 1 ∧
      s ∣
        (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) *
          ArithmeticFunction.sigma 1
            (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) ∧
      (orderOf (q : ZMod s)).factorization r = i ∧ 2 * r ^ i + 1 ≤ s :=
  @OddPerfect.exists_prime_orderOf_factorization_eq_of_level

theorem StatementGate.two_mul_prime_pow_lt_sigma_indexCore_of_dvd_pow_sub_one :
    ∀ {N q a m r i : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → r ≠ 2 → r % q ≠ 1 → r ∣ q ^ (a + 1) - 1 →
    r ^ i ∣ (a + 1) / 2 →
    2 * r ^ i <
      ArithmeticFunction.sigma 1
        (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) :=
  @OddPerfect.two_mul_prime_pow_lt_sigma_indexCore_of_dvd_pow_sub_one

theorem StatementGate.prod_two_mul_prime_pow_add_one_sq_lt_indexCore :
    ∀ {N q a m r t : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    _root_.Nat.Prime r → r ≠ 2 → r % q ≠ 1 → r ∣ q ^ (a + 1) - 1 →
    r ^ t ∣ (a + 1) / 2 →
    (∏ j ∈ Finset.Icc 1 t, (2 * r ^ j + 1)) ^ 2 <
      4 *
        (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) ^ 3 :=
  @OddPerfect.prod_two_mul_prime_pow_add_one_sq_lt_indexCore

theorem StatementGate.visible_index_part_sq_lt_indexCore :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    (∏ r ∈ ((a + 1) / 2).primeFactors.filter
        (fun r => r % q ≠ 1 ∧ r ∣ q ^ (a + 1) - 1),
        r ^ ((a + 1) / 2).factorization r) ^ 2 <
      4 *
        (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1)) ^ 3 :=
  @OddPerfect.visible_index_part_sq_lt_indexCore

theorem StatementGate.three_dvd_sigma_indexCore_five :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 5 ^ a * m ^ 2 → ¬5 ∣ m →
    3 ∣
      ArithmeticFunction.sigma 1
        (∏ p ∈ N.primeFactors.erase 5,
      p ^ ((N.factorization p + 1) / 5 ^ (N.factorization p + 1).factorization 5 - 1)) :=
  @OddPerfect.three_dvd_sigma_indexCore_five

theorem StatementGate.two_le_card_primeFactors_indexCore_five :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 5 ^ a * m ^ 2 → ¬5 ∣ m →
    2 ≤
      (Nat.primeFactors
        (∏ p ∈ N.primeFactors.erase 5,
      p ^ ((N.factorization p + 1) / 5 ^ (N.factorization p + 1).factorization 5 - 1))).card :=
  @OddPerfect.two_le_card_primeFactors_indexCore_five

theorem StatementGate.sixty_one_or_dvd_indexCore_five :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 5 ^ a * m ^ 2 → ¬5 ∣ m →
    3 ∣
      (Nat.factorization
        (∏ p ∈ N.primeFactors.erase 5,
      p ^ ((N.factorization p + 1) / 5 ^ (N.factorization p + 1).factorization 5 - 1))) 13 + 1 →
    61 ∣
        (∏ p ∈ N.primeFactors.erase 5,
      p ^ ((N.factorization p + 1) / 5 ^ (N.factorization p + 1).factorization 5 - 1)) ∨
      131 ∣
        (∏ p ∈ N.primeFactors.erase 5,
      p ^ ((N.factorization p + 1) / 5 ^ (N.factorization p + 1).factorization 5 - 1)) :=
  @OddPerfect.sixty_one_or_dvd_indexCore_five

theorem StatementGate.prod_le_of_card_le_five :
    ∀ {T : Finset ℕ},
    (∀ t ∈ T, 3 ≤ t ∧ Odd t ∧
      (t != 0 && (t == 3 || t % 3 != 0) && (t == 5 || t % 5 != 0) &&
        (t == 7 || t % 7 != 0)) = true) →
    T.card ≤ 5 →
    ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤
      ((2 * 2 ^ 540 : ℕ) : ℚ) / (((2 ^ 90 - 1) ^ 6 : ℕ) : ℚ) →
    ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤ ((2 ^ 32 - 1 : ℕ) : ℚ) / ((2 ^ 31 : ℕ) : ℚ) :=
  @OddPerfect.prod_le_of_card_le_five

theorem StatementGate.prod_primes_le_of_card_le_five :
    ∀ {T : Finset ℕ}, (∀ t ∈ T, _root_.Nat.Prime t ∧ t ≠ 2) → T.card ≤ 5 →
    ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤
      ((2 * 2 ^ 540 : ℕ) : ℚ) / (((2 ^ 90 - 1) ^ 6 : ℕ) : ℚ) →
    ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) ≤ ((2 ^ 32 - 1 : ℕ) : ℚ) / ((2 ^ 31 : ℕ) : ℚ) :=
  @OddPerfect.prod_primes_le_of_card_le_five

theorem StatementGate.prod_fermat_primes_eq :
    ∏ t ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), ((t : ℚ) / ((t : ℚ) - 1)) =
      ((2 ^ 32 - 1 : ℕ) : ℚ) / ((2 ^ 31 : ℕ) : ℚ) :=
  @OddPerfect.prod_fermat_primes_eq

theorem StatementGate.prod_six_primes_mem_interval :
    ((2 ^ 32 - 1 : ℕ) : ℚ) / ((2 ^ 31 : ℕ) : ℚ) <
        ∏ t ∈ ({3, 5, 17, 257, 65537, 4294967311} : Finset ℕ), ((t : ℚ) / ((t : ℚ) - 1)) ∧
      ∏ t ∈ ({3, 5, 17, 257, 65537, 4294967311} : Finset ℕ), ((t : ℚ) / ((t : ℚ) - 1)) ≤
        ((2 * 2 ^ 540 : ℕ) : ℚ) / (((2 ^ 90 - 1) ^ 6 : ℕ) : ℚ) :=
  @OddPerfect.prod_six_primes_mem_interval

theorem StatementGate.inv_le_abs_two_sub_special_mul_prod :
    ∀ {q a n : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → a % 4 = 1 →
    ∀ (T : Finset ℕ), (∀ t ∈ T, 3 ≤ t ∧ Odd t) → T.card + 2 ≤ n →
    1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤
      |2 - ((ArithmeticFunction.sigma 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
        ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))| :=
  @OddPerfect.inv_le_abs_two_sub_special_mul_prod

theorem StatementGate.inv_le_abs_two_sub_prod :
    ∀ {n : ℕ} (T : Finset ℕ), (∀ t ∈ T, 3 ≤ t ∧ Odd t) → T.card ≤ n → 1 ≤ n →
    1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤
      |2 - ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))| :=
  @OddPerfect.inv_le_abs_two_sub_prod

theorem StatementGate.index_lt_of_common_index_of_gap :
    ∀ {N q a m l k g : ℕ} {δ : ℚ}, _root_.OddPerfect N → _root_.Nat.Prime q →
    N = q ^ a * m ^ 2 → ¬q ∣ m → _root_.Nat.Prime l → 37 ≤ l →
    (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) →
    (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).primeFactors.card ≤ k → 1 ≤ k → 2 ≤ g →
    (∀ T : Finset ℕ, T ⊆ N.primeFactors.erase q → T.card ≤ k →
      δ ≤ |2 - ((ArithmeticFunction.sigma 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) *
        ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1))|) →
    8 * (k : ℚ) < δ * (3 ^ g - 1) → l < 4 * k ^ 2 * g + 2 :=
  @OddPerfect.index_lt_of_common_index_of_gap

theorem StatementGate.index_lt_of_common_index_eulerIndex_height :
    ∀ {N q a m l k g : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q →
    N = q ^ a * m ^ 2 → ¬q ∣ m → _root_.Nat.Prime l → 37 ≤ l →
    (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1) →
    (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).primeFactors.card ≤ k → 1 ≤ k →
    16 * k * (12 * (k + 2)) ^ (2 ^ (k + 2) - 1) < 3 ^ g - 1 → l < 4 * k ^ 2 * g + 2 :=
  @OddPerfect.index_lt_of_common_index_eulerIndex_height

theorem StatementGate.lt_sum_inv_pred_sdiff_of_selected_indices :
    ∀ {N q a m b W g : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
    ¬q ∣ m → 1 ≤ b → 1 ≤ W → ∀ (X T : Finset ℕ) (sel : ℕ → ℕ),
    T ⊆ N.primeFactors.erase q →
    (∀ p ∈ T, _root_.Nat.Prime (sel p) ∧ sel p ∣ N.factorization p + 1) →
    (∀ p ∈ T, ∀ r, _root_.Nat.Prime r → r ∣ ∑ i ∈ Finset.range (sel p), p ^ i →
      r = sel p ∨ r ∈ X) →
    (∀ l ∈ T.image sel, (X.filter (fun r => r % l = 1)).card ≤ b) →
    ∑ l ∈ T.image sel, (X.filter (fun r => r % l = 1)).card ≤ W →
    16 * W * (12 * (W + 2)) ^ (2 ^ (W + 2) - 1) < 3 ^ g - 1 →
    (∀ p ∈ T, 4 * b ^ 2 * g + 2 ≤ sel p) →
    1 / (16 * (12 * ((W : ℚ) + 2)) ^ (2 ^ (W + 2) - 1)) <
      ∑ p ∈ (N.primeFactors.erase q) \ T, 1 / ((p : ℚ) - 1) :=
  @OddPerfect.lt_sum_inv_pred_sdiff_of_selected_indices

theorem StatementGate.exists_selected_index_lt_of_eulerIndex_height :
    ∀ {N q a m s b g : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
    ¬q ∣ m → 1 ≤ s → ∀ (sel : ℕ → ℕ),
    (∀ p ∈ N.primeFactors, p ≠ q →
      _root_.Nat.Prime (sel p) ∧ sel p ∣ N.factorization p + 1) →
    ((N.primeFactors.erase q).image sel).card ≤ s →
    (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).primeFactors.card + 1 ≤ b →
    16 * (s * b) * (12 * (s * b + 2)) ^ (2 ^ (s * b + 2) - 1) < 3 ^ g - 1 →
    ∃ p ∈ N.primeFactors, p ≠ q ∧ sel p < 4 * b ^ 2 * g + 2 :=
  @OddPerfect.exists_selected_index_lt_of_eulerIndex_height

/-! ## Senders, the peel, the exponent menu -/

theorem StatementGate.factorization_sigma_indexCore_eq_sum_senders :
    ∀ {N q : ℕ}, _root_.Nat.Prime q → q ≠ 2 →
    (ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase q,
      p ^ ((N.factorization p + 1) / q ^ (N.factorization p + 1).factorization q - 1))
      ).factorization q =
      ∑ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => orderOf (p : ZMod q) ≠ 1 ∧
          orderOf (p : ZMod q) ∣ N.factorization p + 1),
        (p ^ orderOf (p : ZMod q) - 1).factorization q :=
  @OddPerfect.factorization_sigma_indexCore_eq_sum_senders

theorem StatementGate.thirteen_mul_lt_sum_senders_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    m ≤ q ^ a →
    13 * a < 14 * ∑ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ =>
        orderOf (p : ZMod q) ≠ 1 ∧ orderOf (p : ZMod q) ∣ N.factorization p + 1),
      (p ^ orderOf (p : ZMod q) - 1).factorization q :=
  @OddPerfect.thirteen_mul_lt_sum_senders_of_le_special_pow

theorem StatementGate.factorization_sigma_indexCore_thirteen :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 13 ^ a * m ^ 2 → ¬13 ∣ m →
    (ArithmeticFunction.sigma 1 (∏ p ∈ N.primeFactors.erase 13,
      p ^ ((N.factorization p + 1) / 13 ^ (N.factorization p + 1).factorization 13 - 1))
      ).factorization 13 =
      ∑ p ∈ (N.primeFactors.erase 13).filter (fun p => (p % 13 = 3 ∨ p % 13 = 9) ∧
          3 ∣ N.factorization p + 1),
        (p ^ 2 + p + 1).factorization 13 :=
  @OddPerfect.factorization_sigma_indexCore_thirteen

theorem StatementGate.thirteen_mul_lt_sum_senders_thirteen :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 13 ^ a * m ^ 2 → ¬13 ∣ m → m ≤ 13 ^ a →
    13 * a < 14 * ∑ p ∈ (N.primeFactors.erase 13).filter (fun p =>
        (p % 13 = 3 ∨ p % 13 = 9) ∧ 3 ∣ N.factorization p + 1),
      (p ^ 2 + p + 1).factorization 13 :=
  @OddPerfect.thirteen_mul_lt_sum_senders_thirteen

theorem StatementGate.peel_dvd :
    ∀ (q X : ℕ), X ≠ 0 →
    (∏ p ∈ X.primeFactors,
      p ^ ((X.factorization p + 1) / q ^ (X.factorization p + 1).factorization q - 1)) ∣ X :=
  @OddPerfect.peel_dvd

theorem StatementGate.factorization_sigma_peel :
    ∀ {X q r : ℕ}, _root_.Nat.Prime q → _root_.Nat.Prime r → r ≠ q → ¬q ∣ r - 1 →
    (ArithmeticFunction.sigma 1 (∏ p ∈ X.primeFactors,
      p ^ ((X.factorization p + 1) / q ^ (X.factorization p + 1).factorization q - 1))
      ).factorization r = (ArithmeticFunction.sigma 1 X).factorization r :=
  @OddPerfect.factorization_sigma_peel

theorem StatementGate.peel_mul_pow_le :
    ∀ {X q : ℕ}, Odd X → _root_.Nat.Prime q → q ≠ 2 →
    (∏ p ∈ X.primeFactors,
      p ^ ((X.factorization p + 1) / q ^ (X.factorization p + 1).factorization q - 1)) *
      (2 * q + 1) ^ ((q - 1) *
        ((ArithmeticFunction.sigma 1 X).factorization q -
          (ArithmeticFunction.sigma 1 (∏ p ∈ X.primeFactors,
            p ^ ((X.factorization p + 1) / q ^ (X.factorization p + 1).factorization q - 1))
            ).factorization q)) ≤ X :=
  @OddPerfect.peel_mul_pow_le

theorem StatementGate.peel_chain_mul_prod_le :
    ∀ {k : ℕ} (q X : ℕ → ℕ), Odd (X 0) →
    (∀ i < k, _root_.Nat.Prime (q i) ∧ q i ≠ 2) →
    (∀ i j, i < j → j < k → q i ≠ q j ∧ ¬q i ∣ q j - 1) →
    (∀ i < k, X (i + 1) = ∏ p ∈ (X i).primeFactors,
      p ^ (((X i).factorization p + 1) /
        q i ^ ((X i).factorization p + 1).factorization (q i) - 1)) →
    X k * ∏ i ∈ Finset.range k, (2 * q i + 1) ^ ((q i - 1) *
      ((ArithmeticFunction.sigma 1 (X 0)).factorization (q i) -
        (ArithmeticFunction.sigma 1 (X (i + 1))).factorization (q i))) ≤ X 0 :=
  @OddPerfect.peel_chain_mul_prod_le

theorem StatementGate.peel_chain_mul_prod_le_of_oddPerfect :
    ∀ {N k : ℕ}, _root_.OddPerfect N → ∀ (q X : ℕ → ℕ), X 0 = N →
    (∀ i < k, _root_.Nat.Prime (q i) ∧ q i ≠ 2) →
    (∀ i j, i < j → j < k → q j < q i) →
    (∀ i < k, X (i + 1) = ∏ p ∈ (X i).primeFactors,
      p ^ (((X i).factorization p + 1) /
        q i ^ ((X i).factorization p + 1).factorization (q i) - 1)) →
    X k * ∏ i ∈ Finset.range k, (2 * q i + 1) ^ ((q i - 1) *
      (N.factorization (q i) -
        (ArithmeticFunction.sigma 1 (X (i + 1))).factorization (q i))) ≤ N :=
  @OddPerfect.peel_chain_mul_prod_le_of_oddPerfect

theorem StatementGate.exists_odd_sq_eq_indexCore :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    ∃ x, Odd x ∧
      (∏ r ∈ N.primeFactors.erase q,
        r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1)) = x ^ 2 :=
  @OddPerfect.exists_odd_sq_eq_indexCore

theorem StatementGate.sigma_indexCore_lt_two_mul :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
      (ArithmeticFunction.sigma 1
        (∏ r ∈ N.primeFactors.erase q,
          r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1))) < 2 *
      (∏ r ∈ N.primeFactors.erase q,
        r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1)) :=
  @OddPerfect.sigma_indexCore_lt_two_mul

theorem StatementGate.not_special_dvd_indexCore :
    ∀ (N : ℕ) {q : ℕ}, _root_.Nat.Prime q → ¬q ∣
      (∏ r ∈ N.primeFactors.erase q,
        r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1)) :=
  @OddPerfect.not_special_dvd_indexCore

theorem StatementGate.not_dvd_factorization_indexCore_succ :
    ∀ (N : ℕ) {q : ℕ}, _root_.Nat.Prime q → ∀ (p : ℕ), ¬q ∣
      (∏ r ∈ N.primeFactors.erase q,
        r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q -
          1)).factorization p + 1 :=
  @OddPerfect.not_dvd_factorization_indexCore_succ

theorem StatementGate.special_dvd_sigma_indexCore_or_dvd_sub :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    q ∣
      (ArithmeticFunction.sigma 1
        (∏ r ∈ N.primeFactors.erase q,
          r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1))) ∨ q ∣ 2
          *
      (∏ r ∈ N.primeFactors.erase q,
        r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1)) -
      (ArithmeticFunction.sigma 1
        (∏ r ∈ N.primeFactors.erase q,
          r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1))) :=
  @OddPerfect.special_dvd_sigma_indexCore_or_dvd_sub

theorem StatementGate.factorization_menu :
    ∀ {N q a m p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
    ¬q ∣ m → _root_.Nat.Prime p → p ≠ 2 → p ≠ q → p % q ≠ 1 →
    Even (N.factorization p) ∧
      (∃ j, N.factorization p + 1 = (
      (∏ r ∈ N.primeFactors.erase q,
        r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q -
          1)).factorization p + 1) * q ^ j) ∧
      ((N.factorization p =
      (ArithmeticFunction.sigma 1
        (∏ r ∈ N.primeFactors.erase q,
          r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q -
          1))).factorization p ∧ q % p ≠ 1 ∧ q % p ≠ p - 1) ∨
        ∃ w, N.factorization p =
      (ArithmeticFunction.sigma 1
        (∏ r ∈ N.primeFactors.erase q,
          r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q -
          1))).factorization p +
            (if q % p = 1 then 0 else (q ^ (p - 1) - 1).factorization p) + w ∧
          (w = 0 ∨ ∃ s, _root_.Nat.Prime s ∧ s ≠ q ∧ s % q ≠ 1 ∧
            s ∣
      (∏ r ∈ N.primeFactors.erase q,
        r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1)) *
      (ArithmeticFunction.sigma 1
        (∏ r ∈ N.primeFactors.erase q,
          r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1))) ∧ p ^ w
          ∣ s - 1)) :=
  @OddPerfect.factorization_menu

theorem StatementGate.factorization_menu_of_cap :
    ∀ {N q a m p f W : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
    ¬q ∣ m → _root_.Nat.Prime p → p ≠ 2 → p ≠ q → p % q ≠ 1 → (q % p = 1 → f = 0) →
    (q % p ≠ 1 → p ^ f ∣ q ^ (p - 1) - 1 ∧ ¬p ^ (f + 1) ∣ q ^ (p - 1) - 1) →
    (∀ s, _root_.Nat.Prime s → s ∣
      (∏ r ∈ N.primeFactors.erase q,
        r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1)) *
      (ArithmeticFunction.sigma 1
        (∏ r ∈ N.primeFactors.erase q,
          r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1))) → s ≠ q
          → s % q ≠ 1 → ¬p ^ (W + 1) ∣ s - 1) →
    Even (N.factorization p) ∧
      (∃ j ≤ N.factorization p + 1,
        N.factorization p + 1 = (
      (∏ r ∈ N.primeFactors.erase q,
        r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q -
          1)).factorization p + 1) * q ^ j) ∧
      ((N.factorization p =
      (ArithmeticFunction.sigma 1
        (∏ r ∈ N.primeFactors.erase q,
          r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q -
          1))).factorization p ∧ q % p ≠ 1 ∧ q % p ≠ p - 1) ∨
        ∃ w ≤ W, N.factorization p =
      (ArithmeticFunction.sigma 1
        (∏ r ∈ N.primeFactors.erase q,
          r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q -
          1))).factorization p + f + w) :=
  @OddPerfect.factorization_menu_of_cap

/-! ## The index core exceeds 10^8 -/

theorem StatementGate.indexCore_ne_sq_of_odd_of_le :
    ∀ {N q a m x : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 →
    ¬q ∣ m → Odd x → x ≤ 9999 →
      (∏ r ∈ N.primeFactors.erase q,
        r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1)) ≠ x ^ 2 :=
  @OddPerfect.indexCore_ne_sq_of_odd_of_le

theorem StatementGate.ten_pow_eight_lt_indexCore :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬q ∣ m →
    10 ^ 8 <
      (∏ r ∈ N.primeFactors.erase q,
        r ^ ((N.factorization r + 1) / q ^ (N.factorization r + 1).factorization q - 1)) :=
  @OddPerfect.ten_pow_eight_lt_indexCore

/-! ## Rows, the index core, gaps of products -/

theorem StatementGate.nine_mul_pow_two_mul_factorization_sigma_prime_pow_le :
    ∀ {p q e : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime q → p ≠ 2 → 5 ≤ q → p ≠ q → Even e → 0
      < e → orderOf (p : ZMod q) ≠ e + 1 → 9 * q ^ (2 * (ArithmeticFunction.sigma 1
      (p ^ e)).factorization q) ≤ p ^ e :=
  @OddPerfect.nine_mul_pow_two_mul_factorization_sigma_prime_pow_le

theorem StatementGate.nine_pow_card_mul_prod_full_rows_lt :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → 9 ^ ((N.primeFactors.erase q).filter (fun p : ℕ => orderOf (p : ZMod q) ≠
      N.factorization p + 1)).card * ∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => orderOf
      (p : ZMod q) = N.factorization p + 1), p ^ N.factorization p < ∏ p ∈ (N.primeFactors.erase
      q).filter (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1), q ^ (2 *
      (ArithmeticFunction.sigma 1 (p ^ N.factorization p)).factorization q) :=
  @OddPerfect.nine_pow_card_mul_prod_full_rows_lt

theorem StatementGate.le_two_mul_totient_of_short_row :
    ∀ {p q e : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime q → p ≠ 2 → q ≠ 2 → p ≠ q → Even e → 0
      < e → orderOf (p : ZMod q) = e + 1 → p ^ e < q ^ (2 * (ArithmeticFunction.sigma 1
      (p ^ e)).factorization q) → e ≤ 2 * (e + 1).totient :=
  @OddPerfect.le_two_mul_totient_of_short_row

theorem StatementGate.exists_short_row_le_two_mul_totient_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → ∃ p ∈ N.primeFactors, p ≠ q ∧ orderOf (p : ZMod q) = N.factorization p + 1 ∧
      p ^ N.factorization p < q ^ (2 * (ArithmeticFunction.sigma 1 (p ^ N.factorization
      p)).factorization q) ∧ 4 * (N.factorization p + 1) ∣ q - 1 ∧ N.factorization p ≤ 2 *
      (N.factorization p + 1).totient :=
  @OddPerfect.exists_short_row_le_two_mul_totient_of_le_special_pow

theorem StatementGate.factorization_sigma_prime_pow_lt_of_short :
    ∀ {p r q e : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime r → _root_.Nat.Prime q → Even e → 4 ≤
      e → ¬ q ∣ e + 1 → p < r → r ^ e < q ^ (2 * (ArithmeticFunction.sigma 1
      (r ^ e)).factorization q) → (ArithmeticFunction.sigma 1 (p ^ e)).factorization q <
      (ArithmeticFunction.sigma 1 (r ^ e)).factorization q :=
  @OddPerfect.factorization_sigma_prime_pow_lt_of_short

theorem StatementGate.card_mul_succ_le_two_mul_sum_factorization_of_short :
    ∀ {q e : ℕ}, _root_.Nat.Prime q → Even e → 4 ≤ e → ¬ q ∣ e + 1 → ∀ (S : Finset ℕ), (∀ p ∈ S,
      _root_.Nat.Prime p ∧ p ^ e < q ^ (2 * (ArithmeticFunction.sigma 1 (p ^ e)).factorization
      q)) → S.card * (S.card + 1) ≤ 2 * ∑ p ∈ S, (ArithmeticFunction.sigma 1
      (p ^ e)).factorization q :=
  @OddPerfect.card_mul_succ_le_two_mul_sum_factorization_of_short

theorem StatementGate.factorization_sigma_prime_sq_lt_of_short :
    ∀ {p r s q : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime r → _root_.Nat.Prime s →
      _root_.Nat.Prime q → q ≠ 3 → p < r → r < s → s ^ 2 < q ^ (2 * (ArithmeticFunction.sigma 1
      (s ^ 2)).factorization q) → (ArithmeticFunction.sigma 1 (s ^ 2)).factorization q ≤
      (ArithmeticFunction.sigma 1 (p ^ 2)).factorization q → (ArithmeticFunction.sigma 1
      (r ^ 2)).factorization q < (ArithmeticFunction.sigma 1 (s ^ 2)).factorization q :=
  @OddPerfect.factorization_sigma_prime_sq_lt_of_short

theorem StatementGate.orderOf_eq_of_ordCompl_sigma_pow_three_lt :
    ∀ {p q e : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime q → p ≠ 2 → 5 ≤ q → p ≠ q → Even e → 0
      < e → (ordCompl[q] (ArithmeticFunction.sigma 1 (p ^ e))) ^ 3 < (p ^ e) ^ 2 → orderOf (p :
      ZMod q) = e + 1 :=
  @OddPerfect.orderOf_eq_of_ordCompl_sigma_pow_three_lt

theorem StatementGate.pow_mul_prod_ordCompl_pow_lt_of_le_special_pow :
    ∀ {N q a m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      m ≤ q ^ a → ∀ (T : Finset ℕ), T ⊆ N.primeFactors.erase q → (∀ p ∈ N.primeFactors.erase q,
      p ∉ T → (p ^ N.factorization p) ^ (k - 1) ≤ (ordCompl[q] (ArithmeticFunction.sigma 1
      (p ^ N.factorization p))) ^ k) → N ^ k * (∏ p ∈ T, ordCompl[q] (ArithmeticFunction.sigma 1
      (p ^ N.factorization p))) ^ (3 * k) < 2 ^ (3 * k) * N ^ 2 * (∏ p ∈ T, p ^ N.factorization
      p) ^ (3 * (k - 1)) :=
  @OddPerfect.pow_mul_prod_ordCompl_pow_lt_of_le_special_pow

theorem StatementGate.mul_prod_ordCompl_pow_nine_lt_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → N * (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => orderOf (p : ZMod q) =
      N.factorization p + 1), ordCompl[q] (ArithmeticFunction.sigma 1 (p ^ N.factorization
      p))) ^ 9 < 512 * (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => orderOf (p : ZMod q)
      = N.factorization p + 1), p ^ N.factorization p) ^ 6 :=
  @OddPerfect.mul_prod_ordCompl_pow_nine_lt_of_le_special_pow

theorem StatementGate.factorization_indexCore :
    ∀ {N q s : ℕ}, s ≠ q → ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1))).factorization s = ordCompl[q]
      (N.factorization s + 1) - 1 :=
  @OddPerfect.factorization_indexCore

theorem StatementGate.factorization_indexCore_add_one :
    ∀ {N q s : ℕ}, s ≠ q → ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1))).factorization s + 1 = ordCompl[q]
      (N.factorization s + 1) :=
  @OddPerfect.factorization_indexCore_add_one

theorem StatementGate.factorization_sigma_special_add_sigma_indexCore :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → r ≠ 2 → r ≠ q → r % q ≠ 1 → (ArithmeticFunction.sigma 1
      (q ^ a)).factorization r + (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1)))).factorization r + 1 = (((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1)
      / q ^ (N.factorization z + 1).factorization q - 1))).factorization r + 1) *
      q ^ (N.factorization r + 1).factorization q :=
  @OddPerfect.factorization_sigma_special_add_sigma_indexCore

theorem StatementGate.ordCompl_factorization_sigma_indexCore_add_one :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → r ≠ q → r % q ≠ 1 → 4 ∣ orderOf (q : ZMod r) → ordCompl[q]
      ((ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1)
      / q ^ (N.factorization z + 1).factorization q - 1)))).factorization r + 1) = ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))).factorization r + 1 :=
  @OddPerfect.ordCompl_factorization_sigma_indexCore_add_one

theorem StatementGate.factorization_succ_add_half_add_sigma_indexCore :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → r ≠ 2 → r ∣ q + 1 → (q + 1).factorization r + ((a + 1) /
      2).factorization r + (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1)))).factorization r + 1 = (((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1)
      / q ^ (N.factorization z + 1).factorization q - 1))).factorization r + 1) *
      q ^ (N.factorization r + 1).factorization q :=
  @OddPerfect.factorization_succ_add_half_add_sigma_indexCore

theorem StatementGate.indexCore_mul_three_pow_mul_special_pow_le :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → (∏
      z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)) * 3 ^ ((q - 1) * ((N.primeFactors.erase q).filter (fun p : ℕ => ¬
      p ∣ (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)))).card) * q ^ (2 * a) ≤ m ^ 2 * q ^ (2 *
      (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)))).factorization q) :=
  @OddPerfect.indexCore_mul_three_pow_mul_special_pow_le

theorem StatementGate.indexCore_mul_three_pow_lt_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)) * 3 ^ ((q - 1) * ((N.primeFactors.erase
      q).filter (fun p : ℕ => ¬ p ∣ (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1)
      / q ^ (N.factorization z + 1).factorization q - 1)))).card) < q ^ (2 *
      (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)))).factorization q) :=
  @OddPerfect.indexCore_mul_three_pow_lt_of_le_special_pow

theorem StatementGate.indexCore_mul_three_pow_sub_lt_of_le_special_pow :
    ∀ {N q a m n : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      m ≤ q ^ a → n ≤ (N.primeFactors.erase q).card → (∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q - 1)) * 3 ^ ((q
      - 1) * (n - ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1))).primeFactors.card)) < q ^ (2 *
      (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)))).factorization q) :=
  @OddPerfect.indexCore_mul_three_pow_sub_lt_of_le_special_pow

theorem StatementGate.factorization_sigma_indexCore_le_special_exponent :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)))).factorization q ≤ a :=
  @OddPerfect.factorization_sigma_indexCore_le_special_exponent

theorem StatementGate.five_le_special_exponent_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → 5 ≤ a :=
  @OddPerfect.five_le_special_exponent_of_le_special_pow

theorem StatementGate.five_le_factorization_sigma_indexCore_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → 5 ≤ (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1)))).factorization q :=
  @OddPerfect.five_le_factorization_sigma_indexCore_of_le_special_pow

theorem StatementGate.special_exponent_sub_mul_max_lt_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → (a - (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1)))).factorization q) * max (q - 3) 13 < (ArithmeticFunction.sigma 1 ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)))).factorization q :=
  @OddPerfect.special_exponent_sub_mul_max_lt_of_le_special_pow

theorem StatementGate.special_exponent_le_add_div_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → a ≤ (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1)))).factorization q + ((ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1)))).factorization q - 1) / max (q - 3) 13 :=
  @OddPerfect.special_exponent_le_add_div_of_le_special_pow

theorem StatementGate.exists_indexCore_row_index_eq_orderOf_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → ∃ p ∈ ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1))).primeFactors, p ≠ q ∧ ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))).factorization p = N.factorization p ∧ orderOf (p : ZMod q) = ((∏
      z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))).factorization p + 1 ∧ p ^ ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).factorization p < q ^ (2 * (ArithmeticFunction.sigma 1 (p ^ ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))).factorization p)).factorization q) :=
  @OddPerfect.exists_indexCore_row_index_eq_orderOf_of_le_special_pow

theorem StatementGate.pow_rootExponent_dvd_half_succ :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → r ≠ 2 → r ∣ q + 1 → r ^ OddPerfect.rootExponent q ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))) r ∣ (a + 1) / 2 :=
  @OddPerfect.pow_rootExponent_dvd_half_succ

theorem StatementGate.rootModulus_dvd_half_succ :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      OddPerfect.rootModulus q ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1))) ∣ (a + 1) / 2 :=
  @OddPerfect.rootModulus_dvd_half_succ

theorem StatementGate.special_exponent_mod_four_mul_rootModulus :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → a
      % (4 * OddPerfect.rootModulus q ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z +
      1) / q ^ (N.factorization z + 1).factorization q - 1)))) = 2 * OddPerfect.rootModulus q
      ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))) - 1 :=
  @OddPerfect.special_exponent_mod_four_mul_rootModulus

theorem StatementGate.two_mul_rootModulus_le_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → 2 * OddPerfect.rootModulus q ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q - 1))) ≤
      (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)))).factorization q +
      ((ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1)
      / q ^ (N.factorization z + 1).factorization q - 1)))).factorization q - 1) / max (q - 3)
      13 + 1 :=
  @OddPerfect.two_mul_rootModulus_le_of_le_special_pow

theorem StatementGate.four_pow_mul_pow_le_prod_sq :
    ∀ (r t : ℕ), 4 ^ t * r ^ (t * (t + 1)) ≤ (∏ j ∈ Finset.Icc 1 t, (2 * r ^ j + 1)) ^ 2 :=
  @OddPerfect.four_pow_mul_pow_le_prod_sq

theorem StatementGate.four_pow_mul_pow_lt_indexCore_of_pow_dvd_half_succ :
    ∀ {N q a m r t : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → _root_.Nat.Prime r → r ≠ 2 → r ∣ q + 1 → r ^ t ∣ (a + 1) / 2 → 4 ^ t * r ^ (t * (t + 1))
      < 4 * (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z
      + 1).factorization q - 1)) ^ 3 :=
  @OddPerfect.four_pow_mul_pow_lt_indexCore_of_pow_dvd_half_succ

theorem StatementGate.prod_two_mul_pow_add_one_sq_lt_indexCore_of_dvd_succ :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → r ≠ 2 → r ∣ q + 1 → (∏ j ∈ Finset.Icc 1 (OddPerfect.rootExponent q
      ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))) r), (2 * r ^ j + 1)) ^ 2 < 4 * (∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q - 1)) ^ 3 :=
  @OddPerfect.prod_two_mul_pow_add_one_sq_lt_indexCore_of_dvd_succ

theorem StatementGate.four_pow_rootExponent_mul_pow_lt_indexCore :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → r ≠ 2 → r ∣ q + 1 → 4 ^ OddPerfect.rootExponent q ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))) r * r ^ (OddPerfect.rootExponent q ((∏ z ∈ N.primeFactors.erase
      q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q - 1))) r *
      (OddPerfect.rootExponent q ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1))) r + 1)) < 4 * (∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)) ^ 3 :=
  @OddPerfect.four_pow_rootExponent_mul_pow_lt_indexCore

theorem StatementGate.nine_pow_mul_prod_core_full_rows_lt :
    ∀ {N q a m n : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      m ≤ q ^ a → n ≤ (N.primeFactors.erase q).card → 9 ^ (n - (((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).primeFactors.filter (fun p : ℕ => orderOf (p : ZMod q) = ((∏ z ∈ N.primeFactors.erase
      q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).factorization p + 1)).card) * ∏ p ∈ ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).primeFactors.filter (fun p : ℕ => orderOf (p : ZMod q) = ((∏ z ∈ N.primeFactors.erase
      q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).factorization p + 1 ∧ p ^ ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z +
      1) / q ^ (N.factorization z + 1).factorization q - 1))).factorization p < q ^ (2 *
      (ArithmeticFunction.sigma 1 (p ^ ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z +
      1) / q ^ (N.factorization z + 1).factorization q - 1))).factorization p)).factorization
      q)), p ^ ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1))).factorization p < ∏ p ∈ ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))).primeFactors.filter (fun p : ℕ => orderOf (p : ZMod q) = ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))).factorization p + 1 ∧ p ^ ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).factorization p < q ^ (2 * (ArithmeticFunction.sigma 1 (p ^ ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))).factorization p)).factorization q)), q ^ (2 *
      (ArithmeticFunction.sigma 1 (p ^ ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z +
      1) / q ^ (N.factorization z + 1).factorization q - 1))).factorization p)).factorization q) :=
  @OddPerfect.nine_pow_mul_prod_core_full_rows_lt

theorem StatementGate.nine_pow_lt_prod_core_full_rows :
    ∀ {N q a m n : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      m ≤ q ^ a → n ≤ (N.primeFactors.erase q).card → 9 ^ (n - (((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).primeFactors.filter (fun p : ℕ => orderOf (p : ZMod q) = ((∏ z ∈ N.primeFactors.erase
      q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).factorization p + 1)).card) < ∏ p ∈ ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).primeFactors.filter (fun p : ℕ => orderOf (p : ZMod q) = ((∏ z ∈ N.primeFactors.erase
      q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).factorization p + 1 ∧ p ^ ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z +
      1) / q ^ (N.factorization z + 1).factorization q - 1))).factorization p < q ^ (2 *
      (ArithmeticFunction.sigma 1 (p ^ ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z +
      1) / q ^ (N.factorization z + 1).factorization q - 1))).factorization p)).factorization
      q)), q ^ (2 * (ArithmeticFunction.sigma 1 (p ^ ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).factorization p)).factorization q) :=
  @OddPerfect.nine_pow_lt_prod_core_full_rows

theorem StatementGate.prod_div_pred_le_of_take_prod_le :
    ∀ {x y : List ℕ}, x.length = y.length → (∀ t ∈ x, 2 ≤ t) → (∀ t ∈ y, 2 ≤ t) → y.Pairwise (·
      ≤ ·) → (∀ j ≤ y.length, (x.take j).prod ≤ (y.take j).prod) → (y.map fun t : ℕ => (t : ℚ) /
      ((t : ℚ) - 1)).prod ≤ (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod :=
  @OddPerfect.prod_div_pred_le_of_take_prod_le

theorem StatementGate.mul_prod_lt_succ_pow_of_crossing :
    ∀ {x : List ℕ}, ∀ {a b : ℕ}, 0 < a → (∀ t ∈ x, 2 ≤ t) → x.Pairwise (· ≤ ·) →
      ((x.dropLast.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod < (b : ℚ) / a) → ((b : ℚ) / a
      < (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod) → a * x.prod < (a + 1) ^ 2 ^ x.length :=
  @OddPerfect.mul_prod_lt_succ_pow_of_crossing

theorem StatementGate.prod_div_pred_le_of_lt :
    ∀ {x : List ℕ}, ∀ {a b : ℕ}, 0 < a → (∀ t ∈ x, 2 ≤ t) → x.Pairwise (· ≤ ·) → ((x.map fun t :
      ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod < (b : ℚ) / a) → (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ)
      - 1)).prod ≤ (b : ℚ) / a * (1 - 1 / ((a : ℚ) + 1) ^ 2 ^ x.length) :=
  @OddPerfect.prod_div_pred_le_of_lt

theorem StatementGate.lt_prod_div_pred_of_lt :
    ∀ {x : List ℕ}, ∀ {a b : ℕ}, 0 < a → a < b → (∀ t ∈ x, 2 ≤ t) → x.Pairwise (· ≤ ·) → ((b :
      ℚ) / a < (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod) → (∀ j < x.length, ((x.take
      j).map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod ≠ (b : ℚ) / a) → (b : ℚ) / a * (1 + 1 /
      ((a : ℚ) + 1) ^ 2 ^ x.length) < (x.map fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod :=
  @OddPerfect.lt_prod_div_pred_of_lt

theorem StatementGate.inv_two_pow_le_abs_two_sub_list_prod :
    ∀ {x : List ℕ}, (∀ t ∈ x, 3 ≤ t ∧ Odd t) → 1 / (2 : ℚ) ^ (2 ^ x.length - 1) ≤ |2 - (x.map
      fun t : ℕ => (t : ℚ) / ((t : ℚ) - 1)).prod| :=
  @OddPerfect.inv_two_pow_le_abs_two_sub_list_prod

theorem StatementGate.inv_two_pow_le_abs_two_sub_prod :
    ∀ {n : ℕ}, ∀ (T : Finset ℕ), (∀ t ∈ T, 3 ≤ t ∧ Odd t) → T.card ≤ n → 1 / (2 : ℚ) ^ (2 ^ n -
      1) ≤ |2 - ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))| :=
  @OddPerfect.inv_two_pow_le_abs_two_sub_prod

theorem StatementGate.inv_two_pow_le_abs_two_sub_special_mul_prod :
    ∀ {q e k : ℕ}, _root_.Nat.Prime q → q ≠ 2 → 1 ≤ e → ∀ (T : Finset ℕ), (∀ t ∈ T, 3 ≤ t ∧ Odd
      t ∧ ¬ q ∣ t) → T.card ≤ k → 1 / (2 : ℚ) ^ 2 ^ (k + 2) ≤ |2 - ((ArithmeticFunction.sigma 1
      (q ^ e) : ℕ) : ℚ) / ((q ^ e : ℕ) : ℚ) * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1))| :=
  @OddPerfect.inv_two_pow_le_abs_two_sub_special_mul_prod

theorem StatementGate.index_lt_of_common_index_eulerIndex_two_pow :
    ∀ {N q a m l k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → _root_.Nat.Prime l → 37 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
      → (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).primeFactors.card ≤ k → 1 ≤ k → l < 4 *
      k ^ 2 * (2 ^ (k + 2) + k + 4) + 2 :=
  @OddPerfect.index_lt_of_common_index_eulerIndex_two_pow

theorem StatementGate.lt_card_primeFactors_eulerIndex_of_common_index :
    ∀ {N q a m l k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → _root_.Nat.Prime l → 37 ≤ l → (∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
      → 1 ≤ k → 4 * k ^ 2 * (2 ^ (k + 2) + k + 4) + 2 ≤ l → k < (ArithmeticFunction.sigma 1
      (m ^ 2) / q ^ a).primeFactors.card :=
  @OddPerfect.lt_card_primeFactors_eulerIndex_of_common_index

/-! ## An index prime bounded by exceptions and receivers -/

theorem StatementGate.inv_le_abs_two_sub_list_prod :
    ∀ (n : ℕ), 1 ≤ n → ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, 2 ≤ x.1 ∧ (x.2 = x.1 + 1 ∨ x.2 + 1 =
      x.1)) → L.length ≤ n → (∀ s : List (ℕ × ℕ), s.Subperm L → (∀ x ∈ L, ∀ y ∈ s, x.1 < y.1 → x
      ∈ s) → (s.map fun x => (x.2 : ℚ) / x.1).prod ≠ 2) → 1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1))
      ≤ |2 - (L.map fun x => (x.2 : ℚ) / x.1).prod| :=
  @OddPerfect.inv_le_abs_two_sub_list_prod

theorem StatementGate.inv_le_abs_two_sub_special_mul_exact_mul_prod :
    ∀ {q a n : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → a % 4 = 1 → ∀ (X T : Finset ℕ), ∀ (e : ℕ →
      ℕ), (∀ p ∈ X, _root_.Nat.Prime p ∧ p ≠ 2 ∧ p ≠ q ∧ Even (e p)) → (∀ t ∈ T, 3 ≤ t ∧ Odd t ∧
      t ≠ q ∧ t ∉ X) → (∀ S ⊆ X, ((ArithmeticFunction.sigma 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) :
      ℚ) * ∏ p ∈ S, (((ArithmeticFunction.sigma 1 (p ^ e p) : ℕ) : ℚ) / ((p ^ e p : ℕ) : ℚ)) ≠
      2) → 2 * X.card + T.card + 2 ≤ n → 1 / (2 * (12 * (n : ℚ)) ^ (2 ^ n - 1)) ≤ |2 -
      ((ArithmeticFunction.sigma 1 (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) * (∏ p ∈ X,
      (((ArithmeticFunction.sigma 1 (p ^ e p) : ℕ) : ℚ) / ((p ^ e p : ℕ) : ℚ))) * ∏ t ∈ T, ((t :
      ℚ) / ((t : ℚ) - 1))| :=
  @OddPerfect.inv_le_abs_two_sub_special_mul_exact_mul_prod

theorem StatementGate.index_lt_of_exceptions_of_gap :
    ∀ {N q a m l w g : ℕ}, ∀ {δ : ℚ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a *
      m ^ 2 → ¬ q ∣ m → _root_.Nat.Prime l → l ≠ 2 → ((N.primeFactors.filter (fun s => s % l =
      1)).card ≤ w) → 1 ≤ w → 2 ≤ g → (∀ T : Finset ℕ, T ⊆ (N.primeFactors.erase q).filter (fun
      p => l ∣ N.factorization p + 1) → T.card ≤ w → δ ≤ |2 - ((ArithmeticFunction.sigma 1
      (q ^ a) : ℕ) : ℚ) / ((q ^ a : ℕ) : ℚ) * (∏ p ∈ (N.primeFactors.erase q).filter (fun p => ¬
      l ∣ N.factorization p + 1), (((ArithmeticFunction.sigma 1 (p ^ N.factorization p) : ℕ) :
      ℚ) / ((p ^ N.factorization p : ℕ) : ℚ))) * ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1))|) → 8 * (w :
      ℚ) < δ * (3 ^ g - 1) → l < 4 * w ^ 2 * g + 2 :=
  @OddPerfect.index_lt_of_exceptions_of_gap

theorem StatementGate.index_lt_of_exceptions_of_receivers :
    ∀ {N q a m l E w g : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q
      ∣ m → _root_.Nat.Prime l → l ≠ 2 → (((N.primeFactors.erase q).filter (fun p => ¬ l ∣
      N.factorization p + 1)).card ≤ E) → ((N.primeFactors.filter (fun s => s % l = 1)).card ≤
      w) → 1 ≤ w → (∃ p ∈ N.primeFactors, p ≠ q ∧ l ∣ N.factorization p + 1) → 16 * w * (12 * (2
      * E + w + 2)) ^ (2 ^ (2 * E + w + 2) - 1) < 3 ^ g - 1 → l < 4 * w ^ 2 * g + 2 :=
  @OddPerfect.index_lt_of_exceptions_of_receivers

theorem StatementGate.index_lt_of_exceptions_of_receivers_explicit :
    ∀ {N q a m l E w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → _root_.Nat.Prime l → l ≠ 2 → (((N.primeFactors.erase q).filter (fun p => ¬ l ∣
      N.factorization p + 1)).card ≤ E) → ((N.primeFactors.filter (fun s => s % l = 1)).card ≤
      w) → 1 ≤ w → (∃ p ∈ N.primeFactors, p ≠ q ∧ l ∣ N.factorization p + 1) → l < 4 * w ^ 2 *
      ((2 * E + w + 3) * 2 ^ (2 * E + w + 2)) + 2 :=
  @OddPerfect.index_lt_of_exceptions_of_receivers_explicit

theorem StatementGate.card_filter_not_special_dvd_le_card_primeFactors_indexCore :
    ∀ {N q : ℕ}, _root_.Nat.Prime q → ((N.primeFactors.erase q).filter (fun p => ¬ q ∣
      N.factorization p + 1)).card ≤ ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z +
      1) / q ^ (N.factorization z + 1).factorization q - 1))).primeFactors.card :=
  @OddPerfect.card_filter_not_special_dvd_le_card_primeFactors_indexCore

theorem StatementGate.card_filter_mod_special_le_card_primeFactors_indexCore_add_sum :
    ∀ {N q : ℕ}, _root_.Nat.Prime q → (N.primeFactors.filter (fun s => s % q = 1)).card ≤ ((∏ z
      ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))).primeFactors.card + ∑ p ∈ ((N.primeFactors.erase q).filter (fun
      z => z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q) % q =
      1)), (N.factorization p + 1).factorization q :=
  @OddPerfect.card_filter_mod_special_le_card_primeFactors_indexCore_add_sum

theorem StatementGate.special_lt_of_special_dvd_index :
    ∀ {N q a m d w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → (∃ p ∈ N.primeFactors, p ≠ q ∧ q ∣ N.factorization p + 1) → ((∏ z ∈ N.primeFactors.erase
      q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).primeFactors.card ≤ d → ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1)
      / q ^ (N.factorization z + 1).factorization q - 1))).primeFactors.card + (a -
      (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)))).factorization q) ≤ w → 1 ≤ w → q < 4 *
      w ^ 2 * ((2 * d + w + 3) * 2 ^ (2 * d + w + 2)) + 2 :=
  @OddPerfect.special_lt_of_special_dvd_index

theorem StatementGate.indexCore_eq_sq_of_le_special :
    ∀ {N q a m d w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))).primeFactors.card ≤ d → ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1))).primeFactors.card + (a - (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1)))).factorization q) ≤ w → 1 ≤ w → 4 * w ^ 2 * ((2 * d + w + 3) * 2 ^ (2 * d + w + 2)) +
      2 ≤ q → (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization
      z + 1).factorization q - 1)) = m ^ 2 ∧ (ArithmeticFunction.sigma 1 ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)))).factorization q = a :=
  @OddPerfect.indexCore_eq_sq_of_le_special

/-! ## Senders at a Fermat special prime -/

theorem StatementGate.activePrimes_eq_filter_of_pred_two_pow :
    ∀ {N q a m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      q - 1 = 2 ^ k → ((N.primeFactors.erase q).filter (fun z => z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q) % q = 1)) = N.primeFactors.filter (fun p => p
      % q = 1) :=
  @OddPerfect.activePrimes_eq_filter_of_pred_two_pow

theorem StatementGate.special_exponent_eq_sum_of_pred_two_pow :
    ∀ {N q a m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      q - 1 = 2 ^ k → a = ∑ p ∈ N.primeFactors.filter (fun p => p % q = 1), (N.factorization p +
      1).factorization q :=
  @OddPerfect.special_exponent_eq_sum_of_pred_two_pow

theorem StatementGate.exists_sender_of_pred_two_pow :
    ∀ {N q a m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      q - 1 = 2 ^ k → ∃ p ∈ N.primeFactors, p % q = 1 ∧ q ∣ N.factorization p + 1 :=
  @OddPerfect.exists_sender_of_pred_two_pow

theorem StatementGate.card_senders_le_special_exponent_of_pred_two_pow :
    ∀ {N q a m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      q - 1 = 2 ^ k → (N.primeFactors.filter (fun p => p % q = 1 ∧ q ∣ N.factorization p +
      1)).card ≤ a :=
  @OddPerfect.card_senders_le_special_exponent_of_pred_two_pow

theorem StatementGate.existsUnique_sender_of_pred_two_pow :
    ∀ {N q m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 1 * m ^ 2 → ¬ q ∣ m → q
      - 1 = 2 ^ k → ∃! u, u ∈ N.primeFactors ∧ u % q = 1 ∧ q ∣ N.factorization u + 1 :=
  @OddPerfect.existsUnique_sender_of_pred_two_pow

theorem StatementGate.special_lt_of_pred_two_pow :
    ∀ {N q a m k d w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → q - 1 = 2 ^ k → ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1))).primeFactors.card ≤ d → ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1))).primeFactors.card + a ≤ w → q < 4 * w ^ 2 * ((2 * d + w + 3) *
      2 ^ (2 * d + w + 2)) + 2 :=
  @OddPerfect.special_lt_of_pred_two_pow

theorem StatementGate.sq_eleven_dvd_of_five_dvd_three_index :
    ∀ {N : ℕ}, _root_.OddPerfect N → 5 ∣ N.factorization 3 + 1 → 11 ^ 2 ∣ N :=
  @OddPerfect.sq_eleven_dvd_of_five_dvd_three_index

theorem StatementGate.special_exponent_eq_one_of_five_dvd_three_index :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 5 ^ a * m ^ 2 → ¬ 5 ∣ m → 5 ∣ N.factorization 3 + 1
      → a = 1 :=
  @OddPerfect.special_exponent_eq_one_of_five_dvd_three_index

theorem StatementGate.dvd_of_five_dvd_three_index_of_five_dvd_eleven_index :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 5 ^ a * m ^ 2 → ¬ 5 ∣ m → 5 ∣ N.factorization 3 + 1
      → 5 ∣ N.factorization 11 + 1 → 3221 ∣ N ∧ ¬ 5 ∣ N.factorization 3221 + 1 :=
  @OddPerfect.dvd_of_five_dvd_three_index_of_five_dvd_eleven_index

theorem StatementGate.eleven_or_dvd_indexCore_of_five_dvd_three_index :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 5 ^ a * m ^ 2 → ¬ 5 ∣ m → 5 ∣ N.factorization 3 + 1
      → 11 ∣ (∏ z ∈ N.primeFactors.erase 5, z ^ ((N.factorization z + 1) / 5 ^ (N.factorization
      z + 1).factorization 5 - 1)) ∨ 3221 ∣ (∏ z ∈ N.primeFactors.erase 5, z ^ ((N.factorization
      z + 1) / 5 ^ (N.factorization z + 1).factorization 5 - 1)) :=
  @OddPerfect.eleven_or_dvd_indexCore_of_five_dvd_three_index

theorem StatementGate.five_dvd_three_index_of_not_three_dvd_indexCore :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 5 ^ a * m ^ 2 → ¬ 5 ∣ m → ¬ 3 ∣ (∏ z ∈
      N.primeFactors.erase 5, z ^ ((N.factorization z + 1) / 5 ^ (N.factorization z +
      1).factorization 5 - 1)) → 5 ∣ N.factorization 3 + 1 :=
  @OddPerfect.five_dvd_three_index_of_not_three_dvd_indexCore

theorem StatementGate.special_exponent_eq_one_of_not_three_dvd_indexCore :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 5 ^ a * m ^ 2 → ¬ 5 ∣ m → ¬ 3 ∣ (∏ z ∈
      N.primeFactors.erase 5, z ^ ((N.factorization z + 1) / 5 ^ (N.factorization z +
      1).factorization 5 - 1)) → a = 1 ∧ (11 ∣ (∏ z ∈ N.primeFactors.erase 5,
      z ^ ((N.factorization z + 1) / 5 ^ (N.factorization z + 1).factorization 5 - 1)) ∨ 3221 ∣
      (∏ z ∈ N.primeFactors.erase 5, z ^ ((N.factorization z + 1) / 5 ^ (N.factorization z +
      1).factorization 5 - 1))) :=
  @OddPerfect.special_exponent_eq_one_of_not_three_dvd_indexCore

/-! ## A row at the special prime 13 -/

theorem StatementGate.eq_or_add_add_one_eq_of_pow_thirteen_dvd :
    ∀ {v x r : ℕ}, 13 ^ v ∣ r ^ 2 + r + 1 → 13 ^ v ∣ x ^ 2 + x + 1 → r < 13 ^ v → x < 13 ^ v → x
      = r ∨ x + r + 1 = 13 ^ v :=
  @OddPerfect.eq_or_add_add_one_eq_of_pow_thirteen_dvd

theorem StatementGate.eq_of_prime_of_lt_pow_thirteen :
    ∀ {p v : ℕ}, _root_.Nat.Prime p → (p ^ 2 + p + 1).factorization 13 = v → p < 13 ^ v → v ≤ 79
      → (p = 3 ∧ v = 1) ∨ (p = 14600137274456049185171 ∧ v = 20) ∨ (p =
      22384066606615859143319242320402727 ∧ v = 31) ∨ (p =
      6779605828531585362945329435261372873457736192243 ∧ v = 44) :=
  @OddPerfect.eq_of_prime_of_lt_pow_thirteen

theorem StatementGate.prod_mul_special_pow_le_prod_mul_sq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → ∀
      (u w : ℕ → ℕ), (∀ p ∈ N.primeFactors.erase q, u p * q ^ (2 * (ArithmeticFunction.sigma 1
      (p ^ N.factorization p)).factorization q) ≤ w p * p ^ N.factorization p) → (∏ p ∈
      N.primeFactors.erase q, u p) * q ^ (2 * a) ≤ (∏ p ∈ N.primeFactors.erase q, w p) * m ^ 2 :=
  @OddPerfect.prod_mul_special_pow_le_prod_mul_sq

theorem StatementGate.exists_row_pow_thirteen_dvd_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 13 ^ a * m ^ 2 → ¬ 13 ∣ m → m ≤ 13 ^ a → ∃ p ∈
      N.primeFactors, N.factorization p = 2 ∧ 13 ^ 80 ∣ p ^ 2 + p + 1 :=
  @OddPerfect.exists_row_pow_thirteen_dvd_of_le_special_pow

theorem StatementGate.eightyone_le_special_exponent_thirteen_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 13 ^ a * m ^ 2 → ¬ 13 ∣ m → m ≤ 13 ^ a → 81 ≤ a :=
  @OddPerfect.eightyone_le_special_exponent_thirteen_of_le_special_pow

theorem StatementGate.special_pow_thirteen_lt_of_special_exponent_le :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 13 ^ a * m ^ 2 → ¬ 13 ∣ m → a ≤ 80 → 13 ^ a < m :=
  @OddPerfect.special_pow_thirteen_lt_of_special_exponent_le

/-! ## Square rows when q minus 1 is three times a power of two -/

theorem StatementGate.eq_or_add_add_one_eq_of_prime_pow_dvd :
    ∀ {q v x r : ℕ}, _root_.Nat.Prime q → q ≠ 3 → q ^ v ∣ r ^ 2 + r + 1 → q ^ v ∣ x ^ 2 + x + 1
      → r < q ^ v → x < q ^ v → x = r ∨ x + r + 1 = q ^ v :=
  @OddPerfect.eq_or_add_add_one_eq_of_prime_pow_dvd

theorem StatementGate.card_le_two_of_factorization_eq_of_lt_pow :
    ∀ {q v : ℕ}, _root_.Nat.Prime q → q ≠ 3 → ∀ (s : Finset ℕ), (∀ p ∈ s, (p ^ 2 + p +
      1).factorization q = v ∧ p < q ^ v) → s.card ≤ 2 :=
  @OddPerfect.card_le_two_of_factorization_eq_of_lt_pow

theorem StatementGate.exists_square_row_lt_special_pow_of_le_special_pow :
    ∀ {N q a m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      q - 1 = 2 ^ k * 3 → m ≤ q ^ a → ∃ p ∈ N.primeFactors, p ≠ q ∧ N.factorization p = 2 ∧ p <
      q ^ (p ^ 2 + p + 1).factorization q :=
  @OddPerfect.exists_square_row_lt_special_pow_of_le_special_pow

theorem StatementGate.card_square_rows_lt_special_pow_le_two :
    ∀ {N q v : ℕ}, _root_.Nat.Prime q → q ≠ 3 → ((N.primeFactors.filter (fun p =>
      N.factorization p = 2 ∧ (p ^ 2 + p + 1).factorization q = v ∧ p < q ^ v)).card) ≤ 2 :=
  @OddPerfect.card_square_rows_lt_special_pow_le_two

/-! ## Square row tables at special primes -/

theorem StatementGate.factorization_sigma_eq_zero_of_cube_ne_one :
    ∀ {q k s e : ℕ}, _root_.Nat.Prime q → q - 1 = 2 ^ k * 3 → _root_.Nat.Prime s → s ^ 3 % q ≠ 1
      → Even e → (ArithmeticFunction.sigma 1 (s ^ e)).factorization q = 0 :=
  @OddPerfect.SquareRowTable.factorization_sigma_eq_zero_of_cube_ne_one

theorem StatementGate.dvd_of_prime_dvd_square_row :
    ∀ {N p s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → N.factorization p = 2 →
      _root_.Nat.Prime s → s ≠ 2 → s ∣ p ^ 2 + p + 1 → s ∣ N :=
  @OddPerfect.SquareRowTable.dvd_of_prime_dvd_square_row

theorem StatementGate.square_row_of_pow_lt :
    ∀ {N q a m k p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → q - 1 = 2 ^ k * 3 → p ∈ N.primeFactors.erase q → p ^ N.factorization p < q ^ (2 *
      (ArithmeticFunction.sigma 1 (p ^ N.factorization p)).factorization q) → N.factorization p
      = 2 ∧ p < q ^ (p ^ 2 + p + 1).factorization q :=
  @OddPerfect.SquareRowTable.square_row_of_pow_lt

theorem StatementGate.special_pow_lt_of_weights :
    ∀ {N q a m s W : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ∀ (w : ℕ → ℕ), (∀ p ∈ N.primeFactors.erase q, q ^ (2 * (ArithmeticFunction.sigma 1
      (p ^ N.factorization p)).factorization q) ≤ w p * p ^ N.factorization p) → (∏ p ∈
      N.primeFactors.erase q, w p ≤ W) → s ∈ N.primeFactors.erase q → (ArithmeticFunction.sigma
      1 (s ^ N.factorization s)).factorization q = 0 → w s = 1 → W < s ^ N.factorization s →
      q ^ a < m :=
  @OddPerfect.SquareRowTable.special_pow_lt_of_weights

theorem StatementGate.even_factorization_of_mem_erase :
    ∀ {N q a m p : ℕ}, _root_.Nat.Prime q → N = q ^ a * m ^ 2 → p ∈ N.primeFactors.erase q →
      Even (N.factorization p) ∧ 2 ≤ N.factorization p :=
  @OddPerfect.SquareRowTable.even_factorization_of_mem_erase

theorem StatementGate.odd_special_exponent :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Odd a :=
  @OddPerfect.SquareRowTable.odd_special_exponent

theorem StatementGate.mem_erase_of_dvd_succ :
    ∀ {N q a m t : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime t → t ≠ 2 → t ∣ q + 1 → t ∈ N.primeFactors.erase q :=
  @OddPerfect.SquareRowTable.mem_erase_of_dvd_succ

theorem StatementGate.succ_le_special_exponent_of_square_row :
    ∀ {N q a m p V : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → _root_.Nat.Prime p → N.factorization p = 2 → q ^ (V + 1) ∣ p ^ 2 + p + 1 → V + 1 ≤ a :=
  @OddPerfect.SquareRowTable.succ_le_special_exponent_of_square_row

theorem StatementGate.exists_row_thirteen_pow_2049_dvd_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 13 ^ a * m ^ 2 → ¬ 13 ∣ m → m ≤ 13 ^ a → ∃ p ∈
      N.primeFactors, N.factorization p = 2 ∧ 13 ^ 2049 ∣ p ^ 2 + p + 1 :=
  @OddPerfect.exists_row_thirteen_pow_2049_dvd_of_le_special_pow

theorem StatementGate.special_exponent_thirteen_ge_2049_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 13 ^ a * m ^ 2 → ¬ 13 ∣ m → m ≤ 13 ^ a → 2049 ≤ a :=
  @OddPerfect.special_exponent_thirteen_ge_2049_of_le_special_pow

theorem StatementGate.special_pow_thirteen_lt_of_special_exponent_le_2048 :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 13 ^ a * m ^ 2 → ¬ 13 ∣ m → a ≤ 2048 → 13 ^ a < m :=
  @OddPerfect.special_pow_thirteen_lt_of_special_exponent_le_2048

theorem StatementGate.exists_row_ninetyseven_pow_1025_dvd_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 97 ^ a * m ^ 2 → ¬ 97 ∣ m → m ≤ 97 ^ a → ∃ p ∈
      N.primeFactors, N.factorization p = 2 ∧ 97 ^ 1025 ∣ p ^ 2 + p + 1 :=
  @OddPerfect.exists_row_ninetyseven_pow_1025_dvd_of_le_special_pow

theorem StatementGate.special_exponent_ninetyseven_ge_1025_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 97 ^ a * m ^ 2 → ¬ 97 ∣ m → m ≤ 97 ^ a → 1025 ≤ a :=
  @OddPerfect.special_exponent_ninetyseven_ge_1025_of_le_special_pow

theorem StatementGate.special_pow_ninetyseven_lt_of_special_exponent_le_1024 :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 97 ^ a * m ^ 2 → ¬ 97 ∣ m → a ≤ 1024 → 97 ^ a < m :=
  @OddPerfect.special_pow_ninetyseven_lt_of_special_exponent_le_1024

theorem StatementGate.exists_row_oneninetythree_pow_1025_dvd_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 193 ^ a * m ^ 2 → ¬ 193 ∣ m → m ≤ 193 ^ a → ∃ p ∈
      N.primeFactors, N.factorization p = 2 ∧ 193 ^ 1025 ∣ p ^ 2 + p + 1 :=
  @OddPerfect.exists_row_oneninetythree_pow_1025_dvd_of_le_special_pow

theorem StatementGate.special_exponent_oneninetythree_ge_1025_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 193 ^ a * m ^ 2 → ¬ 193 ∣ m → m ≤ 193 ^ a → 1025 ≤
      a :=
  @OddPerfect.special_exponent_oneninetythree_ge_1025_of_le_special_pow

theorem StatementGate.special_pow_oneninetythree_lt_of_special_exponent_le_1024 :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 193 ^ a * m ^ 2 → ¬ 193 ∣ m → a ≤ 1024 → 193 ^ a <
      m :=
  @OddPerfect.special_pow_oneninetythree_lt_of_special_exponent_le_1024

theorem StatementGate.exists_row_sevensixtynine_pow_1025_dvd_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 769 ^ a * m ^ 2 → ¬ 769 ∣ m → m ≤ 769 ^ a → ∃ p ∈
      N.primeFactors, N.factorization p = 2 ∧ 769 ^ 1025 ∣ p ^ 2 + p + 1 :=
  @OddPerfect.exists_row_sevensixtynine_pow_1025_dvd_of_le_special_pow

theorem StatementGate.special_exponent_sevensixtynine_ge_1025_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 769 ^ a * m ^ 2 → ¬ 769 ∣ m → m ≤ 769 ^ a → 1025 ≤
      a :=
  @OddPerfect.special_exponent_sevensixtynine_ge_1025_of_le_special_pow

theorem StatementGate.special_pow_sevensixtynine_lt_of_special_exponent_le_1024 :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 769 ^ a * m ^ 2 → ¬ 769 ∣ m → a ≤ 1024 → 769 ^ a <
      m :=
  @OddPerfect.special_pow_sevensixtynine_lt_of_special_exponent_le_1024

theorem StatementGate.exists_row_q12289_pow_513_dvd_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 12289 ^ a * m ^ 2 → ¬ 12289 ∣ m → m ≤ 12289 ^ a → ∃
      p ∈ N.primeFactors, N.factorization p = 2 ∧ 12289 ^ 513 ∣ p ^ 2 + p + 1 :=
  @OddPerfect.exists_row_q12289_pow_513_dvd_of_le_special_pow

theorem StatementGate.special_exponent_q12289_ge_513_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 12289 ^ a * m ^ 2 → ¬ 12289 ∣ m → m ≤ 12289 ^ a →
      513 ≤ a :=
  @OddPerfect.special_exponent_q12289_ge_513_of_le_special_pow

theorem StatementGate.special_pow_q12289_lt_of_special_exponent_le_512 :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 12289 ^ a * m ^ 2 → ¬ 12289 ∣ m → a ≤ 512 →
      12289 ^ a < m :=
  @OddPerfect.special_pow_q12289_lt_of_special_exponent_le_512

theorem StatementGate.exists_row_q786433_pow_513_dvd_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 786433 ^ a * m ^ 2 → ¬ 786433 ∣ m → m ≤ 786433 ^ a
      → ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ 786433 ^ 513 ∣ p ^ 2 + p + 1 :=
  @OddPerfect.exists_row_q786433_pow_513_dvd_of_le_special_pow

theorem StatementGate.special_exponent_q786433_ge_513_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 786433 ^ a * m ^ 2 → ¬ 786433 ∣ m → m ≤ 786433 ^ a
      → 513 ≤ a :=
  @OddPerfect.special_exponent_q786433_ge_513_of_le_special_pow

theorem StatementGate.special_pow_q786433_lt_of_special_exponent_le_512 :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 786433 ^ a * m ^ 2 → ¬ 786433 ∣ m → a ≤ 512 →
      786433 ^ a < m :=
  @OddPerfect.special_pow_q786433_lt_of_special_exponent_le_512

theorem StatementGate.ordCompl_indexCoreTail_dvd_indexCore :
    ∀ {N q u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → q ≠ 2 → _root_.Nat.Prime u → (∀ r,
      _root_.Nat.Prime r → r ≠ q → r ∣ (∑ z ∈ Finset.range (q ^ (N.factorization u +
      1).factorization q), (u ^ ((N.factorization u + 1) / q ^ (N.factorization u +
      1).factorization q)) ^ z) → ¬ q ∣ N.factorization r + 1) → ordCompl[q] ((∑ z ∈
      Finset.range (q ^ (N.factorization u + 1).factorization q), (u ^ ((N.factorization u + 1)
      / q ^ (N.factorization u + 1).factorization q)) ^ z)) ∣ (∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q - 1)) :=
  @OddPerfect.ordCompl_indexCoreTail_dvd_indexCore

theorem StatementGate.prime_pow_sub_lt_special_pow_mul_indexCore :
    ∀ {N q u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → q ≠ 2 → _root_.Nat.Prime u → u % q
      = 1 → q ∣ N.factorization u + 1 → (∀ r, _root_.Nat.Prime r → r ≠ q → r ∣ (∑ z ∈
      Finset.range (q ^ (N.factorization u + 1).factorization q), (u ^ ((N.factorization u + 1)
      / q ^ (N.factorization u + 1).factorization q)) ^ z) → ¬ q ∣ N.factorization r + 1) →
      u ^ (N.factorization u - ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1))).factorization u) < q ^ (N.factorization
      u + 1).factorization q * (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)) :=
  @OddPerfect.prime_pow_sub_lt_special_pow_mul_indexCore

theorem StatementGate.two_mul_special_pow_lt_indexCore_of_sink :
    ∀ {N q u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → q ≠ 2 → _root_.Nat.Prime u → u % q
      = 1 → q ∣ N.factorization u + 1 → (∀ r, _root_.Nat.Prime r → r ≠ q → r ∣ (∑ z ∈
      Finset.range (q ^ (N.factorization u + 1).factorization q), (u ^ ((N.factorization u + 1)
      / q ^ (N.factorization u + 1).factorization q)) ^ z) → ¬ q ∣ N.factorization r + 1) → (2 *
      q) ^ (q - 2) < (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)) :=
  @OddPerfect.two_mul_special_pow_lt_indexCore_of_sink

theorem StatementGate.lt_special_pow_mul_sigma_mul_indexCore_cube_of_one_sender :
    ∀ {N q a m u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime u → u % q = 1 → q ∣ N.factorization u + 1 → (∀ r, _root_.Nat.Prime r → r
      ∣ N → r % q = 1 → r ≠ u → ¬ q ∣ N.factorization r + 1) → N < q ^ (a + (N.factorization u +
      1).factorization q) * ArithmeticFunction.sigma 1 (q ^ a) * (∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q - 1)) ^ 3 :=
  @OddPerfect.lt_special_pow_mul_sigma_mul_indexCore_cube_of_one_sender

theorem StatementGate.lt_special_mul_succ_mul_indexCore_sq_of_dvd_sigma :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 1 * m ^ 2 → ¬ q ∣ m → q ∣
      ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1))) → N < q * (q + 1) * (∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)) ^ 2 :=
  @OddPerfect.lt_special_mul_succ_mul_indexCore_sq_of_dvd_sigma

theorem StatementGate.two_mul_special_pow_lt_indexCore_of_not_dvd_sigma :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 1 * m ^ 2 → ¬ q ∣ m → ¬ q
      ∣ ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1)
      / q ^ (N.factorization z + 1).factorization q - 1))) → (2 * q) ^ (q - 2) < (∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)) ∧ N < q ^ 2 * (q + 1) * (∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q - 1)) ^ 3 :=
  @OddPerfect.two_mul_special_pow_lt_indexCore_of_not_dvd_sigma

theorem StatementGate.lt_indexCore_cube_or_of_special_exponent_one :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 1 * m ^ 2 → ¬ q ∣ m → N <
      (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)) ^ 3 ∨ ((2 * q) ^ (q - 2) < (∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q - 1)) ∧ N <
      q ^ 2 * (q + 1) * (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)) ^ 3) :=
  @OddPerfect.lt_indexCore_cube_or_of_special_exponent_one

theorem StatementGate.lt_indexCore_of_special_exponent_one_of_le :
    ∀ {N q m T Q : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 1 * m ^ 2 → ¬ q ∣ m →
      1 ≤ Q → Q ^ 2 * (Q + 1) * T ^ 3 ≤ N → T ≤ (2 * (Q + 1)) ^ (Q - 1) → T < (∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)) :=
  @OddPerfect.lt_indexCore_of_special_exponent_one_of_le

theorem StatementGate.three_mul_ten_pow_lt_indexCore_of_special_exponent_one :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 1 * m ^ 2 → ¬ q ∣ m → 3 *
      10 ^ 48 < (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)) :=
  @OddPerfect.three_mul_ten_pow_lt_indexCore_of_special_exponent_one

theorem StatementGate.five_mul_ten_pow_lt_indexCore_of_special_exponent_one_of_le :
    ∀ {N q m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 1 * m ^ 2 → ¬ q ∣ m →
      10 ^ 1500 ≤ N → 5 * 10 ^ 497 < (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1)
      / q ^ (N.factorization z + 1).factorization q - 1)) :=
  @OddPerfect.five_mul_ten_pow_lt_indexCore_of_special_exponent_one_of_le

theorem StatementGate.two_mul_special_pow_lt_indexCore_of_pred_two_pow :
    ∀ {N q m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 1 * m ^ 2 → ¬ q ∣ m → q
      - 1 = 2 ^ k → (2 * q) ^ (q - 2) < (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z +
      1) / q ^ (N.factorization z + 1).factorization q - 1)) ∧ N < q ^ 2 * (q + 1) * (∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)) ^ 3 :=
  @OddPerfect.two_mul_special_pow_lt_indexCore_of_pred_two_pow

theorem StatementGate.lt_mul_indexCore_cube_of_not_three_dvd_indexCore :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 5 ^ a * m ^ 2 → ¬ 5 ∣ m → ¬ 3 ∣ (∏ z ∈
      N.primeFactors.erase 5, z ^ ((N.factorization z + 1) / 5 ^ (N.factorization z +
      1).factorization 5 - 1)) → N < 150 * (∏ z ∈ N.primeFactors.erase 5, z ^ ((N.factorization
      z + 1) / 5 ^ (N.factorization z + 1).factorization 5 - 1)) ^ 3 :=
  @OddPerfect.lt_mul_indexCore_cube_of_not_three_dvd_indexCore

theorem StatementGate.prod_Icc_two_mul_mul_add_one_le_prod :
    ∀ {q : ℕ}, 0 < q → ∀ (L : Finset ℕ), (∀ x ∈ L, 1 < x ∧ x % (2 * q) = 1) → ∏ i ∈ Finset.Icc 1
      L.card, (2 * q * i + 1) ≤ ∏ x ∈ L, x :=
  @OddPerfect.prod_Icc_two_mul_mul_add_one_le_prod

theorem StatementGate.peel_mul_prod_layers_pow_le :
    ∀ {X q : ℕ}, _root_.Odd X → _root_.Nat.Prime q → q ≠ 2 → (∏ z ∈ X.primeFactors,
      z ^ ((X.factorization z + 1) / q ^ (X.factorization z + 1).factorization q - 1)) * (∏ i ∈
      Finset.Icc 1 ((ArithmeticFunction.sigma 1 X).factorization q - (ArithmeticFunction.sigma 1
      ((∏ z ∈ X.primeFactors, z ^ ((X.factorization z + 1) / q ^ (X.factorization z +
      1).factorization q - 1)))).factorization q), (2 * q * i + 1)) ^ (q - 1) ≤ X :=
  @OddPerfect.peel_mul_prod_layers_pow_le

theorem StatementGate.indexCore_mul_prod_layers_pow_le_sq :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → (∏
      z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)) * (∏ i ∈ Finset.Icc 1 (a - (ArithmeticFunction.sigma 1 ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)))).factorization q), (2 * q * i + 1)) ^ (q - 1) ≤ m ^ 2 :=
  @OddPerfect.indexCore_mul_prod_layers_pow_le_sq

theorem StatementGate.special_pow_mul_prod_layers_pow_lt_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → q ^ (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1)))).factorization q * (∏ i ∈ Finset.Icc 1 (a - (ArithmeticFunction.sigma 1 ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)))).factorization q), (2 * q * i + 1)) ^ (q - 1) < 2 * q ^ (2 * a) :=
  @OddPerfect.special_pow_mul_prod_layers_pow_lt_of_le_special_pow

theorem StatementGate.indexCore_mul_prod_layers_pow_le_sq_of_pred_two_pow :
    ∀ {N q a m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      q - 1 = 2 ^ k → (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)) * (∏ i ∈ Finset.Icc 1 a, (2 * q * i +
      1)) ^ (q - 1) ≤ m ^ 2 :=
  @OddPerfect.indexCore_mul_prod_layers_pow_le_sq_of_pred_two_pow

theorem StatementGate.prod_mul_pow_card_sub_le_prod :
    ∀ {C L : Finset ℕ}, ∀ {M : ℕ}, (∀ x ∈ C, 0 < x ∧ x ≤ M) → (∀ x ∈ L, x ∈ C ∨ M ≤ x) → C.card
      ≤ L.card → (∏ x ∈ C, x) * M ^ (L.card - C.card) ≤ ∏ x ∈ L, x :=
  @OddPerfect.prod_mul_pow_card_sub_le_prod

theorem StatementGate.exists_layer_finset_indexCore :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → ∃
      L : Finset ℕ, L.card = a - (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1)))).factorization q ∧ (∀ x ∈ L, x % (2 * q) = 1 ∧ ∃ p k, _root_.Nat.Prime p ∧ _root_.Odd
      k ∧ x = p ^ k) ∧ (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1)) * (∏ x ∈ L, x) ^ (q - 1) ≤ m ^ 2 :=
  @OddPerfect.exists_layer_finset_indexCore

theorem StatementGate.exists_layer_finset_lt_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → ∃ L : Finset ℕ, L.card = a - (ArithmeticFunction.sigma 1 ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)))).factorization q ∧ (∀ x ∈ L, x % (2 * q) = 1 ∧ ∃ p k,
      _root_.Nat.Prime p ∧ _root_.Odd k ∧ x = p ^ k) ∧ q ^ (ArithmeticFunction.sigma 1 ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)))).factorization q * (∏ x ∈ L, x) ^ (q - 1) < 2 * q ^ (2 * a) :=
  @OddPerfect.exists_layer_finset_lt_of_le_special_pow

theorem StatementGate.le_factorization_sigma_indexCore_of_square_row :
    ∀ {N q p V : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → q ≠ 3 → _root_.Nat.Prime p →
      N.factorization p = 2 → q ^ V ∣ p ^ 2 + p + 1 → V ≤ (ArithmeticFunction.sigma 1 ((∏ z ∈
      N.primeFactors.erase q, z ^ ((N.factorization z + 1) / q ^ (N.factorization z +
      1).factorization q - 1)))).factorization q :=
  @OddPerfect.le_factorization_sigma_indexCore_of_square_row

theorem StatementGate.thirty_four_mul_sub_lt_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → 34 * (a - (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1)))).factorization q) < a :=
  @OddPerfect.thirty_four_mul_sub_lt_of_le_special_pow

theorem StatementGate.thirty_three_mul_lt_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → 33 * a < 34 * (ArithmeticFunction.sigma 1 ((∏ z ∈ N.primeFactors.erase q,
      z ^ ((N.factorization z + 1) / q ^ (N.factorization z + 1).factorization q -
      1)))).factorization q :=
  @OddPerfect.thirty_three_mul_lt_of_le_special_pow

theorem StatementGate.pow_eleven_lt_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → N ^ 11 < (2 * (∏ z ∈ N.primeFactors.erase q, z ^ ((N.factorization z + 1) /
      q ^ (N.factorization z + 1).factorization q - 1))) ^ 34 :=
  @OddPerfect.pow_eleven_lt_of_le_special_pow

theorem StatementGate.sq_add_add_one_ne_three_pow_mul_pow_mul_pow :
    ∀ (x a b c : ℕ), 1 ≤ c → x ^ 2 + x + 1 ≠ 3 ^ a * 97 ^ b * 193 ^ c :=
  @OddPerfect.sq_add_add_one_ne_three_pow_mul_pow_mul_pow

theorem StatementGate.exists_prime_dvd_sq_add_add_one_of_oneninetythree_dvd :
    ∀ {x : ℕ}, 193 ∣ x ^ 2 + x + 1 → ∃ r, _root_.Nat.Prime r ∧ r ∣ x ^ 2 + x + 1 ∧ r ≠ 3 ∧ r ≠
      97 ∧ r ≠ 193 :=
  @OddPerfect.exists_prime_dvd_sq_add_add_one_of_oneninetythree_dvd

theorem StatementGate.exists_prime_dvd_of_square_row_oneninetythree :
    ∀ {N p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → N.factorization p = 2 → 193 ∣ p ^ 2
      + p + 1 → ∃ r, _root_.Nat.Prime r ∧ r ∣ N ∧ r ∣ p ^ 2 + p + 1 ∧ r ≠ 3 ∧ r ≠ 97 ∧ r ≠ 193 :=
  @OddPerfect.exists_prime_dvd_of_square_row_oneninetythree

theorem StatementGate.exists_row_and_prime_oneninetythree_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 193 ^ a * m ^ 2 → ¬ 193 ∣ m → m ≤ 193 ^ a → ∃ p ∈
      N.primeFactors, N.factorization p = 2 ∧ 193 ^ 1025 ∣ p ^ 2 + p + 1 ∧ ∃ r, _root_.Nat.Prime
      r ∧ r ∣ N ∧ r ∣ p ^ 2 + p + 1 ∧ r ≠ 3 ∧ r ≠ 97 ∧ r ≠ 193 :=
  @OddPerfect.exists_row_and_prime_oneninetythree_of_le_special_pow

theorem StatementGate.special_pow_pow_le_prime_pow_of_mod_three :
    ∀ {N q k r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → q - 1 = 2 ^ k * 3 → ¬ 3 ∣ N → r
      ∈ N.primeFactors.erase q → r % 3 = 1 → Even (N.factorization r) → (q ^ (2 *
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r)).factorization q)) ^ ((q - 1) / 2) ≤
      r ^ N.factorization r :=
  @OddPerfect.special_pow_pow_le_prime_pow_of_mod_three

theorem StatementGate.exists_strong_square_row_of_le_special_pow :
    ∀ {N q a m k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      q - 1 = 2 ^ k * 3 → ¬ 3 ∣ N → m ≤ q ^ a → ∃ p ∈ N.primeFactors, N.factorization p = 2 ∧ p
      % 3 = 2 ∧ p ^ (4 * q - 8) < (q ^ (p ^ 2 + p + 1).factorization q) ^ (3 * q - 5) :=
  @OddPerfect.exists_strong_square_row_of_le_special_pow

theorem StatementGate.not_three_dvd_of_special_sevensixtynine :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 769 ^ a * m ^ 2 → ¬ 769 ∣ m → ¬ 3 ∣ N :=
  @OddPerfect.not_three_dvd_of_special_sevensixtynine

theorem StatementGate.exists_strong_square_row_sevensixtynine_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 769 ^ a * m ^ 2 → ¬ 769 ∣ m → m ≤ 769 ^ a → ∃ p ∈
      N.primeFactors, N.factorization p = 2 ∧ p % 3 = 2 ∧ p ^ 3068 < (769 ^ (p ^ 2 + p +
      1).factorization 769) ^ 2302 :=
  @OddPerfect.exists_strong_square_row_sevensixtynine_of_le_special_pow

theorem StatementGate.exists_row_sevensixtynine_pow_1174183_dvd_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 769 ^ a * m ^ 2 → ¬ 769 ∣ m → m ≤ 769 ^ a → ∃ p ∈
      N.primeFactors, N.factorization p = 2 ∧ p % 3 = 2 ∧ 769 ^ 1174183 ∣ p ^ 2 + p + 1 :=
  @OddPerfect.exists_row_sevensixtynine_pow_1174183_dvd_of_le_special_pow

theorem StatementGate.le_special_exponent_sevensixtynine_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 769 ^ a * m ^ 2 → ¬ 769 ∣ m → m ≤ 769 ^ a → 1174183
      ≤ a :=
  @OddPerfect.le_special_exponent_sevensixtynine_of_le_special_pow

theorem StatementGate.row_ne_pow_mul_pow_sevensixtynine :
    ∀ (x : ℤ), ∀ (c e : ℕ), c % 2304 = 2 → e % 1152 = 1 → 2 ≤ e → (⟨x, -1⟩ : QuadraticAlgebra ℤ
      (-1) (-1)) ≠ ⟨4, 1⟩ ^ c * ⟨17, -15⟩ ^ e :=
  @OddPerfect.row_ne_pow_mul_pow_sevensixtynine

theorem StatementGate.row_ne_neg_pow_mul_pow_sevensixtynine :
    ∀ (x : ℤ), ∀ (c e : ℕ), c % 2304 = 2 → e % 1152 = 1 → 2 ≤ e → (⟨x, -1⟩ : QuadraticAlgebra ℤ
      (-1) (-1)) ≠ -(⟨3, -1⟩ ^ c * ⟨32, 15⟩ ^ e) :=
  @OddPerfect.row_ne_neg_pow_mul_pow_sevensixtynine

theorem StatementGate.sq_add_add_one_ne_of_sevensixtynine_sq :
    ∀ (x a b c d e : ℕ), 2 ≤ e → x ^ 2 + x + 1 ≠ 3 ^ a * 7 ^ b * 13 ^ c * 19 ^ d * 769 ^ e :=
  @OddPerfect.sq_add_add_one_ne_of_sevensixtynine_sq

theorem StatementGate.exists_prime_dvd_sq_add_add_one_of_sevensixtynine_sq_dvd :
    ∀ {x : ℕ}, 769 ^ 2 ∣ x ^ 2 + x + 1 → ∃ r, _root_.Nat.Prime r ∧ r ∣ x ^ 2 + x + 1 ∧ 31 ≤ r ∧
      r % 3 = 1 ∧ r ≠ 769 :=
  @OddPerfect.exists_prime_dvd_sq_add_add_one_of_sevensixtynine_sq_dvd

theorem StatementGate.exists_prime_dvd_of_square_row_sevensixtynine_sq :
    ∀ {N p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime p → N.factorization p = 2 → 769 ^ 2 ∣
      p ^ 2 + p + 1 → ∃ r, _root_.Nat.Prime r ∧ r ∣ N ∧ r ∣ p ^ 2 + p + 1 ∧ 31 ≤ r ∧ r % 3 = 1 ∧
      r ≠ 769 :=
  @OddPerfect.exists_prime_dvd_of_square_row_sevensixtynine_sq

theorem StatementGate.exists_row_and_prime_sevensixtynine_of_le_special_pow :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 769 ^ a * m ^ 2 → ¬ 769 ∣ m → m ≤ 769 ^ a → ∃ p ∈
      N.primeFactors, N.factorization p = 2 ∧ p % 3 = 2 ∧ 769 ^ 1174183 ∣ p ^ 2 + p + 1 ∧ ∃ r,
      _root_.Nat.Prime r ∧ r ∣ N ∧ r ∣ p ^ 2 + p + 1 ∧ 31 ≤ r ∧ r % 3 = 1 ∧ r ≠ 769 ∧ 4 ≤
      N.factorization r :=
  @OddPerfect.exists_row_and_prime_sevensixtynine_of_le_special_pow

theorem StatementGate.mul_dvd_and_eulerIndex_eq_of_half_sigma_eq :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → u * b ∣ m ∧
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) = u * (m / (u * b)) ^ 2 :=
  @OddPerfect.mul_dvd_and_eulerIndex_eq_of_half_sigma_eq

theorem StatementGate.div_mul_lt_two_mul_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → m ≤ q ^ a → m / (u *
      b) < 2 * b :=
  @OddPerfect.div_mul_lt_two_mul_of_le_special_pow

theorem StatementGate.special_pow_lt_of_squarefree_half_sigma :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (q ^ a) / 2) → q ^ a < m :=
  @OddPerfect.special_pow_lt_of_squarefree_half_sigma

theorem StatementGate.pow_three_mul_factorization_sigma_prime_pow_le :
    ∀ {p q e : ℕ}, _root_.Nat.Prime p → _root_.Nat.Prime q → p ≠ 2 → 5 ≤ q → p ≠ q → Even e → 0
      < e → orderOf (p : ZMod q) ≠ e + 1 → q ^ (3 * (ArithmeticFunction.sigma 1
      (p ^ e)).factorization q) ≤ p ^ e :=
  @OddPerfect.pow_three_mul_factorization_sigma_prime_pow_le

theorem StatementGate.prod_sq_rows_le_of_not_three_dvd :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → ¬
      3 ∣ N → ∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p = 2), p ^ 2
      ≤ (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p = 2),
      q ^ (ArithmeticFunction.sigma 1 (p ^ 2)).factorization q) * ∏ p ∈ (N.primeFactors.erase
      q).filter (fun p : ℕ => N.factorization p ≠ 2), p ^ N.factorization p :=
  @OddPerfect.prod_sq_rows_le_of_not_three_dvd

theorem StatementGate.special_pow_mul_prod_order_rows_le_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → m
      ≤ q ^ a → q ^ a * ∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => orderOf (p : ZMod q)
      = N.factorization p + 1), p ^ N.factorization p ≤ (∏ p ∈ (N.primeFactors.erase q).filter
      (fun p : ℕ => orderOf (p : ZMod q) = N.factorization p + 1), q ^ (ArithmeticFunction.sigma
      1 (p ^ N.factorization p)).factorization q) ^ 3 :=
  @OddPerfect.special_pow_mul_prod_order_rows_le_of_le_special_pow

theorem StatementGate.prod_order_rows_pow_le_of_le_special_pow :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → ¬
      3 ∣ N → m ≤ q ^ a → (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ => N.factorization p
      = 2 ∧ orderOf (p : ZMod q) = 3), p ^ 2) ^ 4 * (∏ p ∈ (N.primeFactors.erase q).filter (fun
      p : ℕ => N.factorization p ≠ 2 ∧ orderOf (p : ZMod q) = N.factorization p + 1),
      p ^ N.factorization p) ^ 2 ≤ (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ =>
      N.factorization p = 2 ∧ orderOf (p : ZMod q) = 3), q ^ (ArithmeticFunction.sigma 1
      (p ^ 2)).factorization q) ^ 7 * (∏ p ∈ (N.primeFactors.erase q).filter (fun p : ℕ =>
      N.factorization p ≠ 2 ∧ orderOf (p : ZMod q) = N.factorization p + 1),
      q ^ (ArithmeticFunction.sigma 1 (p ^ N.factorization p)).factorization q) ^ 6 :=
  @OddPerfect.prod_order_rows_pow_le_of_le_special_pow

theorem StatementGate.four_le_cardFactors_add_of_half_sigma_eq :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → 4 ≤
      ArithmeticFunction.cardFactors b + ArithmeticFunction.cardFactors (m / (u * b)) :=
  @OddPerfect.four_le_cardFactors_add_of_half_sigma_eq

theorem StatementGate.special_pow_lt_of_half_sigma_eq_of_small :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → b = 1 ∨
      (_root_.Nat.Prime b ∧ b ≤ 13) → q ^ a < m :=
  @OddPerfect.special_pow_lt_of_half_sigma_eq_of_small

theorem StatementGate.special_pow_lt_of_not_three_dvd_of_half_sigma_eq :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ¬ 3 ∣ N → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → q ^ a < 4
      * b ^ 10 * (m / (u * b)) ^ 8 :=
  @OddPerfect.special_pow_lt_of_not_three_dvd_of_half_sigma_eq

theorem StatementGate.special_pow_lt_of_not_three_dvd_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ¬ 3 ∣ N → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → m ≤ q ^ a
      → q ^ a < 1024 * b ^ 18 :=
  @OddPerfect.special_pow_lt_of_not_three_dvd_of_le_special_pow

theorem StatementGate.special_pow_lt_of_not_three_dvd_of_small_square :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ¬ 3 ∣ N → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → 1024 *
      b ^ 18 ≤ q ^ a → q ^ a < m :=
  @OddPerfect.special_pow_lt_of_not_three_dvd_of_small_square

theorem StatementGate.special_mod_twelve_of_not_three_dvd :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → ¬
      3 ∣ N → q % 12 = 1 :=
  @OddPerfect.special_mod_twelve_of_not_three_dvd

theorem StatementGate.prime_dvd_mul_of_not_three_dvd_of_dvd_free :
    ∀ {N q a m b u p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ¬ 3 ∣ N → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      _root_.Nat.Prime p → p % 3 = 1 → p ∣ u → p ∣ b * (m / (u * b)) :=
  @OddPerfect.prime_dvd_mul_of_not_three_dvd_of_dvd_free

theorem StatementGate.prime_dvd_or_lt_of_not_three_dvd_of_le_special_pow :
    ∀ {N q a m b u p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ¬ 3 ∣ N → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      _root_.Nat.Prime p → p % 3 = 1 → p ∣ u → m ≤ q ^ a → p ∣ b ∨ p < 2 * b :=
  @OddPerfect.prime_dvd_or_lt_of_not_three_dvd_of_le_special_pow

theorem StatementGate.special_pow_lt_of_not_three_dvd_of_dvd_succ :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ¬ 3 ∣ N → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → b ∣ a + 1
      → q ^ a < m :=
  @OddPerfect.special_pow_lt_of_not_three_dvd_of_dvd_succ

theorem StatementGate.half_sigma_le_pow_four_of_rows_coprime :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → (∀ p,
      _root_.Nat.Prime p → N.factorization p = 2 → ¬ q ∣ p ^ 2 + p + 1) →
      ArithmeticFunction.sigma 1 (q ^ a) / 2 ≤ (b * (m / (u * b))) ^ 4 :=
  @OddPerfect.half_sigma_le_pow_four_of_rows_coprime

theorem StatementGate.special_pow_lt_of_rows_coprime :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → (∀ p,
      _root_.Nat.Prime p → N.factorization p = 2 → ¬ q ∣ p ^ 2 + p + 1) → q ^ a < 2 * (b * (m /
      (u * b))) ^ 4 :=
  @OddPerfect.special_pow_lt_of_rows_coprime

theorem StatementGate.special_pow_lt_of_rows_coprime_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → (∀ p,
      _root_.Nat.Prime p → N.factorization p = 2 → ¬ q ∣ p ^ 2 + p + 1) → m ≤ q ^ a → q ^ a < 32
      * b ^ 8 :=
  @OddPerfect.special_pow_lt_of_rows_coprime_of_le_special_pow

theorem StatementGate.not_dvd_sq_add_add_one_of_mod_three_eq_two :
    ∀ {q y : ℕ}, _root_.Nat.Prime q → q % 3 = 2 → ¬ q ∣ y ^ 2 + y + 1 :=
  @OddPerfect.not_dvd_sq_add_add_one_of_mod_three_eq_two

theorem StatementGate.special_pow_lt_of_mod_three_eq_two_of_large :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → q % 3 = 2 → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → 32 *
      b ^ 8 ≤ q ^ a → q ^ a < m :=
  @OddPerfect.special_pow_lt_of_mod_three_eq_two_of_large

theorem StatementGate.special_pow_lt_of_mod_three_eq_two_of_dvd_succ :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → q % 3 = 2 → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → b ∣ a +
      1 → q ^ a < m :=
  @OddPerfect.special_pow_lt_of_mod_three_eq_two_of_dvd_succ

theorem StatementGate.exists_prime_of_not_dvd_succ_of_half_sigma :
    ∀ {q a b u : ℕ}, _root_.Nat.Prime q → q ≠ 2 → _root_.Odd a → ArithmeticFunction.sigma 1
      (q ^ a) / 2 = b ^ 2 * u → _root_.Odd b → ¬ b ∣ a + 1 → ∃ p, _root_.Nat.Prime p ∧ p ∣ b ∧ 1
      < orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a + 1 ∧ p ^ (padicValNat p (a + 1) + 2) ∣
      q ^ orderOf (q : ZMod p) - 1 ∧ p ^ 2 ∣ q ^ (p - 1) - 1 :=
  @OddPerfect.exists_prime_of_not_dvd_succ_of_half_sigma

theorem StatementGate.special_pow_lt_of_rows_coprime_of_dvd_succ :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → (∀ p,
      _root_.Nat.Prime p → N.factorization p = 2 → ¬ q ∣ p ^ 2 + p + 1) → b ∣ a + 1 → q ^ a < m :=
  @OddPerfect.special_pow_lt_of_rows_coprime_of_dvd_succ

theorem StatementGate.exists_prime_of_not_three_dvd_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ¬ 3 ∣ N → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → m ≤ q ^ a
      → ∃ p, _root_.Nat.Prime p ∧ p ∣ b ∧ 1 < orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a +
      1 ∧ p ^ (padicValNat p (a + 1) + 2) ∣ q ^ orderOf (q : ZMod p) - 1 ∧ p ^ 2 ∣ q ^ (p - 1) -
      1 :=
  @OddPerfect.exists_prime_of_not_three_dvd_of_le_special_pow

theorem StatementGate.exists_prime_of_rows_coprime_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → (∀ p,
      _root_.Nat.Prime p → N.factorization p = 2 → ¬ q ∣ p ^ 2 + p + 1) → m ≤ q ^ a → ∃ p,
      _root_.Nat.Prime p ∧ p ∣ b ∧ 1 < orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a + 1 ∧
      p ^ (padicValNat p (a + 1) + 2) ∣ q ^ orderOf (q : ZMod p) - 1 ∧ p ^ 2 ∣ q ^ (p - 1) - 1 :=
  @OddPerfect.exists_prime_of_rows_coprime_of_le_special_pow

theorem StatementGate.special_pow_lt_of_receivers :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → q ^ a < 12 * b ^ 7 *
      (m / (u * b)) ^ 5 * ∏ r ∈ u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u *
      b))), r :=
  @OddPerfect.special_pow_lt_of_receivers

theorem StatementGate.card_receivers_le_eulerIndex :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      (u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b)))).card ≤
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).factorization 3 :=
  @OddPerfect.card_receivers_le_eulerIndex

theorem StatementGate.eulerIndex_factorization_three_le :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).factorization 3 ≤ N.factorization 3 :=
  @OddPerfect.eulerIndex_factorization_three_le

theorem StatementGate.special_pow_lt_of_receivers_card_le_one :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      ((u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b)))).card ≤ 1) → q ^ a
      < 432 * b ^ 15 * (m / (u * b)) ^ 13 :=
  @OddPerfect.special_pow_lt_of_receivers_card_le_one

theorem StatementGate.special_pow_lt_of_eulerIndex_three_le_one :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).factorization 3 ≤ 1 → q ^ a < 432 * b ^ 15 *
      (m / (u * b)) ^ 13 :=
  @OddPerfect.special_pow_lt_of_eulerIndex_three_le_one

theorem StatementGate.special_pow_lt_of_receivers_card_le_one_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      ((u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b)))).card ≤ 1) → m ≤
      q ^ a → q ^ a < 3538944 * b ^ 28 :=
  @OddPerfect.special_pow_lt_of_receivers_card_le_one_of_le_special_pow

theorem StatementGate.special_pow_lt_of_receivers_card_le_two :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      ((u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b)))).card ≤ 2) → q ^ a
      < 1679616 * b ^ 31 * (m / (u * b)) ^ 29 :=
  @OddPerfect.special_pow_lt_of_receivers_card_le_two

theorem StatementGate.special_pow_lt_of_eulerIndex_three_le_two :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).factorization 3 ≤ 2 → q ^ a < 1679616 *
      b ^ 31 * (m / (u * b)) ^ 29 :=
  @OddPerfect.special_pow_lt_of_eulerIndex_three_le_two

theorem StatementGate.special_pow_lt_of_three_factorization_le_two :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → N.factorization 3 ≤
      2 → q ^ a < 1679616 * b ^ 31 * (m / (u * b)) ^ 29 :=
  @OddPerfect.special_pow_lt_of_three_factorization_le_two

theorem StatementGate.special_pow_lt_of_three_factorization_le_two_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → N.factorization 3 ≤
      2 → m ≤ q ^ a → q ^ a < 1679616 * 2 ^ 29 * b ^ 60 :=
  @OddPerfect.special_pow_lt_of_three_factorization_le_two_of_le_special_pow

theorem StatementGate.special_pow_lt_of_receivers_pairwise_not_dvd :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → (∀ r ∈
      u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))), ∀ r' ∈
      u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))), r ≠ r' → ¬ r' ∣
      r ^ 2 + r + 1) → q ^ a < 432 * b ^ 15 * (m / (u * b)) ^ 13 :=
  @OddPerfect.special_pow_lt_of_receivers_pairwise_not_dvd

theorem StatementGate.special_pow_lt_of_receivers_pairwise_not_dvd_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → (∀ r ∈
      u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))), ∀ r' ∈
      u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u * b))), r ≠ r' → ¬ r' ∣
      r ^ 2 + r + 1) → m ≤ q ^ a → q ^ a < 3538944 * b ^ 28 :=
  @OddPerfect.special_pow_lt_of_receivers_pairwise_not_dvd_of_le_special_pow

theorem StatementGate.eulerIndex_factorization_three_le_one_of_not_three_dvd :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → ¬ 3 ∣ m / (u * b) →
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a).factorization 3 ≤ 1 :=
  @OddPerfect.eulerIndex_factorization_three_le_one_of_not_three_dvd

theorem StatementGate.special_pow_lt_of_not_three_dvd_cofactor :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → ¬ 3 ∣ m / (u * b) →
      q ^ a < 432 * b ^ 15 * (m / (u * b)) ^ 13 :=
  @OddPerfect.special_pow_lt_of_not_three_dvd_cofactor

theorem StatementGate.special_pow_lt_of_not_three_dvd_cofactor_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → ¬ 3 ∣ m / (u * b) →
      m ≤ q ^ a → q ^ a < 3538944 * b ^ 28 :=
  @OddPerfect.special_pow_lt_of_not_three_dvd_cofactor_of_le_special_pow

theorem StatementGate.lt_card_mul_sq_of_row_gap :
    ∀ {q a M B x : ℕ}, ∀ {S : Finset ℕ}, 2 ≤ q → 1 ≤ M → (∀ y ∈ S, 1 ≤ y) → x ∈ S → (∀ y ∈ S, x
      ≤ y) → x < q ^ (a + 1) → ((q - 1) * M * q ^ (a + 1) * ∏ y ∈ S, y ^ 2 = q * B * (q ^ (a +
      1) - 1) * ∏ y ∈ S, (y ^ 2 + y + 1)) → x < S.card * M ^ 2 :=
  @OddPerfect.lt_card_mul_sq_of_row_gap

theorem StatementGate.prod_le_of_row_gap :
    ∀ {q a M B : ℕ}, ∀ {S : Finset ℕ}, 2 ≤ q → 1 ≤ M → (∀ y ∈ S, 1 ≤ y ∧ y < q ^ (a + 1)) → ((q
      - 1) * M * q ^ (a + 1) * ∏ y ∈ S, y ^ 2 = q * B * (q ^ (a + 1) - 1) * ∏ y ∈ S, (y ^ 2 + y
      + 1)) → ∏ y ∈ S, y ≤ (S.card * M ^ 2) ^ ((5 ^ S.card - 1) / 4) :=
  @OddPerfect.prod_le_of_row_gap

theorem StatementGate.special_pow_lt_of_receivers_card :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → q ^ a < 12 * b ^ 7 *
      (m / (u * b)) ^ 5 * (5184 * (u.primeFactors.filter (fun r => r % 3 = 1 ∧ ¬ r ∣ b * (m / (u
      * b)))).card * b ^ 16 * (m / (u * b)) ^ 16) ^ ((5 ^ (u.primeFactors.filter (fun r => r % 3
      = 1 ∧ ¬ r ∣ b * (m / (u * b)))).card - 1) / 4) :=
  @OddPerfect.special_pow_lt_of_receivers_card

theorem StatementGate.special_pow_lt_of_three_factorization :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → q ^ a < 12 * b ^ 7 *
      (m / (u * b)) ^ 5 * (5184 * N.factorization 3 * b ^ 16 * (m / (u *
      b)) ^ 16) ^ ((5 ^ N.factorization 3 - 1) / 4) :=
  @OddPerfect.special_pow_lt_of_three_factorization

theorem StatementGate.special_pow_lt_of_cofactor_three_factorization :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → q ^ a < 12 * b ^ 7 *
      (m / (u * b)) ^ 5 * (5184 * (1 + 2 * (m / (u * b)).factorization 3) * b ^ 16 * (m / (u *
      b)) ^ 16) ^ ((5 ^ (1 + 2 * (m / (u * b)).factorization 3) - 1) / 4) :=
  @OddPerfect.special_pow_lt_of_cofactor_three_factorization

theorem StatementGate.special_pow_lt_of_three_factorization_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → m ≤ q ^ a → q ^ a <
      384 * b ^ 12 * (339738624 * N.factorization 3 * b ^ 32) ^ ((5 ^ N.factorization 3 - 1) /
      4) :=
  @OddPerfect.special_pow_lt_of_three_factorization_of_le_special_pow

theorem StatementGate.mixed_pair_invariant :
    ∀ {x y : ℕ}, 1 ≤ x → 1 ≤ y → x ∣ y ^ 2 - y + 1 → y ∣ x ^ 2 + x + 1 → x ^ 2 + y ^ 2 + x + 1 =
      3 * x * y + y :=
  @OddPerfect.mixed_pair_invariant

theorem StatementGate.not_dvd_phi3_of_sq_dvd_sigma_five :
    ∀ {q p : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → _root_.Nat.Prime p → p ^ 2 ∣
      ArithmeticFunction.sigma 1 (q ^ 5) → ¬ q ∣ p ^ 2 + p + 1 :=
  @OddPerfect.not_dvd_phi3_of_sq_dvd_sigma_five

theorem StatementGate.sum_padicValNat_phi3_le_three :
    ∀ {q : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → ∀ {S : Finset ℕ}, (∀ p ∈ S, _root_.Nat.Prime p ∧
      p ∣ ArithmeticFunction.sigma 1 (q ^ 5)) → ∑ p ∈ S, padicValNat q (p ^ 2 + p + 1) ≤ 3 :=
  @OddPerfect.sum_padicValNat_phi3_le_three

theorem StatementGate.special_sq_lt_of_special_five :
    ∀ {N q m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 5 * m ^ 2 → ¬ q ∣ m →
      ArithmeticFunction.sigma 1 (q ^ 5) / 2 = b ^ 2 * u → Squarefree u → q ^ 2 < 2 * (b * (m /
      (u * b))) ^ 4 :=
  @OddPerfect.special_sq_lt_of_special_five

theorem StatementGate.special_pow_lt_of_special_five :
    ∀ {N q m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 5 * m ^ 2 → ¬ q ∣ m →
      ArithmeticFunction.sigma 1 (q ^ 5) / 2 = b ^ 2 * u → Squarefree u → q ^ 5 < 6 * (b * (m /
      (u * b))) ^ 10 :=
  @OddPerfect.special_pow_lt_of_special_five

theorem StatementGate.special_sq_lt_of_special_five_of_le_special_pow :
    ∀ {N q m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ 5 * m ^ 2 → ¬ q ∣ m →
      ArithmeticFunction.sigma 1 (q ^ 5) / 2 = b ^ 2 * u → Squarefree u → m ≤ q ^ 5 → q ^ 2 < 32
      * b ^ 8 :=
  @OddPerfect.special_sq_lt_of_special_five_of_le_special_pow

theorem StatementGate.pow_dvd_half_succ_of_sigma_eq_special_pow :
    ∀ {N q a m b u p w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q
      ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → _root_.Nat.Prime p → p ∣ b →
      ArithmeticFunction.sigma 1 (p ^ N.factorization p) = q ^ w → p ^ (2 * b.factorization p -
      1) ∣ (a + 1) / 2 :=
  @OddPerfect.pow_dvd_half_succ_of_sigma_eq_special_pow

theorem StatementGate.prod_pure_dvd_half_succ :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → (∏ p ∈ b.primeFactors.filter (fun p
      => ArithmeticFunction.sigma 1 (p ^ N.factorization p) = q ^ padicValNat q
      (ArithmeticFunction.sigma 1 (p ^ N.factorization p))), p ^ b.factorization p) ∣ (a + 1) /
      2 :=
  @OddPerfect.prod_pure_dvd_half_succ

theorem StatementGate.three_pow_card_impure_le_eulerIndex :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → 3 ^ (b.primeFactors.filter (fun p
      => ArithmeticFunction.sigma 1 (p ^ N.factorization p) ≠ q ^ padicValNat q
      (ArithmeticFunction.sigma 1 (p ^ N.factorization p)))).card ≤ (ArithmeticFunction.sigma 1
      (m ^ 2) / q ^ a) :=
  @OddPerfect.three_pow_card_impure_le_eulerIndex

theorem StatementGate.three_pow_card_primeFactors_le :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → 3 ^ b.primeFactors.card ≤ 3 ^ ((a +
      1) / 2).primeFactors.card * (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) :=
  @OddPerfect.three_pow_card_primeFactors_le

theorem StatementGate.sender_weight_le :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → (∑ p ∈
      u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))), padicValNat q (p ^ 2 + p + 1)) ≤
      a :=
  @OddPerfect.sender_weight_le

theorem StatementGate.special_pow_lt_mul_pow_sender_weight :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → q ^ a < 2 * (b * (m
      / (u * b))) ^ 4 * q ^ (∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))),
      padicValNat q (p ^ 2 + p + 1)) :=
  @OddPerfect.special_pow_lt_mul_pow_sender_weight

theorem StatementGate.special_pow_lt_of_sender_weight_add_le :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → ∀ {c : ℕ}, ((∑ p ∈
      u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))), padicValNat q (p ^ 2 + p + 1)) +
      c ≤ a) → q ^ c < 2 * (b * (m / (u * b))) ^ 4 :=
  @OddPerfect.special_pow_lt_of_sender_weight_add_le

theorem StatementGate.special_pow_lt_mul_pow_sender_weight_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → m ≤ q ^ a → q ^ a <
      32 * b ^ 8 * q ^ (∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))),
      padicValNat q (p ^ 2 + p + 1)) :=
  @OddPerfect.special_pow_lt_mul_pow_sender_weight_of_le_special_pow

theorem StatementGate.padicValNat_phi3_le_half_succ :
    ∀ {q a p : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → a % 2 = 1 → _root_.Nat.Prime p → p ∣
      ArithmeticFunction.sigma 1 (q ^ a) → padicValNat q (p ^ 2 + p + 1) ≤ (a + 1) / 2 :=
  @OddPerfect.padicValNat_phi3_le_half_succ

theorem StatementGate.phi3_eq_of_padicValNat_eq_half_succ :
    ∀ {q a p : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → a % 2 = 1 → _root_.Nat.Prime p → p ∣
      ArithmeticFunction.sigma 1 (q ^ a) → padicValNat q (p ^ 2 + p + 1) = (a + 1) / 2 → p ^ 2 +
      p + 1 = q ^ ((a + 1) / 2) :=
  @OddPerfect.phi3_eq_of_padicValNat_eq_half_succ

theorem StatementGate.card_senders_le :
    ∀ {q a : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → a % 2 = 1 → ∀ {S : Finset ℕ}, (∀ p ∈ S,
      _root_.Nat.Prime p ∧ p ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ q ∣ p ^ 2 + p + 1) → S.card
      ≤ a - 1 :=
  @OddPerfect.card_senders_le

theorem StatementGate.exists_small_heavy_sender :
    ∀ {q a : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → a % 2 = 1 → ∀ {S : Finset ℕ}, (∀ p ∈ S,
      _root_.Nat.Prime p ∧ p ∣ ArithmeticFunction.sigma 1 (q ^ a)) → (a ≤ ∑ p ∈ S, padicValNat q
      (p ^ 2 + p + 1)) → ∃ p ∈ S, q ^ 2 ∣ p ^ 2 + p + 1 ∧ p < q ^ padicValNat q (p ^ 2 + p + 1) :=
  @OddPerfect.exists_small_heavy_sender

theorem StatementGate.special_lt_of_no_small_heavy_sender :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → (∀ p ∈
      u.primeFactors, ¬ p ∣ b * (m / (u * b)) → q ^ 2 ∣ p ^ 2 + p + 1 → q ^ padicValNat q (p ^ 2
      + p + 1) ≤ p) → q < 2 * (b * (m / (u * b))) ^ 4 :=
  @OddPerfect.special_lt_of_no_small_heavy_sender

theorem StatementGate.special_lt_of_no_small_heavy_sender_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → (∀ p ∈
      u.primeFactors, ¬ p ∣ b * (m / (u * b)) → q ^ 2 ∣ p ^ 2 + p + 1 → q ^ padicValNat q (p ^ 2
      + p + 1) ≤ p) → m ≤ q ^ a → q < 32 * b ^ 8 :=
  @OddPerfect.special_lt_of_no_small_heavy_sender_of_le_special_pow

theorem StatementGate.pow_dvd_half_succ_of_not_sq_dvd_row :
    ∀ {N q a m b u p w c : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬
      q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → _root_.Nat.Prime p → p ∣ b →
      ArithmeticFunction.sigma 1 (p ^ N.factorization p) = q ^ w * c → ¬ p ^ 2 ∣ ((p - 1) *
      c) ^ (p - 1) - 1 → p ^ (2 * b.factorization p - 1) ∣ (a + 1) / 2 :=
  @OddPerfect.pow_dvd_half_succ_of_not_sq_dvd_row

theorem StatementGate.sq_dvd_of_not_pow_dvd_half_succ :
    ∀ {N q a m b u p w c : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬
      q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → _root_.Nat.Prime p → p ∣ b →
      ArithmeticFunction.sigma 1 (p ^ N.factorization p) = q ^ w * c → ¬ p ^ (2 *
      b.factorization p - 1) ∣ (a + 1) / 2 → p ^ 2 ∣ q ^ (p - 1) - 1 ∧ p ^ 2 ∣ ((p - 1) *
      c) ^ (p - 1) - 1 :=
  @OddPerfect.sq_dvd_of_not_pow_dvd_half_succ

theorem StatementGate.prod_fermat_rows_dvd_half_succ :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → (∏ p ∈ b.primeFactors.filter (fun p
      => ¬ p ^ 2 ∣ ((p - 1) * (ArithmeticFunction.sigma 1 (p ^ N.factorization p) /
      q ^ padicValNat q (ArithmeticFunction.sigma 1 (p ^ N.factorization p)))) ^ (p - 1) - 1),
      p ^ b.factorization p) ∣ (a + 1) / 2 :=
  @OddPerfect.prod_fermat_rows_dvd_half_succ

theorem StatementGate.special_pow_lt_of_not_three_dvd_cofactor_of_dvd_succ :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → ¬ 3 ∣ m / (u * b) →
      b ∣ a + 1 → q ^ a < m :=
  @OddPerfect.special_pow_lt_of_not_three_dvd_cofactor_of_dvd_succ

theorem StatementGate.exists_wieferich_of_not_three_dvd_cofactor_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → ¬ 3 ∣ m / (u * b) →
      m ≤ q ^ a → ∃ p, _root_.Nat.Prime p ∧ p ∣ b ∧ ¬ p ^ (2 * b.factorization p - 1) ∣ (a + 1)
      / 2 ∧ p ^ 2 ∣ q ^ (p - 1) - 1 :=
  @OddPerfect.exists_wieferich_of_not_three_dvd_cofactor_of_le_special_pow

theorem StatementGate.padicValNat_phi3_le_half_pred :
    ∀ {q a p : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → a % 2 = 1 → 1 < a → _root_.Nat.Prime p → p ∣
      ArithmeticFunction.sigma 1 (q ^ a) → padicValNat q (p ^ 2 + p + 1) ≤ (a - 1) / 2 :=
  @OddPerfect.padicValNat_phi3_le_half_pred

theorem StatementGate.sender_weight_le_card_mul :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → 1 < a → (∑ p ∈
      u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))), padicValNat q (p ^ 2 + p + 1)) ≤
      (u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b)) ∧ q ∣ p ^ 2 + p + 1)).card * ((a
      - 1) / 2) :=
  @OddPerfect.sender_weight_le_card_mul

theorem StatementGate.special_pow_lt_of_card_senders_le :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → 1 < a → ∀ {k : ℕ},
      ((u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b)) ∧ q ∣ p ^ 2 + p + 1)).card ≤ k)
      → q ^ (a - k * ((a - 1) / 2)) < 2 * (b * (m / (u * b))) ^ 4 :=
  @OddPerfect.special_pow_lt_of_card_senders_le

theorem StatementGate.special_lt_of_card_senders_le_two :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → 1 < a →
      ((u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b)) ∧ q ∣ p ^ 2 + p + 1)).card ≤ 2)
      → q < 2 * (b * (m / (u * b))) ^ 4 :=
  @OddPerfect.special_lt_of_card_senders_le_two

theorem StatementGate.special_lt_of_card_senders_le_two_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      ((u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b)) ∧ q ∣ p ^ 2 + p + 1)).card ≤ 2)
      → m ≤ q ^ a → q < 32 * b ^ 8 :=
  @OddPerfect.special_lt_of_card_senders_le_two_of_le_special_pow

theorem StatementGate.special_pow_half_lt_of_card_senders_le_one_of_le_special_pow :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      ((u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b)) ∧ q ∣ p ^ 2 + p + 1)).card ≤ 1)
      → m ≤ q ^ a → q ^ ((a + 1) / 2) < 32 * b ^ 8 :=
  @OddPerfect.special_pow_half_lt_of_card_senders_le_one_of_le_special_pow

theorem StatementGate.padicValNat_sigma_eq_padicValInt_cyclotomic_add :
    ∀ {q a p : ℕ}, _root_.Nat.Prime q → _root_.Nat.Prime p → p ≠ 2 → 1 < orderOf (q : ZMod p) →
      orderOf (q : ZMod p) ∣ a + 1 → padicValNat p (ArithmeticFunction.sigma 1 (q ^ a)) =
      padicValInt p ((Polynomial.cyclotomic (orderOf (q : ZMod p)) ℤ).eval (q : ℤ)) +
      padicValNat p ((a + 1) / orderOf (q : ZMod p)) :=
  @OddPerfect.padicValNat_sigma_eq_padicValInt_cyclotomic_add

theorem StatementGate.sq_dvd_half_succ_mul_prod_cyclotomic :
    ∀ {q a b u : ℕ}, _root_.Nat.Prime q → q ≠ 2 → _root_.Odd a → ArithmeticFunction.sigma 1
      (q ^ a) / 2 = b ^ 2 * u → _root_.Odd b → (b : ℤ) ^ 2 ∣ (((a + 1) / 2 : ℕ) : ℤ) * ∏ d ∈
      (b.primeFactors.image (fun p => orderOf (q : ZMod p))).filter (fun d => 1 < d),
      (Polynomial.cyclotomic d ℤ).eval (q : ℤ) :=
  @OddPerfect.sq_dvd_half_succ_mul_prod_cyclotomic

theorem StatementGate.pow_dvd_cyclotomic_of_not_dvd_half_succ :
    ∀ {q a b u p : ℕ}, _root_.Nat.Prime q → q ≠ 2 → _root_.Odd a → ArithmeticFunction.sigma 1
      (q ^ a) / 2 = b ^ 2 * u → _root_.Nat.Prime p → p ≠ 2 → p ∣ b → ¬ p ∣ (a + 1) / 2 → 1 <
      orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a + 1 ∧ (p : ℤ) ^ (2 * padicValNat p b) ∣
      (Polynomial.cyclotomic (orderOf (q : ZMod p)) ℤ).eval (q : ℤ) :=
  @OddPerfect.pow_dvd_cyclotomic_of_not_dvd_half_succ

theorem StatementGate.special_pow_lt_of_le_special_pow_prod_cyclotomic :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → m ≤ q ^ a → ((q ^ a
      : ℕ) : ℤ) < 32 * ((((a + 1) / 2 : ℕ) : ℤ) * ∏ d ∈ (b.primeFactors.image (fun p => orderOf
      (q : ZMod p))).filter (fun d => 1 < d), (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) ^ 4 * (q
      : ℤ) ^ (∑ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ b * (m / (u * b))), padicValNat q
      (p ^ 2 + p + 1)) :=
  @OddPerfect.special_pow_lt_of_le_special_pow_prod_cyclotomic

theorem StatementGate.eq_mul_of_squarefree_eulerIndex :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → m = u * b :=
  @OddPerfect.eq_mul_of_squarefree_eulerIndex

theorem StatementGate.lt_special_pow_of_squarefree_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → m < q ^ a :=
  @OddPerfect.lt_special_pow_of_squarefree_eulerIndex

theorem StatementGate.not_coprime_of_squarefree_eulerIndex :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → ¬ Nat.Coprime b u :=
  @OddPerfect.not_coprime_of_squarefree_eulerIndex

theorem StatementGate.exists_prime_cube_dvd_sigma_special_of_squarefree_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → ∃ p, _root_.Nat.Prime p ∧ p ^ 3
      ∣ ArithmeticFunction.sigma 1 (q ^ a) :=
  @OddPerfect.exists_prime_cube_dvd_sigma_special_of_squarefree_eulerIndex

theorem StatementGate.card_primeFactors_le_add_gcd_of_squarefree_eulerIndex :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → N.primeFactors.card ≤ ((a + 1) /
      2).primeFactors.card + 4 + 2 * (Nat.gcd b u).primeFactors.card :=
  @OddPerfect.card_primeFactors_le_add_gcd_of_squarefree_eulerIndex

theorem StatementGate.exists_prime_dvd_gcd_not_dvd_half_succ_of_squarefree_eulerIndex :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → ∃ p, _root_.Nat.Prime p ∧ p ∣ b ∧ p ∣ u ∧ ¬
      p ∣ (a + 1) / 2 :=
  @OddPerfect.exists_prime_dvd_gcd_not_dvd_half_succ_of_squarefree_eulerIndex

theorem StatementGate.exists_prime_cube_dvd_cyclotomic_of_squarefree_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → ∃ p, _root_.Nat.Prime p ∧ p ∣ m
      ∧ ¬ p ∣ (a + 1) / 2 ∧ 1 < orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ a + 1 ∧ (p :
      ℤ) ^ 3 ∣ (Polynomial.cyclotomic (orderOf (q : ZMod p)) ℤ).eval (q : ℤ) :=
  @OddPerfect.exists_prime_cube_dvd_cyclotomic_of_squarefree_eulerIndex

theorem StatementGate.exists_prime_cube_dvd_fermat_of_squarefree_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → ∃ p, _root_.Nat.Prime p ∧ p ∣ m
      ∧ p ^ 3 ∣ q ^ (p - 1) - 1 :=
  @OddPerfect.exists_prime_cube_dvd_fermat_of_squarefree_eulerIndex

theorem StatementGate.mod_three_of_sigma_prime_pow_eq_prime_pow_two_mod_three :
    ∀ {p e q w : ℕ}, _root_.Nat.Prime p → p ≠ 2 → Even e → e ≠ 0 → _root_.Nat.Prime q → q % 4 =
      1 → q % 3 = 2 → ArithmeticFunction.sigma 1 (p ^ e) = q ^ w → p % 3 = 1 ∧ e % 6 = 4 ∧
      _root_.Odd w :=
  @OddPerfect.mod_three_of_sigma_prime_pow_eq_prime_pow_two_mod_three

theorem StatementGate.pure_common_prime_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → ∃ p, _root_.Nat.Prime p ∧ p ∣ b
      ∧ p ∣ u ∧ p % 3 = 1 ∧ N.factorization p % 6 = 4 ∧ _root_.Nat.Prime (N.factorization p + 1)
      ∧ q % (N.factorization p + 1) = 1 ∧ p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧ ∃ w,
      _root_.Odd w ∧ ArithmeticFunction.sigma 1 (p ^ N.factorization p) = q ^ w :=
  @OddPerfect.pure_common_prime_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.exists_sq_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → ∃ p,
      _root_.Nat.Prime p ∧ p % 3 = 1 ∧ p ^ 2 ∣ (a + 1) / 2 :=
  @OddPerfect.exists_sq_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.not_squarefree_half_succ_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → ¬ Squarefree ((a +
      1) / 2) :=
  @OddPerfect.not_squarefree_half_succ_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.ninety_seven_le_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → 97 ≤ a :=
  @OddPerfect.ninety_seven_le_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.le_sq_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → u ≤ b ^ 2 :=
  @OddPerfect.le_sq_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.special_pow_lt_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → q ^ a < 2 * b ^ 4 :=
  @OddPerfect.special_pow_lt_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.not_dvd_sigma_prime_pow_of_pow_dvd_succ :
    ∀ {p q j e : ℕ}, _root_.Nat.Prime p → p ≠ 2 → _root_.Nat.Prime q → q ≠ 2 → 1 ≤ j → p ^ j ∣ q
      + 1 → Even e → e ≤ j + 1 → ¬ q ∣ ArithmeticFunction.sigma 1 (p ^ e) :=
  @OddPerfect.not_dvd_sigma_prime_pow_of_pow_dvd_succ

theorem StatementGate.padicValNat_sigma_prime_pow_of_dvd_succ :
    ∀ {p q a : ℕ}, _root_.Nat.Prime p → p ≠ 2 → _root_.Nat.Prime q → _root_.Odd a → p ∣ q + 1 →
      ¬ p ∣ (a + 1) / 2 → padicValNat p (ArithmeticFunction.sigma 1 (q ^ a)) = padicValNat p (q
      + 1) :=
  @OddPerfect.padicValNat_sigma_prime_pow_of_dvd_succ

theorem StatementGate.not_dvd_sigma_of_dvd_special_succ_of_not_dvd_half_succ :
    ∀ {N q a m b u p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → _root_.Nat.Prime p
      → p ∣ q + 1 → ¬ p ∣ (a + 1) / 2 → ¬ p ∣ m / (u * b) → ¬ q ∣ ArithmeticFunction.sigma 1
      (p ^ N.factorization p) :=
  @OddPerfect.not_dvd_sigma_of_dvd_special_succ_of_not_dvd_half_succ

theorem StatementGate.not_dvd_sigma_of_dvd_special_succ_of_squarefree_eulerIndex :
    ∀ {N q a m p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime p → p ∣ q + 1 →
      ¬ p ∣ (a + 1) / 2 → ¬ q ∣ ArithmeticFunction.sigma 1 (p ^ N.factorization p) :=
  @OddPerfect.not_dvd_sigma_of_dvd_special_succ_of_squarefree_eulerIndex

theorem StatementGate.prime_succ_five_mod_six_of_sigma_prime_pow_eq_prime_pow :
    ∀ {p e q w : ℕ}, _root_.Nat.Prime p → p ≠ 2 → Even e → e ≠ 0 → _root_.Nat.Prime q → q % 4 =
      1 → q % 3 = 2 → ArithmeticFunction.sigma 1 (p ^ e) = q ^ w → _root_.Nat.Prime (e + 1) ∧ (e
      + 1) % 6 = 5 ∧ q % (e + 1) = 1 :=
  @OddPerfect.prime_succ_five_mod_six_of_sigma_prime_pow_eq_prime_pow

theorem StatementGate.mod_prime_five_mod_six_ne_one_of_lt_forty_one :
    ∀ {q : ℕ}, _root_.Nat.Prime q → q % 4 = 1 → q % 3 = 2 → q < 41 → ∀ l, _root_.Nat.Prime l → l
      % 6 = 5 → q % l ≠ 1 :=
  @OddPerfect.mod_prime_five_mod_six_ne_one_of_lt_forty_one

theorem StatementGate.sigma_ne_special_pow_of_two_mod_three :
    ∀ {N q a m p w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → q % 3 = 2 → (∀ l, _root_.Nat.Prime l → l % 6 = 5 → q % l ≠ 1) → _root_.Nat.Prime p → p ∣
      m → ArithmeticFunction.sigma 1 (p ^ N.factorization p) ≠ q ^ w :=
  @OddPerfect.sigma_ne_special_pow_of_two_mod_three

theorem StatementGate.three_pow_card_impure_primeFactors_le_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      3 ^ (m.primeFactors.filter (fun p => ArithmeticFunction.sigma 1 (p ^ N.factorization p) ≠
      q ^ padicValNat q (ArithmeticFunction.sigma 1 (p ^ N.factorization p)))).card ≤
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) :=
  @OddPerfect.three_pow_card_impure_primeFactors_le_eulerIndex

theorem StatementGate.three_pow_card_primeFactors_le_eulerIndex_of_two_mod_three :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → q
      % 3 = 2 → (∀ l, _root_.Nat.Prime l → l % 6 = 5 → q % l ≠ 1) → 3 ^ m.primeFactors.card ≤
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) :=
  @OddPerfect.three_pow_card_primeFactors_le_eulerIndex_of_two_mod_three

theorem StatementGate.exists_prime_five_mod_six_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → ∃ l,
      _root_.Nat.Prime l ∧ l % 6 = 5 ∧ q % l = 1 :=
  @OddPerfect.exists_prime_five_mod_six_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.forty_one_le_special_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → 41 ≤ q :=
  @OddPerfect.forty_one_le_special_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.not_squarefree_eulerIndex_of_two_mod_three_of_lt_forty_one :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → q
      % 3 = 2 → q < 41 → ¬ Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) :=
  @OddPerfect.not_squarefree_eulerIndex_of_two_mod_three_of_lt_forty_one

theorem StatementGate.two_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → 2 ≤ (Nat.gcd b
      u).primeFactors.card :=
  @OddPerfect.two_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.ordCompl_eq_one_iff_exists_eq_pow :
    ∀ {q x : ℕ}, _root_.Nat.Prime q → x ≠ 0 → (ordCompl[q] x = 1 ↔ ∃ w, x = q ^ w) :=
  @OddPerfect.ordCompl_eq_one_iff_exists_eq_pow

theorem StatementGate.prod_ordCompl_sigma_eq_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → ∏
      p ∈ m.primeFactors, ordCompl[q] (ArithmeticFunction.sigma 1 (p ^ N.factorization p)) =
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) :=
  @OddPerfect.prod_ordCompl_sigma_eq_eulerIndex

theorem StatementGate.ordCompl_sigma_dvd_eulerIndex :
    ∀ {N q a m p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime p → p ∣ m → ordCompl[q] (ArithmeticFunction.sigma 1 (p ^ N.factorization
      p)) ∣ (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) :=
  @OddPerfect.ordCompl_sigma_dvd_eulerIndex

theorem StatementGate.padicValNat_sigma_special_eq_two_mul_add :
    ∀ {N q a m b u r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → _root_.Nat.Prime r → r ≠ 2 →
      padicValNat r (ArithmeticFunction.sigma 1 (q ^ a)) = 2 * padicValNat r b + padicValNat r u :=
  @OddPerfect.padicValNat_sigma_special_eq_two_mul_add

theorem StatementGate.pow_dvd_fermat_of_pow_dvd_sigma_of_not_dvd_succ :
    ∀ {q a r k : ℕ}, _root_.Nat.Prime q → _root_.Nat.Prime r → r ≠ 2 → ¬ r ∣ a + 1 → r ^ k ∣
      ArithmeticFunction.sigma 1 (q ^ a) → r ^ k ∣ q ^ (r - 1) - 1 :=
  @OddPerfect.pow_dvd_fermat_of_pow_dvd_sigma_of_not_dvd_succ

theorem StatementGate.cube_dvd_fermat_of_dvd_of_dvd_of_not_dvd_half_succ :
    ∀ {N q a m b u r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → _root_.Nat.Prime r → r ∣ b → r ∣
      u → ¬ r ∣ (a + 1) / 2 → r ^ 3 ∣ q ^ (r - 1) - 1 :=
  @OddPerfect.cube_dvd_fermat_of_dvd_of_dvd_of_not_dvd_half_succ

theorem StatementGate.eulerIndex_eq_of_squarefree_eulerIndex :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (ArithmeticFunction.sigma 1 (m ^ 2) /
      q ^ a) = u :=
  @OddPerfect.eulerIndex_eq_of_squarefree_eulerIndex

theorem StatementGate.coprime_ordCompl_sigma_of_squarefree_eulerIndex :
    ∀ {N q a m p r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime p → p ∣ m →
      _root_.Nat.Prime r → r ∣ m → p ≠ r → Nat.Coprime (ordCompl[q] (ArithmeticFunction.sigma 1
      (p ^ N.factorization p))) (ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization
      r))) :=
  @OddPerfect.coprime_ordCompl_sigma_of_squarefree_eulerIndex

theorem StatementGate.factorization_eq_of_squarefree_eulerIndex :
    ∀ {N q a m b u r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime r → r ≠ q →
      N.factorization r = 2 * u.factorization r + 2 * b.factorization r :=
  @OddPerfect.factorization_eq_of_squarefree_eulerIndex

theorem StatementGate.sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex :
    ∀ {N q a m b u r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime r → r ∣ u → ¬ r ∣ b →
      N.factorization r = 2 ∧ ArithmeticFunction.sigma 1 (r ^ N.factorization r) = r ^ 2 + r + 1 :=
  @OddPerfect.sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex

theorem StatementGate.padicValNat_pow_pred_eq_one_of_sigma_eq :
    ∀ {p e q w : ℕ}, _root_.Nat.Prime p → e ≠ 0 → ArithmeticFunction.sigma 1 (p ^ e) = q ^ w →
      padicValNat p (q ^ w - 1) = 1 :=
  @OddPerfect.padicValNat_pow_pred_eq_one_of_sigma_eq

theorem StatementGate.not_dvd_exponent_of_sigma_eq :
    ∀ {p e q w : ℕ}, _root_.Nat.Prime p → p ≠ 2 → e ≠ 0 → ArithmeticFunction.sigma 1 (p ^ e) =
      q ^ w → ¬ p ∣ w :=
  @OddPerfect.not_dvd_exponent_of_sigma_eq

theorem StatementGate.padicValNat_half_succ_of_pure_common_of_squarefree_eulerIndex :
    ∀ {N q a m b u p w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q
      ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime p → p ∣ b → p ∣ u →
      ArithmeticFunction.sigma 1 (p ^ N.factorization p) = q ^ w → padicValNat p ((a + 1) / 2) =
      if q % p = 1 then N.factorization p - 1 else N.factorization p - 2 :=
  @OddPerfect.padicValNat_half_succ_of_pure_common_of_squarefree_eulerIndex

theorem StatementGate.mod_four_eq_one_of_dvd_pow_succ_of_dvd_sigma_even :
    ∀ {q r e k : ℕ}, _root_.Nat.Prime q → _root_.Nat.Prime r → q % 4 = 1 → r ≠ 2 → _root_.Odd k
      → r ∣ q ^ k + 1 → Even e → q ∣ ArithmeticFunction.sigma 1 (r ^ e) → r % 4 = 1 :=
  @OddPerfect.mod_four_eq_one_of_dvd_pow_succ_of_dvd_sigma_even

theorem StatementGate.not_dvd_sigma_of_dvd_special_pow_succ :
    ∀ {N q r k : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → Odd (N.factorization q) →
      _root_.Nat.Prime r → r % 4 = 3 → _root_.Odd k → r ∣ q ^ k + 1 → ¬ q ∣
      ArithmeticFunction.sigma 1 (r ^ N.factorization r) :=
  @OddPerfect.not_dvd_sigma_of_dvd_special_pow_succ

theorem StatementGate.sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → r % 4 = 3 → r ∣ q ^ ((a + 1) / 2) + 1 → r ∣ m ∧
      ArithmeticFunction.sigma 1 (r ^ N.factorization r) ∣ (ArithmeticFunction.sigma 1 (m ^ 2) /
      q ^ a) :=
  @OddPerfect.sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ

theorem StatementGate.prod_sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m → (∏
      r ∈ m.primeFactors.filter (fun r => r % 4 = 3 ∧ r ∣ q ^ ((a + 1) / 2) + 1),
      ArithmeticFunction.sigma 1 (r ^ N.factorization r)) ∣ (ArithmeticFunction.sigma 1 (m ^ 2)
      / q ^ a) :=
  @OddPerfect.prod_sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ

theorem StatementGate.exists_prime_three_mod_four_dvd_of_special_mod_eight :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → q % 8 = 5 → ∃ r, _root_.Nat.Prime r
      ∧ r % 4 = 3 ∧ r ∣ q ^ ((a + 1) / 2) + 1 ∧ r ∣ u ∧ ¬ q ∣ ArithmeticFunction.sigma 1
      (r ^ N.factorization r) :=
  @OddPerfect.exists_prime_three_mod_four_dvd_of_special_mod_eight

theorem StatementGate.exists_prime_one_mod_three_dvd_sigma_of_three_dvd :
    ∀ {p e : ℕ}, _root_.Nat.Prime p → Even e → 3 ∣ ArithmeticFunction.sigma 1 (p ^ e) → ∃ y,
      _root_.Nat.Prime y ∧ y % 3 = 1 ∧ y ∣ ArithmeticFunction.sigma 1 (p ^ e) :=
  @OddPerfect.exists_prime_one_mod_three_dvd_sigma_of_three_dvd

theorem StatementGate.two_mul_padicValNat_mul_card_le_card_divisors_filter :
    ∀ {n p : ℕ}, _root_.Odd n → _root_.Nat.Prime p → 2 * padicValNat p n * n.primeFactors.card ≤
      ((2 * n).divisors.filter (fun D => p ∣ D)).card :=
  @OddPerfect.two_mul_padicValNat_mul_card_le_card_divisors_filter

theorem StatementGate.card_pure_common_le_card_primeFactors_half_succ :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → ((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) = 1)).card ≤
      ((a + 1) / 2).primeFactors.card :=
  @OddPerfect.card_pure_common_le_card_primeFactors_half_succ

theorem StatementGate.card_impure_add_le_card_pure_common_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → (b.primeFactors.filter (fun r
      => ¬ r ∣ u ∧ ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) ≠ 1)).card +
      (if 3 ∣ u then 1 else 0) ≤ ((Nat.gcd b u).primeFactors.filter (fun r => ordCompl[q]
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) = 1)).card :=
  @OddPerfect.card_impure_add_le_card_pure_common_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.card_divisors_filter_succ_le_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → _root_.Nat.Prime p → p ∣ (a +
      1) / 2 → ((a + 1).divisors.filter (fun D => p ∣ D)).card + 1 ≤ ((Nat.gcd b
      u).primeFactors.filter (fun r => ¬ r ∣ (a + 1) / 2)).card + ((a + 1) /
      2).primeFactors.card + ((Nat.gcd b u).primeFactors.filter (fun r => ordCompl[q]
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) = 1)).card :=
  @OddPerfect.card_divisors_filter_succ_le_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.two_mul_padicValNat_mul_card_succ_le_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → _root_.Nat.Prime p → p ∣ (a +
      1) / 2 → 2 * padicValNat p ((a + 1) / 2) * ((a + 1) / 2).primeFactors.card + 1 ≤ ((Nat.gcd
      b u).primeFactors.filter (fun r => ¬ r ∣ (a + 1) / 2)).card + 2 * ((a + 1) /
      2).primeFactors.card :=
  @OddPerfect.two_mul_padicValNat_mul_card_succ_le_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.two_mul_factorization_le_card_common_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → _root_.Nat.Prime p → p ∣ b → p
      ∣ u → ordCompl[q] (ArithmeticFunction.sigma 1 (p ^ N.factorization p)) = 1 → 2 *
      N.factorization p ≤ ((Nat.gcd b u).primeFactors.filter (fun r => ¬ r ∣ (a + 1) / 2)).card
      + 5 :=
  @OddPerfect.two_mul_factorization_le_card_common_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.five_le_card_common_not_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → 5 ≤ ((Nat.gcd b
      u).primeFactors.filter (fun r => ¬ r ∣ (a + 1) / 2)).card :=
  @OddPerfect.five_le_card_common_not_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.six_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → 6 ≤ (Nat.gcd b
      u).primeFactors.card :=
  @OddPerfect.six_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.padicValNat_half_succ_add_of_sigma_eq_special_pow :
    ∀ {N q a m b u p w : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q
      ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → _root_.Nat.Prime p → p ≠ 2 → p
      ∣ ArithmeticFunction.sigma 1 (q ^ a) → ArithmeticFunction.sigma 1 (p ^ N.factorization p)
      = q ^ w → padicValNat p ((a + 1) / 2) + (if q % p = 1 then 0 else 1) = 2 * padicValNat p b
      + padicValNat p u :=
  @OddPerfect.padicValNat_half_succ_add_of_sigma_eq_special_pow

theorem StatementGate.bare_mul_nonsender_lt_sender_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → (∏ r ∈ u.primeFactors.filter
      (fun r => ¬ r ∣ b), r) * (∏ r ∈ (Nat.gcd b u).primeFactors.filter (fun r => ¬ q ∣
      ArithmeticFunction.sigma 1 (r ^ N.factorization r)), r ^ (N.factorization r - 1)) < ∏ r ∈
      (Nat.gcd b u).primeFactors.filter (fun r => q ∣ ArithmeticFunction.sigma 1
      (r ^ N.factorization r)), r :=
  @OddPerfect.bare_mul_nonsender_lt_sender_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.succ_pow_card_divisors_lt_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → _root_.Nat.Prime p → p ∣ (a +
      1) / 2 → (∀ s, _root_.Nat.Prime s → s ∣ (a + 1) / 2 → s ≤ p) → (p + 1) ^ ((a +
      1).divisors.filter (fun D => p ∣ D)).card < (p + 1) ^ ((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) = 1)).card * (∏
      s ∈ ((a + 1) / 2).primeFactors, s) * (∏ r ∈ (Nat.gcd b u).primeFactors.filter (fun r => ¬
      r ∣ (a + 1) / 2 ∧ q ∣ ArithmeticFunction.sigma 1 (r ^ N.factorization r)), r) ^ 2 :=
  @OddPerfect.succ_pow_card_divisors_lt_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.exists_common_sender_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → ∃ r, _root_.Nat.Prime r ∧ r ∣ b
      ∧ r ∣ u ∧ ¬ r ∣ (a + 1) / 2 ∧ q ∣ ArithmeticFunction.sigma 1 (r ^ N.factorization r) ∧ ¬
      Nat.Coprime (N.factorization r + 1) (q * (q - 1)) ∧ r ^ 3 ∣ q ^ (r - 1) - 1 :=
  @OddPerfect.exists_common_sender_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.exists_common_sender_sq_dvd_of_squarefree_eulerIndex_two_mod_three :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → ¬ 5 ∣ q - 1 → ∃ r,
      _root_.Nat.Prime r ∧ r ^ 2 ∣ b ∧ r ∣ u ∧ ¬ r ∣ (a + 1) / 2 ∧ q ∣ ArithmeticFunction.sigma
      1 (r ^ N.factorization r) ∧ r ^ 5 ∣ q ^ (r - 1) - 1 :=
  @OddPerfect.exists_common_sender_sq_dvd_of_squarefree_eulerIndex_two_mod_three

theorem StatementGate.not_dvd_sigma_of_dvd_sigma_of_three_mod_four :
    ∀ {r s e f : ℕ}, _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → r % 4 = 3 → s % 4 = 3 →
      Even e → Even f → s ∣ ArithmeticFunction.sigma 1 (r ^ e) → ¬ r ∣ ArithmeticFunction.sigma
      1 (s ^ f) :=
  @OddPerfect.not_dvd_sigma_of_dvd_sigma_of_three_mod_four

theorem StatementGate.not_dvd_sigma_factorization_of_dvd_sigma_of_three_mod_four :
    ∀ {N r s : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime r → _root_.Nat.Prime s → r ≠ s → r % 4
      = 3 → s % 4 = 3 → s ∣ ArithmeticFunction.sigma 1 (r ^ N.factorization r) → ¬ r ∣
      ArithmeticFunction.sigma 1 (s ^ N.factorization s) :=
  @OddPerfect.not_dvd_sigma_factorization_of_dvd_sigma_of_three_mod_four

theorem StatementGate.sq_add_add_one_ne_pow_of_fermat_dvd_succ :
    ∀ {x q w L i : ℕ}, _root_.Nat.Prime L → 1 ≤ i → L = 2 ^ 2 ^ i + 1 → L ∣ q + 1 → _root_.Odd w
      → x ^ 2 + x + 1 ≠ q ^ w :=
  @OddPerfect.sq_add_add_one_ne_pow_of_fermat_dvd_succ

theorem StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_fermat_dvd_succ :
    ∀ {N q a m b u L i : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q
      ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime L → 1 ≤ i → L = 2 ^ 2 ^ i
      + 1 → L ∣ q + 1 → ∃ p, _root_.Nat.Prime p ∧ p ∣ b ∧ p ∣ u ∧ _root_.Nat.Prime
      (N.factorization p + 1) ∧ q % (N.factorization p + 1) = 1 ∧ p ^ (N.factorization p - 2) ∣
      (a + 1) / 2 ∧ ∃ w, _root_.Odd w ∧ ArithmeticFunction.sigma 1 (p ^ N.factorization p) =
      q ^ w :=
  @OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_fermat_dvd_succ

theorem StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_four_mod_five :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 5 = 4 → ∃ p, _root_.Nat.Prime p ∧ p ∣ b
      ∧ p ∣ u ∧ _root_.Nat.Prime (N.factorization p + 1) ∧ q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧ ∃ w, _root_.Odd w ∧ ArithmeticFunction.sigma 1
      (p ^ N.factorization p) = q ^ w :=
  @OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_four_mod_five

theorem StatementGate.exists_sq_dvd_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ :
    ∀ {N q a m L i : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime L → 1 ≤ i → L
      = 2 ^ 2 ^ i + 1 → L ∣ q + 1 → ∃ p, _root_.Nat.Prime p ∧ p ^ 2 ∣ (a + 1) / 2 :=
  @OddPerfect.exists_sq_dvd_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ

theorem StatementGate.not_squarefree_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ :
    ∀ {N q a m L i : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime L → 1 ≤ i → L
      = 2 ^ 2 ^ i + 1 → L ∣ q + 1 → ¬ Squarefree ((a + 1) / 2) :=
  @OddPerfect.not_squarefree_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ

theorem StatementGate.forty_nine_le_of_squarefree_eulerIndex_of_fermat_dvd_succ :
    ∀ {N q a m L i : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime L → 1 ≤ i → L
      = 2 ^ 2 ^ i + 1 → L ∣ q + 1 → 49 ≤ a :=
  @OddPerfect.forty_nine_le_of_squarefree_eulerIndex_of_fermat_dvd_succ

theorem StatementGate.exists_pow_four_dvd_half_succ_of_squarefree_eulerIndex_of_four_mod_five :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 5 = 4 → ∃ p,
      _root_.Nat.Prime p ∧ p ^ 4 ∣ (a + 1) / 2 :=
  @OddPerfect.exists_pow_four_dvd_half_succ_of_squarefree_eulerIndex_of_four_mod_five

theorem StatementGate.one_hundred_sixty_one_le_of_squarefree_eulerIndex_of_four_mod_five :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 5 = 4 → 161 ≤ a :=
  @OddPerfect.one_hundred_sixty_one_le_of_squarefree_eulerIndex_of_four_mod_five

theorem StatementGate.card_low_one_mod_le_card_not_one_mod_of_squarefree_eulerIndex :
    ∀ {N q a m b u p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime p → q % p = 1 →
      (m.primeFactors.filter (fun r => r % p = 1 ∧ ¬ p ∣ N.factorization r)).card ≤
      (u.primeFactors.filter (fun y => y % p ≠ 1)).card :=
  @OddPerfect.card_low_one_mod_le_card_not_one_mod_of_squarefree_eulerIndex

theorem StatementGate.two_mul_le_factorization_of_dvd_factorization :
    ∀ {N q a m r p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → _root_.Nat.Prime r → r ∣ m → _root_.Nat.Prime p → p ≠ 2 → p ∣ N.factorization r → 2 * p
      ≤ N.factorization r :=
  @OddPerfect.two_mul_le_factorization_of_dvd_factorization

theorem StatementGate.card_divisors_filter_le_card_exits_add_card_high_of_squarefree_eulerIndex :
    ∀ {N q a m b u p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime p → p ∣ (a + 1) / 2 → q %
      p = 1 → ((a + 1).divisors.filter (fun D => p ∣ D)).card ≤ (u.primeFactors.filter (fun y =>
      y % p ≠ 1)).card + (m.primeFactors.filter (fun r => r % p = 1 ∧ p ∣ N.factorization
      r)).card :=
  @OddPerfect.card_divisors_filter_le_card_exits_add_card_high_of_squarefree_eulerIndex

theorem StatementGate.two_mul_le_card_primeFactors_succ_add_card_high_of_squarefree_eulerIndex :
    ∀ {N q a m b u p v : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q
      ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime p → (a + 1) / 2 = p ^ v →
      q % p = 1 → 2 * v ≤ (q + 1).primeFactors.card + (m.primeFactors.filter (fun r => r % p = 1
      ∧ p ∣ N.factorization r)).card :=
  @OddPerfect.two_mul_le_card_primeFactors_succ_add_card_high_of_squarefree_eulerIndex

theorem StatementGate.not_pow_dvd_sq_sub_one_of_dvd_sigma_prime_pow :
    ∀ {r e t Q : ℕ}, _root_.Nat.Prime r → r ≠ 2 → 2 ≤ t → t ≤ e + 1 → e + 2 ≤ 2 * t → Q ∣
      ArithmeticFunction.sigma 1 (r ^ e) → 1 < Q → ¬ r ^ t ∣ Q ^ 2 - 1 :=
  @OddPerfect.not_pow_dvd_sq_sub_one_of_dvd_sigma_prime_pow

theorem StatementGate.not_orderOf_dvd_two_mul_of_pow_dvd_sigma :
    ∀ {N q a m r j : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → _root_.Nat.Prime r → r ∣ m → ¬ r ∣ (a + 1) / 2 → m.factorization r <
      (ArithmeticFunction.sigma 1 (q ^ a)).factorization r → 0 < j → q ^ j ∣
      ArithmeticFunction.sigma 1 (r ^ N.factorization r) → ¬ orderOf (q : ZMod r) ∣ 2 * j :=
  @OddPerfect.not_orderOf_dvd_two_mul_of_pow_dvd_sigma

theorem StatementGate.factorization_sigma_lt_orderOf :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → r ∣ m → ¬ r ∣ (a + 1) / 2 → m.factorization r <
      (ArithmeticFunction.sigma 1 (q ^ a)).factorization r → (ArithmeticFunction.sigma 1
      (r ^ N.factorization r)).factorization q < orderOf (q : ZMod r) :=
  @OddPerfect.factorization_sigma_lt_orderOf

theorem StatementGate.two_mul_factorization_sigma_lt_orderOf :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → r ∣ m → ¬ r ∣ (a + 1) / 2 → m.factorization r <
      (ArithmeticFunction.sigma 1 (q ^ a)).factorization r → Even (orderOf (q : ZMod r)) → 2 *
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r)).factorization q < orderOf (q : ZMod
      r) :=
  @OddPerfect.two_mul_factorization_sigma_lt_orderOf

theorem StatementGate.factorization_sigma_lt_orderOf_of_squarefree_eulerIndex :
    ∀ {N q a m b u r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime r → r ∣ b → ¬ r ∣ (a + 1)
      / 2 → (ArithmeticFunction.sigma 1 (r ^ N.factorization r)).factorization q < orderOf (q :
      ZMod r) :=
  @OddPerfect.factorization_sigma_lt_orderOf_of_squarefree_eulerIndex

theorem StatementGate.two_mul_factorization_sigma_lt_orderOf_of_squarefree_eulerIndex :
    ∀ {N q a m b u r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime r → r ∣ b → ¬ r ∣ (a + 1)
      / 2 → Even (orderOf (q : ZMod r)) → 2 * (ArithmeticFunction.sigma 1 (r ^ N.factorization
      r)).factorization q < orderOf (q : ZMod r) :=
  @OddPerfect.two_mul_factorization_sigma_lt_orderOf_of_squarefree_eulerIndex

theorem StatementGate.prime_succ_and_orderOf_eq_of_ordCompl_sigma_lt :
    ∀ {r q e : ℕ}, _root_.Nat.Prime r → r ≠ 2 → _root_.Nat.Prime q → 5 ≤ q → r ≠ q → Even e → 0
      < e → ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ e)) < r ^ 2 + r + 1 → _root_.Nat.Prime
      (e + 1) ∧ orderOf (r : ZMod q) = e + 1 :=
  @OddPerfect.prime_succ_and_orderOf_eq_of_ordCompl_sigma_lt

theorem StatementGate.succ_pow_card_divisors_le_of_squarefree_eulerIndex_short_cofactor :
    ∀ {N q a m b u p : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣
      m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → _root_.Nat.Prime p → p ∣ (a +
      1) / 2 → (∀ s, _root_.Nat.Prime s → s ∣ (a + 1) / 2 → s ≤ p) → (p + 1) ^ ((a +
      1).divisors.filter (fun D => p ∣ D)).card ≤ (p + 1) ^ ((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) = 1)).card * (∏
      s ∈ ((a + 1) / 2).primeFactors, s) * (∏ r ∈ (Nat.gcd b u).primeFactors.filter (fun r => ¬
      r ∣ (a + 1) / 2 ∧ ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) < r ^ 2
      + r + 1), r) ^ 2 :=
  @OddPerfect.succ_pow_card_divisors_le_of_squarefree_eulerIndex_short_cofactor

theorem StatementGate.exists_common_prime_short_cofactor_of_squarefree_eulerIndex :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → q % 3 = 2 → ∃ r, _root_.Nat.Prime r ∧ r ∣ b
      ∧ r ∣ u ∧ ¬ r ∣ (a + 1) / 2 ∧ _root_.Nat.Prime (N.factorization r + 1) ∧ orderOf (r : ZMod
      q) = N.factorization r + 1 ∧ N.factorization r + 1 ∣ q - 1 ∧ 1 < ordCompl[q]
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) ∧ ordCompl[q]
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) < r ^ 2 + r + 1 ∧ q ∣
      ArithmeticFunction.sigma 1 (r ^ N.factorization r) :=
  @OddPerfect.exists_common_prime_short_cofactor_of_squarefree_eulerIndex

theorem StatementGate.sq_add_add_one_ne_pow_of_neg_seven_not_isSquare :
    ∀ {x q w K : ℕ}, _root_.Nat.Prime K → K ∣ q + 1 → ¬ IsSquare (-7 : ZMod K) → _root_.Odd w →
      x ^ 2 + x + 1 ≠ q ^ w :=
  @OddPerfect.sq_add_add_one_ne_pow_of_neg_seven_not_isSquare

theorem StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_witnesses :
    ∀ {N q a m b u K L : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q
      ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime K → K ∣ q + 1 → ¬ IsSquare
      (-7 : ZMod K) → _root_.Nat.Prime L → L ≠ 2 → L ∣ ArithmeticFunction.sigma 1 (q ^ a) → Even
      (orderOf (q : ZMod L)) → (∀ t, _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1)
      ∧ ∀ x, ∑ i ∈ Finset.range t, x ^ i ≠ L) → ∃ p, _root_.Nat.Prime p ∧ p ∣ b ∧ p ∣ u ∧
      _root_.Nat.Prime (N.factorization p + 1) ∧ q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧ ∃ w, _root_.Odd w ∧ ArithmeticFunction.sigma 1
      (p ^ N.factorization p) = q ^ w :=
  @OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_witnesses

theorem StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_witnesses_dvd_succ :
    ∀ {N q a m b u K L : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q
      ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime K → K ∣ q + 1 → ¬ IsSquare
      (-7 : ZMod K) → _root_.Nat.Prime L → L ≠ 2 → L ∣ q + 1 → (∀ t, _root_.Nat.Prime t → t ≠ 2
      → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t, x ^ i ≠ L) → ∃ p,
      _root_.Nat.Prime p ∧ p ∣ b ∧ p ∣ u ∧ _root_.Nat.Prime (N.factorization p + 1) ∧ q %
      (N.factorization p + 1) = 1 ∧ p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧ ∃ w, _root_.Odd
      w ∧ ArithmeticFunction.sigma 1 (p ^ N.factorization p) = q ^ w :=
  @OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_witnesses_dvd_succ

theorem StatementGate.not_squarefree_half_succ_of_squarefree_eulerIndex_of_witnesses :
    ∀ {N q a m K L : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime K → K ∣ q + 1
      → ¬ IsSquare (-7 : ZMod K) → _root_.Nat.Prime L → L ≠ 2 → L ∣ ArithmeticFunction.sigma 1
      (q ^ a) → Even (orderOf (q : ZMod L)) → (∀ t, _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t
      ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t, x ^ i ≠ L) → ¬ Squarefree ((a + 1) / 2) :=
  @OddPerfect.not_squarefree_half_succ_of_squarefree_eulerIndex_of_witnesses

theorem StatementGate.forty_nine_le_of_squarefree_eulerIndex_of_witnesses :
    ∀ {N q a m K L : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime K → K ∣ q + 1
      → ¬ IsSquare (-7 : ZMod K) → _root_.Nat.Prime L → L ≠ 2 → L ∣ ArithmeticFunction.sigma 1
      (q ^ a) → Even (orderOf (q : ZMod L)) → (∀ t, _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t
      ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t, x ^ i ≠ L) → 49 ≤ a :=
  @OddPerfect.forty_nine_le_of_squarefree_eulerIndex_of_witnesses

theorem StatementGate.pow_dvd_cofactor_pow_sub_one :
    ∀ {N q a m r J : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → _root_.Nat.Prime r → r ∣ m → ¬ r ∣ (a + 1) / 2 → orderOf (q : ZMod r) ∣
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r)).factorization q * J → ((r :
      ℤ) ^ (ArithmeticFunction.sigma 1 (q ^ a)).factorization r) ∣ ((1 - (r : ℤ)) *
      ((ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) : ℕ) : ℤ)) ^ J - 1 :=
  @OddPerfect.pow_dvd_cofactor_pow_sub_one

theorem StatementGate.factorization_sigma_special_lt_three_mul :
    ∀ {N q a m r J : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → _root_.Nat.Prime r → r ∣ m → ¬ r ∣ (a + 1) / 2 → ordCompl[q] (ArithmeticFunction.sigma 1
      (r ^ N.factorization r)) < r ^ 2 + r + 1 → 0 < J → orderOf (q : ZMod r) ∣
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r)).factorization q * J →
      (ArithmeticFunction.sigma 1 (q ^ a)).factorization r < 3 * J :=
  @OddPerfect.factorization_sigma_special_lt_three_mul

theorem StatementGate.factorization_pred_lt_three_mul_of_squarefree_eulerIndex :
    ∀ {N q a m b u r J : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q
      ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime r → r ∣ b → r ∣ u → ¬ r ∣
      (a + 1) / 2 → ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) < r ^ 2 + r
      + 1 → 0 < J → orderOf (q : ZMod r) ∣ (ArithmeticFunction.sigma 1 (r ^ N.factorization
      r)).factorization q * J → N.factorization r - 1 < 3 * J :=
  @OddPerfect.factorization_pred_lt_three_mul_of_squarefree_eulerIndex

theorem StatementGate.not_sq_dvd_cofactor_pow_pred_sub_one :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → r ∣ m → r ^ 2 ∣ q ^ (r - 1) - 1 → ¬ r ^ 2 ∣ (ordCompl[q]
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r))) ^ (r - 1) - 1 :=
  @OddPerfect.not_sq_dvd_cofactor_pow_pred_sub_one

theorem StatementGate.exists_prime_dvd_row_not_wieferich :
    ∀ {N q a m r : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      _root_.Nat.Prime r → r ∣ m → r ^ 2 ∣ q ^ (r - 1) - 1 → ∃ y, _root_.Nat.Prime y ∧ y ≠ q ∧ y
      ∣ ArithmeticFunction.sigma 1 (r ^ N.factorization r) ∧ y ∣ (ArithmeticFunction.sigma 1
      (m ^ 2) / q ^ a) ∧ ¬ r ^ 2 ∣ y ^ (r - 1) - 1 :=
  @OddPerfect.exists_prime_dvd_row_not_wieferich

theorem StatementGate.card_witnesses_le_two_mul_card_pure_common_of_squarefree_eulerIndex :
    ∀ {N q a m b u K : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N =
      q ^ a * m ^ 2 → ¬ q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree
      u → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime K → K ∣ q +
      1 → ¬ IsSquare (-7 : ZMod K) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L ≠ 2 ∧ L ∣
      ArithmeticFunction.sigma 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧ ∀ t, _root_.Nat.Prime t
      → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t, x ^ i ≠ L) → W.card ≤
      2 * ((Nat.gcd b u).primeFactors.filter (fun r => ordCompl[q] (ArithmeticFunction.sigma 1
      (r ^ N.factorization r)) = 1)).card :=
  @OddPerfect.card_witnesses_le_two_mul_card_pure_common_of_squarefree_eulerIndex

theorem StatementGate.card_witnesses_le_two_mul_card_sq_dvd_half_succ_of_squarefree_eulerIndex :
    ∀ {N q a m K : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a *
      m ^ 2 → ¬ q ∣ m → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) →
      _root_.Nat.Prime K → K ∣ q + 1 → ¬ IsSquare (-7 : ZMod K) → (∀ L ∈ W, _root_.Nat.Prime L ∧
      L ≠ 2 ∧ L ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧ ∀ t,
      _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t,
      x ^ i ≠ L) → W.card ≤ 2 * (((a + 1) / 2).primeFactors.filter (fun p => p ^ 2 ∣ (a + 1) /
      2)).card :=
  @OddPerfect.card_witnesses_le_two_mul_card_sq_dvd_half_succ_of_squarefree_eulerIndex

theorem StatementGate.exists_two_sq_dvd_half_succ_of_squarefree_eulerIndex_of_three_witnesses :
    ∀ {N q a m K : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a *
      m ^ 2 → ¬ q ∣ m → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) →
      _root_.Nat.Prime K → K ∣ q + 1 → ¬ IsSquare (-7 : ZMod K) → (∀ L ∈ W, _root_.Nat.Prime L ∧
      L ≠ 2 ∧ L ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧ ∀ t,
      _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t,
      x ^ i ≠ L) → 3 ≤ W.card → ∃ p r, _root_.Nat.Prime p ∧ _root_.Nat.Prime r ∧ p ≠ r ∧ p ^ 2 ∣
      (a + 1) / 2 ∧ r ^ 2 ∣ (a + 1) / 2 :=
  @OddPerfect.exists_two_sq_dvd_half_succ_of_squarefree_eulerIndex_of_three_witnesses

theorem StatementGate.four_hundred_forty_nine_le_of_squarefree_eulerIndex_of_three_witnesses :
    ∀ {N q a m K : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a *
      m ^ 2 → ¬ q ∣ m → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) →
      _root_.Nat.Prime K → K ∣ q + 1 → ¬ IsSquare (-7 : ZMod K) → (∀ L ∈ W, _root_.Nat.Prime L ∧
      L ≠ 2 ∧ L ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧ ∀ t,
      _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x, ∑ i ∈ Finset.range t,
      x ^ i ≠ L) → 3 ≤ W.card → 449 ≤ a :=
  @OddPerfect.four_hundred_forty_nine_le_of_squarefree_eulerIndex_of_three_witnesses

theorem StatementGate.card_witnesses_le_two_mul_card_pure_common_add_two :
    ∀ {N q a m b u : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a
      * m ^ 2 → ¬ q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L
      ≠ 2 ∧ L ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧ ∀ t,
      _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x, _root_.Nat.Prime x → x ≠
      2 → ∑ i ∈ Finset.range t, x ^ i ≠ L) → W.card ≤ 2 * ((Nat.gcd b u).primeFactors.filter
      (fun r => ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) = 1)).card + 2 :=
  @OddPerfect.card_witnesses_le_two_mul_card_pure_common_add_two

theorem StatementGate.card_witnesses_le_two_mul_card_pure_common_of_ne_sq_add_add_one :
    ∀ {N q a m b u : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a
      * m ^ 2 → ¬ q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ x, _root_.Nat.Prime x → x ^ 2
      + x + 1 ≠ q) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L ≠ 2 ∧ L ∣ ArithmeticFunction.sigma 1
      (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧ ∀ t, _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t
      ∣ q * (q - 1) ∧ ∀ x, _root_.Nat.Prime x → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L) →
      W.card ≤ 2 * ((Nat.gcd b u).primeFactors.filter (fun r => ordCompl[q]
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) = 1)).card :=
  @OddPerfect.card_witnesses_le_two_mul_card_pure_common_of_ne_sq_add_add_one

theorem StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_three_witnesses :
    ∀ {N q a m b u : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a
      * m ^ 2 → ¬ q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L
      ≠ 2 ∧ L ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧ ∀ t,
      _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x, _root_.Nat.Prime x → x ≠
      2 → ∑ i ∈ Finset.range t, x ^ i ≠ L) → 3 ≤ W.card → ∃ p, _root_.Nat.Prime p ∧ p ∣ b ∧ p ∣
      u ∧ _root_.Nat.Prime (N.factorization p + 1) ∧ q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧ ∃ w, _root_.Odd w ∧ ArithmeticFunction.sigma 1
      (p ^ N.factorization p) = q ^ w :=
  @OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_three_witnesses

theorem StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_witness_of_ne_sq_add_add_one :
    ∀ {N q a m b u : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a
      * m ^ 2 → ¬ q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ x, _root_.Nat.Prime x → x ^ 2
      + x + 1 ≠ q) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L ≠ 2 ∧ L ∣ ArithmeticFunction.sigma 1
      (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧ ∀ t, _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t
      ∣ q * (q - 1) ∧ ∀ x, _root_.Nat.Prime x → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L) → 1 ≤
      W.card → ∃ p, _root_.Nat.Prime p ∧ p ∣ b ∧ p ∣ u ∧ _root_.Nat.Prime (N.factorization p +
      1) ∧ q % (N.factorization p + 1) = 1 ∧ p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧ ∃ w,
      _root_.Odd w ∧ ArithmeticFunction.sigma 1 (p ^ N.factorization p) = q ^ w :=
  @OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_witness_of_ne_sq_add_add_one

theorem StatementGate.forty_nine_le_of_squarefree_eulerIndex_of_three_witnesses :
    ∀ {N q a m : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a *
      m ^ 2 → ¬ q ∣ m → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ L ∈ W,
      _root_.Nat.Prime L ∧ L ≠ 2 ∧ L ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ Even (orderOf (q :
      ZMod L)) ∧ ∀ t, _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x,
      _root_.Nat.Prime x → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L) → 3 ≤ W.card → 49 ≤ a :=
  @OddPerfect.forty_nine_le_of_squarefree_eulerIndex_of_three_witnesses

theorem StatementGate.four_hundred_forty_nine_le_of_squarefree_eulerIndex_of_five_witnesses :
    ∀ {N q a m : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a *
      m ^ 2 → ¬ q ∣ m → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ L ∈ W,
      _root_.Nat.Prime L ∧ L ≠ 2 ∧ L ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ Even (orderOf (q :
      ZMod L)) ∧ ∀ t, _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x,
      _root_.Nat.Prime x → x ≠ 2 → ∑ i ∈ Finset.range t, x ^ i ≠ L) → 5 ≤ W.card → 449 ≤ a :=
  @OddPerfect.four_hundred_forty_nine_le_of_squarefree_eulerIndex_of_five_witnesses

theorem StatementGate.four_hundred_forty_nine_le_of_three_witnesses_of_ne_sq_add_add_one :
    ∀ {N q a m : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a *
      m ^ 2 → ¬ q ∣ m → Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ x,
      _root_.Nat.Prime x → x ^ 2 + x + 1 ≠ q) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L ≠ 2 ∧ L ∣
      ArithmeticFunction.sigma 1 (q ^ a) ∧ Even (orderOf (q : ZMod L)) ∧ ∀ t, _root_.Nat.Prime t
      → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x, _root_.Nat.Prime x → x ≠ 2 → ∑ i ∈
      Finset.range t, x ^ i ≠ L) → 3 ≤ W.card → 449 ≤ a :=
  @OddPerfect.four_hundred_forty_nine_le_of_three_witnesses_of_ne_sq_add_add_one

theorem StatementGate.sigma_prime_pow_ne_prime_pow_mul_of_repunit_test :
    ∀ {x e q w L : ℕ}, _root_.Nat.Prime x → Even e → _root_.Nat.Prime q → _root_.Nat.Prime L → L
      ≠ q → q % L ≠ 1 → (∀ t, _root_.Nat.Prime t → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∑ i ∈
      Finset.range t, x ^ i ≠ L) → ArithmeticFunction.sigma 1 (x ^ e) ≠ q ^ w * L :=
  @OddPerfect.sigma_prime_pow_ne_prime_pow_mul_of_repunit_test

theorem StatementGate.ordCompl_sigma_ne_one_of_not_dvd_half_succ_of_squarefree_eulerIndex :
    ∀ {N q a m L : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → _root_.Nat.Prime L → L ∣ m → ¬ L
      ∣ (a + 1) / 2 → ordCompl[q] (ArithmeticFunction.sigma 1 (L ^ N.factorization L)) ≠ 1 :=
  @OddPerfect.ordCompl_sigma_ne_one_of_not_dvd_half_succ_of_squarefree_eulerIndex

theorem StatementGate.card_pure_bare_le_one_of_squarefree_eulerIndex :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (u.primeFactors.filter (fun r => ¬ r ∣ b ∧
      ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) = 1)).card ≤ 1 :=
  @OddPerfect.card_pure_bare_le_one_of_squarefree_eulerIndex

theorem StatementGate.card_protected_le_two_mul_card_pure_of_squarefree_eulerIndex :
    ∀ {N q a m b u : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a
      * m ^ 2 → ¬ q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L
      ∣ m ∧ ordCompl[q] (ArithmeticFunction.sigma 1 (L ^ N.factorization L)) ≠ 1 ∧ ∀ x,
      _root_.Nat.Prime x → x ∣ m → ∀ w, ArithmeticFunction.sigma 1 (x ^ N.factorization x) ≠
      q ^ w * L) → W.card ≤ 2 * (((Nat.gcd b u).primeFactors.filter (fun r => ordCompl[q]
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) = 1)).card + (u.primeFactors.filter
      (fun r => ¬ r ∣ b ∧ ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) =
      1)).card) :=
  @OddPerfect.card_protected_le_two_mul_card_pure_of_squarefree_eulerIndex

theorem StatementGate.card_protected_le_two_mul_card_pure_common_add_two :
    ∀ {N q a m b u : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a
      * m ^ 2 → ¬ q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L
      ∣ m ∧ ordCompl[q] (ArithmeticFunction.sigma 1 (L ^ N.factorization L)) ≠ 1 ∧ ∀ x,
      _root_.Nat.Prime x → x ∣ m → ∀ w, ArithmeticFunction.sigma 1 (x ^ N.factorization x) ≠
      q ^ w * L) → W.card ≤ 2 * ((Nat.gcd b u).primeFactors.filter (fun r => ordCompl[q]
      (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) = 1)).card + 2 :=
  @OddPerfect.card_protected_le_two_mul_card_pure_common_add_two

theorem StatementGate.card_protected_le_two_mul_card_pure_common_of_ne_sq_add_add_one :
    ∀ {N q a m b u : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a
      * m ^ 2 → ¬ q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ x, _root_.Nat.Prime x → x ^ 2
      + x + 1 ≠ q) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L ∣ m ∧ ordCompl[q]
      (ArithmeticFunction.sigma 1 (L ^ N.factorization L)) ≠ 1 ∧ ∀ x, _root_.Nat.Prime x → x ∣ m
      → ∀ w, ArithmeticFunction.sigma 1 (x ^ N.factorization x) ≠ q ^ w * L) → W.card ≤ 2 *
      ((Nat.gcd b u).primeFactors.filter (fun r => ordCompl[q] (ArithmeticFunction.sigma 1
      (r ^ N.factorization r)) = 1)).card :=
  @OddPerfect.card_protected_le_two_mul_card_pure_common_of_ne_sq_add_add_one

theorem StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_three_protected :
    ∀ {N q a m b u : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a
      * m ^ 2 → ¬ q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L
      ∣ m ∧ ordCompl[q] (ArithmeticFunction.sigma 1 (L ^ N.factorization L)) ≠ 1 ∧ ∀ x,
      _root_.Nat.Prime x → x ∣ m → ∀ w, ArithmeticFunction.sigma 1 (x ^ N.factorization x) ≠
      q ^ w * L) → 3 ≤ W.card → ∃ p, _root_.Nat.Prime p ∧ p ∣ b ∧ p ∣ u ∧ _root_.Nat.Prime
      (N.factorization p + 1) ∧ q % (N.factorization p + 1) = 1 ∧ p ^ (N.factorization p - 2) ∣
      (a + 1) / 2 ∧ ∃ w, _root_.Odd w ∧ ArithmeticFunction.sigma 1 (p ^ N.factorization p) =
      q ^ w :=
  @OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_three_protected

theorem StatementGate.card_outside_witnesses_le_two_mul_card_pure_of_squarefree_eulerIndex :
    ∀ {N q a m b u : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a
      * m ^ 2 → ¬ q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L
      ≠ 2 ∧ L ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ ¬ L ∣ (a + 1) / 2 ∧ ∀ t, _root_.Nat.Prime t
      → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x, _root_.Nat.Prime x → x ≠ 2 → ∑ i ∈
      Finset.range t, x ^ i ≠ L) → W.card ≤ 2 * (((Nat.gcd b u).primeFactors.filter (fun r =>
      ordCompl[q] (ArithmeticFunction.sigma 1 (r ^ N.factorization r)) = 1)).card +
      (u.primeFactors.filter (fun r => ¬ r ∣ b ∧ ordCompl[q] (ArithmeticFunction.sigma 1
      (r ^ N.factorization r)) = 1)).card) :=
  @OddPerfect.card_outside_witnesses_le_two_mul_card_pure_of_squarefree_eulerIndex

theorem StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_three_outside_witnesses :
    ∀ {N q a m b u : ℕ}, ∀ {W : Finset ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a
      * m ^ 2 → ¬ q ∣ m → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → (∀ L ∈ W, _root_.Nat.Prime L ∧ L
      ≠ 2 ∧ L ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ ¬ L ∣ (a + 1) / 2 ∧ ∀ t, _root_.Nat.Prime t
      → t ≠ 2 → t ∣ L - 1 → ¬ t ∣ q * (q - 1) ∧ ∀ x, _root_.Nat.Prime x → x ≠ 2 → ∑ i ∈
      Finset.range t, x ^ i ≠ L) → 3 ≤ W.card → ∃ p, _root_.Nat.Prime p ∧ p ∣ b ∧ p ∣ u ∧
      _root_.Nat.Prime (N.factorization p + 1) ∧ q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧ ∃ w, _root_.Odd w ∧ ArithmeticFunction.sigma 1
      (p ^ N.factorization p) = q ^ w :=
  @OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_three_outside_witnesses

theorem StatementGate.exists_eq_mul_three_pow_of_squarefree_ordCompl_three_eulerIndex :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ordCompl[3] (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) → ∃ k, m = u * b * 3 ^ k :=
  @OddPerfect.exists_eq_mul_three_pow_of_squarefree_ordCompl_three_eulerIndex

theorem StatementGate.pure_common_prime_of_squarefree_ordCompl_three_eulerIndex :
    ∀ {N q a m b u : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m
      → ArithmeticFunction.sigma 1 (q ^ a) / 2 = b ^ 2 * u → Squarefree u → Squarefree
      (ordCompl[3] (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) → q % 3 = 2 → ∃ p,
      _root_.Nat.Prime p ∧ p ∣ b ∧ p ∣ u ∧ p % 3 = 1 ∧ N.factorization p % 6 = 4 ∧
      _root_.Nat.Prime (N.factorization p + 1) ∧ q % (N.factorization p + 1) = 1 ∧
      p ^ (N.factorization p - 2) ∣ (a + 1) / 2 ∧ ∃ w, _root_.Odd w ∧ ArithmeticFunction.sigma 1
      (p ^ N.factorization p) = q ^ w :=
  @OddPerfect.pure_common_prime_of_squarefree_ordCompl_three_eulerIndex

theorem StatementGate.exists_sq_dvd_half_succ_of_squarefree_ordCompl_three_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ordCompl[3] (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) → q % 3 = 2 → ∃ p,
      _root_.Nat.Prime p ∧ p % 3 = 1 ∧ p ^ 2 ∣ (a + 1) / 2 :=
  @OddPerfect.exists_sq_dvd_half_succ_of_squarefree_ordCompl_three_eulerIndex

theorem StatementGate.not_squarefree_half_succ_of_squarefree_ordCompl_three_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ordCompl[3] (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) → q % 3 = 2 → ¬
      Squarefree ((a + 1) / 2) :=
  @OddPerfect.not_squarefree_half_succ_of_squarefree_ordCompl_three_eulerIndex

theorem StatementGate.ninety_seven_le_of_squarefree_ordCompl_three_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ordCompl[3] (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) → q % 3 = 2 → 97 ≤ a :=
  @OddPerfect.ninety_seven_le_of_squarefree_ordCompl_three_eulerIndex

theorem StatementGate.forty_one_le_special_of_squarefree_ordCompl_three_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ordCompl[3] (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a)) → q % 3 = 2 → 41 ≤ q :=
  @OddPerfect.forty_one_le_special_of_squarefree_ordCompl_three_eulerIndex

theorem StatementGate.eq_three_of_sigma_prime_pow_eq_thirteen_pow :
    ∀ {x e w : ℕ}, _root_.Nat.Prime x → e ≠ 0 → ArithmeticFunction.sigma 1 (x ^ e) = 13 ^ w → x
      = 3 ∧ e = 2 :=
  @OddPerfect.eq_three_of_sigma_prime_pow_eq_thirteen_pow

theorem StatementGate.sigma_prime_pow_ne_thirteen_pow_mul_sixty_one :
    ∀ {x e w : ℕ}, _root_.Nat.Prime x → ArithmeticFunction.sigma 1 (x ^ e) ≠ 13 ^ w * 61 :=
  @OddPerfect.sigma_prime_pow_ne_thirteen_pow_mul_sixty_one

theorem StatementGate.not_squarefree_eulerIndex_of_special_eq_thirteen :
    ∀ {N a m : ℕ}, _root_.OddPerfect N → N = 13 ^ a * m ^ 2 → ¬ 13 ∣ m → ¬ Squarefree
      (ArithmeticFunction.sigma 1 (m ^ 2) / 13 ^ a) :=
  @OddPerfect.not_squarefree_eulerIndex_of_special_eq_thirteen

theorem StatementGate.thirty_seven_le_special_of_squarefree_eulerIndex :
    ∀ {N q a m : ℕ}, _root_.OddPerfect N → _root_.Nat.Prime q → N = q ^ a * m ^ 2 → ¬ q ∣ m →
      Squarefree (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ a) → 37 ≤ q :=
  @OddPerfect.thirty_seven_le_special_of_squarefree_eulerIndex

/-! ## The Turing machine -/

example : OddPerfect.TuringOPN.Halts ↔
    ∃ (k : ℕ) (c : OddPerfect.TuringOPN.Cfg),
      OddPerfect.TuringOPN.run k OddPerfect.TuringOPN.init = some c ∧
        OddPerfect.TuringOPN.step c = none := Iff.rfl

example : OddPerfect.TuringOPN.St → Int → (Int → Bool) → OddPerfect.TuringOPN.Cfg :=
  OddPerfect.TuringOPN.Cfg.mk

example (c : OddPerfect.TuringOPN.Cfg) : OddPerfect.TuringOPN.run 0 c = some c := rfl

example (k : ℕ) (c : OddPerfect.TuringOPN.Cfg) :
    OddPerfect.TuringOPN.run (k + 1) c =
      Option.bind (OddPerfect.TuringOPN.step c) (OddPerfect.TuringOPN.run k) := rfl

example : OddPerfect.TuringOPN.init =
    OddPerfect.TuringOPN.Cfg.mk OddPerfect.TuringOPN.St.A 0 (fun _ => false) := rfl

example (c : OddPerfect.TuringOPN.Cfg) :
    OddPerfect.TuringOPN.step c =
      match OddPerfect.TuringOPN.table (OddPerfect.TuringOPN.Cfg.state c)
          (OddPerfect.TuringOPN.Cfg.tape c (OddPerfect.TuringOPN.Cfg.pos c)) with
      | none => none
      | some (w, d, q) => some (OddPerfect.TuringOPN.Cfg.mk q
          (OddPerfect.TuringOPN.Cfg.pos c + OddPerfect.TuringOPN.Dir.delta d)
          (fun x => if x = OddPerfect.TuringOPN.Cfg.pos c then w
            else OddPerfect.TuringOPN.Cfg.tape c x)) := rfl

example : OddPerfect.TuringOPN.Dir.delta OddPerfect.TuringOPN.Dir.L = -1 := rfl

example : OddPerfect.TuringOPN.Dir.delta OddPerfect.TuringOPN.Dir.R = 1 := rfl

/-! The transition table, cell by cell (the bbchallenge string in the docstring of
`OddPerfect/TuringOPNCode.lean`, state `A` to `X`, reading 0 and then 1). -/

example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.A false =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.O) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.A true =
    some (false, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.T) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.B false =
    some (false, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.I) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.B true =
    some (false, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.C) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.C false =
    some (false, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.D) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.C true =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.C) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.D false =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.E) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.D true =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.D) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.E false =
    some (false, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.G) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.E true =
    some (false, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.F) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.F false =
    some (false, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.H) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.F true =
    some (true, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.F) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.G false =
    some (false, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.E) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.G true =
    some (true, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.G) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.H false =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.B) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.H true =
    some (true, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.H) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.I false =
    some (false, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.K) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.I true =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.J) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.J false =
    some (true, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.S) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.J true =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.J) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.K false =
    some (false, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.L) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.K true =
    some (true, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.K) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.L false =
    some (false, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.M) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.L true =
    some (true, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.L) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.M false =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.N) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.M true =
    some (true, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.M) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.N false =
    some (false, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.U) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.N true =
    some (false, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.O) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.O false =
    some (false, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.P) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.O true =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.O) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.P false =
    some (false, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.Q) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.P true =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.P) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.Q false =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.R) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.Q true =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.Q) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.R false =
    some (false, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.S) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.R true =
    some (false, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.K) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.S false =
    some (false, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.A) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.S true =
    some (true, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.S) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.T false =
    some (false, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.B) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.T true =
    some (true, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.T) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.U false =
    some (false, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.V) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.U true =
    some (false, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.W) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.V false = none := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.V true =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.X) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.W false =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.X) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.W true =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.W) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.X false =
    some (true, OddPerfect.TuringOPN.Dir.L, OddPerfect.TuringOPN.St.K) := rfl
example : OddPerfect.TuringOPN.table OddPerfect.TuringOPN.St.X true =
    some (true, OddPerfect.TuringOPN.Dir.R, OddPerfect.TuringOPN.St.X) := rfl

theorem StatementGate.turing_halts_iff_exists_oddPerfect :
    OddPerfect.TuringOPN.Halts ↔ ∃ N : ℕ, _root_.OddPerfect N :=
  @OddPerfect.TuringOPN.halts_iff_exists_oddPerfect

/-! ## The check of the statements -/

namespace StatementGate

open Lean Elab Command

/-- The project definitions that the statements above may mention. -/
def allowedDefinitions : List Name :=
  [``OddPerfect, ``OddPerfectConjecture, ``OddPerfect.Cert.Fact,
    ``OddPerfect.Cert.Cert, ``OddPerfect.Cert.check, ``OddPerfect.Cert.State.Holds,
    ``OddPerfect.TwoExcEngine.Params, ``OddPerfect.TwoExcEngine.Params.E,
    ``OddPerfect.TwoExcEngine.Params.V3, ``OddPerfect.TwoExcEngine.Params.e4,
    ``OddPerfect.TwoExcEngine.Params.landed, ``OddPerfect.TwoExcEngine.Key,
    ``OddPerfect.TwoExcEngine.Cert, ``OddPerfect.TwoExcEngine.Fam,
    ``OddPerfect.TwoExcEngine.FamV, ``OddPerfect.TwoExcEngine.Holds,
    ``OddPerfect.TwoExcEngine.DefSound, ``OddPerfect.TwoExcEngine.paramsOK,
    ``OddPerfect.TwoExcEngine.rootKeysV, ``OddPerfect.TwoExcEngine.checkV,
    ``OddPerfect.ball, ``OddPerfect.TuringOPN.Halts, ``OddPerfect.rootExponent,
    ``OddPerfect.rootModulus]

/-- The inventory: every restatement of this file, paired with the library theorem that proves
it. The check requires the theorems `StatementGate.*` to be exactly the first components, each
proved by the second component alone; a restatement removed from the file, or added without
an entry here, fails the check. -/
def expected : List (Name × Name) :=
  [(`StatementGate.lower_bound, ``OddPerfect.LowerBoundTwo.lower_bound),
    (`StatementGate.lt_two_pow_four_pow, ``OddPerfect.lt_two_pow_four_pow),
    (`StatementGate.five_le_card_primeFactors, ``OddPerfect.five_le_card_primeFactors),
    (`StatementGate.six_le_card_primeFactors, ``OddPerfect.six_le_card_primeFactors),
    (`StatementGate.seven_le_card_primeFactors, ``OddPerfect.seven_le_card_primeFactors),
    (`StatementGate.exists_prime_dvd_of_card_eq_six, ``OddPerfect.exists_prime_dvd_of_card_eq_six),
    (`StatementGate.ten_le_card_primeFactors_of_not_three_dvd,
      ``OddPerfect.ten_le_card_primeFactors_of_not_three_dvd),
    (`StatementGate.fifteen_le_card_primeFactors_of_not_three_dvd_of_not_five_dvd,
      ``OddPerfect.fifteen_le_card_primeFactors_of_not_three_dvd_of_not_five_dvd),
    (`StatementGate.sixteen_le_card_primeFactors_of_not_three_not_five,
      ``OddPerfect.sixteen_le_card_primeFactors_of_not_three_not_five),
    (`StatementGate.three_mul_minFac_lt, ``OddPerfect.three_mul_minFac_lt),
    (`StatementGate.card_primeFactors_le_of_equal_exponents,
      ``OddPerfect.card_primeFactors_le_of_equal_exponents),
    (`StatementGate.lt_two_pow_four_pow_of_equal_exponents,
      ``OddPerfect.lt_two_pow_four_pow_of_equal_exponents),
    (`StatementGate.finite_setOf_equal_exponents, ``OddPerfect.finite_setOf_equal_exponents),
    (`StatementGate.card_primeFactors_le_of_prime_pow_index,
      ``OddPerfect.card_primeFactors_le_of_prime_pow_index),
    (`StatementGate.lt_two_pow_four_pow_of_prime_pow_index,
      ``OddPerfect.lt_two_pow_four_pow_of_prime_pow_index),
    (`StatementGate.card_primeFactors_le_of_prime_pow_index_receivers,
      ``OddPerfect.card_primeFactors_le_of_prime_pow_index_receivers),
    (`StatementGate.card_primeFactors_le_of_common_index,
      ``OddPerfect.card_primeFactors_le_of_common_index),
    (`StatementGate.restrained_omega_ge, ``OddPerfect.restrained_omega_ge),
    (`StatementGate.rad_pow_fourteen_lt, ``OddPerfect.rad_pow_fourteen_lt),
    (`StatementGate.rad_pow_twentysix_lt, ``OddPerfect.rad_pow_twentysix_lt),
    (`StatementGate.twentyone_mul_omega_le, ``OddPerfect.twentyone_mul_omega_le),
    (`StatementGate.eight_mul_omega_le_of_not_three_dvd,
      ``OddPerfect.eight_mul_omega_le_of_not_three_dvd),
    (`StatementGate.ninetynine_mul_omega_le, ``OddPerfect.ninetynine_mul_omega_le),
    (`StatementGate.fiftyone_mul_omega_le_of_not_three_dvd,
      ``OddPerfect.fiftyone_mul_omega_le_of_not_three_dvd),
    (`StatementGate.exists_euler_form, ``OddPerfect.exists_euler_form),
    (`StatementGate.special_pow_lt_sq, ``OddPerfect.special_pow_lt_sq),
    (`StatementGate.special_lt_or_shape, ``OddPerfect.special_lt_or_shape),
    (`StatementGate.even_card_primeFactors_of_special_ge,
      ``OddPerfect.even_card_primeFactors_of_special_ge),
    (`StatementGate.mod_refined, ``OddPerfect.mod_refined),
    (`StatementGate.not_105_dvd, ``OddPerfect.not_105_dvd),
    (`StatementGate.exists_mutual_quadratic_residues,
      ``OddPerfect.exists_mutual_quadratic_residues),
    (`StatementGate.exists_primeFactor_gt_200000, ``OddPerfect.exists_primeFactor_gt_200000),
    (`StatementGate.exists_two_primeFactors_gt_72, ``OddPerfect.exists_two_primeFactors_gt_72),
    (`StatementGate.largest_primeFactor_ne_40961, ``OddPerfect.largest_primeFactor_ne_40961),
    (`StatementGate.largest_prime_sub_one_ne_two_pow,
      ``OddPerfect.largest_prime_sub_one_ne_two_pow),
    (`StatementGate.largest_prime_ne_three_mul_four_pow,
      ``OddPerfect.largest_prime_ne_three_mul_four_pow),
    (`StatementGate.factorization_largest_le_sum_totient,
      ``OddPerfect.factorization_largest_le_sum_totient),
    (`StatementGate.two_mul_factorization_add_three_le,
      ``OddPerfect.two_mul_factorization_add_three_le),
    (`StatementGate.sum_inv_lt_log_two, ``OddPerfect.sum_inv_lt_log_two),
    (`StatementGate.sum_inv_gt_5960631_div_10000000, ``OddPerfect.sum_inv_gt_5960631_div_10000000),
    (`StatementGate.sum_inv_lt_677637_of_three_or_five,
      ``OddPerfect.sum_inv_lt_677637_of_three_or_five),
    (`StatementGate.sum_inv_lt_log_two_sub_of_seven_le,
      ``OddPerfect.sum_inv_lt_log_two_sub_of_seven_le),
    (`StatementGate.sum_inv_gt_60470764_of_three_not_five,
      ``OddPerfect.sum_inv_gt_60470764_of_three_not_five),
    (`StatementGate.sum_inv_gt_64764966_of_five_not_three,
      ``OddPerfect.sum_inv_gt_64764966_of_five_not_three),
    (`StatementGate.sum_inv_gt_66747288_of_not_three_not_five,
      ``OddPerfect.sum_inv_gt_66747288_of_not_three_not_five),
    (`StatementGate.prod_div_sub_one_le_two_add_of_seven_le,
      ``OddPerfect.prod_div_sub_one_le_two_add_of_seven_le),
    (`StatementGate.steuerwald, ``OddPerfect.steuerwald),
    (`StatementGate.not_all_exponents_four, ``OddPerfect.not_all_exponents_four),
    (`StatementGate.not_all_exponents_six, ``OddPerfect.not_all_exponents_six),
    (`StatementGate.not_all_exponents_ten, ``OddPerfect.not_all_exponents_ten),
    (`StatementGate.not_all_exponents_twelve, ``OddPerfect.not_all_exponents_twelve),
    (`StatementGate.mcdaniel, ``OddPerfect.mcdaniel),
    (`StatementGate.pow_four_dvd_of_dvd_succ, ``OddPerfect.pow_four_dvd_of_dvd_succ),
    (`StatementGate.pow_five_dvd_of_forall_dvd_succ, ``OddPerfect.pow_five_dvd_of_forall_dvd_succ),
    (`StatementGate.three_dvd_of_one_exception, ``OddPerfect.three_dvd_of_one_exception),
    (`StatementGate.three_dvd_of_two_exceptions, ``OddPerfect.three_dvd_of_two_exceptions),
    (`StatementGate.three_dvd_of_three_exceptions, ``OddPerfect.three_dvd_of_three_exceptions),
    (`StatementGate.three_dvd_of_three_mod_exceptions,
      ``OddPerfect.three_dvd_of_three_mod_exceptions),
    (`StatementGate.four_le_card_mod_exceptions, ``OddPerfect.four_le_card_mod_exceptions),
    (`StatementGate.five_le_card_mod_exceptions_of_thirteen,
      ``OddPerfect.five_le_card_mod_exceptions_of_thirteen),
    (`StatementGate.two_exceptions_five_three_cases, ``OddPerfect.two_exceptions_five_three_cases),
    (`StatementGate.two_exceptions_five_six_le_three,
      ``OddPerfect.two_exceptions_five_six_le_three),
    (`StatementGate.two_exceptions_five_normal_form, ``OddPerfect.two_exceptions_five_normal_form),
    (`StatementGate.two_exceptions_five_thirtysix_le_three,
      ``OddPerfect.two_exceptions_five_thirtysix_le_three),
    (`StatementGate.two_exceptions_three_ne_two_of_nine_dvd,
      ``OddPerfect.two_exceptions_three_ne_two_of_nine_dvd),
    (`StatementGate.two_exceptions_three_pow_four, ``OddPerfect.two_exceptions_three_pow_four),
    (`StatementGate.two_exceptions_three_pow_four_special_mod_twelve,
      ``OddPerfect.two_exceptions_three_pow_four_special_mod_twelve),
    (`StatementGate.two_exceptions_three_ne_four, ``OddPerfect.two_exceptions_three_ne_four),
    (`StatementGate.exists_pow_four_dvd_of_three_sq,
      ``OddPerfect.exists_pow_four_dvd_of_three_sq),
    (`StatementGate.two_exceptions_three_ne_two, ``OddPerfect.two_exceptions_three_ne_two),
    (`StatementGate.two_exceptions_six_le_three, ``OddPerfect.two_exceptions_six_le_three),
    (`StatementGate.two_exceptions_three_exceptional,
      ``OddPerfect.two_exceptions_three_exceptional),
    (`StatementGate.exists_pow_four_dvd_of_three_pow_four,
      ``OddPerfect.exists_pow_four_dvd_of_three_pow_four),
    (`StatementGate.exists_seven_mod_twelve_exception,
      ``OddPerfect.exists_seven_mod_twelve_exception),
    (`StatementGate.special_index_witnesses, ``OddPerfect.special_index_witnesses),
    (`StatementGate.four_exceptions_of_three_sq_of_nine_dvd,
      ``OddPerfect.four_exceptions_of_three_sq_of_nine_dvd),
    (`StatementGate.four_le_excess, ``OddPerfect.four_le_excess),
    (`StatementGate.four_le_cardFactors_sub, ``OddPerfect.four_le_cardFactors_sub),
    (`StatementGate.two_mul_omega_add_special_le_Omega,
      ``OddPerfect.two_mul_omega_add_special_le_Omega),
    (`StatementGate.two_mul_omega_add_seven_le_Omega,
      ``OddPerfect.two_mul_omega_add_seven_le_Omega),
    (`StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_five,
      ``OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_five),
    (`StatementGate.card_primeFactors_le_five_excess_add_three,
      ``OddPerfect.card_primeFactors_le_five_excess_add_three),
    (`StatementGate.cardDistinctFactors_le_five_mul_sub_add_three,
      ``OddPerfect.cardDistinctFactors_le_five_mul_sub_add_three),
    (`StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_escape,
      ``OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_escape),
    (`StatementGate.conditional_card_primeFactors_le_five_excess_add_six,
      ``OddPerfect.conditional_card_primeFactors_le_five_excess_add_six),
    (`StatementGate.conditional_finite_of_excess_le,
      ``OddPerfect.conditional_finite_of_excess_le),
    (`StatementGate.not_all_pure_common_index,
      ``OddPerfect.not_all_pure_common_index),
    (`StatementGate.three_cycle_excess_or_outside,
      ``OddPerfect.three_cycle_excess_or_outside),
    (`StatementGate.card_divisors_filter_three_add_le,
      ``OddPerfect.card_divisors_filter_three_add_le),
    (`StatementGate.card_divisors_special_index_le_four_mul_excess,
      ``OddPerfect.card_divisors_special_index_le_four_mul_excess),
    (`StatementGate.orderOf_eq_of_geom_sum_eq_mul_prime_pow,
      ``OddPerfect.orderOf_eq_of_geom_sum_eq_mul_prime_pow),
    (`StatementGate.gcd_phi3_prime_pair,
      ``OddPerfect.gcd_phi3_prime_pair),
    (`StatementGate.not_dvd_sigma_of_dvd_special_succ,
      ``OddPerfect.not_dvd_sigma_of_dvd_special_succ),
    (`StatementGate.phi3_eq_mul_prime_pow_unique,
      ``OddPerfect.phi3_eq_mul_prime_pow_unique),
    (`StatementGate.card_escapeRows_le_two,
      ``OddPerfect.card_escapeRows_le_two),
    (`StatementGate.card_primeFactors_le_five_excess_add_seven,
      ``OddPerfect.card_primeFactors_le_five_excess_add_seven),
    (`StatementGate.lt_two_pow_four_pow_excess,
      ``OddPerfect.lt_two_pow_four_pow_excess),
    (`StatementGate.finite_of_excess_le,
      ``OddPerfect.finite_of_excess_le),
    (`StatementGate.fermat_special_mul_le_excess,
      ``OddPerfect.fermat_special_mul_le_excess),
    (`StatementGate.fermat_factor_excess_le,
      ``OddPerfect.fermat_factor_excess_le),
    (`StatementGate.least_odd_factor_le_excess,
      ``OddPerfect.least_odd_factor_le_excess),
    (`StatementGate.seven_mul_minFac_lt,
      ``OddPerfect.seven_mul_minFac_lt),
    (`StatementGate.special_exponent_add_two_sq_dvd,
      ``OddPerfect.special_exponent_add_two_sq_dvd),
    (`StatementGate.perfect_eq_of_factorization_eq_on_common,
      ``OddPerfect.perfect_eq_of_factorization_eq_on_common),
    (`StatementGate.even_card_one_mod_four_iff,
      ``OddPerfect.even_card_one_mod_four_iff),
    (`StatementGate.finite_oddPerfect_card_primeFactors_le,
      ``OddPerfect.finite_oddPerfect_card_primeFactors_le),
    (`StatementGate.ncard_oddPerfect_card_primeFactors_le,
      ``OddPerfect.ncard_oddPerfect_card_primeFactors_le),
    (`StatementGate.ncard_oddPerfect_excess_le,
      ``OddPerfect.ncard_oddPerfect_excess_le),
    (`StatementGate.finite_oddPerfect_le,
      ``OddPerfect.finite_oddPerfect_le),
    (`StatementGate.ncard_oddPerfect_le_sqrt,
      ``OddPerfect.ncard_oddPerfect_le_sqrt),
    (`StatementGate.factorization_mod_three_ne_two_of_not_three_dvd,
      ``OddPerfect.factorization_mod_three_ne_two_of_not_three_dvd),
    (`StatementGate.even_factorization_of_mod_three_eq_two_of_not_three_dvd,
      ``OddPerfect.even_factorization_of_mod_three_eq_two_of_not_three_dvd),
    (`StatementGate.odd_card_one_mod_three_of_not_three_dvd,
      ``OddPerfect.odd_card_one_mod_three_of_not_three_dvd),
    (`StatementGate.exists_high_pure_row_of_le_special,
      ``OddPerfect.exists_high_pure_row_of_le_special),
    (`StatementGate.special_lt_of_noHighPureRow, ``OddPerfect.special_lt_of_noHighPureRow),
    (`StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_six,
      ``OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_six),
    (`StatementGate.card_primeFactors_le_five_excess_add_two_of_not_three_dvd,
      ``OddPerfect.card_primeFactors_le_five_excess_add_two_of_not_three_dvd),
    (`StatementGate.lt_two_pow_four_pow_excess_add_six,
      ``OddPerfect.lt_two_pow_four_pow_excess_add_six),
    (`StatementGate.phi3_both_shapes_mod_eight, ``OddPerfect.phi3_both_shapes_mod_eight),
    (`StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_five_of_mod_ne,
      ``OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_five_of_mod_ne),
    (`StatementGate.card_escapeRows_le_one, ``OddPerfect.card_escapeRows_le_one),
    (`StatementGate.two_sq_ne_one_add_sigma_of_lt_sixteen,
      ``OddPerfect.two_sq_ne_one_add_sigma_of_lt_sixteen),
    (`StatementGate.sixteen_le_exponent_of_le_special,
      ``OddPerfect.sixteen_le_exponent_of_le_special),
    (`StatementGate.nagellPrimePower_of_highPrimeExponent,
      ``OddPerfect.nagellPrimePower_of_highPrimeExponent),
    (`StatementGate.phi3_prime_pow_exponent, ``OddPerfect.phi3_prime_pow_exponent),
    (`StatementGate.orderOf_dvd_weight_of_shape, ``OddPerfect.orderOf_dvd_weight_of_shape),
    (`StatementGate.three_le_orderOf_of_shape, ``OddPerfect.three_le_orderOf_of_shape),
    (`StatementGate.not_dvd_weight_of_shape, ``OddPerfect.not_dvd_weight_of_shape),
    (`StatementGate.mod_eq_one_of_shape_of_fermat, ``OddPerfect.mod_eq_one_of_shape_of_fermat),
    (`StatementGate.prod_dvd_index_add_two_of_shape, ``OddPerfect.prod_dvd_index_add_two_of_shape),
    (`StatementGate.prod_primeFactors_mod_of_shape, ``OddPerfect.prod_primeFactors_mod_of_shape),
    (`StatementGate.two_mul_add_one_le_prod_primeFactors_of_shape,
      ``OddPerfect.two_mul_add_one_le_prod_primeFactors_of_shape),
    (`StatementGate.exists_row_not_mod_one_of_shape, ``OddPerfect.exists_row_not_mod_one_of_shape),
    (`StatementGate.conditional_card_primeFactors_add_two_mul_le_five_excess_add_five,
      ``OddPerfect.conditional_card_primeFactors_add_two_mul_le_five_excess_add_five),
    (`StatementGate.special_lt_of_noOrderPureRow, ``OddPerfect.special_lt_of_noOrderPureRow),
    (`StatementGate.phi3_eq_special_pow_exponent, ``OddPerfect.phi3_eq_special_pow_exponent),
    (`StatementGate.not_phi3_eq_special_and_three_mul_pow,
      ``OddPerfect.not_phi3_eq_special_and_three_mul_pow),
    (`StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_five_all,
      ``OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_five_all),
    (`StatementGate.special_lt_root, ``OddPerfect.special_lt_root),
    (`StatementGate.noSquareCycle, ``OddPerfect.noSquareCycle),
    (`StatementGate.repunit_rows_size, ``OddPerfect.repunit_rows_size),
    (`StatementGate.prime_index_of_sigma_prime_pow,
      ``OddPerfect.prime_index_of_sigma_prime_pow),
    (`StatementGate.nagellPrimePower, ``OddPerfect.nagellPrimePower),
    (`StatementGate.ljunggrenThreePrimePower, ``OddPerfect.ljunggrenThreePrimePower),
    (`StatementGate.three_mul_prime_pow_exponent_le_two,
      ``OddPerfect.three_mul_prime_pow_exponent_le_two),
    (`StatementGate.two_mul_card_primeFactors_add_three_mul_le_seven_excess_add_ten_add_exponent,
      ``OddPerfect.two_mul_card_primeFactors_add_three_mul_le_seven_excess_add_ten_add_exponent),
    (`StatementGate.two_mul_card_primeFactors_add_three_mul_le_seven_excess_add_nine,
      ``OddPerfect.two_mul_card_primeFactors_add_three_mul_le_seven_excess_add_nine),
    (`StatementGate.not_isSquare_eulerIndex, ``OddPerfect.not_isSquare_eulerIndex),
    (`StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_two,
      ``OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_two),
    (`StatementGate.card_primeFactors_add_two_mul_le_five_excess_add_one_of_three_dvd,
      ``OddPerfect.card_primeFactors_add_two_mul_le_five_excess_add_one_of_three_dvd),
    (`StatementGate.five_le_excess, ``OddPerfect.five_le_excess),
    (`StatementGate.five_le_cardFactors_sub, ``OddPerfect.five_le_cardFactors_sub),
    (`StatementGate.two_mul_omega_add_special_add_eight_le_Omega,
      ``OddPerfect.two_mul_omega_add_special_add_eight_le_Omega),
    (`StatementGate.six_le_excess, ``OddPerfect.six_le_excess),
    (`StatementGate.six_le_cardFactors_sub, ``OddPerfect.six_le_cardFactors_sub),
    (`StatementGate.two_mul_omega_add_special_add_ten_le_Omega,
      ``OddPerfect.two_mul_omega_add_special_add_ten_le_Omega),
    (`StatementGate.seven_le_excess, ``OddPerfect.seven_le_excess),
    (`StatementGate.seven_le_cardFactors_sub, ``OddPerfect.seven_le_cardFactors_sub),
    (`StatementGate.two_mul_omega_add_special_add_twelve_le_Omega,
      ``OddPerfect.two_mul_omega_add_special_add_twelve_le_Omega),
    (`StatementGate.le_succ_of_safe_prime_row, ``OddPerfect.le_succ_of_safe_prime_row),
    (`StatementGate.fermat_row, ``OddPerfect.fermat_row),
    (`StatementGate.exists_pow_dvd_of_safe_prime, ``OddPerfect.exists_pow_dvd_of_safe_prime),
    (`StatementGate.size_of_forall_gt_thousand, ``OddPerfect.size_of_forall_gt_thousand),
    (`StatementGate.restrained_one_ninety_eight_le_three,
      ``OddPerfect.restrained_one_ninety_eight_le_three),
    (`StatementGate.exists_component_gt_of_factorization_five_eq_one,
      ``OddPerfect.exists_component_gt_of_factorization_five_eq_one),
    (`StatementGate.restrained_omega_le, ``OddPerfect.restrained_omega_le),
    (`StatementGate.restrained_nineteen_thousand_le_three,
      ``OddPerfect.restrained_nineteen_thousand_le_three),
    (`StatementGate.restrained_omega_ge_sieve, ``OddPerfect.restrained_omega_ge_sieve),
    (`StatementGate.restrained_sieve_le_three, ``OddPerfect.restrained_sieve_le_three),
    (`StatementGate.restrained_Omega_ge_sieve, ``OddPerfect.restrained_Omega_ge_sieve),
    (`StatementGate.restrained_two_mod_three_cases, ``OddPerfect.restrained_two_mod_three_cases),
    (`StatementGate.restrained_clock, ``OddPerfect.restrained_clock),
    (`StatementGate.restrained_big_succ_lt, ``OddPerfect.restrained_big_succ_lt),
    (`StatementGate.restrained_big_pow_modEq_of_one_lt,
      ``OddPerfect.restrained_big_pow_modEq_of_one_lt),
    (`StatementGate.lt_two_pow_sq, ``OddPerfect.lt_two_pow_sq),
    (`StatementGate.exists_component_gt_ten_pow_thirty_three_of_factorization_five_eq_one,
      ``OddPerfect.exists_component_gt_ten_pow_thirty_three_of_factorization_five_eq_one),
    (`StatementGate.no_mutual_rows_five, ``OddPerfect.no_mutual_rows_five),
    (`StatementGate.factorization_largest_le_eight, ``OddPerfect.factorization_largest_le_eight),
    (`StatementGate.padicValNat_three_sigma_special_of_equal_exponents,
      ``OddPerfect.padicValNat_three_sigma_special_of_equal_exponents),
    (`StatementGate.prime_dvd_sigma_special_of_succ_succ,
      ``OddPerfect.prime_dvd_sigma_special_of_succ_succ),
    (`StatementGate.five_special_exponent_mod_twelve,
      ``OddPerfect.five_special_exponent_mod_twelve),
    (`StatementGate.restrained_omega_eq, ``OddPerfect.restrained_omega_eq),
    (`StatementGate.padicValNat_sigma_prime_pow_row, ``OddPerfect.padicValNat_sigma_prime_pow_row),
    (`StatementGate.restrained_omega_ge_tail, ``OddPerfect.restrained_omega_ge_tail),
    (`StatementGate.restrained_tail_le_three, ``OddPerfect.restrained_tail_le_three),
    (`StatementGate.restrained_Omega_ge_tail, ``OddPerfect.restrained_Omega_ge_tail),
    (`StatementGate.restrained_omega_ge_wheel, ``OddPerfect.restrained_omega_ge_wheel),
    (`StatementGate.restrained_three_ge_wheel, ``OddPerfect.restrained_three_ge_wheel),
    (`StatementGate.restrained_Omega_ge_wheel, ``OddPerfect.restrained_Omega_ge_wheel),
    (`StatementGate.restrained_big_special_fermat, ``OddPerfect.restrained_big_special_fermat),
    (`StatementGate.saturated_receiver, ``OddPerfect.saturated_receiver),
    (`StatementGate.sum_factorization_geom_sum_le_primeIndexCap,
      ``OddPerfect.sum_factorization_geom_sum_le_primeIndexCap),
    (`StatementGate.factorization_largest_le_sum_primeIndexCap,
      ``OddPerfect.factorization_largest_le_sum_primeIndexCap),
    (`StatementGate.factorization_largest_le_twentytwo,
      ``OddPerfect.factorization_largest_le_twentytwo),
    (`StatementGate.factorization_largest_le_fourteen,
      ``OddPerfect.factorization_largest_le_fourteen),
    (`StatementGate.excessS1, ``OddPerfect.excessS1),
    (`StatementGate.excessS2a, ``OddPerfect.excessS2a),
    (`StatementGate.excessS2b, ``OddPerfect.excessS2b),
    (`StatementGate.two_exceptions_five_three_sq_thirteen_ne_two,
      ``OddPerfect.two_exceptions_five_three_sq_thirteen_ne_two),
    (`StatementGate.not_mixed_index_three_five_seven,
      ``OddPerfect.not_mixed_index_three_five_seven),
    (`StatementGate.not_mixed_index_special_five,
      ``OddPerfect.MixedIndexThree.not_mixed_index_special_five),
    (`StatementGate.not_mixed_index_special_five_of_three,
      ``OddPerfect.MixedIndexTwo.not_mixed_index_special_five_of_three),
    (`StatementGate.exists_index_coprime_105,
      ``OddPerfect.MixedIndexThree.exists_index_coprime_105),
    (`StatementGate.three_mul_card_le, ``OddPerfect.three_mul_card_le),
    (`StatementGate.isSquare_sigma_prime_pow_iff, ``OddPerfect.isSquare_sigma_prime_pow_iff),
    (`StatementGate.three_dvd_of_thirtyone_exceptional_mod_three,
      ``OddPerfect.three_dvd_of_thirtyone_exceptional_mod_three),
    (`StatementGate.card_nine_dvd_le, ``OddPerfect.card_nine_dvd_le),
    (`StatementGate.five_le_card_exponents_of_sigma_prime,
      ``OddPerfect.five_le_card_exponents_of_sigma_prime),
    (`StatementGate.eleven_le_card_exponents_of_sigma_prime,
      ``OddPerfect.eleven_le_card_exponents_of_sigma_prime),
    (`StatementGate.exists_prime_sigma_collision, ``OddPerfect.exists_prime_sigma_collision),
    (`StatementGate.restrained_not_dvd_of_lt, ``OddPerfect.restrained_not_dvd_of_lt),
    (`StatementGate.cert_check_sound, ``OddPerfect.Cert.check_sound),
    (`StatementGate.famV_of_fam, ``OddPerfect.TwoExcEngine.famV_of_fam),
    (`StatementGate.holds_rootV, ``OddPerfect.TwoExcEngine.holds_rootV),
    (`StatementGate.checkV_sound, ``OddPerfect.TwoExcEngine.checkV_sound),
    (`StatementGate.exceptSmall_three, ``OddPerfect.exceptSmall_three),
    (`StatementGate.exceptSmall_bound, ``OddPerfect.exceptSmall_bound),
    (`StatementGate.exceptSmall_bound_of_card_le_six,
      ``OddPerfect.exceptSmall_bound_of_card_le_six),
    (`StatementGate.sum_factorization_geom_sum_five_le_six_of_primes,
      ``OddPerfect.sum_factorization_geom_sum_five_le_six_of_primes),
    (`StatementGate.sum_factorization_geom_sum_seven_le_eleven_of_primes,
      ``OddPerfect.sum_factorization_geom_sum_seven_le_eleven_of_primes),
    (`StatementGate.sum_factorization_geom_sum_eleven_le_nineteen_of_primes,
      ``OddPerfect.sum_factorization_geom_sum_eleven_le_nineteen_of_primes),
    (`StatementGate.factorization_largest_le_eighteen,
      ``OddPerfect.factorization_largest_le_eighteen),
    (`StatementGate.factorization_largest_le_twelve, ``OddPerfect.factorization_largest_le_twelve),
    (`StatementGate.special_exponent_eq_one_or_five, ``OddPerfect.special_exponent_eq_one_or_five),
    (`StatementGate.special_exponent_eq_one_of_not_three_dvd,
      ``OddPerfect.special_exponent_eq_one_of_not_three_dvd),
    (`StatementGate.special_mod_five_of_eq_five, ``OddPerfect.special_mod_five_of_eq_five),
    (`StatementGate.special_mod_three_or_mod_five, ``OddPerfect.special_mod_three_or_mod_five),
    (`StatementGate.lt_pow_mul_sigma_sub, ``OddPerfect.lt_pow_mul_sigma_sub),
    (`StatementGate.special_exponent_le_rank_two, ``OddPerfect.special_exponent_le_rank_two),
    (`StatementGate.special_exponent_le_41, ``OddPerfect.special_exponent_le_41),
    (`StatementGate.special_exponent_le_37_of_not_three_dvd,
      ``OddPerfect.special_exponent_le_37_of_not_three_dvd),
    (`StatementGate.not_three_dvd_succ_special_exponent,
      ``OddPerfect.not_three_dvd_succ_special_exponent),
    (`StatementGate.not_dvd_phi3_of_dvd_succ, ``OddPerfect.not_dvd_phi3_of_dvd_succ),
    (`StatementGate.exists_sends_into, ``OddPerfect.exists_sends_into),
    (`StatementGate.exists_ball_eq, ``OddPerfect.exists_ball_eq),
    (`StatementGate.restrained_three_lt, ``OddPerfect.restrained_three_lt),
    (`StatementGate.restrained_exists_far, ``OddPerfect.restrained_exists_far),
    (`StatementGate.famV_of_named, ``OddPerfect.TwoExcEngine.famV_of_named),
    (`StatementGate.exceptRoots_three, ``OddPerfect.exceptRoots_three),
    (`StatementGate.not_three_dvd_of_exceptions_mod_three,
      ``OddPerfect.not_three_dvd_of_exceptions_mod_three),
    (`StatementGate.thirtytwo_le_card_exceptions_of_mod_three,
      ``OddPerfect.thirtytwo_le_card_exceptions_of_mod_three),
    (`StatementGate.lt_pow_mul_sigma_sub_sharp, ``OddPerfect.lt_pow_mul_sigma_sub_sharp),
    (`StatementGate.eulerIndex_ne_prime_pow_of_exponent_one,
      ``OddPerfect.eulerIndex_ne_prime_pow_of_exponent_one),
    (`StatementGate.two_mul_le_eulerIndex_of_exponent_one,
      ``OddPerfect.two_mul_le_eulerIndex_of_exponent_one),
    (`StatementGate.not_squarefree_eulerIndex_of_exponent_one,
      ``OddPerfect.not_squarefree_eulerIndex_of_exponent_one),
    (`StatementGate.not_isSquare_half_cube_succ, ``OddPerfect.not_isSquare_half_cube_succ),
    (`StatementGate.not_isSquare_half_fifth_succ, ``OddPerfect.not_isSquare_half_fifth_succ),
    (`StatementGate.exists_two_odd_valuation_of_mod_eight_eq_five,
      ``OddPerfect.exists_two_odd_valuation_of_mod_eight_eq_five),
    (`StatementGate.exists_two_odd_valuation_of_exponent_mod_twelve,
      ``OddPerfect.exists_two_odd_valuation_of_exponent_mod_twelve),
    (`StatementGate.exists_two_odd_valuation_of_exponent_mod_twenty,
      ``OddPerfect.exists_two_odd_valuation_of_exponent_mod_twenty),
    (`StatementGate.two_le_card_primeFactors_eulerIndex_of_cases,
      ``OddPerfect.two_le_card_primeFactors_eulerIndex_of_cases),
    (`StatementGate.eulerIndex_pair_not_both_odd, ``OddPerfect.eulerIndex_pair_not_both_odd),
    (`StatementGate.eulerIndex_pair_not_both_three_mod_four,
      ``OddPerfect.eulerIndex_pair_not_both_three_mod_four),
    (`StatementGate.restrained_two_mul_omega_le, ``OddPerfect.restrained_two_mul_omega_le),
    (`StatementGate.restrained_eight_mul_omega_le, ``OddPerfect.restrained_eight_mul_omega_le),
    (`StatementGate.restrained_omega_ge_wheel_res, ``OddPerfect.restrained_omega_ge_wheel_res),
    (`StatementGate.restrained_three_ge_wheel_res, ``OddPerfect.restrained_three_ge_wheel_res),
    (`StatementGate.restrained_bigOmega_ge_wheel_res,
      ``OddPerfect.restrained_bigOmega_ge_wheel_res),
    (`StatementGate.restrained_three_ge_wheel_res_of_exponent_one,
      ``OddPerfect.restrained_three_ge_wheel_res_of_exponent_one),
    (`StatementGate.factorization_largest_le_six_of_odd_part_five,
      ``OddPerfect.factorization_largest_le_six_of_odd_part_five),
    (`StatementGate.factorization_largest_le_eleven_of_odd_part_seven,
      ``OddPerfect.factorization_largest_le_eleven_of_odd_part_seven),
    (`StatementGate.factorization_largest_le_thirteen_of_odd_part_nine,
      ``OddPerfect.factorization_largest_le_thirteen_of_odd_part_nine),
    (`StatementGate.factorization_largest_le_nineteen_of_odd_part_eleven,
      ``OddPerfect.factorization_largest_le_nineteen_of_odd_part_eleven),
    (`StatementGate.sum_factorization_geom_sum_thirteen_le_of_primes,
      ``OddPerfect.sum_factorization_geom_sum_thirteen_le_of_primes),
    (`StatementGate.sum_factorization_geom_sum_seventeen_le_of_primes,
      ``OddPerfect.sum_factorization_geom_sum_seventeen_le_of_primes),
    (`StatementGate.sum_factorization_geom_sum_nineteen_le_of_primes,
      ``OddPerfect.sum_factorization_geom_sum_nineteen_le_of_primes),
    (`StatementGate.sum_factorization_geom_sum_twentythree_le_of_primes,
      ``OddPerfect.sum_factorization_geom_sum_twentythree_le_of_primes),
    (`StatementGate.padicValNat_geom_sum_eq_ite_gcd, ``OddPerfect.padicValNat_geom_sum_eq_ite_gcd),
    (`StatementGate.factorization_largest_le_seventyeight,
      ``OddPerfect.factorization_largest_le_seventyeight),
    (`StatementGate.largest_not_dvd_succ_factorization,
      ``OddPerfect.largest_not_dvd_succ_factorization),
    (`StatementGate.factorization_largest_le_eighteen_of_gcd,
      ``OddPerfect.factorization_largest_le_eighteen_of_gcd),
    (`StatementGate.factorization_largest_le_twelve_of_gcd,
      ``OddPerfect.factorization_largest_le_twelve_of_gcd),
    (`StatementGate.factorization_largest_le_eight_of_primeSenderCap_of_gcd,
      ``OddPerfect.factorization_largest_le_eight_of_primeSenderCap_of_gcd),
    (`StatementGate.exceptSmallTwo_bound, ``OddPerfect.exceptSmallTwo_bound),
    (`StatementGate.exceptSmallTwo_bound_of_card_le_twelve,
      ``OddPerfect.exceptSmallTwo_bound_of_card_le_twelve),
    (`StatementGate.special_exponent_eq_one_five_nine_or_thirteen,
      ``OddPerfect.special_exponent_eq_one_five_nine_or_thirteen),
    (`StatementGate.special_exponent_eq_one_nine_or_thirteen_of_not_three_dvd,
      ``OddPerfect.special_exponent_eq_one_nine_or_thirteen_of_not_three_dvd),
    (`StatementGate.card_le_of_two_signed_primes, ``OddPerfect.card_le_of_two_signed_primes),
    (`StatementGate.card_le_one_of_signed_primes_four,
      ``OddPerfect.card_le_one_of_signed_primes_four),
    (`StatementGate.card_le_one_of_signed_primes_five,
      ``OddPerfect.card_le_one_of_signed_primes_five),
    (`StatementGate.card_le_two_of_signed_primes_cube,
      ``OddPerfect.card_le_two_of_signed_primes_cube),
    (`StatementGate.factorization_largest_le_twentyfive_of_odd_part_thirteen,
      ``OddPerfect.factorization_largest_le_twentyfive_of_odd_part_thirteen),
    (`StatementGate.factorization_largest_le_twentythree_of_odd_part_fifteen,
      ``OddPerfect.factorization_largest_le_twentythree_of_odd_part_fifteen),
    (`StatementGate.factorization_largest_le_thirtyfive_of_odd_part_twentyone,
      ``OddPerfect.factorization_largest_le_thirtyfive_of_odd_part_twentyone),
    (`StatementGate.factorization_largest_le_fortyseven_of_odd_part_twentyfive,
      ``OddPerfect.factorization_largest_le_fortyseven_of_odd_part_twentyfive),
    (`StatementGate.sigma_prime_pow_eq_prime_pow_row,
      ``OddPerfect.sigma_prime_pow_eq_prime_pow_row),
    (`StatementGate.succ_prime_or_prime_sq_of_sigma_eq_mul_prime_pow,
      ``OddPerfect.succ_prime_or_prime_sq_of_sigma_eq_mul_prime_pow),
    (`StatementGate.eulerIndex_pair_rows, ``OddPerfect.eulerIndex_pair_rows),
    (`StatementGate.sub_two_mul_cyclotomic_eval_le, ``OddPerfect.sub_two_mul_cyclotomic_eval_le),
    (`StatementGate.special_exponent_le_eight_or_succ_le_pow_nine,
      ``OddPerfect.special_exponent_le_eight_or_succ_le_pow_nine),
    (`StatementGate.special_exponent_le_113_or_eq_of_two_above,
      ``OddPerfect.special_exponent_le_113_or_eq_of_two_above),
    (`StatementGate.special_exponent_le_121_of_two_above,
      ``OddPerfect.special_exponent_le_121_of_two_above),
    (`StatementGate.not_isSquare_half_seventh_succ, ``OddPerfect.not_isSquare_half_seventh_succ),
    (`StatementGate.not_isSquare_half_eleventh_succ, ``OddPerfect.not_isSquare_half_eleventh_succ),
    (`StatementGate.not_isSquare_half_thirteenth_succ,
      ``OddPerfect.not_isSquare_half_thirteenth_succ),
    (`StatementGate.exists_two_odd_valuation_of_exponent_mod_twentyeight,
      ``OddPerfect.exists_two_odd_valuation_of_exponent_mod_twentyeight),
    (`StatementGate.exists_two_odd_valuation_of_exponent_mod_fortyfour,
      ``OddPerfect.exists_two_odd_valuation_of_exponent_mod_fortyfour),
    (`StatementGate.exists_two_odd_valuation_of_exponent_mod_fiftytwo,
      ``OddPerfect.exists_two_odd_valuation_of_exponent_mod_fiftytwo),
    (`StatementGate.two_le_card_primeFactors_eulerIndex_of_cases_more,
      ``OddPerfect.two_le_card_primeFactors_eulerIndex_of_cases_more),
    (`StatementGate.succ_prime_or_prime_sq_of_sigma_eq_prime_pow_mul_prime_pow,
      ``OddPerfect.succ_prime_or_prime_sq_of_sigma_eq_prime_pow_mul_prime_pow),
    (`StatementGate.eulerIndex_pair_rows_all, ``OddPerfect.eulerIndex_pair_rows_all),
    (`StatementGate.geom_sum_prime_pow_ne_sq, ``OddPerfect.geom_sum_prime_pow_ne_sq),
    (`StatementGate.alternating_sum_prime_pow_ne_sq, ``OddPerfect.alternating_sum_prime_pow_ne_sq),
    (`StatementGate.half_pow_succ_sq_necessary, ``OddPerfect.half_pow_succ_sq_necessary),
    (`StatementGate.exists_two_odd_valuation_of_half_residue,
      ``OddPerfect.exists_two_odd_valuation_of_half_residue),
    (`StatementGate.cardFactors_half_succ_le_card_odd_valuation_eulerIndex,
      ``OddPerfect.cardFactors_half_succ_le_card_odd_valuation_eulerIndex),
    (`StatementGate.cardFactors_half_succ_le_card_primeFactors_eulerIndex,
      ``OddPerfect.cardFactors_half_succ_le_card_primeFactors_eulerIndex),
    (`StatementGate.cardFactors_half_succ_le_two_of_eulerIndex_pair,
      ``OddPerfect.cardFactors_half_succ_le_two_of_eulerIndex_pair),
    (`StatementGate.special_exponent_le_85_of_two_above,
      ``OddPerfect.special_exponent_le_85_of_two_above),
    (`StatementGate.sigma_prime_fourth_succ_ne_two_mul_sq,
      ``OddPerfect.sigma_prime_fourth_succ_ne_two_mul_sq),
    (`StatementGate.eq_five_of_sigma_prime_sq_succ_eq_two_mul_sq,
      ``OddPerfect.eq_five_of_sigma_prime_sq_succ_eq_two_mul_sq),
    (`StatementGate.eulerIndex_pair_pure_exponent_odd,
      ``OddPerfect.eulerIndex_pair_pure_exponent_odd),
    (`StatementGate.eulerIndex_pair_palette, ``OddPerfect.eulerIndex_pair_palette),
    (`StatementGate.eulerIndex_pair_outside_prod_dvd,
      ``OddPerfect.eulerIndex_pair_outside_prod_dvd),
    (`StatementGate.eulerIndex_pair_special_ge, ``OddPerfect.eulerIndex_pair_special_ge),
    (`StatementGate.restrained_two_mul_omega_add_le, ``OddPerfect.restrained_two_mul_omega_add_le),
    (`StatementGate.restrained_eight_mul_omega_add_le,
      ``OddPerfect.restrained_eight_mul_omega_add_le),
    (`StatementGate.restrained_three_mul_bigOmega_ge,
      ``OddPerfect.restrained_three_mul_bigOmega_ge),
    (`StatementGate.restrained_three_mul_three_ge, ``OddPerfect.restrained_three_mul_three_ge),
    (`StatementGate.exceptRoots_three_cases, ``OddPerfect.exceptRoots_three_cases),
    (`StatementGate.exceptRoots_le_97_of_special_ne, ``OddPerfect.exceptRoots_le_97_of_special_ne),
    (`StatementGate.exceptRoots_le_127_of_special_ne,
      ``OddPerfect.exceptRoots_le_127_of_special_ne),
    (`StatementGate.factorization_mod_four_ne_three, ``OddPerfect.factorization_mod_four_ne_three),
    (`StatementGate.eulerIndex_pair_outside_succ_sq_le,
      ``OddPerfect.eulerIndex_pair_outside_succ_sq_le),
    (`StatementGate.factorization_largest_le_fortyeight_of_odd_part_twentyseven,
      ``OddPerfect.factorization_largest_le_fortyeight_of_odd_part_twentyseven),
    (`StatementGate.factorization_largest_le_sixtyone_of_odd_part_twentynine,
      ``OddPerfect.factorization_largest_le_sixtyone_of_odd_part_twentynine),
    (`StatementGate.factorization_largest_le_sixtysix_of_odd_part_thirtyone,
      ``OddPerfect.factorization_largest_le_sixtysix_of_odd_part_thirtyone),
    (`StatementGate.factorization_largest_le_fiftyeight_of_odd_part_thirtythree,
      ``OddPerfect.factorization_largest_le_fiftyeight_of_odd_part_thirtythree),
    (`StatementGate.factorization_largest_le_sixtyfour_of_odd_part_thirtyfive,
      ``OddPerfect.factorization_largest_le_sixtyfour_of_odd_part_thirtyfive),
    (`StatementGate.factorization_largest_le_seventyeight_of_odd_part_thirtyseven,
      ``OddPerfect.factorization_largest_le_seventyeight_of_odd_part_thirtyseven),
    (`StatementGate.factorization_largest_le_sixtynine_of_odd_part_thirtynine,
      ``OddPerfect.factorization_largest_le_sixtynine_of_odd_part_thirtynine),
    (`StatementGate.factorization_largest_le_eightysix_of_odd_part_fortyone,
      ``OddPerfect.factorization_largest_le_eightysix_of_odd_part_fortyone),
    (`StatementGate.factorization_largest_le_seventysix_of_odd_part_fortyfive,
      ``OddPerfect.factorization_largest_le_seventysix_of_odd_part_fortyfive),
    (`StatementGate.factorization_largest_le_onehundredten_of_odd_part_sixtythree,
      ``OddPerfect.factorization_largest_le_onehundredten_of_odd_part_sixtythree),
    (`StatementGate.factorization_largest_le_twohundredeighteen_of_odd_part_onehundredone,
      ``OddPerfect.factorization_largest_le_twohundredeighteen_of_odd_part_onehundredone),
    (`StatementGate.mixed_square_prime_mod_three, ``OddPerfect.mixed_square_prime_mod_three),
    (`StatementGate.mixed_quartic_prime_mod_five, ``OddPerfect.mixed_quartic_prime_mod_five),
    (`StatementGate.mixed_square_row_target_exponent_four,
      ``OddPerfect.mixed_square_row_target_exponent_four),
    (`StatementGate.mixed_quartic_row_target_exponent_two,
      ``OddPerfect.mixed_quartic_row_target_exponent_two),
    (`StatementGate.restrained_five_mod_twelve_sq_dvd,
      ``OddPerfect.restrained_five_mod_twelve_sq_dvd),
    (`StatementGate.restrained_five_mod_twelve_prod_sq_dvd,
      ``OddPerfect.restrained_five_mod_twelve_prod_sq_dvd),
    (`StatementGate.restrained_five_mod_twelve_prod_sq_dvd_succ,
      ``OddPerfect.restrained_five_mod_twelve_prod_sq_dvd_succ),
    (`StatementGate.eulerIndex_pair_cofactor, ``OddPerfect.eulerIndex_pair_cofactor),
    (`StatementGate.eulerIndex_pair_t_count, ``OddPerfect.eulerIndex_pair_t_count),
    (`StatementGate.eulerIndex_pair_character, ``OddPerfect.eulerIndex_pair_character),
    (`StatementGate.special_exponent_eq_one_or_thirteen_of_not_three_five_dvd,
      ``OddPerfect.special_exponent_eq_one_or_thirteen_of_not_three_five_dvd),
    (`StatementGate.special_exponent_le_73_of_two_above_of_not_three_dvd,
      ``OddPerfect.special_exponent_le_73_of_two_above_of_not_three_dvd),
    (`StatementGate.geom_sum_eq_pow_mod_four, ``OddPerfect.geom_sum_eq_pow_mod_four),
    (`StatementGate.geom_sum_seven_ne_twentynine_pow,
      ``OddPerfect.geom_sum_seven_ne_twentynine_pow),
    (`StatementGate.geom_sum_five_ne_fortyone_pow, ``OddPerfect.geom_sum_five_ne_fortyone_pow),
    (`StatementGate.geom_sum_eleven_ne_twentythree_pow,
      ``OddPerfect.geom_sum_eleven_ne_twentythree_pow),
    (`StatementGate.geom_sum_twentythree_ne_fortyseven_pow,
      ``OddPerfect.geom_sum_twentythree_ne_fortyseven_pow),
    (`StatementGate.sigma_prime_pow_eq_pow_mul_pow_mod_four,
      ``OddPerfect.sigma_prime_pow_eq_pow_mul_pow_mod_four),
    (`StatementGate.eulerIndex_pair_emitter_ge, ``OddPerfect.eulerIndex_pair_emitter_ge),
    (`StatementGate.sigma_row_split, ``OddPerfect.sigma_row_split),
    (`StatementGate.eulerIndex_pair_split, ``OddPerfect.eulerIndex_pair_split),
    (`StatementGate.sigma_row_not_prime_sq, ``OddPerfect.sigma_row_not_prime_sq),
    (`StatementGate.sigma_row_special_mod_of_one, ``OddPerfect.sigma_row_special_mod_of_one),
    (`StatementGate.eulerIndex_pair_prime_length, ``OddPerfect.eulerIndex_pair_prime_length),
    (`StatementGate.eulerIndex_pair_special_largest, ``OddPerfect.eulerIndex_pair_special_largest),
    (`StatementGate.three_le_card_primeFactors_eulerIndex_of_special_lt,
      ``OddPerfect.three_le_card_primeFactors_eulerIndex_of_special_lt),
    (`StatementGate.sigma_prime_sq_row_eq_thirtyone, ``OddPerfect.sigma_prime_sq_row_eq_thirtyone),
    (`StatementGate.sigma_prime_fourth_row_false, ``OddPerfect.sigma_prime_fourth_row_false),
    (`StatementGate.sigma_outsider_row_three_false, ``OddPerfect.sigma_outsider_row_three_false),
    (`StatementGate.eulerIndex_pair_short_rows, ``OddPerfect.eulerIndex_pair_short_rows),
    (`StatementGate.mixed_largest_cube_dvd_sigma_special,
      ``OddPerfect.mixed_largest_cube_dvd_sigma_special),
    (`StatementGate.mixed_largest_exponent_two_of_special_exponent_one,
      ``OddPerfect.mixed_largest_exponent_two_of_special_exponent_one),
    (`StatementGate.cardFactors_add_free_le_card_odd_valuation_half_sigma,
      ``OddPerfect.cardFactors_add_free_le_card_odd_valuation_half_sigma),
    (`StatementGate.cardFactors_add_free_le_card_odd_valuation_eulerIndex,
      ``OddPerfect.cardFactors_add_free_le_card_odd_valuation_eulerIndex),
    (`StatementGate.isSquare_of_dvd_geom_sum_of_mod_four,
      ``OddPerfect.isSquare_of_dvd_geom_sum_of_mod_four),
    (`StatementGate.isSquare_of_dvd_sigma_special, ``OddPerfect.isSquare_of_dvd_sigma_special),
    (`StatementGate.restrained_five_mod_twelve_isSquare,
      ``OddPerfect.restrained_five_mod_twelve_isSquare),
    (`StatementGate.alternating_sum_ne_prime_mul_sq, ``OddPerfect.alternating_sum_ne_prime_mul_sq),
    (`StatementGate.halfPowerNotSquare, ``OddPerfect.halfPowerNotSquare),
    (`StatementGate.two_le_card_primeFactors_eulerIndex,
      ``OddPerfect.two_le_card_primeFactors_eulerIndex),
    (`StatementGate.cardFactors_add_signed_le_card_odd_valuation_half_sigma,
      ``OddPerfect.cardFactors_add_signed_le_card_odd_valuation_half_sigma),
    (`StatementGate.cardFactors_add_one_le_card_odd_valuation_half_sigma,
      ``OddPerfect.cardFactors_add_one_le_card_odd_valuation_half_sigma),
    (`StatementGate.cardFactors_add_signed_le_card_odd_valuation_eulerIndex,
      ``OddPerfect.cardFactors_add_signed_le_card_odd_valuation_eulerIndex),
    (`StatementGate.cardFactors_add_one_le_card_odd_valuation_eulerIndex,
      ``OddPerfect.cardFactors_add_one_le_card_odd_valuation_eulerIndex),
    (`StatementGate.exists_two_odd_valuation_eulerIndex,
      ``OddPerfect.exists_two_odd_valuation_eulerIndex),
    (`StatementGate.prime_half_succ_of_eulerIndex_pair,
      ``OddPerfect.prime_half_succ_of_eulerIndex_pair),
    (`StatementGate.eulerIndex_pair_higher, ``OddPerfect.eulerIndex_pair_higher),
    (`StatementGate.mixed_special_exponent_ne_thirteen_of_not_three_five_dvd,
      ``OddPerfect.mixed_special_exponent_ne_thirteen_of_not_three_five_dvd),
    (`StatementGate.mixed_one_above, ``OddPerfect.mixed_one_above),
    (`StatementGate.three_pow_sub_one_eq_two_mul_sq, ``OddPerfect.three_pow_sub_one_eq_two_mul_sq),
    (`StatementGate.largest_primeFactor_ne_two_mul_prime_add_one,
      ``OddPerfect.largest_primeFactor_ne_two_mul_prime_add_one),
    (`StatementGate.largest_four_special, ``OddPerfect.largest_four_special),
    (`StatementGate.sum_sigmaWeight_below_le_cube, ``OddPerfect.sum_sigmaWeight_below_le_cube),
    (`StatementGate.sum_sigmaWeight_below_special_le_cube,
      ``OddPerfect.sum_sigmaWeight_below_special_le_cube),
    (`StatementGate.sigma_sub_mul_pred_lt_card_mul, ``OddPerfect.sigma_sub_mul_pred_lt_card_mul),
    (`StatementGate.special_exponent_ladder, ``OddPerfect.special_exponent_ladder),
    (`StatementGate.special_exponent_ladder_palette, ``OddPerfect.special_exponent_ladder_palette),
    (`StatementGate.special_exponent_ladder_palette_card,
      ``OddPerfect.special_exponent_ladder_palette_card),
    (`StatementGate.special_exponent_le_1093_of_three_above,
      ``OddPerfect.special_exponent_le_1093_of_three_above),
    (`StatementGate.special_exponent_ladder_cube, ``OddPerfect.special_exponent_ladder_cube),
    (`StatementGate.special_exponent_ladder_cube_card,
      ``OddPerfect.special_exponent_ladder_cube_card),
    (`StatementGate.geom_sum_mod_three_of_mod_six, ``OddPerfect.geom_sum_mod_three_of_mod_six),
    (`StatementGate.largest_primeFactor_ne_four_mul_prime_add_one,
      ``OddPerfect.largest_primeFactor_ne_four_mul_prime_add_one),
    (`StatementGate.sigma_prime_pow_ne_five_pow, ``OddPerfect.sigma_prime_pow_ne_five_pow),
    (`StatementGate.eulerIndex_pair_emitter_six, ``OddPerfect.eulerIndex_pair_emitter_six),
    (`StatementGate.eulerIndex_pair_not_palette, ``OddPerfect.eulerIndex_pair_not_palette),
    (`StatementGate.prime_pow_six_poly_ne_two_mul_sq,
      ``OddPerfect.prime_pow_six_poly_ne_two_mul_sq),
    (`StatementGate.sigma_prime_pow_six_add_one_ne_two_mul_sq,
      ``OddPerfect.sigma_prime_pow_six_add_one_ne_two_mul_sq),
    (`StatementGate.sigma_prime_sixth_row_even, ``OddPerfect.sigma_prime_sixth_row_even),
    (`StatementGate.eulerIndex_pair_six_half_square, ``OddPerfect.eulerIndex_pair_six_half_square),
    (`StatementGate.eulerIndex_pair_emitter_ten, ``OddPerfect.eulerIndex_pair_emitter_ten),
    (`StatementGate.three_le_card_primeFactors_eulerIndex_of_palette,
      ``OddPerfect.three_le_card_primeFactors_eulerIndex_of_palette),
    (`StatementGate.three_pow_ne_seven_pow_add_two, ``OddPerfect.three_pow_ne_seven_pow_add_two),
    (`StatementGate.sigma_prime_pow_ne_seven_pow, ``OddPerfect.sigma_prime_pow_ne_seven_pow),
    (`StatementGate.eulerIndex_pair_emitter_ten_all, ``OddPerfect.eulerIndex_pair_emitter_ten_all),
    (`StatementGate.ordinary_of_all_exponents_eq_pred,
      ``OddPerfect.ordinary_of_all_exponents_eq_pred),
    (`StatementGate.card_mod_one_le_of_all_exponents_eq_pred,
      ``OddPerfect.card_mod_one_le_of_all_exponents_eq_pred),
    (`StatementGate.sigma_pred_dvd_of_ordinary, ``OddPerfect.sigma_pred_dvd_of_ordinary),
    (`StatementGate.not_all_exponents_eq_forty_six, ``OddPerfect.not_all_exponents_eq_forty_six),
    (`StatementGate.not_all_exponents_eq_fifty_two, ``OddPerfect.not_all_exponents_eq_fifty_two),
    (`StatementGate.not_all_exponents_eq_fifty_eight,
      ``OddPerfect.not_all_exponents_eq_fifty_eight),
    (`StatementGate.not_all_exponents_eq_sixty_six, ``OddPerfect.not_all_exponents_eq_sixty_six),
    (`StatementGate.not_all_exponents_eq_sixty, ``OddPerfect.not_all_exponents_eq_sixty),
    (`StatementGate.not_all_exponents_eq_seventy, ``OddPerfect.not_all_exponents_eq_seventy),
    (`StatementGate.not_all_exponents_eq_seventy_two,
      ``OddPerfect.not_all_exponents_eq_seventy_two),
    (`StatementGate.not_all_exponents_eq_seventy_eight,
      ``OddPerfect.not_all_exponents_eq_seventy_eight),
    (`StatementGate.not_all_exponents_eq_eighty_two, ``OddPerfect.not_all_exponents_eq_eighty_two),
    (`StatementGate.not_all_exponents_eq_eighty_eight,
      ``OddPerfect.not_all_exponents_eq_eighty_eight),
    (`StatementGate.not_all_exponents_eq_ninety_six, ``OddPerfect.not_all_exponents_eq_ninety_six),
    (`StatementGate.not_all_exponents_eq_one_hundred,
      ``OddPerfect.not_all_exponents_eq_one_hundred),
    (`StatementGate.exponent_floor_sixty_one, ``OddPerfect.exponent_floor_sixty_one),
    (`StatementGate.exponent_floor_seventy_one, ``OddPerfect.exponent_floor_seventy_one),
    (`StatementGate.exponent_floor_seventy_three, ``OddPerfect.exponent_floor_seventy_three),
    (`StatementGate.exponent_floor_seventy_nine, ``OddPerfect.exponent_floor_seventy_nine),
    (`StatementGate.exponent_floor_eighty_three, ``OddPerfect.exponent_floor_eighty_three),
    (`StatementGate.exponent_floor_eighty_nine, ``OddPerfect.exponent_floor_eighty_nine),
    (`StatementGate.exponent_floor_ninety_seven, ``OddPerfect.exponent_floor_ninety_seven),
    (`StatementGate.ninetyseven_dvd_of_two_exceptions,
      ``OddPerfect.ninetyseven_dvd_of_two_exceptions),
    (`StatementGate.card_filter_pow_dvd_geom_sum_le, ``OddPerfect.card_filter_pow_dvd_geom_sum_le),
    (`StatementGate.pow_lt_of_geom_sum_eq_prime_pow, ``OddPerfect.pow_lt_of_geom_sum_eq_prime_pow),
    (`StatementGate.card_divisors_filter_dvd_eq, ``OddPerfect.card_divisors_filter_dvd_eq),
    (`StatementGate.padicValNat_mul_succ_card_divisors_le,
      ``OddPerfect.padicValNat_mul_succ_card_divisors_le),
    (`StatementGate.three_mul_padicValNat_le, ``OddPerfect.three_mul_padicValNat_le),
    (`StatementGate.padicValNat_mul_two_mul_add_three_le,
      ``OddPerfect.padicValNat_mul_two_mul_add_three_le),
    (`StatementGate.exists_two_fifth_order_receivers,
      ``OddPerfect.exists_two_fifth_order_receivers),
    (`StatementGate.two_mul_padicValNat_le_card_mod_four_eq_three,
      ``OddPerfect.two_mul_padicValNat_le_card_mod_four_eq_three),
    (`StatementGate.eulerIndex_pair_not_five_dvd_succ,
      ``OddPerfect.eulerIndex_pair_not_five_dvd_succ),
    (`StatementGate.three_le_card_primeFactors_eulerIndex_of_exponent_le_eight,
      ``OddPerfect.three_le_card_primeFactors_eulerIndex_of_exponent_le_eight),
    (`StatementGate.eulerIndex_pair_receiver_ge, ``OddPerfect.eulerIndex_pair_receiver_ge),
    (`StatementGate.eulerIndex_pair_exponent_twelve, ``OddPerfect.eulerIndex_pair_exponent_twelve),
    (`StatementGate.sigma_prime_pow_ten_add_one_ne_two_mul_sq,
      ``OddPerfect.sigma_prime_pow_ten_add_one_ne_two_mul_sq),
    (`StatementGate.not_all_exponents_eq_one_hundred_two,
      ``OddPerfect.not_all_exponents_eq_one_hundred_two),
    (`StatementGate.not_all_exponents_eq_one_hundred_six,
      ``OddPerfect.not_all_exponents_eq_one_hundred_six),
    (`StatementGate.sixtyseven_dvd_of_two_exceptions,
      ``OddPerfect.sixtyseven_dvd_of_two_exceptions),
    (`StatementGate.eightynine_dvd_of_two_exceptions,
      ``OddPerfect.eightynine_dvd_of_two_exceptions),
    (`StatementGate.two_le_card_of_pure_outside, ``OddPerfect.two_le_card_of_pure_outside),
    (`StatementGate.three_le_card_of_pure_outside, ``OddPerfect.three_le_card_of_pure_outside),
    (`StatementGate.four_le_card_of_pure_outside, ``OddPerfect.four_le_card_of_pure_outside),
    (`StatementGate.not_all_pure_common_index_one_hole,
      ``OddPerfect.not_all_pure_common_index_one_hole),
    (`StatementGate.exists_centers_of_pure_cover, ``OddPerfect.exists_centers_of_pure_cover),
    (`StatementGate.not_all_exponents_eq_one_hundred_eight,
      ``OddPerfect.not_all_exponents_eq_one_hundred_eight),
    (`StatementGate.not_all_exponents_eq_one_hundred_twelve,
      ``OddPerfect.not_all_exponents_eq_one_hundred_twelve),
    (`StatementGate.four_le_card_of_pure_outside_small,
      ``OddPerfect.four_le_card_of_pure_outside_small),
    (`StatementGate.four_le_card_of_pure_outside_all,
      ``OddPerfect.four_le_card_of_pure_outside_all),
    (`StatementGate.exists_abundancy_gap,
      ``OddPerfect.exists_abundancy_gap),
    (`StatementGate.exists_index_bound_of_impure_rows,
      ``OddPerfect.exists_index_bound_of_impure_rows),
    (`StatementGate.abundancy_three_components_le,
      ``OddPerfect.abundancy_three_components_le),
    (`StatementGate.pow_lt_of_common_receiver_power,
      ``OddPerfect.pow_lt_of_common_receiver_power),
    (`StatementGate.dvd_of_two_exceptions_uniform,
      ``OddPerfect.dvd_of_two_exceptions_uniform),
    (`StatementGate.dvd_of_three_exceptions_uniform,
      ``OddPerfect.dvd_of_three_exceptions_uniform),
    (`StatementGate.exists_abundancy_gap_general,
      ``OddPerfect.exists_abundancy_gap_general),
    (`StatementGate.exists_index_bound_of_exceptions,
      ``OddPerfect.exists_index_bound_of_exceptions),
    (`StatementGate.exists_index_bound_of_six_exceptions,
      ``OddPerfect.exists_index_bound_of_six_exceptions),
    (`StatementGate.index_pred_lt_sixteen_pow_of_pure_outside,
      ``OddPerfect.index_pred_lt_sixteen_pow_of_pure_outside),
    (`StatementGate.card_le_of_pure_outside_of_sixteen_pow_lt,
      ``OddPerfect.card_le_of_pure_outside_of_sixteen_pow_lt),
    (`StatementGate.dvd_of_exceptions_of_sixteen_pow_lt,
      ``OddPerfect.dvd_of_exceptions_of_sixteen_pow_lt),
    (`StatementGate.dvd_of_six_exceptions_of_lt,
      ``OddPerfect.dvd_of_six_exceptions_of_lt),
    (`StatementGate.two_mul_index_pred_le_of_no_outside_feeder,
      ``OddPerfect.two_mul_index_pred_le_of_no_outside_feeder),
    (`StatementGate.two_mul_index_pred_le_of_prime_pow_index,
      ``OddPerfect.two_mul_index_pred_le_of_prime_pow_index),
    (`StatementGate.two_mul_index_pred_le_of_fermat,
      ``OddPerfect.two_mul_index_pred_le_of_fermat),
    (`StatementGate.two_mul_index_pred_le_three_mul_card_of_equal_exponents,
      ``OddPerfect.two_mul_index_pred_le_three_mul_card_of_equal_exponents),
    (`StatementGate.two_mul_index_add_four_le_of_equal_exponents,
      ``OddPerfect.two_mul_index_add_four_le_of_equal_exponents),
    (`StatementGate.padicValNat_mul_card_sub_le_factorization,
      ``OddPerfect.padicValNat_mul_card_sub_le_factorization),
    (`StatementGate.dvd_of_divisor_rich,
      ``OddPerfect.dvd_of_divisor_rich),
    (`StatementGate.dvd_of_two_mul_lt_card_divisors,
      ``OddPerfect.dvd_of_two_mul_lt_card_divisors),
    (`StatementGate.mul_sub_le_factorization_of_pow_dvd,
      ``OddPerfect.mul_sub_le_factorization_of_pow_dvd),
    (`StatementGate.dvd_of_exceptions_of_pow_dvd,
      ``OddPerfect.dvd_of_exceptions_of_pow_dvd),
    (`StatementGate.eulerIndex_pair_no_common_index,
      ``OddPerfect.eulerIndex_pair_no_common_index),
    (`StatementGate.false_of_few_receivers,
      ``OddPerfect.false_of_few_receivers),
    (`StatementGate.index_le_of_common_index_receivers,
      ``OddPerfect.index_le_of_common_index_receivers),
    (`StatementGate.index_le_of_common_index_eulerIndex,
      ``OddPerfect.index_le_of_common_index_eulerIndex),
    (`StatementGate.not_all_exponents_eq_one_hundred_twenty_six,
      ``OddPerfect.not_all_exponents_eq_one_hundred_twenty_six),
    (`StatementGate.exists_center_of_common_receiver,
      ``OddPerfect.exists_center_of_common_receiver),
    (`StatementGate.eulerIndex_pair_receiver_ge_packing,
      ``OddPerfect.eulerIndex_pair_receiver_ge_packing),
    (`StatementGate.not_sigma_pow_pred_eq_prime_pow_of_mod_eq_one,
      ``OddPerfect.not_sigma_pow_pred_eq_prime_pow_of_mod_eq_one),
    (`StatementGate.two_mul_index_pred_le_three_mul_card_impure,
      ``OddPerfect.two_mul_index_pred_le_three_mul_card_impure),
    (`StatementGate.index_pred_le_card_impure_of_not_dvd_special_index,
      ``OddPerfect.index_pred_le_card_impure_of_not_dvd_special_index),
    (`StatementGate.three_le_card_primeFactors_eulerIndex_of_exponent_le_ten,
      ``OddPerfect.three_le_card_primeFactors_eulerIndex_of_exponent_le_ten),
    (`StatementGate.eulerIndex_pair_receiver_ge_wide,
      ``OddPerfect.eulerIndex_pair_receiver_ge_wide),
    (`StatementGate.weighted_row_capacity,
      ``OddPerfect.weighted_row_capacity),
    (`StatementGate.not_all_exponents_eq_pred_of_lt_131,
      ``OddPerfect.not_all_exponents_eq_pred_of_lt_131),
    (`StatementGate.equal_exponents_row_capacity,
      ``OddPerfect.equal_exponents_row_capacity),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_equal_exponents,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_equal_exponents),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_or_eq_of_special_le_five,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_or_eq_of_special_le_five),
    (`StatementGate.index_le_of_card_primeFactors_eulerIndex_le_six,
      ``OddPerfect.index_le_of_card_primeFactors_eulerIndex_le_six),
    (`StatementGate.eulerIndex_pair_receiver_ge_far,
      ``OddPerfect.eulerIndex_pair_receiver_ge_far),
    (`StatementGate.component_lt_three_mul, ``OddPerfect.component_lt_three_mul),
    (`StatementGate.component_lt_thirty_six_mul_pow_four,
      ``OddPerfect.component_lt_thirty_six_mul_pow_four),
    (`StatementGate.lt_mul_complement_pow_ten, ``OddPerfect.lt_mul_complement_pow_ten),
    (`StatementGate.lt_mul_complement_pow_ten_of_ne, ``OddPerfect.lt_mul_complement_pow_ten_of_ne),
    (`StatementGate.exists_congrPrime_pow_dvd_sigma_special,
      ``OddPerfect.exists_congrPrime_pow_dvd_sigma_special),
    (`StatementGate.special_gt_of_small_eulerIndex, ``OddPerfect.special_gt_of_small_eulerIndex),
    (`StatementGate.card_odd_valuation_eulerIndex_le_of_equal_exponents,
      ``OddPerfect.card_odd_valuation_eulerIndex_le_of_equal_exponents),
    (`StatementGate.not_dvd_special_pred_of_mem_otherPrimes,
      ``OddPerfect.not_dvd_special_pred_of_mem_otherPrimes),
    (`StatementGate.two_mul_sum_padicValNat_otherPrimes_le,
      ``OddPerfect.two_mul_sum_padicValNat_otherPrimes_le),
    (`StatementGate.pow_half_dvd_pow_pred_sub_one_of_mem_otherPrimes,
      ``OddPerfect.pow_half_dvd_pow_pred_sub_one_of_mem_otherPrimes),
    (`StatementGate.card_primeFactors_le_of_eulerIndex_exponents,
      ``OddPerfect.card_primeFactors_le_of_eulerIndex_exponents),
    (`StatementGate.factorization_succ_le_pow_of_mem_eulerIndex,
      ``OddPerfect.factorization_succ_le_pow_of_mem_eulerIndex),
    (`StatementGate.card_primeFactors_le_of_eulerIndex_index_primes,
      ``OddPerfect.card_primeFactors_le_of_eulerIndex_index_primes),
    (`StatementGate.lt_two_pow_four_pow_of_eulerIndex_index_primes,
      ``OddPerfect.lt_two_pow_four_pow_of_eulerIndex_index_primes),
    (`StatementGate.card_primeFactors_le_of_prime_pow_index_eulerIndex,
      ``OddPerfect.card_primeFactors_le_of_prime_pow_index_eulerIndex),
    (`StatementGate.padicValNat_eulerIndex_index_add,
      ``OddPerfect.padicValNat_eulerIndex_index_add),
    (`StatementGate.equal_exponents_row_budget, ``OddPerfect.equal_exponents_row_budget),
    (`StatementGate.equal_exponents_row_budget_two, ``OddPerfect.equal_exponents_row_budget_two),
    (`StatementGate.index_le_of_special_eq_five, ``OddPerfect.index_le_of_special_eq_five),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_special_le_five,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_le_five),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_or_of_special_le_forty_nine,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_or_of_special_le_forty_nine),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_special_le_twenty_nine,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_le_twenty_nine),
    (`StatementGate.not_all_exponents_eq_one_hundred_thirty,
      ``OddPerfect.not_all_exponents_eq_one_hundred_thirty),
    (`StatementGate.not_all_exponents_eq_pred_of_lt_137,
      ``OddPerfect.not_all_exponents_eq_pred_of_lt_137),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_or_eq_of_special_le_forty_nine,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_or_eq_of_special_le_forty_nine),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_special_le_forty_nine_of_ne,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_le_forty_nine_of_ne),
    (`StatementGate.congrPrimes_pow_le_sigma_special,
      ``OddPerfect.congrPrimes_pow_le_sigma_special),
    (`StatementGate.special_gt_of_small_eulerIndex_pow,
      ``OddPerfect.special_gt_of_small_eulerIndex_pow),
    (`StatementGate.ten_pow_ten_lt_special_of_small_eulerIndex,
      ``OddPerfect.ten_pow_ten_lt_special_of_small_eulerIndex),
    (`StatementGate.ten_pow_eight_hundred_lt_special_of_special_le_forty_nine,
      ``OddPerfect.ten_pow_eight_hundred_lt_special_of_special_le_forty_nine),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_special_le_four_thousand,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_le_four_thousand),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_or_of_special_le_221,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_or_of_special_le_221),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_or_of_special_le_sixty_nine,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_or_of_special_le_sixty_nine),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_index_mem,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_index_mem),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_index_mod_four,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_index_mod_four),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_split_mem,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_split_mem),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_index_le_331,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_index_le_331),
    (`StatementGate.component_pair_lt_normalized, ``OddPerfect.component_pair_lt_normalized),
    (`StatementGate.lt_mul_complement_normalized, ``OddPerfect.lt_mul_complement_normalized),
    (`StatementGate.lt_mul_complement_pow_five_of_ne,
      ``OddPerfect.lt_mul_complement_pow_five_of_ne),
    (`StatementGate.le_mul_complement_sq_of_square_pair,
      ``OddPerfect.le_mul_complement_sq_of_square_pair),
    (`StatementGate.lt_mul_complement_cube_of_square_pair,
      ``OddPerfect.lt_mul_complement_cube_of_square_pair),
    (`StatementGate.card_primeFactors_le_cardFactors_eulerIndex,
      ``OddPerfect.card_primeFactors_le_cardFactors_eulerIndex),
    (`StatementGate.card_primeFactors_le_of_squarefree_eulerIndex,
      ``OddPerfect.card_primeFactors_le_of_squarefree_eulerIndex),
    (`StatementGate.sum_divisors_card_pred_le_of_eulerIndex,
      ``OddPerfect.sum_divisors_card_pred_le_of_eulerIndex),
    (`StatementGate.sum_divisors_card_pred_le_four_of_eulerIndex,
      ``OddPerfect.sum_divisors_card_pred_le_four_of_eulerIndex),
    (`StatementGate.factorization_five_eq_one_of_rows_thirteen,
      ``OddPerfect.factorization_five_eq_one_of_rows_thirteen),
    (`StatementGate.even_factorization_of_rows_thirteen,
      ``OddPerfect.even_factorization_of_rows_thirteen),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_mod_four,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_mod_four),
    (`StatementGate.card_filter_pow_modEq_one_le, ``OddPerfect.card_filter_pow_modEq_one_le),
    (`StatementGate.choose_le_of_prime_roots, ``OddPerfect.choose_le_of_prime_roots),
    (`StatementGate.card_shell_le, ``OddPerfect.card_shell_le),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_special_le_221,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_le_221),
    (`StatementGate.prime_dvd_seed_mod_four, ``OddPerfect.prime_dvd_seed_mod_four),
    (`StatementGate.ordinary_mod_four_of_free_seed, ``OddPerfect.ordinary_mod_four_of_free_seed),
    (`StatementGate.card_primeFactors_le_of_small_eulerIndex,
      ``OddPerfect.card_primeFactors_le_of_small_eulerIndex),
    (`StatementGate.false_of_allowed_list, ``OddPerfect.false_of_allowed_list),
    (`StatementGate.false_of_two_small, ``OddPerfect.false_of_two_small),
    (`StatementGate.false_of_index_271, ``OddPerfect.false_of_index_271),
    (`StatementGate.ordinary_small_of_index_223_three,
      ``OddPerfect.ordinary_small_of_index_223_three),
    (`StatementGate.exists_receivers_of_common_index,
      ``OddPerfect.exists_receivers_of_common_index),
    (`StatementGate.prod_ordinary_tail_le_of_common_index,
      ``OddPerfect.prod_ordinary_tail_le_of_common_index),
    (`StatementGate.exists_receivers_of_common_index_of_special_mod_ne_one,
      ``OddPerfect.exists_receivers_of_common_index_of_special_mod_ne_one),
    (`StatementGate.two_mul_add_one_le_special_of_mod_one,
      ``OddPerfect.two_mul_add_one_le_special_of_mod_one),
    (`StatementGate.three_mem_primeFactors_of_special_five,
      ``OddPerfect.three_mem_primeFactors_of_special_five),
    (`StatementGate.thirteen_le_special_of_ne_five, ``OddPerfect.thirteen_le_special_of_ne_five),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_179,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_179),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_223,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_223),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_263,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_263),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_271,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_271),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_range,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_range),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_223,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_223),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_equal_exponents_of_index_le_331,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_equal_exponents_of_index_le_331),
    (`StatementGate.index_gt_and_special_gt_of_small_eulerIndex,
      ``OddPerfect.index_gt_and_special_gt_of_small_eulerIndex),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_127,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_127),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_131,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_131),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_139,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_139),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_151,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_151),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_163,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_163),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_167,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_167),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_191,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_191),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_199,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_199),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_227,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_227),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_239,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_239),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_251,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_251),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_283,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_283),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_mem,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_mem),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_mod_four,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_mod_four),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_127,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_127),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_mem),
    (`StatementGate.exists_receivers_of_common_index_of_special_eq,
      ``OddPerfect.exists_receivers_of_common_index_of_special_eq),
    (`StatementGate.mem_primeFactors_of_dvd_special_succ,
      ``OddPerfect.mem_primeFactors_of_dvd_special_succ),
    (`StatementGate.ne_special_of_mod_four_eq_three, ``OddPerfect.ne_special_of_mod_four_eq_three),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_23,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_23),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_ne),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_29,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_29),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_31,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_31),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_37,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_37),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_41,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_41),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_43,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_43),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_47,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_47),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_53,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_53),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_59,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_59),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_61_of_ne,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_61_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_61_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_61_of_eq),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_61,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_61),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_67,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_67),
    (`StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_71,
      ``OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_71),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_73_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_73_of_ne),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_73_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_73_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_73,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_73),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_79,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_79),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_83,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_83),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_89,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_89),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_97_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_97_of_ne),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_97,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_97),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_101_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_101,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_101),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_103,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_103),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_107,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_107),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_109_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_109_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_109_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_109_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_109,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_109),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_113,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_113),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_137_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_137,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_137),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_149_of_ne),
    (`StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq,
      ``OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq),
    (`StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_149,
      ``OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_149),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_151,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_151),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_157_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_157_of_ne),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_157_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_157_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_157,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_157),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_173_of_eq),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_173,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_173),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_181_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_181_of_ne),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_181_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_181_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_181,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_181),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_193_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_193_of_ne),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_193_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_193_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_193,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_193),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_197_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_197_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_197_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_197_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_197,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_197),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_229_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_229,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_229),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_233,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_233),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_241_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_241_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_241_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_241_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_241,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_241),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_257_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_257_of_ne),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_257_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_257_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_257,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_257),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_269_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_269_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_269_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_269_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_269,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_269),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_277_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_277_of_ne),
    (`StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_277_of_eq,
      ``OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_277_of_eq),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_277,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_277),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne),
    (`StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_eq,
      ``OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_eq),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_281,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_281),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_293,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_293),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_307,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_307),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_311,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_311),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_313_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_313,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_313),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_317_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_317_of_ne),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_317_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_317_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_317,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_317),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_331,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_331),
    (`StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23,
      ``OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_ne,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_tail_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_ge_37,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_equal_exponents_of_ge_37),
    (`StatementGate.component_lt_mul_of_even_pair, ``OddPerfect.component_lt_mul_of_even_pair),
    (`StatementGate.component_lt_four_mul_pow_four_of_even_pair,
      ``OddPerfect.component_lt_four_mul_pow_four_of_even_pair),
    (`StatementGate.pow_factorization_dvd_half_sigma_special,
      ``OddPerfect.pow_factorization_dvd_half_sigma_special),
    (`StatementGate.prod_pow_factorization_dvd_half_sigma_special,
      ``OddPerfect.prod_pow_factorization_dvd_half_sigma_special),
    (`StatementGate.card_primeFactors_le_eulerIndex_add_half_sigma,
      ``OddPerfect.card_primeFactors_le_eulerIndex_add_half_sigma),
    (`StatementGate.primeFactors_eulerIndex_eq_of_half_sigma_lt,
      ``OddPerfect.primeFactors_eulerIndex_eq_of_half_sigma_lt),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_half_sigma_lt,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_half_sigma_lt),
    (`StatementGate.primeFactors_eulerIndex_eq_of_special_five_one,
      ``OddPerfect.primeFactors_eulerIndex_eq_of_special_five_one),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_special_five_one,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_five_one),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_rows_thirteen,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_rows_thirteen),
    (`StatementGate.seventeen_not_mem_primeFactors_of_common_index_71,
      ``OddPerfect.seventeen_not_mem_primeFactors_of_common_index_71),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_71,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_71),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_149_of_eq),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_149,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_149),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_le_331,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_23_of_le_331),
    (`StatementGate.succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne,
      ``OddPerfect.succ_le_card_primeFactors_eulerIndex_of_common_index_of_count_of_ne),
    (`StatementGate.succ_le_card_primeFactors_eulerIndex_of_common_index_of_count,
      ``OddPerfect.succ_le_card_primeFactors_eulerIndex_of_common_index_of_count),
    (`StatementGate.lt_cube_of_coprime_cut, ``OddPerfect.lt_cube_of_coprime_cut),
    (`StatementGate.lt_complement_cube_of_mod_four_eq_three_pair,
      ``OddPerfect.lt_complement_cube_of_mod_four_eq_three_pair),
    (`StatementGate.lt_fifty_four_mul_pow_five_of_even_pair,
      ``OddPerfect.lt_fifty_four_mul_pow_five_of_even_pair),
    (`StatementGate.lt_complement_cube_of_square_pair,
      ``OddPerfect.lt_complement_cube_of_square_pair),
    (`StatementGate.not_two_rows_supported_of_mod_four,
      ``OddPerfect.not_two_rows_supported_of_mod_four),
    (`StatementGate.five_le_special_exponent_of_three_primeFactors_mod_four,
      ``OddPerfect.five_le_special_exponent_of_three_primeFactors_mod_four),
    (`StatementGate.exists_mod_four_eq_one_of_three_primeFactors,
      ``OddPerfect.exists_mod_four_eq_one_of_three_primeFactors),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37_of_count,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_37_of_count),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_of_count,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_of_count),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_count,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_count),
    (`StatementGate.pow_le_of_common_index_of_count_of_ne,
      ``OddPerfect.pow_le_of_common_index_of_count_of_ne),
    (`StatementGate.not_coprime_sigma_of_special_five_one,
      ``OddPerfect.not_coprime_sigma_of_special_five_one),
    (`StatementGate.primeFactors_eulerIndex_eq_of_odd_factorization_half_sigma,
      ``OddPerfect.primeFactors_eulerIndex_eq_of_odd_factorization_half_sigma),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_odd_factorization_half_sigma,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_odd_factorization_half_sigma),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_squarefree_half_sigma,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_squarefree_half_sigma),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_special_exponent_one_of_squarefree,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_exponent_one_of_squarefree),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_special_thirteen_one,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_special_thirteen_one),
    (`StatementGate.le_of_prime_dvd_row, ``OddPerfect.le_of_prime_dvd_row),
    (`StatementGate.card_shell_le_general, ``OddPerfect.card_shell_le_general),
    (`StatementGate.card_head_le, ``OddPerfect.card_head_le),
    (`StatementGate.false_of_receivers_of_head_tail, ``OddPerfect.false_of_receivers_of_head_tail),
    (`StatementGate.dvd_eulerIndex_of_common_index, ``OddPerfect.dvd_eulerIndex_of_common_index),
    (`StatementGate.three_le_card_primeFactors_eulerIndex_of_common_index_of_ge_137,
      ``OddPerfect.three_le_card_primeFactors_eulerIndex_of_common_index_of_ge_137),
    (`StatementGate.four_le_card_primeFactors_eulerIndex_of_common_index_of_special_mod_ne_one,
      ``OddPerfect.four_le_card_primeFactors_eulerIndex_of_common_index_of_special_mod_ne_one),
    (`StatementGate.factorization_pow_sub_one_le, ``OddPerfect.factorization_pow_sub_one_le),
    (`StatementGate.pow_dvd_special_pow_pred_sub_one_of_not_dvd_eulerIndex,
      ``OddPerfect.pow_dvd_special_pow_pred_sub_one_of_not_dvd_eulerIndex),
    (`StatementGate.pow_lt_special_pow_pred_of_not_dvd_eulerIndex,
      ``OddPerfect.pow_lt_special_pow_pred_of_not_dvd_eulerIndex),
    (`StatementGate.dvd_eulerIndex_of_special_pow_pred_le,
      ``OddPerfect.dvd_eulerIndex_of_special_pow_pred_le),
    (`StatementGate.four_le_card_primeFactors_eulerIndex_of_common_index_of_mod_ne_one,
      ``OddPerfect.four_le_card_primeFactors_eulerIndex_of_common_index_of_mod_ne_one),
    (`StatementGate.four_le_card_primeFactors_eulerIndex_of_common_index_of_special_lt,
      ``OddPerfect.four_le_card_primeFactors_eulerIndex_of_common_index_of_special_lt),
    (`StatementGate.card_head_le_of_receivers, ``OddPerfect.card_head_le_of_receivers),
    (`StatementGate.pow_le_pow_of_ge_337, ``OddPerfect.pow_le_pow_of_ge_337),
    (`StatementGate.dvd_eulerIndex_of_common_index_of_le_81,
      ``OddPerfect.dvd_eulerIndex_of_common_index_of_le_81),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_small,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_small),
    (`StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_of_special_small,
      ``OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_of_special_small),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_eq_of_ge_337,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_eq_of_ge_337),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337),
    (`StatementGate.five_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337,
      ``OddPerfect.five_le_card_primeFactors_eulerIndex_of_common_index_lt_of_ge_337),
    (`StatementGate.pow_lt_special_pow_of_card_le_five,
      ``OddPerfect.pow_lt_special_pow_of_card_le_five),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_five,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_five),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_seventeen,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_seventeen),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_small,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_small),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_lt,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_lt),
    (`StatementGate.pow_lt_special_pow_of_common_index_of_card_le_five,
      ``OddPerfect.pow_lt_special_pow_of_common_index_of_card_le_five),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_small_of_ge_23,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_small_of_ge_23),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_le,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_special_le),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_211,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_211),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_29_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_29,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_29),
    (`StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq,
      ``OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_37_of_eq),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_ne),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_41_of_eq),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_41,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_41),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_53_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_53_of_eq),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_53,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_53),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_89_of_eq),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_89,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_89),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_97_of_eq),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_97,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_97),
    (`StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq,
      ``OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_113_of_eq),
    (`StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_113,
      ``OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_113),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_139,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_139),
    (`StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne,
      ``OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_173_of_ne),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_211,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_211),
    (`StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne,
      ``OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_233_of_ne),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_233_of_eq),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_233,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_233),
    (`StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne,
      ``OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_281_of_ne),
    (`StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_281,
      ``OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_281),
    (`StatementGate.nine_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne,
      ``OddPerfect.nine_le_card_primeFactors_eulerIndex_of_common_index_293_of_ne),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_293_of_eq),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_293,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_293),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_le_331,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_le_331),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_forced,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_forced),
    (`StatementGate.factorization_pow_two_mul_sub_one_of_dvd_succ,
      ``OddPerfect.factorization_pow_two_mul_sub_one_of_dvd_succ),
    (`StatementGate.sum_two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex,
      ``OddPerfect.sum_two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex),
    (`StatementGate.two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex,
      ``OddPerfect.two_mul_sub_le_card_of_dvd_succ_of_not_dvd_eulerIndex),
    (`StatementGate.sum_two_mul_sub_le_card_of_not_dvd_eulerIndex,
      ``OddPerfect.sum_two_mul_sub_le_card_of_not_dvd_eulerIndex),
    (`StatementGate.dvd_eulerIndex_of_dvd_succ_of_card_lt,
      ``OddPerfect.dvd_eulerIndex_of_dvd_succ_of_card_lt),
    (`StatementGate.add_card_le_card_primeFactors_eulerIndex_of_roots,
      ``OddPerfect.add_card_le_card_primeFactors_eulerIndex_of_roots),
    (`StatementGate.two_mul_sub_le_card_of_common_index_of_dvd_succ,
      ``OddPerfect.two_mul_sub_le_card_of_common_index_of_dvd_succ),
    (`StatementGate.add_card_le_card_primeFactors_eulerIndex_of_common_index_of_roots,
      ``OddPerfect.add_card_le_card_primeFactors_eulerIndex_of_common_index_of_roots),
    (`StatementGate.card_filter_eulerIndex_le_special_exponent_of_common_index,
      ``OddPerfect.card_filter_eulerIndex_le_special_exponent_of_common_index),
    (`StatementGate.le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem,
      ``OddPerfect.le_card_primeFactors_eulerIndex_of_common_index_of_special_of_mem),
    (`StatementGate.le_special_exponent_of_common_index_of_special_of_mem,
      ``OddPerfect.le_special_exponent_of_common_index_of_special_of_mem),
    (`StatementGate.le_card_primeFactors_eulerIndex_of_common_index_113_of_ne,
      ``OddPerfect.le_card_primeFactors_eulerIndex_of_common_index_113_of_ne),
    (`StatementGate.add_two_le_card_primeFactors_eulerIndex_of_count_of_special_five,
      ``OddPerfect.add_two_le_card_primeFactors_eulerIndex_of_count_of_special_five),
    (`StatementGate.le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots,
      ``OddPerfect.le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_149,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_149),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_31,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_29_of_ne_31),
    (`StatementGate.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots,
      ``OddPerfect.eight_le_card_primeFactors_eulerIndex_of_common_index_of_mem_roots),
    (`StatementGate.lt_mul_gcd_sigma_of_layers, ``OddPerfect.lt_mul_gcd_sigma_of_layers),
    (`StatementGate.lt_pow_succ_length_mul_prod_gcd_of_layers,
      ``OddPerfect.lt_pow_succ_length_mul_prod_gcd_of_layers),
    (`StatementGate.lt_of_coprime_layers, ``OddPerfect.lt_of_coprime_layers),
    (`StatementGate.lt_pow_succ_length_of_coprime_layers,
      ``OddPerfect.lt_pow_succ_length_of_coprime_layers),
    (`StatementGate.exists_residual_cut_scaled, ``OddPerfect.exists_residual_cut_scaled),
    (`StatementGate.exists_residual_cut_of_coprime, ``OddPerfect.exists_residual_cut_of_coprime),
    (`StatementGate.not_coprime_sigma_of_exact_core_45,
      ``OddPerfect.not_coprime_sigma_of_exact_core_45),
    (`StatementGate.not_coprime_sigma_of_exact_core_7605,
      ``OddPerfect.not_coprime_sigma_of_exact_core_7605),
    (`StatementGate.gcd_sigma_eq_three_iff_of_special_five_one,
      ``OddPerfect.gcd_sigma_eq_three_iff_of_special_five_one),
    (`StatementGate.coprime_sigma_iff_of_special_seventeen_one,
      ``OddPerfect.coprime_sigma_iff_of_special_seventeen_one),
    (`StatementGate.exists_receivers_of_common_index_of_card_le_five,
      ``OddPerfect.exists_receivers_of_common_index_of_card_le_five),
    (`StatementGate.lt_prod_head_of_common_index_of_card_le_five,
      ``OddPerfect.lt_prod_head_of_common_index_of_card_le_five),
    (`StatementGate.prod_div_pred_le_of_common_index_of_card_le_six,
      ``OddPerfect.prod_div_pred_le_of_common_index_of_card_le_six),
    (`StatementGate.card_head_le_five_of_common_index_of_card_le_five,
      ``OddPerfect.card_head_le_five_of_common_index_of_card_le_five),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_24092,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_of_ge_24092),
    (`StatementGate.six_le_card_primeFactors_eulerIndex_of_common_index_unrestricted,
      ``OddPerfect.six_le_card_primeFactors_eulerIndex_of_common_index_unrestricted),
    (`StatementGate.exists_receivers_of_common_index_of_card_le_six,
      ``OddPerfect.exists_receivers_of_common_index_of_card_le_six),
    (`StatementGate.card_le_card_of_receiver_powers, ``OddPerfect.card_le_card_of_receiver_powers),
    (`StatementGate.lt_special_mul_prod_head_of_supported,
      ``OddPerfect.lt_special_mul_prod_head_of_supported),
    (`StatementGate.special_mul_prod_div_pred_le_of_common_index,
      ``OddPerfect.special_mul_prod_div_pred_le_of_common_index),
    (`StatementGate.dvd_eulerIndex_of_common_index_of_le_1100,
      ``OddPerfect.dvd_eulerIndex_of_common_index_of_le_1100),
    (`StatementGate.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_8000,
      ``OddPerfect.seven_le_card_primeFactors_eulerIndex_of_common_index_of_ge_8000),
    (`StatementGate.special_lt_indexCore, ``OddPerfect.special_lt_indexCore),
    (`StatementGate.ordCompl_sigma_indexCore_modEq, ``OddPerfect.ordCompl_sigma_indexCore_modEq),
    (`StatementGate.factorization_eulerIndex_eq_sigma_indexCore,
      ``OddPerfect.factorization_eulerIndex_eq_sigma_indexCore),
    (`StatementGate.special_exponent_eq_add_sum, ``OddPerfect.special_exponent_eq_add_sum),
    (`StatementGate.indexCore_mul_pow_le_sq, ``OddPerfect.indexCore_mul_pow_le_sq),
    (`StatementGate.special_pow_lt_of_not_dvd_sigma_indexCore,
      ``OddPerfect.special_pow_lt_of_not_dvd_sigma_indexCore),
    (`StatementGate.special_exponent_le_of_le_special_pow,
      ``OddPerfect.special_exponent_le_of_le_special_pow),
    (`StatementGate.exists_odd_valuation_half_sigma_ge_of_prime_pow_dvd,
      ``OddPerfect.exists_odd_valuation_half_sigma_ge_of_prime_pow_dvd),
    (`StatementGate.exists_odd_valuation_eulerIndex_ge_of_prime_pow_dvd,
      ``OddPerfect.exists_odd_valuation_eulerIndex_ge_of_prime_pow_dvd),
    (`StatementGate.two_mul_prime_pow_add_one_le_of_forall_le_eulerIndex,
      ``OddPerfect.two_mul_prime_pow_add_one_le_of_forall_le_eulerIndex),
    (`StatementGate.not_coprime_sigma_of_special_twenty_nine_one,
      ``OddPerfect.not_coprime_sigma_of_special_twenty_nine_one),
    (`StatementGate.not_dvd_sigma_indexCore_of_pred_two_pow,
      ``OddPerfect.not_dvd_sigma_indexCore_of_pred_two_pow),
    (`StatementGate.special_pow_lt_of_pred_two_pow, ``OddPerfect.special_pow_lt_of_pred_two_pow),
    (`StatementGate.five_pow_lt_of_special_five, ``OddPerfect.five_pow_lt_of_special_five),
    (`StatementGate.thirteen_le_special_of_le_special_pow,
      ``OddPerfect.thirteen_le_special_of_le_special_pow),
    (`StatementGate.pred_pred_mul_sub_lt_of_le_special_pow,
      ``OddPerfect.pred_pred_mul_sub_lt_of_le_special_pow),
    (`StatementGate.thirteen_mul_lt_of_le_special_pow,
      ``OddPerfect.thirteen_mul_lt_of_le_special_pow),
    (`StatementGate.pow_thirteen_lt_of_le_special_pow,
      ``OddPerfect.pow_thirteen_lt_of_le_special_pow),
    (`StatementGate.special_pow_dvd_sigma_indexCore_of_le,
      ``OddPerfect.special_pow_dvd_sigma_indexCore_of_le),
    (`StatementGate.mul_card_add_lt_card_primeFactors_of_common_receiver,
      ``OddPerfect.mul_card_add_lt_card_primeFactors_of_common_receiver),
    (`StatementGate.card_le_sum_receivers_mul_of_selected_indices,
      ``OddPerfect.card_le_sum_receivers_mul_of_selected_indices),
    (`StatementGate.exists_selected_index_le_of_card_image_le,
      ``OddPerfect.exists_selected_index_le_of_card_image_le),
    (`StatementGate.exists_selected_index_le_of_eulerIndex,
      ``OddPerfect.exists_selected_index_le_of_eulerIndex),
    (`StatementGate.exists_injOn_odd_valuation_half_sigma_of_prime_pow_dvd,
      ``OddPerfect.exists_injOn_odd_valuation_half_sigma_of_prime_pow_dvd),
    (`StatementGate.prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_half_sigma,
      ``OddPerfect.prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_half_sigma),
    (`StatementGate.prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_eulerIndex,
      ``OddPerfect.prod_two_mul_prime_pow_add_one_le_prod_odd_valuation_eulerIndex),
    (`StatementGate.prod_two_mul_prime_pow_add_one_le_eulerIndex,
      ``OddPerfect.prod_two_mul_prime_pow_add_one_le_eulerIndex),
    (`StatementGate.exists_prime_dvd_indexCore_mul_sigma_orderOf,
      ``OddPerfect.exists_prime_dvd_indexCore_mul_sigma_orderOf),
    (`StatementGate.two_mul_prime_pow_lt_sigma_indexCore,
      ``OddPerfect.two_mul_prime_pow_lt_sigma_indexCore),
    (`StatementGate.special_mul_succ_lt_indexCore_of_dvd_sigma,
      ``OddPerfect.special_mul_succ_lt_indexCore_of_dvd_sigma),
    (`StatementGate.special_mul_succ_lt_indexCore_of_le_special_pow,
      ``OddPerfect.special_mul_succ_lt_indexCore_of_le_special_pow),
    (`StatementGate.ten_pow_lt_two_mul_indexCore_of_le_special_pow_of_le,
      ``OddPerfect.ten_pow_lt_two_mul_indexCore_of_le_special_pow_of_le),
    (`StatementGate.ten_pow_lt_two_mul_indexCore_of_le_special_pow,
      ``OddPerfect.ten_pow_lt_two_mul_indexCore_of_le_special_pow),
    (`StatementGate.zmod_pow_factorization_indexCore_eq,
      ``OddPerfect.zmod_pow_factorization_indexCore_eq),
    (`StatementGate.two_mul_prod_even_order_indexCore,
      ``OddPerfect.two_mul_prod_even_order_indexCore),
    (`StatementGate.exists_prime_even_order_dvd_indexCore_mul_sigma,
      ``OddPerfect.exists_prime_even_order_dvd_indexCore_mul_sigma),
    (`StatementGate.pow_two_mul_factorization_sigma_prime_pow_lt,
      ``OddPerfect.pow_two_mul_factorization_sigma_prime_pow_lt),
    (`StatementGate.exists_row_index_eq_orderOf_of_le_special_pow,
      ``OddPerfect.exists_row_index_eq_orderOf_of_le_special_pow),
    (`StatementGate.exists_row_four_mul_index_dvd_of_le_special_pow,
      ``OddPerfect.exists_row_four_mul_index_dvd_of_le_special_pow),
    (`StatementGate.exists_prime_orderOf_factorization_eq_of_level,
      ``OddPerfect.exists_prime_orderOf_factorization_eq_of_level),
    (`StatementGate.two_mul_prime_pow_lt_sigma_indexCore_of_dvd_pow_sub_one,
      ``OddPerfect.two_mul_prime_pow_lt_sigma_indexCore_of_dvd_pow_sub_one),
    (`StatementGate.prod_two_mul_prime_pow_add_one_sq_lt_indexCore,
      ``OddPerfect.prod_two_mul_prime_pow_add_one_sq_lt_indexCore),
    (`StatementGate.visible_index_part_sq_lt_indexCore,
      ``OddPerfect.visible_index_part_sq_lt_indexCore),
    (`StatementGate.three_dvd_sigma_indexCore_five, ``OddPerfect.three_dvd_sigma_indexCore_five),
    (`StatementGate.two_le_card_primeFactors_indexCore_five,
      ``OddPerfect.two_le_card_primeFactors_indexCore_five),
    (`StatementGate.sixty_one_or_dvd_indexCore_five, ``OddPerfect.sixty_one_or_dvd_indexCore_five),
    (`StatementGate.prod_le_of_card_le_five, ``OddPerfect.prod_le_of_card_le_five),
    (`StatementGate.prod_primes_le_of_card_le_five, ``OddPerfect.prod_primes_le_of_card_le_five),
    (`StatementGate.prod_fermat_primes_eq, ``OddPerfect.prod_fermat_primes_eq),
    (`StatementGate.prod_six_primes_mem_interval, ``OddPerfect.prod_six_primes_mem_interval),
    (`StatementGate.inv_le_abs_two_sub_special_mul_prod,
      ``OddPerfect.inv_le_abs_two_sub_special_mul_prod),
    (`StatementGate.inv_le_abs_two_sub_prod, ``OddPerfect.inv_le_abs_two_sub_prod),
    (`StatementGate.index_lt_of_common_index_of_gap, ``OddPerfect.index_lt_of_common_index_of_gap),
    (`StatementGate.index_lt_of_common_index_eulerIndex_height,
      ``OddPerfect.index_lt_of_common_index_eulerIndex_height),
    (`StatementGate.lt_sum_inv_pred_sdiff_of_selected_indices,
      ``OddPerfect.lt_sum_inv_pred_sdiff_of_selected_indices),
    (`StatementGate.exists_selected_index_lt_of_eulerIndex_height,
      ``OddPerfect.exists_selected_index_lt_of_eulerIndex_height),
    (`StatementGate.factorization_sigma_indexCore_eq_sum_senders,
      ``OddPerfect.factorization_sigma_indexCore_eq_sum_senders),
    (`StatementGate.thirteen_mul_lt_sum_senders_of_le_special_pow,
      ``OddPerfect.thirteen_mul_lt_sum_senders_of_le_special_pow),
    (`StatementGate.factorization_sigma_indexCore_thirteen,
      ``OddPerfect.factorization_sigma_indexCore_thirteen),
    (`StatementGate.thirteen_mul_lt_sum_senders_thirteen,
      ``OddPerfect.thirteen_mul_lt_sum_senders_thirteen),
    (`StatementGate.peel_dvd, ``OddPerfect.peel_dvd),
    (`StatementGate.factorization_sigma_peel, ``OddPerfect.factorization_sigma_peel),
    (`StatementGate.peel_mul_pow_le, ``OddPerfect.peel_mul_pow_le),
    (`StatementGate.peel_chain_mul_prod_le, ``OddPerfect.peel_chain_mul_prod_le),
    (`StatementGate.peel_chain_mul_prod_le_of_oddPerfect,
      ``OddPerfect.peel_chain_mul_prod_le_of_oddPerfect),
    (`StatementGate.exists_odd_sq_eq_indexCore, ``OddPerfect.exists_odd_sq_eq_indexCore),
    (`StatementGate.sigma_indexCore_lt_two_mul, ``OddPerfect.sigma_indexCore_lt_two_mul),
    (`StatementGate.not_special_dvd_indexCore, ``OddPerfect.not_special_dvd_indexCore),
    (`StatementGate.not_dvd_factorization_indexCore_succ,
      ``OddPerfect.not_dvd_factorization_indexCore_succ),
    (`StatementGate.special_dvd_sigma_indexCore_or_dvd_sub,
      ``OddPerfect.special_dvd_sigma_indexCore_or_dvd_sub),
    (`StatementGate.factorization_menu, ``OddPerfect.factorization_menu),
    (`StatementGate.factorization_menu_of_cap, ``OddPerfect.factorization_menu_of_cap),
    (`StatementGate.indexCore_ne_sq_of_odd_of_le, ``OddPerfect.indexCore_ne_sq_of_odd_of_le),
    (`StatementGate.ten_pow_eight_lt_indexCore, ``OddPerfect.ten_pow_eight_lt_indexCore),
    (`StatementGate.nine_mul_pow_two_mul_factorization_sigma_prime_pow_le,
      ``OddPerfect.nine_mul_pow_two_mul_factorization_sigma_prime_pow_le),
    (`StatementGate.nine_pow_card_mul_prod_full_rows_lt,
      ``OddPerfect.nine_pow_card_mul_prod_full_rows_lt),
    (`StatementGate.le_two_mul_totient_of_short_row, ``OddPerfect.le_two_mul_totient_of_short_row),
    (`StatementGate.exists_short_row_le_two_mul_totient_of_le_special_pow,
      ``OddPerfect.exists_short_row_le_two_mul_totient_of_le_special_pow),
    (`StatementGate.factorization_sigma_prime_pow_lt_of_short,
      ``OddPerfect.factorization_sigma_prime_pow_lt_of_short),
    (`StatementGate.card_mul_succ_le_two_mul_sum_factorization_of_short,
      ``OddPerfect.card_mul_succ_le_two_mul_sum_factorization_of_short),
    (`StatementGate.factorization_sigma_prime_sq_lt_of_short,
      ``OddPerfect.factorization_sigma_prime_sq_lt_of_short),
    (`StatementGate.orderOf_eq_of_ordCompl_sigma_pow_three_lt,
      ``OddPerfect.orderOf_eq_of_ordCompl_sigma_pow_three_lt),
    (`StatementGate.pow_mul_prod_ordCompl_pow_lt_of_le_special_pow,
      ``OddPerfect.pow_mul_prod_ordCompl_pow_lt_of_le_special_pow),
    (`StatementGate.mul_prod_ordCompl_pow_nine_lt_of_le_special_pow,
      ``OddPerfect.mul_prod_ordCompl_pow_nine_lt_of_le_special_pow),
    (`StatementGate.factorization_indexCore, ``OddPerfect.factorization_indexCore),
    (`StatementGate.factorization_indexCore_add_one, ``OddPerfect.factorization_indexCore_add_one),
    (`StatementGate.factorization_sigma_special_add_sigma_indexCore,
      ``OddPerfect.factorization_sigma_special_add_sigma_indexCore),
    (`StatementGate.ordCompl_factorization_sigma_indexCore_add_one,
      ``OddPerfect.ordCompl_factorization_sigma_indexCore_add_one),
    (`StatementGate.factorization_succ_add_half_add_sigma_indexCore,
      ``OddPerfect.factorization_succ_add_half_add_sigma_indexCore),
    (`StatementGate.indexCore_mul_three_pow_mul_special_pow_le,
      ``OddPerfect.indexCore_mul_three_pow_mul_special_pow_le),
    (`StatementGate.indexCore_mul_three_pow_lt_of_le_special_pow,
      ``OddPerfect.indexCore_mul_three_pow_lt_of_le_special_pow),
    (`StatementGate.indexCore_mul_three_pow_sub_lt_of_le_special_pow,
      ``OddPerfect.indexCore_mul_three_pow_sub_lt_of_le_special_pow),
    (`StatementGate.factorization_sigma_indexCore_le_special_exponent,
      ``OddPerfect.factorization_sigma_indexCore_le_special_exponent),
    (`StatementGate.five_le_special_exponent_of_le_special_pow,
      ``OddPerfect.five_le_special_exponent_of_le_special_pow),
    (`StatementGate.five_le_factorization_sigma_indexCore_of_le_special_pow,
      ``OddPerfect.five_le_factorization_sigma_indexCore_of_le_special_pow),
    (`StatementGate.special_exponent_sub_mul_max_lt_of_le_special_pow,
      ``OddPerfect.special_exponent_sub_mul_max_lt_of_le_special_pow),
    (`StatementGate.special_exponent_le_add_div_of_le_special_pow,
      ``OddPerfect.special_exponent_le_add_div_of_le_special_pow),
    (`StatementGate.exists_indexCore_row_index_eq_orderOf_of_le_special_pow,
      ``OddPerfect.exists_indexCore_row_index_eq_orderOf_of_le_special_pow),
    (`StatementGate.pow_rootExponent_dvd_half_succ, ``OddPerfect.pow_rootExponent_dvd_half_succ),
    (`StatementGate.rootModulus_dvd_half_succ, ``OddPerfect.rootModulus_dvd_half_succ),
    (`StatementGate.special_exponent_mod_four_mul_rootModulus,
      ``OddPerfect.special_exponent_mod_four_mul_rootModulus),
    (`StatementGate.two_mul_rootModulus_le_of_le_special_pow,
      ``OddPerfect.two_mul_rootModulus_le_of_le_special_pow),
    (`StatementGate.four_pow_mul_pow_le_prod_sq, ``OddPerfect.four_pow_mul_pow_le_prod_sq),
    (`StatementGate.four_pow_mul_pow_lt_indexCore_of_pow_dvd_half_succ,
      ``OddPerfect.four_pow_mul_pow_lt_indexCore_of_pow_dvd_half_succ),
    (`StatementGate.prod_two_mul_pow_add_one_sq_lt_indexCore_of_dvd_succ,
      ``OddPerfect.prod_two_mul_pow_add_one_sq_lt_indexCore_of_dvd_succ),
    (`StatementGate.four_pow_rootExponent_mul_pow_lt_indexCore,
      ``OddPerfect.four_pow_rootExponent_mul_pow_lt_indexCore),
    (`StatementGate.nine_pow_mul_prod_core_full_rows_lt,
      ``OddPerfect.nine_pow_mul_prod_core_full_rows_lt),
    (`StatementGate.nine_pow_lt_prod_core_full_rows, ``OddPerfect.nine_pow_lt_prod_core_full_rows),
    (`StatementGate.prod_div_pred_le_of_take_prod_le,
      ``OddPerfect.prod_div_pred_le_of_take_prod_le),
    (`StatementGate.mul_prod_lt_succ_pow_of_crossing,
      ``OddPerfect.mul_prod_lt_succ_pow_of_crossing),
    (`StatementGate.prod_div_pred_le_of_lt, ``OddPerfect.prod_div_pred_le_of_lt),
    (`StatementGate.lt_prod_div_pred_of_lt, ``OddPerfect.lt_prod_div_pred_of_lt),
    (`StatementGate.inv_two_pow_le_abs_two_sub_list_prod,
      ``OddPerfect.inv_two_pow_le_abs_two_sub_list_prod),
    (`StatementGate.inv_two_pow_le_abs_two_sub_prod, ``OddPerfect.inv_two_pow_le_abs_two_sub_prod),
    (`StatementGate.inv_two_pow_le_abs_two_sub_special_mul_prod,
      ``OddPerfect.inv_two_pow_le_abs_two_sub_special_mul_prod),
    (`StatementGate.index_lt_of_common_index_eulerIndex_two_pow,
      ``OddPerfect.index_lt_of_common_index_eulerIndex_two_pow),
    (`StatementGate.lt_card_primeFactors_eulerIndex_of_common_index,
      ``OddPerfect.lt_card_primeFactors_eulerIndex_of_common_index),
    (`StatementGate.inv_le_abs_two_sub_list_prod, ``OddPerfect.inv_le_abs_two_sub_list_prod),
    (`StatementGate.inv_le_abs_two_sub_special_mul_exact_mul_prod,
      ``OddPerfect.inv_le_abs_two_sub_special_mul_exact_mul_prod),
    (`StatementGate.index_lt_of_exceptions_of_gap, ``OddPerfect.index_lt_of_exceptions_of_gap),
    (`StatementGate.index_lt_of_exceptions_of_receivers,
      ``OddPerfect.index_lt_of_exceptions_of_receivers),
    (`StatementGate.index_lt_of_exceptions_of_receivers_explicit,
      ``OddPerfect.index_lt_of_exceptions_of_receivers_explicit),
    (`StatementGate.card_filter_not_special_dvd_le_card_primeFactors_indexCore,
      ``OddPerfect.card_filter_not_special_dvd_le_card_primeFactors_indexCore),
    (`StatementGate.card_filter_mod_special_le_card_primeFactors_indexCore_add_sum,
      ``OddPerfect.card_filter_mod_special_le_card_primeFactors_indexCore_add_sum),
    (`StatementGate.special_lt_of_special_dvd_index, ``OddPerfect.special_lt_of_special_dvd_index),
    (`StatementGate.indexCore_eq_sq_of_le_special, ``OddPerfect.indexCore_eq_sq_of_le_special),
    (`StatementGate.activePrimes_eq_filter_of_pred_two_pow,
      ``OddPerfect.activePrimes_eq_filter_of_pred_two_pow),
    (`StatementGate.special_exponent_eq_sum_of_pred_two_pow,
      ``OddPerfect.special_exponent_eq_sum_of_pred_two_pow),
    (`StatementGate.exists_sender_of_pred_two_pow, ``OddPerfect.exists_sender_of_pred_two_pow),
    (`StatementGate.card_senders_le_special_exponent_of_pred_two_pow,
      ``OddPerfect.card_senders_le_special_exponent_of_pred_two_pow),
    (`StatementGate.existsUnique_sender_of_pred_two_pow,
      ``OddPerfect.existsUnique_sender_of_pred_two_pow),
    (`StatementGate.special_lt_of_pred_two_pow, ``OddPerfect.special_lt_of_pred_two_pow),
    (`StatementGate.sq_eleven_dvd_of_five_dvd_three_index,
      ``OddPerfect.sq_eleven_dvd_of_five_dvd_three_index),
    (`StatementGate.special_exponent_eq_one_of_five_dvd_three_index,
      ``OddPerfect.special_exponent_eq_one_of_five_dvd_three_index),
    (`StatementGate.dvd_of_five_dvd_three_index_of_five_dvd_eleven_index,
      ``OddPerfect.dvd_of_five_dvd_three_index_of_five_dvd_eleven_index),
    (`StatementGate.eleven_or_dvd_indexCore_of_five_dvd_three_index,
      ``OddPerfect.eleven_or_dvd_indexCore_of_five_dvd_three_index),
    (`StatementGate.five_dvd_three_index_of_not_three_dvd_indexCore,
      ``OddPerfect.five_dvd_three_index_of_not_three_dvd_indexCore),
    (`StatementGate.special_exponent_eq_one_of_not_three_dvd_indexCore,
      ``OddPerfect.special_exponent_eq_one_of_not_three_dvd_indexCore),
    (`StatementGate.eq_or_add_add_one_eq_of_pow_thirteen_dvd,
      ``OddPerfect.eq_or_add_add_one_eq_of_pow_thirteen_dvd),
    (`StatementGate.eq_of_prime_of_lt_pow_thirteen, ``OddPerfect.eq_of_prime_of_lt_pow_thirteen),
    (`StatementGate.prod_mul_special_pow_le_prod_mul_sq,
      ``OddPerfect.prod_mul_special_pow_le_prod_mul_sq),
    (`StatementGate.exists_row_pow_thirteen_dvd_of_le_special_pow,
      ``OddPerfect.exists_row_pow_thirteen_dvd_of_le_special_pow),
    (`StatementGate.eightyone_le_special_exponent_thirteen_of_le_special_pow,
      ``OddPerfect.eightyone_le_special_exponent_thirteen_of_le_special_pow),
    (`StatementGate.special_pow_thirteen_lt_of_special_exponent_le,
      ``OddPerfect.special_pow_thirteen_lt_of_special_exponent_le),
    (`StatementGate.eq_or_add_add_one_eq_of_prime_pow_dvd,
      ``OddPerfect.eq_or_add_add_one_eq_of_prime_pow_dvd),
    (`StatementGate.card_le_two_of_factorization_eq_of_lt_pow,
      ``OddPerfect.card_le_two_of_factorization_eq_of_lt_pow),
    (`StatementGate.exists_square_row_lt_special_pow_of_le_special_pow,
      ``OddPerfect.exists_square_row_lt_special_pow_of_le_special_pow),
    (`StatementGate.card_square_rows_lt_special_pow_le_two,
      ``OddPerfect.card_square_rows_lt_special_pow_le_two),
    (`StatementGate.factorization_sigma_eq_zero_of_cube_ne_one,
      ``OddPerfect.SquareRowTable.factorization_sigma_eq_zero_of_cube_ne_one),
    (`StatementGate.dvd_of_prime_dvd_square_row,
      ``OddPerfect.SquareRowTable.dvd_of_prime_dvd_square_row),
    (`StatementGate.square_row_of_pow_lt, ``OddPerfect.SquareRowTable.square_row_of_pow_lt),
    (`StatementGate.special_pow_lt_of_weights,
      ``OddPerfect.SquareRowTable.special_pow_lt_of_weights),
    (`StatementGate.even_factorization_of_mem_erase,
      ``OddPerfect.SquareRowTable.even_factorization_of_mem_erase),
    (`StatementGate.odd_special_exponent, ``OddPerfect.SquareRowTable.odd_special_exponent),
    (`StatementGate.mem_erase_of_dvd_succ, ``OddPerfect.SquareRowTable.mem_erase_of_dvd_succ),
    (`StatementGate.succ_le_special_exponent_of_square_row,
      ``OddPerfect.SquareRowTable.succ_le_special_exponent_of_square_row),
    (`StatementGate.exists_row_thirteen_pow_2049_dvd_of_le_special_pow,
      ``OddPerfect.exists_row_thirteen_pow_2049_dvd_of_le_special_pow),
    (`StatementGate.special_exponent_thirteen_ge_2049_of_le_special_pow,
      ``OddPerfect.special_exponent_thirteen_ge_2049_of_le_special_pow),
    (`StatementGate.special_pow_thirteen_lt_of_special_exponent_le_2048,
      ``OddPerfect.special_pow_thirteen_lt_of_special_exponent_le_2048),
    (`StatementGate.exists_row_ninetyseven_pow_1025_dvd_of_le_special_pow,
      ``OddPerfect.exists_row_ninetyseven_pow_1025_dvd_of_le_special_pow),
    (`StatementGate.special_exponent_ninetyseven_ge_1025_of_le_special_pow,
      ``OddPerfect.special_exponent_ninetyseven_ge_1025_of_le_special_pow),
    (`StatementGate.special_pow_ninetyseven_lt_of_special_exponent_le_1024,
      ``OddPerfect.special_pow_ninetyseven_lt_of_special_exponent_le_1024),
    (`StatementGate.exists_row_oneninetythree_pow_1025_dvd_of_le_special_pow,
      ``OddPerfect.exists_row_oneninetythree_pow_1025_dvd_of_le_special_pow),
    (`StatementGate.special_exponent_oneninetythree_ge_1025_of_le_special_pow,
      ``OddPerfect.special_exponent_oneninetythree_ge_1025_of_le_special_pow),
    (`StatementGate.special_pow_oneninetythree_lt_of_special_exponent_le_1024,
      ``OddPerfect.special_pow_oneninetythree_lt_of_special_exponent_le_1024),
    (`StatementGate.exists_row_sevensixtynine_pow_1025_dvd_of_le_special_pow,
      ``OddPerfect.exists_row_sevensixtynine_pow_1025_dvd_of_le_special_pow),
    (`StatementGate.special_exponent_sevensixtynine_ge_1025_of_le_special_pow,
      ``OddPerfect.special_exponent_sevensixtynine_ge_1025_of_le_special_pow),
    (`StatementGate.special_pow_sevensixtynine_lt_of_special_exponent_le_1024,
      ``OddPerfect.special_pow_sevensixtynine_lt_of_special_exponent_le_1024),
    (`StatementGate.exists_row_q12289_pow_513_dvd_of_le_special_pow,
      ``OddPerfect.exists_row_q12289_pow_513_dvd_of_le_special_pow),
    (`StatementGate.special_exponent_q12289_ge_513_of_le_special_pow,
      ``OddPerfect.special_exponent_q12289_ge_513_of_le_special_pow),
    (`StatementGate.special_pow_q12289_lt_of_special_exponent_le_512,
      ``OddPerfect.special_pow_q12289_lt_of_special_exponent_le_512),
    (`StatementGate.exists_row_q786433_pow_513_dvd_of_le_special_pow,
      ``OddPerfect.exists_row_q786433_pow_513_dvd_of_le_special_pow),
    (`StatementGate.special_exponent_q786433_ge_513_of_le_special_pow,
      ``OddPerfect.special_exponent_q786433_ge_513_of_le_special_pow),
    (`StatementGate.special_pow_q786433_lt_of_special_exponent_le_512,
      ``OddPerfect.special_pow_q786433_lt_of_special_exponent_le_512),
    (`StatementGate.ordCompl_indexCoreTail_dvd_indexCore,
      ``OddPerfect.ordCompl_indexCoreTail_dvd_indexCore),
    (`StatementGate.prime_pow_sub_lt_special_pow_mul_indexCore,
      ``OddPerfect.prime_pow_sub_lt_special_pow_mul_indexCore),
    (`StatementGate.two_mul_special_pow_lt_indexCore_of_sink,
      ``OddPerfect.two_mul_special_pow_lt_indexCore_of_sink),
    (`StatementGate.lt_special_pow_mul_sigma_mul_indexCore_cube_of_one_sender,
      ``OddPerfect.lt_special_pow_mul_sigma_mul_indexCore_cube_of_one_sender),
    (`StatementGate.lt_special_mul_succ_mul_indexCore_sq_of_dvd_sigma,
      ``OddPerfect.lt_special_mul_succ_mul_indexCore_sq_of_dvd_sigma),
    (`StatementGate.two_mul_special_pow_lt_indexCore_of_not_dvd_sigma,
      ``OddPerfect.two_mul_special_pow_lt_indexCore_of_not_dvd_sigma),
    (`StatementGate.lt_indexCore_cube_or_of_special_exponent_one,
      ``OddPerfect.lt_indexCore_cube_or_of_special_exponent_one),
    (`StatementGate.lt_indexCore_of_special_exponent_one_of_le,
      ``OddPerfect.lt_indexCore_of_special_exponent_one_of_le),
    (`StatementGate.three_mul_ten_pow_lt_indexCore_of_special_exponent_one,
      ``OddPerfect.three_mul_ten_pow_lt_indexCore_of_special_exponent_one),
    (`StatementGate.five_mul_ten_pow_lt_indexCore_of_special_exponent_one_of_le,
      ``OddPerfect.five_mul_ten_pow_lt_indexCore_of_special_exponent_one_of_le),
    (`StatementGate.two_mul_special_pow_lt_indexCore_of_pred_two_pow,
      ``OddPerfect.two_mul_special_pow_lt_indexCore_of_pred_two_pow),
    (`StatementGate.lt_mul_indexCore_cube_of_not_three_dvd_indexCore,
      ``OddPerfect.lt_mul_indexCore_cube_of_not_three_dvd_indexCore),
    (`StatementGate.prod_Icc_two_mul_mul_add_one_le_prod,
      ``OddPerfect.prod_Icc_two_mul_mul_add_one_le_prod),
    (`StatementGate.peel_mul_prod_layers_pow_le, ``OddPerfect.peel_mul_prod_layers_pow_le),
    (`StatementGate.indexCore_mul_prod_layers_pow_le_sq,
      ``OddPerfect.indexCore_mul_prod_layers_pow_le_sq),
    (`StatementGate.special_pow_mul_prod_layers_pow_lt_of_le_special_pow,
      ``OddPerfect.special_pow_mul_prod_layers_pow_lt_of_le_special_pow),
    (`StatementGate.indexCore_mul_prod_layers_pow_le_sq_of_pred_two_pow,
      ``OddPerfect.indexCore_mul_prod_layers_pow_le_sq_of_pred_two_pow),
    (`StatementGate.prod_mul_pow_card_sub_le_prod, ``OddPerfect.prod_mul_pow_card_sub_le_prod),
    (`StatementGate.exists_layer_finset_indexCore, ``OddPerfect.exists_layer_finset_indexCore),
    (`StatementGate.exists_layer_finset_lt_of_le_special_pow,
      ``OddPerfect.exists_layer_finset_lt_of_le_special_pow),
    (`StatementGate.le_factorization_sigma_indexCore_of_square_row,
      ``OddPerfect.le_factorization_sigma_indexCore_of_square_row),
    (`StatementGate.thirty_four_mul_sub_lt_of_le_special_pow,
      ``OddPerfect.thirty_four_mul_sub_lt_of_le_special_pow),
    (`StatementGate.thirty_three_mul_lt_of_le_special_pow,
      ``OddPerfect.thirty_three_mul_lt_of_le_special_pow),
    (`StatementGate.pow_eleven_lt_of_le_special_pow, ``OddPerfect.pow_eleven_lt_of_le_special_pow),
    (`StatementGate.sq_add_add_one_ne_three_pow_mul_pow_mul_pow,
      ``OddPerfect.sq_add_add_one_ne_three_pow_mul_pow_mul_pow),
    (`StatementGate.exists_prime_dvd_sq_add_add_one_of_oneninetythree_dvd,
      ``OddPerfect.exists_prime_dvd_sq_add_add_one_of_oneninetythree_dvd),
    (`StatementGate.exists_prime_dvd_of_square_row_oneninetythree,
      ``OddPerfect.exists_prime_dvd_of_square_row_oneninetythree),
    (`StatementGate.exists_row_and_prime_oneninetythree_of_le_special_pow,
      ``OddPerfect.exists_row_and_prime_oneninetythree_of_le_special_pow),
    (`StatementGate.special_pow_pow_le_prime_pow_of_mod_three,
      ``OddPerfect.special_pow_pow_le_prime_pow_of_mod_three),
    (`StatementGate.exists_strong_square_row_of_le_special_pow,
      ``OddPerfect.exists_strong_square_row_of_le_special_pow),
    (`StatementGate.not_three_dvd_of_special_sevensixtynine,
      ``OddPerfect.not_three_dvd_of_special_sevensixtynine),
    (`StatementGate.exists_strong_square_row_sevensixtynine_of_le_special_pow,
      ``OddPerfect.exists_strong_square_row_sevensixtynine_of_le_special_pow),
    (`StatementGate.exists_row_sevensixtynine_pow_1174183_dvd_of_le_special_pow,
      ``OddPerfect.exists_row_sevensixtynine_pow_1174183_dvd_of_le_special_pow),
    (`StatementGate.le_special_exponent_sevensixtynine_of_le_special_pow,
      ``OddPerfect.le_special_exponent_sevensixtynine_of_le_special_pow),
    (`StatementGate.row_ne_pow_mul_pow_sevensixtynine,
      ``OddPerfect.row_ne_pow_mul_pow_sevensixtynine),
    (`StatementGate.row_ne_neg_pow_mul_pow_sevensixtynine,
      ``OddPerfect.row_ne_neg_pow_mul_pow_sevensixtynine),
    (`StatementGate.sq_add_add_one_ne_of_sevensixtynine_sq,
      ``OddPerfect.sq_add_add_one_ne_of_sevensixtynine_sq),
    (`StatementGate.exists_prime_dvd_sq_add_add_one_of_sevensixtynine_sq_dvd,
      ``OddPerfect.exists_prime_dvd_sq_add_add_one_of_sevensixtynine_sq_dvd),
    (`StatementGate.exists_prime_dvd_of_square_row_sevensixtynine_sq,
      ``OddPerfect.exists_prime_dvd_of_square_row_sevensixtynine_sq),
    (`StatementGate.exists_row_and_prime_sevensixtynine_of_le_special_pow,
      ``OddPerfect.exists_row_and_prime_sevensixtynine_of_le_special_pow),
    (`StatementGate.mul_dvd_and_eulerIndex_eq_of_half_sigma_eq,
      ``OddPerfect.mul_dvd_and_eulerIndex_eq_of_half_sigma_eq),
    (`StatementGate.div_mul_lt_two_mul_of_le_special_pow,
      ``OddPerfect.div_mul_lt_two_mul_of_le_special_pow),
    (`StatementGate.special_pow_lt_of_squarefree_half_sigma,
      ``OddPerfect.special_pow_lt_of_squarefree_half_sigma),
    (`StatementGate.pow_three_mul_factorization_sigma_prime_pow_le,
      ``OddPerfect.pow_three_mul_factorization_sigma_prime_pow_le),
    (`StatementGate.prod_sq_rows_le_of_not_three_dvd,
      ``OddPerfect.prod_sq_rows_le_of_not_three_dvd),
    (`StatementGate.special_pow_mul_prod_order_rows_le_of_le_special_pow,
      ``OddPerfect.special_pow_mul_prod_order_rows_le_of_le_special_pow),
    (`StatementGate.prod_order_rows_pow_le_of_le_special_pow,
      ``OddPerfect.prod_order_rows_pow_le_of_le_special_pow),
    (`StatementGate.four_le_cardFactors_add_of_half_sigma_eq,
      ``OddPerfect.four_le_cardFactors_add_of_half_sigma_eq),
    (`StatementGate.special_pow_lt_of_half_sigma_eq_of_small,
      ``OddPerfect.special_pow_lt_of_half_sigma_eq_of_small),
    (`StatementGate.special_pow_lt_of_not_three_dvd_of_half_sigma_eq,
      ``OddPerfect.special_pow_lt_of_not_three_dvd_of_half_sigma_eq),
    (`StatementGate.special_pow_lt_of_not_three_dvd_of_le_special_pow,
      ``OddPerfect.special_pow_lt_of_not_three_dvd_of_le_special_pow),
    (`StatementGate.special_pow_lt_of_not_three_dvd_of_small_square,
      ``OddPerfect.special_pow_lt_of_not_three_dvd_of_small_square),
    (`StatementGate.special_mod_twelve_of_not_three_dvd,
      ``OddPerfect.special_mod_twelve_of_not_three_dvd),
    (`StatementGate.prime_dvd_mul_of_not_three_dvd_of_dvd_free,
      ``OddPerfect.prime_dvd_mul_of_not_three_dvd_of_dvd_free),
    (`StatementGate.prime_dvd_or_lt_of_not_three_dvd_of_le_special_pow,
      ``OddPerfect.prime_dvd_or_lt_of_not_three_dvd_of_le_special_pow),
    (`StatementGate.special_pow_lt_of_not_three_dvd_of_dvd_succ,
      ``OddPerfect.special_pow_lt_of_not_three_dvd_of_dvd_succ),
    (`StatementGate.half_sigma_le_pow_four_of_rows_coprime,
      ``OddPerfect.half_sigma_le_pow_four_of_rows_coprime),
    (`StatementGate.special_pow_lt_of_rows_coprime, ``OddPerfect.special_pow_lt_of_rows_coprime),
    (`StatementGate.special_pow_lt_of_rows_coprime_of_le_special_pow,
      ``OddPerfect.special_pow_lt_of_rows_coprime_of_le_special_pow),
    (`StatementGate.not_dvd_sq_add_add_one_of_mod_three_eq_two,
      ``OddPerfect.not_dvd_sq_add_add_one_of_mod_three_eq_two),
    (`StatementGate.special_pow_lt_of_mod_three_eq_two_of_large,
      ``OddPerfect.special_pow_lt_of_mod_three_eq_two_of_large),
    (`StatementGate.special_pow_lt_of_mod_three_eq_two_of_dvd_succ,
      ``OddPerfect.special_pow_lt_of_mod_three_eq_two_of_dvd_succ),
    (`StatementGate.exists_prime_of_not_dvd_succ_of_half_sigma,
      ``OddPerfect.exists_prime_of_not_dvd_succ_of_half_sigma),
    (`StatementGate.special_pow_lt_of_rows_coprime_of_dvd_succ,
      ``OddPerfect.special_pow_lt_of_rows_coprime_of_dvd_succ),
    (`StatementGate.exists_prime_of_not_three_dvd_of_le_special_pow,
      ``OddPerfect.exists_prime_of_not_three_dvd_of_le_special_pow),
    (`StatementGate.exists_prime_of_rows_coprime_of_le_special_pow,
      ``OddPerfect.exists_prime_of_rows_coprime_of_le_special_pow),
    (`StatementGate.special_pow_lt_of_receivers, ``OddPerfect.special_pow_lt_of_receivers),
    (`StatementGate.card_receivers_le_eulerIndex, ``OddPerfect.card_receivers_le_eulerIndex),
    (`StatementGate.eulerIndex_factorization_three_le,
      ``OddPerfect.eulerIndex_factorization_three_le),
    (`StatementGate.special_pow_lt_of_receivers_card_le_one,
      ``OddPerfect.special_pow_lt_of_receivers_card_le_one),
    (`StatementGate.special_pow_lt_of_eulerIndex_three_le_one,
      ``OddPerfect.special_pow_lt_of_eulerIndex_three_le_one),
    (`StatementGate.special_pow_lt_of_receivers_card_le_one_of_le_special_pow,
      ``OddPerfect.special_pow_lt_of_receivers_card_le_one_of_le_special_pow),
    (`StatementGate.special_pow_lt_of_receivers_card_le_two,
      ``OddPerfect.special_pow_lt_of_receivers_card_le_two),
    (`StatementGate.special_pow_lt_of_eulerIndex_three_le_two,
      ``OddPerfect.special_pow_lt_of_eulerIndex_three_le_two),
    (`StatementGate.special_pow_lt_of_three_factorization_le_two,
      ``OddPerfect.special_pow_lt_of_three_factorization_le_two),
    (`StatementGate.special_pow_lt_of_three_factorization_le_two_of_le_special_pow,
      ``OddPerfect.special_pow_lt_of_three_factorization_le_two_of_le_special_pow),
    (`StatementGate.special_pow_lt_of_receivers_pairwise_not_dvd,
      ``OddPerfect.special_pow_lt_of_receivers_pairwise_not_dvd),
    (`StatementGate.special_pow_lt_of_receivers_pairwise_not_dvd_of_le_special_pow,
      ``OddPerfect.special_pow_lt_of_receivers_pairwise_not_dvd_of_le_special_pow),
    (`StatementGate.eulerIndex_factorization_three_le_one_of_not_three_dvd,
      ``OddPerfect.eulerIndex_factorization_three_le_one_of_not_three_dvd),
    (`StatementGate.special_pow_lt_of_not_three_dvd_cofactor,
      ``OddPerfect.special_pow_lt_of_not_three_dvd_cofactor),
    (`StatementGate.special_pow_lt_of_not_three_dvd_cofactor_of_le_special_pow,
      ``OddPerfect.special_pow_lt_of_not_three_dvd_cofactor_of_le_special_pow),
    (`StatementGate.lt_card_mul_sq_of_row_gap, ``OddPerfect.lt_card_mul_sq_of_row_gap),
    (`StatementGate.prod_le_of_row_gap, ``OddPerfect.prod_le_of_row_gap),
    (`StatementGate.special_pow_lt_of_receivers_card,
      ``OddPerfect.special_pow_lt_of_receivers_card),
    (`StatementGate.special_pow_lt_of_three_factorization,
      ``OddPerfect.special_pow_lt_of_three_factorization),
    (`StatementGate.special_pow_lt_of_cofactor_three_factorization,
      ``OddPerfect.special_pow_lt_of_cofactor_three_factorization),
    (`StatementGate.special_pow_lt_of_three_factorization_of_le_special_pow,
      ``OddPerfect.special_pow_lt_of_three_factorization_of_le_special_pow),
    (`StatementGate.mixed_pair_invariant, ``OddPerfect.mixed_pair_invariant),
    (`StatementGate.not_dvd_phi3_of_sq_dvd_sigma_five,
      ``OddPerfect.not_dvd_phi3_of_sq_dvd_sigma_five),
    (`StatementGate.sum_padicValNat_phi3_le_three, ``OddPerfect.sum_padicValNat_phi3_le_three),
    (`StatementGate.special_sq_lt_of_special_five, ``OddPerfect.special_sq_lt_of_special_five),
    (`StatementGate.special_pow_lt_of_special_five, ``OddPerfect.special_pow_lt_of_special_five),
    (`StatementGate.special_sq_lt_of_special_five_of_le_special_pow,
      ``OddPerfect.special_sq_lt_of_special_five_of_le_special_pow),
    (`StatementGate.pow_dvd_half_succ_of_sigma_eq_special_pow,
      ``OddPerfect.pow_dvd_half_succ_of_sigma_eq_special_pow),
    (`StatementGate.prod_pure_dvd_half_succ, ``OddPerfect.prod_pure_dvd_half_succ),
    (`StatementGate.three_pow_card_impure_le_eulerIndex,
      ``OddPerfect.three_pow_card_impure_le_eulerIndex),
    (`StatementGate.three_pow_card_primeFactors_le, ``OddPerfect.three_pow_card_primeFactors_le),
    (`StatementGate.sender_weight_le, ``OddPerfect.sender_weight_le),
    (`StatementGate.special_pow_lt_mul_pow_sender_weight,
      ``OddPerfect.special_pow_lt_mul_pow_sender_weight),
    (`StatementGate.special_pow_lt_of_sender_weight_add_le,
      ``OddPerfect.special_pow_lt_of_sender_weight_add_le),
    (`StatementGate.special_pow_lt_mul_pow_sender_weight_of_le_special_pow,
      ``OddPerfect.special_pow_lt_mul_pow_sender_weight_of_le_special_pow),
    (`StatementGate.padicValNat_phi3_le_half_succ, ``OddPerfect.padicValNat_phi3_le_half_succ),
    (`StatementGate.phi3_eq_of_padicValNat_eq_half_succ,
      ``OddPerfect.phi3_eq_of_padicValNat_eq_half_succ),
    (`StatementGate.card_senders_le, ``OddPerfect.card_senders_le),
    (`StatementGate.exists_small_heavy_sender, ``OddPerfect.exists_small_heavy_sender),
    (`StatementGate.special_lt_of_no_small_heavy_sender,
      ``OddPerfect.special_lt_of_no_small_heavy_sender),
    (`StatementGate.special_lt_of_no_small_heavy_sender_of_le_special_pow,
      ``OddPerfect.special_lt_of_no_small_heavy_sender_of_le_special_pow),
    (`StatementGate.pow_dvd_half_succ_of_not_sq_dvd_row,
      ``OddPerfect.pow_dvd_half_succ_of_not_sq_dvd_row),
    (`StatementGate.sq_dvd_of_not_pow_dvd_half_succ, ``OddPerfect.sq_dvd_of_not_pow_dvd_half_succ),
    (`StatementGate.prod_fermat_rows_dvd_half_succ, ``OddPerfect.prod_fermat_rows_dvd_half_succ),
    (`StatementGate.special_pow_lt_of_not_three_dvd_cofactor_of_dvd_succ,
      ``OddPerfect.special_pow_lt_of_not_three_dvd_cofactor_of_dvd_succ),
    (`StatementGate.exists_wieferich_of_not_three_dvd_cofactor_of_le_special_pow,
      ``OddPerfect.exists_wieferich_of_not_three_dvd_cofactor_of_le_special_pow),
    (`StatementGate.padicValNat_phi3_le_half_pred, ``OddPerfect.padicValNat_phi3_le_half_pred),
    (`StatementGate.sender_weight_le_card_mul, ``OddPerfect.sender_weight_le_card_mul),
    (`StatementGate.special_pow_lt_of_card_senders_le,
      ``OddPerfect.special_pow_lt_of_card_senders_le),
    (`StatementGate.special_lt_of_card_senders_le_two,
      ``OddPerfect.special_lt_of_card_senders_le_two),
    (`StatementGate.special_lt_of_card_senders_le_two_of_le_special_pow,
      ``OddPerfect.special_lt_of_card_senders_le_two_of_le_special_pow),
    (`StatementGate.special_pow_half_lt_of_card_senders_le_one_of_le_special_pow,
      ``OddPerfect.special_pow_half_lt_of_card_senders_le_one_of_le_special_pow),
    (`StatementGate.padicValNat_sigma_eq_padicValInt_cyclotomic_add,
      ``OddPerfect.padicValNat_sigma_eq_padicValInt_cyclotomic_add),
    (`StatementGate.sq_dvd_half_succ_mul_prod_cyclotomic,
      ``OddPerfect.sq_dvd_half_succ_mul_prod_cyclotomic),
    (`StatementGate.pow_dvd_cyclotomic_of_not_dvd_half_succ,
      ``OddPerfect.pow_dvd_cyclotomic_of_not_dvd_half_succ),
    (`StatementGate.special_pow_lt_of_le_special_pow_prod_cyclotomic,
      ``OddPerfect.special_pow_lt_of_le_special_pow_prod_cyclotomic),
    (`StatementGate.eq_mul_of_squarefree_eulerIndex, ``OddPerfect.eq_mul_of_squarefree_eulerIndex),
    (`StatementGate.lt_special_pow_of_squarefree_eulerIndex,
      ``OddPerfect.lt_special_pow_of_squarefree_eulerIndex),
    (`StatementGate.not_coprime_of_squarefree_eulerIndex,
      ``OddPerfect.not_coprime_of_squarefree_eulerIndex),
    (`StatementGate.exists_prime_cube_dvd_sigma_special_of_squarefree_eulerIndex,
      ``OddPerfect.exists_prime_cube_dvd_sigma_special_of_squarefree_eulerIndex),
    (`StatementGate.card_primeFactors_le_add_gcd_of_squarefree_eulerIndex,
      ``OddPerfect.card_primeFactors_le_add_gcd_of_squarefree_eulerIndex),
    (`StatementGate.exists_prime_dvd_gcd_not_dvd_half_succ_of_squarefree_eulerIndex,
      ``OddPerfect.exists_prime_dvd_gcd_not_dvd_half_succ_of_squarefree_eulerIndex),
    (`StatementGate.exists_prime_cube_dvd_cyclotomic_of_squarefree_eulerIndex,
      ``OddPerfect.exists_prime_cube_dvd_cyclotomic_of_squarefree_eulerIndex),
    (`StatementGate.exists_prime_cube_dvd_fermat_of_squarefree_eulerIndex,
      ``OddPerfect.exists_prime_cube_dvd_fermat_of_squarefree_eulerIndex),
    (`StatementGate.mod_three_of_sigma_prime_pow_eq_prime_pow_two_mod_three,
      ``OddPerfect.mod_three_of_sigma_prime_pow_eq_prime_pow_two_mod_three),
    (`StatementGate.pure_common_prime_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.pure_common_prime_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.exists_sq_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.exists_sq_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.not_squarefree_half_succ_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.not_squarefree_half_succ_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.ninety_seven_le_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.ninety_seven_le_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.le_sq_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.le_sq_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.special_pow_lt_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.special_pow_lt_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.not_dvd_sigma_prime_pow_of_pow_dvd_succ,
      ``OddPerfect.not_dvd_sigma_prime_pow_of_pow_dvd_succ),
    (`StatementGate.padicValNat_sigma_prime_pow_of_dvd_succ,
      ``OddPerfect.padicValNat_sigma_prime_pow_of_dvd_succ),
    (`StatementGate.not_dvd_sigma_of_dvd_special_succ_of_not_dvd_half_succ,
      ``OddPerfect.not_dvd_sigma_of_dvd_special_succ_of_not_dvd_half_succ),
    (`StatementGate.not_dvd_sigma_of_dvd_special_succ_of_squarefree_eulerIndex,
      ``OddPerfect.not_dvd_sigma_of_dvd_special_succ_of_squarefree_eulerIndex),
    (`StatementGate.prime_succ_five_mod_six_of_sigma_prime_pow_eq_prime_pow,
      ``OddPerfect.prime_succ_five_mod_six_of_sigma_prime_pow_eq_prime_pow),
    (`StatementGate.mod_prime_five_mod_six_ne_one_of_lt_forty_one,
      ``OddPerfect.mod_prime_five_mod_six_ne_one_of_lt_forty_one),
    (`StatementGate.sigma_ne_special_pow_of_two_mod_three,
      ``OddPerfect.sigma_ne_special_pow_of_two_mod_three),
    (`StatementGate.three_pow_card_impure_primeFactors_le_eulerIndex,
      ``OddPerfect.three_pow_card_impure_primeFactors_le_eulerIndex),
    (`StatementGate.three_pow_card_primeFactors_le_eulerIndex_of_two_mod_three,
      ``OddPerfect.three_pow_card_primeFactors_le_eulerIndex_of_two_mod_three),
    (`StatementGate.exists_prime_five_mod_six_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.exists_prime_five_mod_six_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.forty_one_le_special_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.forty_one_le_special_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.not_squarefree_eulerIndex_of_two_mod_three_of_lt_forty_one,
      ``OddPerfect.not_squarefree_eulerIndex_of_two_mod_three_of_lt_forty_one),
    (`StatementGate.two_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.two_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.ordCompl_eq_one_iff_exists_eq_pow,
      ``OddPerfect.ordCompl_eq_one_iff_exists_eq_pow),
    (`StatementGate.prod_ordCompl_sigma_eq_eulerIndex,
      ``OddPerfect.prod_ordCompl_sigma_eq_eulerIndex),
    (`StatementGate.ordCompl_sigma_dvd_eulerIndex, ``OddPerfect.ordCompl_sigma_dvd_eulerIndex),
    (`StatementGate.padicValNat_sigma_special_eq_two_mul_add,
      ``OddPerfect.padicValNat_sigma_special_eq_two_mul_add),
    (`StatementGate.pow_dvd_fermat_of_pow_dvd_sigma_of_not_dvd_succ,
      ``OddPerfect.pow_dvd_fermat_of_pow_dvd_sigma_of_not_dvd_succ),
    (`StatementGate.cube_dvd_fermat_of_dvd_of_dvd_of_not_dvd_half_succ,
      ``OddPerfect.cube_dvd_fermat_of_dvd_of_dvd_of_not_dvd_half_succ),
    (`StatementGate.eulerIndex_eq_of_squarefree_eulerIndex,
      ``OddPerfect.eulerIndex_eq_of_squarefree_eulerIndex),
    (`StatementGate.coprime_ordCompl_sigma_of_squarefree_eulerIndex,
      ``OddPerfect.coprime_ordCompl_sigma_of_squarefree_eulerIndex),
    (`StatementGate.factorization_eq_of_squarefree_eulerIndex,
      ``OddPerfect.factorization_eq_of_squarefree_eulerIndex),
    (`StatementGate.sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex,
      ``OddPerfect.sigma_eq_of_dvd_of_not_dvd_of_squarefree_eulerIndex),
    (`StatementGate.padicValNat_pow_pred_eq_one_of_sigma_eq,
      ``OddPerfect.padicValNat_pow_pred_eq_one_of_sigma_eq),
    (`StatementGate.not_dvd_exponent_of_sigma_eq, ``OddPerfect.not_dvd_exponent_of_sigma_eq),
    (`StatementGate.padicValNat_half_succ_of_pure_common_of_squarefree_eulerIndex,
      ``OddPerfect.padicValNat_half_succ_of_pure_common_of_squarefree_eulerIndex),
    (`StatementGate.mod_four_eq_one_of_dvd_pow_succ_of_dvd_sigma_even,
      ``OddPerfect.mod_four_eq_one_of_dvd_pow_succ_of_dvd_sigma_even),
    (`StatementGate.not_dvd_sigma_of_dvd_special_pow_succ,
      ``OddPerfect.not_dvd_sigma_of_dvd_special_pow_succ),
    (`StatementGate.sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ,
      ``OddPerfect.sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ),
    (`StatementGate.prod_sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ,
      ``OddPerfect.prod_sigma_dvd_eulerIndex_of_dvd_special_half_pow_succ),
    (`StatementGate.exists_prime_three_mod_four_dvd_of_special_mod_eight,
      ``OddPerfect.exists_prime_three_mod_four_dvd_of_special_mod_eight),
    (`StatementGate.exists_prime_one_mod_three_dvd_sigma_of_three_dvd,
      ``OddPerfect.exists_prime_one_mod_three_dvd_sigma_of_three_dvd),
    (`StatementGate.two_mul_padicValNat_mul_card_le_card_divisors_filter,
      ``OddPerfect.two_mul_padicValNat_mul_card_le_card_divisors_filter),
    (`StatementGate.card_pure_common_le_card_primeFactors_half_succ,
      ``OddPerfect.card_pure_common_le_card_primeFactors_half_succ),
    (`StatementGate.card_impure_add_le_card_pure_common_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.card_impure_add_le_card_pure_common_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.card_divisors_filter_succ_le_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.card_divisors_filter_succ_le_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.two_mul_padicValNat_mul_card_succ_le_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.two_mul_padicValNat_mul_card_succ_le_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.two_mul_factorization_le_card_common_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.two_mul_factorization_le_card_common_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.five_le_card_common_not_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.five_le_card_common_not_dvd_half_succ_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.six_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.six_le_card_primeFactors_gcd_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.padicValNat_half_succ_add_of_sigma_eq_special_pow,
      ``OddPerfect.padicValNat_half_succ_add_of_sigma_eq_special_pow),
    (`StatementGate.bare_mul_nonsender_lt_sender_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.bare_mul_nonsender_lt_sender_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.succ_pow_card_divisors_lt_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.succ_pow_card_divisors_lt_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.exists_common_sender_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.exists_common_sender_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.exists_common_sender_sq_dvd_of_squarefree_eulerIndex_two_mod_three,
      ``OddPerfect.exists_common_sender_sq_dvd_of_squarefree_eulerIndex_two_mod_three),
    (`StatementGate.not_dvd_sigma_of_dvd_sigma_of_three_mod_four,
      ``OddPerfect.not_dvd_sigma_of_dvd_sigma_of_three_mod_four),
    (`StatementGate.not_dvd_sigma_factorization_of_dvd_sigma_of_three_mod_four,
      ``OddPerfect.not_dvd_sigma_factorization_of_dvd_sigma_of_three_mod_four),
    (`StatementGate.sq_add_add_one_ne_pow_of_fermat_dvd_succ,
      ``OddPerfect.sq_add_add_one_ne_pow_of_fermat_dvd_succ),
    (`StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_fermat_dvd_succ,
      ``OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_fermat_dvd_succ),
    (`StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_four_mod_five,
      ``OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_four_mod_five),
    (`StatementGate.exists_sq_dvd_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ,
      ``OddPerfect.exists_sq_dvd_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ),
    (`StatementGate.not_squarefree_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ,
      ``OddPerfect.not_squarefree_half_succ_of_squarefree_eulerIndex_of_fermat_dvd_succ),
    (`StatementGate.forty_nine_le_of_squarefree_eulerIndex_of_fermat_dvd_succ,
      ``OddPerfect.forty_nine_le_of_squarefree_eulerIndex_of_fermat_dvd_succ),
    (`StatementGate.exists_pow_four_dvd_half_succ_of_squarefree_eulerIndex_of_four_mod_five,
      ``OddPerfect.exists_pow_four_dvd_half_succ_of_squarefree_eulerIndex_of_four_mod_five),
    (`StatementGate.one_hundred_sixty_one_le_of_squarefree_eulerIndex_of_four_mod_five,
      ``OddPerfect.one_hundred_sixty_one_le_of_squarefree_eulerIndex_of_four_mod_five),
    (`StatementGate.card_low_one_mod_le_card_not_one_mod_of_squarefree_eulerIndex,
      ``OddPerfect.card_low_one_mod_le_card_not_one_mod_of_squarefree_eulerIndex),
    (`StatementGate.two_mul_le_factorization_of_dvd_factorization,
      ``OddPerfect.two_mul_le_factorization_of_dvd_factorization),
    (`StatementGate.card_divisors_filter_le_card_exits_add_card_high_of_squarefree_eulerIndex,
      ``OddPerfect.card_divisors_filter_le_card_exits_add_card_high_of_squarefree_eulerIndex),
    (`StatementGate.two_mul_le_card_primeFactors_succ_add_card_high_of_squarefree_eulerIndex,
      ``OddPerfect.two_mul_le_card_primeFactors_succ_add_card_high_of_squarefree_eulerIndex),
    (`StatementGate.not_pow_dvd_sq_sub_one_of_dvd_sigma_prime_pow,
      ``OddPerfect.not_pow_dvd_sq_sub_one_of_dvd_sigma_prime_pow),
    (`StatementGate.not_orderOf_dvd_two_mul_of_pow_dvd_sigma,
      ``OddPerfect.not_orderOf_dvd_two_mul_of_pow_dvd_sigma),
    (`StatementGate.factorization_sigma_lt_orderOf, ``OddPerfect.factorization_sigma_lt_orderOf),
    (`StatementGate.two_mul_factorization_sigma_lt_orderOf,
      ``OddPerfect.two_mul_factorization_sigma_lt_orderOf),
    (`StatementGate.factorization_sigma_lt_orderOf_of_squarefree_eulerIndex,
      ``OddPerfect.factorization_sigma_lt_orderOf_of_squarefree_eulerIndex),
    (`StatementGate.two_mul_factorization_sigma_lt_orderOf_of_squarefree_eulerIndex,
      ``OddPerfect.two_mul_factorization_sigma_lt_orderOf_of_squarefree_eulerIndex),
    (`StatementGate.prime_succ_and_orderOf_eq_of_ordCompl_sigma_lt,
      ``OddPerfect.prime_succ_and_orderOf_eq_of_ordCompl_sigma_lt),
    (`StatementGate.succ_pow_card_divisors_le_of_squarefree_eulerIndex_short_cofactor,
      ``OddPerfect.succ_pow_card_divisors_le_of_squarefree_eulerIndex_short_cofactor),
    (`StatementGate.exists_common_prime_short_cofactor_of_squarefree_eulerIndex,
      ``OddPerfect.exists_common_prime_short_cofactor_of_squarefree_eulerIndex),
    (`StatementGate.sq_add_add_one_ne_pow_of_neg_seven_not_isSquare,
      ``OddPerfect.sq_add_add_one_ne_pow_of_neg_seven_not_isSquare),
    (`StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_witnesses,
      ``OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_witnesses),
    (`StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_witnesses_dvd_succ,
      ``OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_witnesses_dvd_succ),
    (`StatementGate.not_squarefree_half_succ_of_squarefree_eulerIndex_of_witnesses,
      ``OddPerfect.not_squarefree_half_succ_of_squarefree_eulerIndex_of_witnesses),
    (`StatementGate.forty_nine_le_of_squarefree_eulerIndex_of_witnesses,
      ``OddPerfect.forty_nine_le_of_squarefree_eulerIndex_of_witnesses),
    (`StatementGate.pow_dvd_cofactor_pow_sub_one, ``OddPerfect.pow_dvd_cofactor_pow_sub_one),
    (`StatementGate.factorization_sigma_special_lt_three_mul,
      ``OddPerfect.factorization_sigma_special_lt_three_mul),
    (`StatementGate.factorization_pred_lt_three_mul_of_squarefree_eulerIndex,
      ``OddPerfect.factorization_pred_lt_three_mul_of_squarefree_eulerIndex),
    (`StatementGate.not_sq_dvd_cofactor_pow_pred_sub_one,
      ``OddPerfect.not_sq_dvd_cofactor_pow_pred_sub_one),
    (`StatementGate.exists_prime_dvd_row_not_wieferich,
      ``OddPerfect.exists_prime_dvd_row_not_wieferich),
    (`StatementGate.card_witnesses_le_two_mul_card_pure_common_of_squarefree_eulerIndex,
      ``OddPerfect.card_witnesses_le_two_mul_card_pure_common_of_squarefree_eulerIndex),
    (`StatementGate.card_witnesses_le_two_mul_card_sq_dvd_half_succ_of_squarefree_eulerIndex,
      ``OddPerfect.card_witnesses_le_two_mul_card_sq_dvd_half_succ_of_squarefree_eulerIndex),
    (`StatementGate.exists_two_sq_dvd_half_succ_of_squarefree_eulerIndex_of_three_witnesses,
      ``OddPerfect.exists_two_sq_dvd_half_succ_of_squarefree_eulerIndex_of_three_witnesses),
    (`StatementGate.four_hundred_forty_nine_le_of_squarefree_eulerIndex_of_three_witnesses,
      ``OddPerfect.four_hundred_forty_nine_le_of_squarefree_eulerIndex_of_three_witnesses),
    (`StatementGate.card_witnesses_le_two_mul_card_pure_common_add_two,
      ``OddPerfect.card_witnesses_le_two_mul_card_pure_common_add_two),
    (`StatementGate.card_witnesses_le_two_mul_card_pure_common_of_ne_sq_add_add_one,
      ``OddPerfect.card_witnesses_le_two_mul_card_pure_common_of_ne_sq_add_add_one),
    (`StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_three_witnesses,
      ``OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_three_witnesses),
    (`StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_witness_of_ne_sq_add_add_one,
      ``OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_witness_of_ne_sq_add_add_one),
    (`StatementGate.forty_nine_le_of_squarefree_eulerIndex_of_three_witnesses,
      ``OddPerfect.forty_nine_le_of_squarefree_eulerIndex_of_three_witnesses),
    (`StatementGate.four_hundred_forty_nine_le_of_squarefree_eulerIndex_of_five_witnesses,
      ``OddPerfect.four_hundred_forty_nine_le_of_squarefree_eulerIndex_of_five_witnesses),
    (`StatementGate.four_hundred_forty_nine_le_of_three_witnesses_of_ne_sq_add_add_one,
      ``OddPerfect.four_hundred_forty_nine_le_of_three_witnesses_of_ne_sq_add_add_one),
    (`StatementGate.sigma_prime_pow_ne_prime_pow_mul_of_repunit_test,
      ``OddPerfect.sigma_prime_pow_ne_prime_pow_mul_of_repunit_test),
    (`StatementGate.ordCompl_sigma_ne_one_of_not_dvd_half_succ_of_squarefree_eulerIndex,
      ``OddPerfect.ordCompl_sigma_ne_one_of_not_dvd_half_succ_of_squarefree_eulerIndex),
    (`StatementGate.card_pure_bare_le_one_of_squarefree_eulerIndex,
      ``OddPerfect.card_pure_bare_le_one_of_squarefree_eulerIndex),
    (`StatementGate.card_protected_le_two_mul_card_pure_of_squarefree_eulerIndex,
      ``OddPerfect.card_protected_le_two_mul_card_pure_of_squarefree_eulerIndex),
    (`StatementGate.card_protected_le_two_mul_card_pure_common_add_two,
      ``OddPerfect.card_protected_le_two_mul_card_pure_common_add_two),
    (`StatementGate.card_protected_le_two_mul_card_pure_common_of_ne_sq_add_add_one,
      ``OddPerfect.card_protected_le_two_mul_card_pure_common_of_ne_sq_add_add_one),
    (`StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_three_protected,
      ``OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_three_protected),
    (`StatementGate.card_outside_witnesses_le_two_mul_card_pure_of_squarefree_eulerIndex,
      ``OddPerfect.card_outside_witnesses_le_two_mul_card_pure_of_squarefree_eulerIndex),
    (`StatementGate.pure_common_prime_of_squarefree_eulerIndex_of_three_outside_witnesses,
      ``OddPerfect.pure_common_prime_of_squarefree_eulerIndex_of_three_outside_witnesses),
    (`StatementGate.exists_eq_mul_three_pow_of_squarefree_ordCompl_three_eulerIndex,
      ``OddPerfect.exists_eq_mul_three_pow_of_squarefree_ordCompl_three_eulerIndex),
    (`StatementGate.pure_common_prime_of_squarefree_ordCompl_three_eulerIndex,
      ``OddPerfect.pure_common_prime_of_squarefree_ordCompl_three_eulerIndex),
    (`StatementGate.exists_sq_dvd_half_succ_of_squarefree_ordCompl_three_eulerIndex,
      ``OddPerfect.exists_sq_dvd_half_succ_of_squarefree_ordCompl_three_eulerIndex),
    (`StatementGate.not_squarefree_half_succ_of_squarefree_ordCompl_three_eulerIndex,
      ``OddPerfect.not_squarefree_half_succ_of_squarefree_ordCompl_three_eulerIndex),
    (`StatementGate.ninety_seven_le_of_squarefree_ordCompl_three_eulerIndex,
      ``OddPerfect.ninety_seven_le_of_squarefree_ordCompl_three_eulerIndex),
    (`StatementGate.forty_one_le_special_of_squarefree_ordCompl_three_eulerIndex,
      ``OddPerfect.forty_one_le_special_of_squarefree_ordCompl_three_eulerIndex),
    (`StatementGate.eq_three_of_sigma_prime_pow_eq_thirteen_pow,
      ``OddPerfect.eq_three_of_sigma_prime_pow_eq_thirteen_pow),
    (`StatementGate.sigma_prime_pow_ne_thirteen_pow_mul_sixty_one,
      ``OddPerfect.sigma_prime_pow_ne_thirteen_pow_mul_sixty_one),
    (`StatementGate.not_squarefree_eulerIndex_of_special_eq_thirteen,
      ``OddPerfect.not_squarefree_eulerIndex_of_special_eq_thirteen),
    (`StatementGate.thirty_seven_le_special_of_squarefree_eulerIndex,
      ``OddPerfect.thirty_seven_le_special_of_squarefree_eulerIndex),
    (`StatementGate.turing_halts_iff_exists_oddPerfect,
      ``OddPerfect.TuringOPN.halts_iff_exists_oddPerfect)]

/-- Checks every theorem `StatementGate.*` of the environment against the inventory `exp` and
the allowed list (see the module docstring). Throws an error listing every problem, or logs one
summary line. The controls in `GateControls/` call it with a changed inventory. -/
def checkWith (exp : List (Name × Name)) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let names := env.header.moduleNames
  let fromLibraryOrHere (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some i => (`OddPerfect).isPrefixOf names[i.toNat]!
    | none => true
  let mut count := 0
  let mut errors : Array MessageData := #[]
  for (n, ci) in env.constants.toList do
    unless (`StatementGate).isPrefixOf n && ci matches .thmInfo _ do continue
    count := count + 1
    for c in ci.type.getUsedConstants do
      if fromLibraryOrHere c && !allowedDefinitions.contains c then
        errors := errors.push m!"{n}: mentions {c}, a project definition outside the allowed list"
    unless exp.any (·.1 == n) do
      errors := errors.push m!"{n}: restated but not in the expected list"
  for n in (exp.map (·.1)).eraseDups do
    if (exp.map (·.1)).count n > 1 then
      errors := errors.push m!"{n}: occurs more than once in the expected list"
  for n in (exp.map (·.2)).eraseDups do
    if (exp.map (·.2)).count n > 1 then
      errors := errors.push m!"{n}: paired with more than one restatement in the expected list"
  for (g, l) in exp.eraseDups do
    match env.find? g with
    | some (.thmInfo v) =>
      match v.value with
      | .const c _ =>
        unless c == l do
          errors := errors.push m!"{g}: proved by {c}, expected {l}"
      | _ => errors := errors.push m!"{g}: not proved by the library theorem {l} alone"
    | _ => errors := errors.push m!"{g}: expected restatement of {l} is missing"
  unless errors.isEmpty do
    throwError m!"statement gate FAILED ({errors.size} problems):\n" ++
      MessageData.joinSep errors.toList "\n"
  logInfo m!"statement gate OK: {count} restated theorems, exactly those of the expected list, \
    each proved by its library theorem; project definitions mentioned only from \
    {", ".intercalate (allowedDefinitions.map toString)}"

/-- The check with the inventory of this file. -/
def check : CommandElabM Unit := checkWith expected

end StatementGate

run_cmd StatementGate.check
