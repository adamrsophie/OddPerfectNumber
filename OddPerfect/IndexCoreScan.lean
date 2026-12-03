import OddPerfect.IndexCoreMenu
import OddPerfect.Pratt

/-!
# The index core: a checker for one candidate core

A row for an odd number x holds the factorizations of x, of C = σ(x^2) and of 2x^2 − C,
Pratt certificates, and for every prime q that could be the special prime with index core
x^2 a prime p together with the valuation f of q^(p−1) − 1 at p and a cap W. `rowOK x row`
checks the factorizations, the primality certificates, that every prime factor of C or of
2x^2 − C fails one of the necessary conditions on a special prime (q ≡ 1 mod 4, q does not
divide x, q < x^2, q divides no 2k + 1 for an exponent k of x, the congruence
C/q^v ≡ 2x^2 mod q) or is refuted by its prime p: no number in the menu of
`IndexCoreMenu` for the exponent of p is even and one less than (v_p(x^2) + 1) times a
power of q. An accepted row shows that no odd perfect number has index core x^2. The checker
is evaluated in data modules; this module holds no data. No published source was checked;
novelty not verified.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect.CoreScan
open OddPerfect.Pratt

/-- A factorization: a list of pairs (prime, exponent). -/
abbrev Fact := List (ℕ × ℕ)
/-- A row: factorizations of x, of σ(x^2) and of 2x^2 − σ(x^2), a Pratt certificate and the
refutation table. -/
abbrev Row := Fact × Fact × Fact × List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ × ℕ × ℕ)

/-- The list is strictly increasing. -/
def sortedLt : List ℕ → Bool
  | a :: b :: l => decide (a < b) && sortedLt (b :: l)
  | _ => true

/-- The number with the given factorization. -/
def prodPow : Fact → ℕ
  | [] => 1
  | (p, k) :: l => p ^ k * prodPow l

/-- The exponent listed for `p`, or 0. -/
def lookup (p : ℕ) : Fact → ℕ
  | [] => 0
  | (r, k) :: l => if r = p then k else lookup p l

/-- The divisor sum of the square of the number with the given factorization. -/
def sigmaSq : Fact → ℕ
  | [] => 1
  | (p, k) :: l => (p ^ (2 * k + 1) - 1) / (p - 1) * sigmaSq l

/-- `r` is a certified prime or a small prime passing trial division. -/
def primeB (known : List ℕ) (r : ℕ) : Bool :=
  known.contains r || (decide (r < 200) && trialPrime r)

/-- A factorization with increasing certified primes and positive exponents. -/
def factOK (known : List ℕ) (l : Fact) : Bool :=
  sortedLt (l.map Prod.fst) && l.all fun pk => primeB known pk.1 && decide (1 ≤ pk.2)

/-- `e` is even and `e + 1` is `t` times a power of `q`. -/
def adm (t q e : ℕ) : Bool :=
  decide (e % 2 = 0) && (List.range (e + 2)).any fun j => decide (e + 1 = t * q ^ j)

/-- The prime `p` with data `f` and `W` refutes `q` as the special prime. -/
def localB (known : List ℕ) (fx fC : Fact) (q p f W : ℕ) : Bool :=
  decide (p % 2 = 1) && decide (3 ≤ p) && primeB known p && decide (p ≠ q) &&
  decide (p % q ≠ 1) &&
  (if q % p = 1 then decide (f = 0)
   else decide (1 ≤ f) && powMod q (p - 1) (p ^ f) == 1 &&
     powMod q (p - 1) (p ^ (f + 1)) != 1) &&
  (fx.map Prod.fst ++ fC.map Prod.fst).all (fun s =>
    decide (s = q) || decide (s % q = 1) || decide ((s - 1) % p ^ (W + 1) ≠ 0)) &&
  (decide (q % p = 1) || decide (q % p = p - 1) ||
    !adm (2 * lookup p fx + 1) q (lookup p fC)) &&
  (List.range (W + 1)).all fun w => !adm (2 * lookup p fx + 1) q (lookup p fC + f + w)

/-- The refutation data listed for `q`, if any. -/
def rejLookup (q : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ)
  | [] => none
  | (r, t) :: l => if r = q then some t else rejLookup q l

/-- The prime `r` is not the special prime of an odd perfect number with index core `D`. -/
def candOK (known : List ℕ) (x D C : ℕ) (fx fC : Fact) (rej : List (ℕ × ℕ × ℕ × ℕ))
    (r : ℕ) : Bool :=
  decide (r % 4 ≠ 1) || decide (x % r = 0) || decide (D ≤ r) ||
  fx.any (fun pk => decide ((2 * pk.2 + 1) % r = 0)) ||
  decide ((C / r ^ lookup r fC) % r ≠ (2 * D) % r) ||
  match rejLookup r rej with
  | none => false
  | some (p, f, W) => localB known fx fC r p f W

/-- The row excludes the index core `x ^ 2`. -/
def rowOK (x : ℕ) (row : Row) : Bool :=
  check row.2.2.2.1 && factOK (row.2.2.2.1.map Prod.fst) row.1 && decide (prodPow row.1 = x) &&
  (decide (2 * (x * x) ≤ sigmaSq row.1) ||
    (factOK (row.2.2.2.1.map Prod.fst) row.2.1 && decide (prodPow row.2.1 = sigmaSq row.1) &&
     factOK (row.2.2.2.1.map Prod.fst) row.2.2.1 &&
     decide (prodPow row.2.2.1 = 2 * (x * x) - sigmaSq row.1) &&
     (row.2.1 ++ row.2.2.1).all fun rk =>
       candOK (row.2.2.2.1.map Prod.fst) x (x * x) (sigmaSq row.1) row.1 row.2.1 row.2.2.2.2 rk.1))

/-- Every row of the block excludes its core, for `x = lo, lo + 2, ...`. -/
def blockOK : ℕ → List Row → Bool
  | _, [] => true
  | x, r :: l => rowOK x r && blockOK (x + 2) l

/-! ## List lemmas -/

private theorem scan_primeB {known : List ℕ} (hk : ∀ r ∈ known, r.Prime) {r : ℕ}
    (h : primeB known r = true) : r.Prime := by
  simp only [primeB, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | h
  · exact hk r h
  · exact trialPrime_sound h.2

private theorem scan_sortedLt : ∀ {l : List ℕ}, sortedLt l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [sortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := scan_sortedLt h.2
    refine List.pairwise_cons.2 ⟨fun c hc => ?_, ih⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact h.1.trans (List.rel_of_pairwise_cons ih hc)

private theorem scan_factOK {known : List ℕ} (hk : ∀ r ∈ known, r.Prime) {l : Fact}
    (h : factOK known l = true) : (l.map Prod.fst).Nodup ∧ ∀ pk ∈ l, pk.1.Prime := by
  simp only [factOK, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨(scan_sortedLt h.1).imp Nat.ne_of_lt, fun pk hpk => scan_primeB hk (h.2 pk hpk).1⟩

private theorem scan_lookup_eq_zero {s : ℕ} :
    ∀ {l : Fact}, s ∉ l.map Prod.fst → lookup s l = 0
  | [], _ => rfl
  | (r, k) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [lookup, ite_eq_right (Ne.symm h.1)]
    exact scan_lookup_eq_zero h.2

private theorem scan_mem_of_lookup {s : ℕ} :
    ∀ {l : Fact}, lookup s l ≠ 0 → s ∈ l.map Prod.fst
  | [], h => absurd rfl h
  | (r, k) :: l, h => by
    simp only [lookup] at h
    split_ifs at h with hr
    · exact hr ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (scan_mem_of_lookup h)

private theorem scan_lookup_of_mem {p k : ℕ} :
    ∀ {l : Fact}, (l.map Prod.fst).Nodup → (p, k) ∈ l → lookup p l = k
  | [], _, h => absurd h List.not_mem_nil
  | (r, k') :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with h | h
    · simp only [Prod.mk.injEq] at h
      simp [lookup, h.1, h.2]
    · have hpr : r ≠ p := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
      simp only [lookup, ite_eq_right hpr]
      exact scan_lookup_of_mem hn.2 h

private theorem scan_prodPow_ne_zero : ∀ {l : Fact}, (∀ pk ∈ l, pk.1.Prime) → prodPow l ≠ 0
  | [], _ => one_ne_zero
  | (p, k) :: l, h => by
    simp only [prodPow]
    exact mul_ne_zero (pow_ne_zero _ (h (p, k) List.mem_cons_self).ne_zero)
      (scan_prodPow_ne_zero fun pk hpk => h pk (List.mem_cons_of_mem _ hpk))

private theorem scan_fact_lookup (s : ℕ) : ∀ {l : Fact}, (l.map Prod.fst).Nodup →
    (∀ pk ∈ l, pk.1.Prime) → (prodPow l).factorization s = lookup s l
  | [], _, _ => by simp [prodPow, lookup]
  | (p, k) :: l, hn, hP => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hP' : ∀ pk ∈ l, pk.1.Prime := fun pk hpk => hP pk (List.mem_cons_of_mem _ hpk)
    have hp : p.Prime := hP (p, k) List.mem_cons_self
    simp only [prodPow, lookup]
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (scan_prodPow_ne_zero hP'),
      Finsupp.add_apply, hp.factorization_pow, scan_fact_lookup s hn.2 hP']
    by_cases hps : p = s
    · subst hps
      rw [ite_eq_left rfl, scan_lookup_eq_zero hn.1, Finsupp.single_eq_same, add_zero]
    · rw [ite_eq_right hps, Finsupp.single_eq_of_ne (Ne.symm hps), zero_add]

private theorem scan_mem_of_dvd {l : Fact} (hn : (l.map Prod.fst).Nodup)
    (hP : ∀ pk ∈ l, pk.1.Prime) {s : ℕ} (hs : s.Prime) (hd : s ∣ prodPow l) :
    s ∈ l.map Prod.fst := by
  have h1 := (hs.dvd_iff_one_le_factorization (scan_prodPow_ne_zero hP)).1 hd
  rw [scan_fact_lookup s hn hP] at h1
  exact scan_mem_of_lookup (by omega)

private theorem scan_sigma : ∀ {l : Fact}, (l.map Prod.fst).Nodup →
    (∀ pk ∈ l, pk.1.Prime) → σ 1 (prodPow l ^ 2) = sigmaSq l
  | [], _, _ => by simp [prodPow, sigmaSq]
  | (p, k) :: l, hn, hP => by
    have hn' := hn
    simp only [List.map_cons, List.nodup_cons] at hn'
    have hP' : ∀ pk ∈ l, pk.1.Prime := fun pk hpk => hP pk (List.mem_cons_of_mem _ hpk)
    have hp : p.Prime := hP (p, k) List.mem_cons_self
    have hpR : ¬ p ∣ prodPow l := fun hd => hn'.1 (scan_mem_of_dvd hn'.2 hP' hp hd)
    have hcop : Nat.Coprime (p ^ (2 * k)) (prodPow l ^ 2) :=
      Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpR)
    simp only [prodPow, sigmaSq]
    rw [mul_pow, ← pow_mul, mul_comm k 2, isMultiplicative_sigma.map_mul_of_coprime hcop,
      scan_sigma hn'.2 hP', sigma_one_apply_prime_pow hp, Nat.geomSum_eq hp.two_le]

/-! ## The main theorems -/

/-- If the row for `x` is accepted, then no odd perfect number `N = q ^ a * m ^ 2` with special
prime `q` has index core `x ^ 2`.
No published source was checked; novelty not verified. -/
theorem indexCore_ne_sq_of_rowOK {x : ℕ} {row : Row} (hrow : rowOK x row = true)
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    indexCore N q ≠ x ^ 2 := by
  intro hD
  obtain ⟨fx, fC, f2, pr, rej⟩ := row
  simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hrow
  obtain ⟨⟨⟨hc, hfx⟩, hx⟩, hrest⟩ := hrow
  have hk : ∀ r ∈ pr.map Prod.fst, r.Prime := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    exact check_sound hc e he
  obtain ⟨hnx, hPx⟩ := scan_factOK hk hfx
  have hσ : σ 1 (indexCore N q) = sigmaSq fx := by
    rw [hD, ← hx, scan_sigma hnx hPx]
  have hxx : x * x = x ^ 2 := (sq x).symm
  have hlt := sigma_indexCore_lt_two_mul h hq hN hqm
  rw [hσ, hD] at hlt
  rcases hrest with hle | ⟨⟨⟨⟨hfC, hpC⟩, hf2⟩, hp2⟩, hall⟩
  · rw [hxx] at hle
    omega
  obtain ⟨hnC, hPC⟩ := scan_factOK hk hfC
  obtain ⟨hn2, hP2⟩ := scan_factOK hk hf2
  -- the special prime is a listed prime
  have hcand : candOK (pr.map Prod.fst) x (x * x) (sigmaSq fx) fx fC rej q = true := by
    have hdiv := special_dvd_sigma_indexCore_or_dvd_sub h hq hN hqm
    rw [hσ, hD] at hdiv
    have hmem : q ∈ (fC ++ f2).map Prod.fst := by
      rw [List.map_append, List.mem_append]
      rcases hdiv with hd | hd
      · rw [← hpC] at hd
        exact Or.inl (scan_mem_of_dvd hnC hPC hq hd)
      · rw [← hxx, ← hp2] at hd
        exact Or.inr (scan_mem_of_dvd hn2 hP2 hq hd)
    obtain ⟨rk, hrk, rfl⟩ := List.mem_map.1 hmem
    exact hall rk hrk
  have hfacx : ∀ p, (indexCore N q).factorization p = 2 * lookup p fx := by
    intro p
    rw [hD, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hx,
      scan_fact_lookup p hnx hPx]
  simp only [candOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcand
  rcases hcand with ((((h1 | h1) | h1) | h1) | h1) | h1
  · obtain ⟨-, hfa, hodd, -⟩ := EqSupport.euler_frame h hq hN hqm
    exact h1 (special_mod_four h hq (hfa ▸ hodd)).1
  · have hqx : q ∣ x := Nat.dvd_of_mod_eq_zero h1
    exact not_special_dvd_indexCore N hq (hD ▸ dvd_pow hqx two_ne_zero)
  · have := special_lt_indexCore h hq hN hqm
    rw [hD] at this
    omega
  · obtain ⟨⟨p, k⟩, hmem, hmod⟩ := h1
    apply not_dvd_factorization_indexCore_succ N hq p
    rw [hfacx, scan_lookup_of_mem hnx hmem]
    exact Nat.dvd_of_mod_eq_zero hmod
  · apply h1
    have hmod := ordCompl_sigma_indexCore_modEq h hq hN hqm
    rw [hσ, hD, ← hpC, scan_fact_lookup q hnC hPC, ← hxx] at hmod
    rw [← hpC]
    exact hmod
  obtain ⟨p, f, W, hloc⟩ : ∃ p f W,
      localB (pr.map Prod.fst) fx fC q p f W = true := by
    rcases hr : rejLookup q rej with _ | ⟨p, f, W⟩ <;> rw [hr] at h1
    · exact absurd h1 Bool.false_ne_true
    · exact ⟨p, f, W, h1⟩
  simp only [localB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true] at hloc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpodd, hp3⟩, hpB⟩, hpq⟩, hpq1⟩, hif⟩, hall1⟩, hor⟩, hall2⟩ := hloc
  have hp := scan_primeB hk hpB
  have hf1 : q % p = 1 → f = 0 := fun h1 => by
    rw [ite_eq_left h1] at hif
    simpa using hif
  have hone : 1 ≤ q ^ (p - 1) := Nat.one_le_pow _ _ hq.pos
  have hf2 : q % p ≠ 1 → p ^ f ∣ q ^ (p - 1) - 1 ∧ ¬ p ^ (f + 1) ∣ q ^ (p - 1) - 1 := by
    intro h1
    rw [ite_eq_right h1] at hif
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, powMod_eq] at hif
    obtain ⟨⟨hf, hm1⟩, hm2⟩ := hif
    have hpf : 1 < p ^ f := Nat.one_lt_pow (by omega) (by omega)
    have hpf1 : 1 < p ^ (f + 1) := Nat.one_lt_pow (by omega) (by omega)
    refine ⟨(Nat.modEq_iff_dvd' hone).1 ?_, fun hd => hm2 ?_⟩
    · unfold Nat.ModEq
      rw [hm1, Nat.mod_eq_of_lt hpf]
    · have := (Nat.modEq_iff_dvd' hone).2 hd
      unfold Nat.ModEq at this
      rw [Nat.mod_eq_of_lt hpf1] at this
      exact this.symm
  have hW : ∀ s, s.Prime → s ∣ indexCore N q * σ 1 (indexCore N q) → s ≠ q → s % q ≠ 1 →
      ¬ p ^ (W + 1) ∣ s - 1 := by
    intro s hs hsd hsq hs1 hdv
    rw [hσ, hD] at hsd
    have hmem : s ∈ fx.map Prod.fst ++ fC.map Prod.fst := by
      rcases (Nat.Prime.dvd_mul hs).1 hsd with hd | hd
      · rw [← hx] at hd
        exact List.mem_append_left _ (scan_mem_of_dvd hnx hPx hs (hs.dvd_of_dvd_pow hd))
      · rw [← hpC] at hd
        exact List.mem_append_right _ (scan_mem_of_dvd hnC hPC hs hd)
    rcases hall1 s hmem with (h1 | h1) | h1
    · exact hsq h1
    · exact hs1 h1
    · exact h1 (Nat.mod_eq_zero_of_dvd hdv)
  obtain ⟨heven, ⟨j, hj, hje⟩, halt⟩ :=
    factorization_menu_of_cap h hq hN hqm hp (by omega) hpq hpq1 hf1 hf2 hW
  have hCp : (σ 1 (indexCore N q)).factorization p = lookup p fC := by
    rw [hσ, ← hpC, scan_fact_lookup p hnC hPC]
  have hadm : ∀ c, N.factorization p = c → adm (2 * lookup p fx + 1) q c = true := by
    intro c hc
    rw [← hc]
    simp only [adm, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
    rw [hfacx] at hje
    exact ⟨Nat.even_iff.1 heven, j, by omega, hje⟩
  rcases halt with ⟨he, hq1, hqm1⟩ | ⟨w, hw, he⟩
  · rcases hor with (h1 | h1) | h1
    · exact hq1 h1
    · exact hqm1 h1
    · rw [hadm _ (he.trans hCp)] at h1
      exact Bool.noConfusion h1
  · have h1 := hall2 w (List.mem_range.2 (by omega))
    rw [hadm _ (by rw [he, hCp])] at h1
    exact Bool.noConfusion h1

private theorem scan_block : ∀ {lo : ℕ} {rows : List Row}, blockOK lo rows = true →
    ∀ i < rows.length, ∃ row, rowOK (lo + 2 * i) row = true
  | _, [], _, i, hi => absurd hi (Nat.not_lt_zero i)
  | lo, r :: l, hb, i, hi => by
    simp only [blockOK, Bool.and_eq_true] at hb
    cases i with
    | zero => exact ⟨r, hb.1⟩
    | succ i =>
      simp only [List.length_cons] at hi
      obtain ⟨row, hrow⟩ := scan_block hb.2 i (by omega)
      exact ⟨row, by rw [show lo + 2 * (i + 1) = lo + 2 + 2 * i by omega]; exact hrow⟩

/-- If a block of rows starting at `lo` is accepted, then for every `x` of the parity of `lo`
covered by the block, no odd perfect number `N = q ^ a * m ^ 2` with special prime `q` has
index core `x ^ 2`.
No published source was checked; novelty not verified. -/
theorem indexCore_ne_sq_of_blockOK {lo : ℕ} {rows : List Row} (hb : blockOK lo rows = true)
    {x : ℕ} (hlo : lo ≤ x) (hpar : x % 2 = lo % 2) (hx : x < lo + 2 * rows.length)
    {N q a m : ℕ} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) :
    indexCore N q ≠ x ^ 2 := by
  obtain ⟨row, hrow⟩ := scan_block hb ((x - lo) / 2) (by omega)
  rw [show lo + 2 * ((x - lo) / 2) = x by omega] at hrow
  exact indexCore_ne_sq_of_rowOK hrow h hq hN hqm

end OddPerfect.CoreScan

#print axioms OddPerfect.CoreScan.indexCore_ne_sq_of_rowOK
#print axioms OddPerfect.CoreScan.indexCore_ne_sq_of_blockOK
