import OddPerfect.CommonIndexPrivateParts
import OddPerfect.CommonIndexReceivers
import OddPerfect.CommonIndexRoles
import OddPerfect.CommonIndexSpecialIndex
import OddPerfect.EqualExponentSupport
import OddPerfect.KanoldGeneral
import OddPerfect.SpecialPrime

/-! # Private parts closure with the general tail

Let `N = q ^ a * m ^ 2` be odd perfect in Euler form, and let `l` be a prime dividing every
ordinary exponent plus one. An accepted private parts certificate with the general tail
forces the Euler index to have at least `k + 1` distinct prime factors under the stated bounds.
If the index has at most `k` prime factors, the receiver bound and the mandatory ordinary
primes contradict the cap for the applicable role of the special prime. When `l = q`,
the mandatory primes come from the odd prime factors of `l + 1`.

Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect

/-- Closure of the private parts argument with the general tail when `l` differs from the
special prime. An accepted walk, cover, and cap test in each of the three roles of the
special prime show that the Euler index has more than `k` distinct prime factors.

Restricted result; no published source was checked; novelty not verified. -/
theorem succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne {N q a m l k B : ℕ}
    {DE tE DF tF : ℕ} {rows : List (ℕ × ℕ × ℕ)} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hl5 : 5 ≤ l) (hlq : l ≠ q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk2 : 2 ≤ k) (hB : l ≤ B)
    (hDE1 : 1 ≤ DE) (hDE : 2 * DE * k ≤ l - 2) (htE : l < (tE + 1 + DE).choose DE)
    (hkE : k * tE < B - 1)
    (hDF1 : 1 ≤ DF) (hDF : 2 * DF * (k - 1) ≤ l - 2) (htF : l < (tF + 1 + DF).choose DF)
    (hkF : (k - 1) * tF < B - 1)
    (hwalk : PrivParts.walk l 1 1 rows = true) (hcover : PrivParts.coverOK B rows = true)
    (hE : PrivParts.capOKT B k tE rows [l]
      (((2 * l + 1 : ℕ) : ℚ) / ((2 * l : ℕ) : ℚ)) = true)
    (hF : PrivParts.capOKT B (k - 1) tF rows [3, l] (5 / 4) = true)
    (hG : PrivParts.capOKT B (k - 1) tF rows [l] (13 / 12) = true) :
    k + 1 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hlt
  have hk : (eulerIndex q a m).primeFactors.card ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨_, hqa, hao, _⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hl2 : l ≠ 2 := by omega
  have hlN : l ∣ N := dvd_of_dvd_succ h hq hodd hl hl2 hdiv
  have hlmem : l ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, hlN, h.ne_zero⟩
  have hlmand : ∀ p ∈ [l], p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ B := by
    intro p hp
    rw [List.mem_singleton] at hp
    subst p
    exact ⟨hlmem, hlq, hB⟩
  have hlnodup : [l].Nodup := by simp
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.two_le
  have hqden : 0 < (q : ℚ) - 1 := by linarith
  by_cases hq1 : q % l = 1
  · obtain ⟨R, hRcard, hR, hsupport⟩ :=
      exists_receivers_of_common_index h hq hN hqm hl hlq hdiv hk1 hk
    have hboundNat := two_mul_add_one_le_special_of_mod_one h hq hodd hl hl2 hq1
    have hbound : 2 * (l : ℚ) + 1 ≤ (q : ℚ) := by exact_mod_cast hboundNat
    have hlden : 0 < ((2 * l : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < 2 * l by omega)
    have hqb : (q : ℚ) / ((q : ℚ) - 1) ≤
        ((2 * l + 1 : ℕ) : ℚ) / ((2 * l : ℕ) : ℚ) := by
      rw [div_le_div_iff₀ hqden hlden]
      push_cast
      nlinarith only [hbound]
    exact PrivParts.false_of_private_parts_of_tail (w := k) (D := DE) (t := tE) (mand := [l])
      h hq hN hqm hl hl2 R hR hRcard hk1 hDE1 hDE htE hB hkE hsupport hwalk hcover
      hlmand hlnodup hqb hE
  · obtain ⟨R, hRcard, hR, hsupport⟩ :=
      exists_receivers_of_common_index_of_special_mod_ne_one h hq hN hqm hl hl2 hlq hq1 hdiv hk
    have hRw : R.card ≤ k - 1 := by omega
    have hw1 : 1 ≤ k - 1 := by omega
    by_cases hq5 : q = 5
    · subst q
      have h3mem := three_mem_primeFactors_of_special_five h hodd
      have hmand : ∀ p ∈ [3, l], p ∈ N.primeFactors ∧ p ≠ 5 ∧ p ≤ B := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨h3mem, by decide, by omega⟩
        · exact hlmand p hp
      have hmnd : [3, l].Nodup := by
        have h3l : 3 ≠ l := by omega
        exact List.nodup_cons.mpr ⟨fun hp => h3l (List.mem_singleton.mp hp), hlnodup⟩
      have hqb : ((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) ≤ (5 / 4 : ℚ) := by norm_num
      exact PrivParts.false_of_private_parts_of_tail (w := k - 1) (D := DF) (t := tF)
        (mand := [3, l]) h hq hN hqm hl hl2 R hR hRw hw1 hDF1 hDF htF hB hkF hsupport
        hwalk hcover hmand hmnd hqb hF
    · have hboundNat := thirteen_le_special_of_ne_five h hq hodd hq5
      have hbound : (13 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hboundNat
      have hqb : (q : ℚ) / ((q : ℚ) - 1) ≤ (13 / 12 : ℚ) := by
        rw [div_le_div_iff₀ hqden (by norm_num)]
        linarith only [hbound]
      exact PrivParts.false_of_private_parts_of_tail (w := k - 1) (D := DF) (t := tF)
        (mand := [l]) h hq hN hqm hl hl2 R hR hRw hw1 hDF1 hDF htF hB hkF hsupport
        hwalk hcover hlmand hlnodup hqb hG

/-- Closure of the private parts argument with the general tail when the common index prime
is the special prime. The odd prime factors of `l + 1` in `mand` are mandatory ordinary
primes. An accepted certificate shows that the Euler index has more than `k` distinct
prime factors.

Restricted result; no published source was checked; novelty not verified. -/
theorem succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq {N q a m l k B D t : ℕ}
    {rows : List (ℕ × ℕ × ℕ)} {mand : List ℕ} (h : OddPerfect N) (hq : q.Prime)
    (hN : N = q ^ a * m ^ 2) (hqm : ¬ q ∣ m) (hl : l.Prime) (hlq : l = q)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk1 : 1 ≤ k) (hB : l ≤ B)
    (hD1 : 1 ≤ D) (hD : 2 * D * k ≤ l - 2) (ht : l < (t + 1 + D).choose D)
    (hkB : k * t < B - 1)
    (hmand : ∀ p ∈ mand, p.Prime ∧ p ≠ 2 ∧ p ∣ l + 1 ∧ p ≤ B) (hmnd : mand.Nodup)
    (hwalk : PrivParts.walk l 1 1 rows = true) (hcover : PrivParts.coverOK B rows = true)
    (hS : PrivParts.capOKT B k t rows mand ((l : ℚ) / ((l : ℚ) - 1)) = true) :
    k + 1 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hlt
  have hk : (eulerIndex q a m).primeFactors.card ≤ k := by omega
  obtain ⟨R, hRcard, hR, hsupport⟩ :=
    exists_receivers_of_common_index_of_special_eq h hq hN hqm hl hlq hdiv hk
  obtain ⟨_, hqa, hao, _⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hq4 := (special_mod_four h hq hodd).1
  have hl2 : l ≠ 2 := by
    rw [hlq]
    omega
  have hmandN : ∀ p ∈ mand, p ∈ N.primeFactors ∧ p ≠ q ∧ p ≤ B := by
    intro p hp
    obtain ⟨hpp, hp2, hpd, hpB⟩ := hmand p hp
    have hpdq : p ∣ q + 1 := by simpa only [hlq] using hpd
    obtain ⟨hpN, hpq⟩ := mem_primeFactors_of_dvd_special_succ h hq hodd hpp hp2 hpdq
    exact ⟨hpN, hpq, hpB⟩
  have hqb : (q : ℚ) / ((q : ℚ) - 1) ≤ (l : ℚ) / ((l : ℚ) - 1) :=
    le_of_eq (congrArg (fun x : ℕ => (x : ℚ) / ((x : ℚ) - 1)) hlq.symm)
  exact PrivParts.false_of_private_parts_of_tail (w := k) (D := D) (t := t)
    h hq hN hqm hl hl2 R hR hRcard hk1 hD1 hD ht hB hkB hsupport hwalk hcover
    hmandN hmnd hqb hS

end OddPerfect

#print axioms OddPerfect.succ_le_card_primeFactors_eulerIndex_of_private_parts_of_ne
#print axioms OddPerfect.succ_le_card_primeFactors_eulerIndex_of_private_parts_of_eq
