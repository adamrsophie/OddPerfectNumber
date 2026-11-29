import OddPerfect.CommonIndexPrivateParts
import OddPerfect.CommonIndexReceivers
import OddPerfect.CommonIndexRoles
import OddPerfect.EqualExponentSupport
import OddPerfect.KanoldGeneral
import OddPerfect.SpecialPrime

/-! # Private parts closure for a common index prime

Let `N = q ^ a * m ^ 2` be odd perfect, with `q ∤ m`, and let `l` be a prime congruent
to `3` modulo `4` that divides every ordinary exponent plus one. Under the stated bounds
on `l`, `k`, and `B`, an accepted private parts certificate forces the Euler index to have
at least `k + 1` distinct prime factors. If it has at most `k`, the receiver bound and the
mandatory ordinary primes give a contradiction with the cap for the applicable role of `q`.

Restricted result; no published source was checked; novelty not verified.
-/

namespace OddPerfect

/-- Closure of the private parts argument under a common index prime `l` with `l % 4 = 3`:
an accepted certificate (walk, cover, and the cap test in the three roles of the special
prime) shows that the Euler index has more than `k` prime factors.

Restricted result; no published source was checked; novelty not verified. -/
theorem succ_le_card_primeFactors_eulerIndex_of_private_parts {N q a m l k B : ℕ}
    {rows : List (ℕ × ℕ × ℕ)} (h : OddPerfect N) (hq : q.Prime) (hN : N = q ^ a * m ^ 2)
    (hqm : ¬ q ∣ m) (hl : l.Prime) (hl4 : l % 4 = 3) (hl286 : l < 286)
    (hdiv : ∀ p ∈ N.primeFactors, p ≠ q → l ∣ N.factorization p + 1)
    (hk2 : 2 ≤ k) (h20 : 20 * k ≤ l - 2) (hB : l ≤ B) (hkB : k * 2 < B - 1)
    (hwalk : PrivParts.walk l 1 1 rows = true) (hcover : PrivParts.coverOK B rows = true)
    (hE : PrivParts.capOK B k rows [l] (((2 * l + 1 : ℕ) : ℚ) / ((2 * l : ℕ) : ℚ)) = true)
    (hF : PrivParts.capOK B (k - 1) rows [3, l] (5 / 4) = true)
    (hG : PrivParts.capOK B (k - 1) rows [l] (13 / 12) = true) :
    k + 1 ≤ (eulerIndex q a m).primeFactors.card := by
  by_contra hlt
  have hk : (eulerIndex q a m).primeFactors.card ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨_, hqa, hao, _⟩ := EqSupport.euler_frame h hq hN hqm
  have hodd : Odd (N.factorization q) := hqa ▸ hao
  have hq4 := (special_mod_four h hq hodd).1
  have hlq : l ≠ q := by
    intro he
    rw [he, hq4] at hl4
    omega
  have hl42 : 42 ≤ l := by omega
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
    exact PrivParts.false_of_private_parts (w := k) (mand := [l]) h hq hN hqm hl hl2 hl286
      R hR hRcard hk1 h20 hB hkB hsupport hwalk hcover hlmand hlnodup hqb hE
  · obtain ⟨R, hRcard, hR, hsupport⟩ :=
      exists_receivers_of_common_index_of_special_mod_ne_one h hq hN hqm hl hl2 hlq hq1 hdiv hk
    have hRw : R.card ≤ k - 1 := by omega
    have hw1 : 1 ≤ k - 1 := by omega
    have hw20 : 20 * (k - 1) ≤ l - 2 := by omega
    have hwB : (k - 1) * 2 < B - 1 := by omega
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
      exact PrivParts.false_of_private_parts (w := k - 1) (mand := [3, l])
        h hq hN hqm hl hl2 hl286 R hR hRw hw1 hw20 hB hwB hsupport hwalk hcover hmand hmnd hqb hF
    · have hboundNat := thirteen_le_special_of_ne_five h hq hodd hq5
      have hbound : (13 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hboundNat
      have hqb : (q : ℚ) / ((q : ℚ) - 1) ≤ (13 / 12 : ℚ) := by
        rw [div_le_div_iff₀ hqden (by norm_num)]
        linarith only [hbound]
      exact PrivParts.false_of_private_parts (w := k - 1) (mand := [l]) h hq hN hqm hl hl2 hl286
        R hR hRw hw1 hw20 hB hwB hsupport hwalk hcover hlmand hlnodup hqb hG

end OddPerfect

#print axioms OddPerfect.succ_le_card_primeFactors_eulerIndex_of_private_parts
