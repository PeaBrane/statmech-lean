module

public import StatMech.FK.Tiles.BankChart

/-!
# The wire at a marked bank

Moving two tiles towards the mark preserves checker parity. Away from the mark, each
checker pair either closes with a cap or joins the next pair towards the mark.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.BankChart
open Diagram DiamondCover

variable {M r : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M} {f : Flag M}

/-- Given the checker steps and confinement of capped pairs, all remaining floor
corners share the wire at the unpaired side of the mark. -/
theorem mark_floor (hr : 8 ≤ r) (hD : D.Regular r) (hf : D.Mark f) (hc : D.Caps cap)
    (step : ∀ j : ℤ, |j| < 2 * r → Primal (parity hD.even f) (j, 0) →
      D.port cap (checker hD.even 0) (along f (j - 1)) = vertex D cap hD.even f (j, 0) ∧
      D.port cap (checker hD.even 0) (along f j) = vertex D cap hD.even f (j, 0))
    (short : ∀ j : ℤ, |j| < 2 * r → Primal (parity hD.even f) (j, 0) →
      D.high (along f (j - 1)) → D.high (along f j) = false →
      ∀ g, D.port cap (checker hD.even 0) g = vertex D cap hD.even f (j, 0) →
        g.1 = place f (j - 1, 0) ∨ g.1 = place f (j, 0)) : Floor D cap hD.even f r := by
  let H (k : ℤ) := D.high (along f k)
  let P (k : ℤ) := D.port cap (checker hD.even 0) (along f k)
  have adj (k : ℤ) (lo : -(2 * (r : ℤ)) ≤ k) (hi : k < 2 * r) (ne : k ≠ 0) :
      (H k = true ∧ H (k + 1) = false ∧ P k = P (k + 1)) ∨
      (H k = false ∧ H (k + 1) = true) := by
    have hw := hD.mark_tip f hf k (by omega) (by omega)
    have hw' : D.wall (along (along f k) 1) := by
      rw [along_add]
      exact hD.mark_tip f hf _ (by omega) (by omega)
    have hn : H (k + 1) ≠ H k := by
      intro h
      exact hD.mark_mark f hf k ne (by rw [abs_le]; omega)
        ⟨hw, hw', by rw [along_add]; exact h⟩
    cases h : H k
    · exact .inr ⟨rfl, by simpa [h] using hn⟩
    have h' : H (k + 1) = false := by simpa [h] using hn
    refine .inl ⟨rfl, h', port_eq hD.wall_opp hc (.inr ⟨hw, ?_⟩)⟩
    rw [hc.next _ hw h hw' (by rw [along_add]; exact h'), along_add]
  have run (n : ℕ) (j : ℤ) (hn : (j - 1).natAbs < n) (hj : |j| < 2 * r)
      (hp : Primal (parity hD.even f) (j, 0)) (hs : ¬(H (j - 1) = true ∧ H j = false)) :
      vertex D cap hD.even f (j, 0) = hub D cap hD.even f := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      obtain ⟨hl, hr'⟩ := step j hj hp
      by_cases h₁ : j = 1
      · subst j
        unfold hub
        split
        · simpa only [sub_self, along_zero] using hl.symm
        · exact hr'.symm
      have hb := abs_lt.mp hj
      have pair := adj (j - 1) (by omega) (by omega) (by omega)
      rw [sub_add_cancel] at pair
      rcases pair with ⟨a, b, -⟩ | ⟨a, b⟩
      · exact (hs ⟨a, b⟩).elim
      rcases lt_or_gt_of_ne h₁ with h | h
      · by_cases h₀ : j = 0
        · subst j
          have hf₀ : D.high f := by simpa only [H, along_zero] using b
          simpa only [hub, hf₀, ite_true, along_zero] using hr'.symm
        rcases adj j (by omega) (by omega) h₀ with ⟨-, low, link⟩ | ⟨low, -⟩
        · have hj' : |j + 2| < 2 * r := by rw [abs_lt]; omega
          have hp' : Primal (parity hD.even f) (j + 2, 0) := by
            simp only [Primal] at hp ⊢
            omega
          have he := (step _ hj' hp').1
          have eq : j + 2 - 1 = j + 1 := by omega
          rw [eq] at he
          refine hr'.symm.trans (link.trans (he.trans (ih _ (by omega) hj' hp' ?_)))
          simp [eq, low]
        · simp [b] at low
      by_cases h₂ : j = 2
      · subst j
        rw [show (2 : ℤ) - 1 = 1 by decide] at hl a
        have hf₁ : D.high (along f 1) = false := a
        have hf₀ : D.high f = false := hf.2.2.symm.trans hf₁
        simpa only [hub, hf₀, Bool.false_eq_true, ite_false] using hl.symm
      have prev := adj (j - 2) (by omega) (by omega) (by omega)
      rw [show j - 2 + 1 = j - 1 by omega] at prev
      rcases prev with ⟨high, -, link⟩ | ⟨-, high⟩
      · have hj' : |j - 2| < 2 * r := by rw [abs_lt]; omega
        have hp' : Primal (parity hD.even f) (j - 2, 0) := by
          simp only [Primal] at hp ⊢
          omega
        have he := (step _ hj' hp').2
        refine hl.symm.trans (link.symm.trans (he.trans (ih _ (by omega) hj' hp' ?_)))
        simp [high]
      · simp [a] at high
  intro j hj hp
  by_cases hs : H (j - 1) = true ∧ H j = false
  · exact .inr (short j hj hp hs.1 hs.2)
  exact .inl (run _ j (Nat.lt_succ_self _) hj hp hs)

end StatMech.Tiles.BankChart
