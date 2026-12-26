module

public import StatMech.FK.Tiles.BankChart

/-!
# The checker pair at a floor corner

The checker strand crosses the free side between the two tiles above a primal floor
corner. If the cap joins the two wall flags, the resulting loop has only four flags.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.BankChart
open Diagram DiamondCover

variable {M r : ℕ} {D : Diagram M} {cap : Flag M → Flag M} {f : Flag M}

private theorem floor_path (he : Even M) (pan : Panel D f r) {j : ℤ} (hj : |j| < 2 * r)
    (hc : colour he (along f (j - 1)) = 0) :
    pass (checker he 0) (along f (j - 1)) = lift f (j - 1, 0) 0 ∧
    D.wall (lift f (j - 1, 0) 0) = false ∧
    opp (lift f (j - 1, 0) 0) = lift f (j, 0) 2 ∧
    pass (checker he 0) (lift f (j, 0) 2) = along f j := by
  have left : pass (checker he 0) (along f (j - 1)) = lift f (j - 1, 0) 0 := by
    rw [← hc, pass_checker, along_eq_lift]
    exact Prod.ext rfl ((show ∀ d : Fin 4, 3 + d + 1 + 1 = 0 + d + 1 by decide) f.2)
  have across : opp (lift f (j - 1, 0) 0) = lift f (j, 0) 2 := by
    rw [opp_lift]
    exact congrArg₂ (lift f) (Prod.ext (by simp [dir]) (by simp [dir])) rfl
  refine ⟨left, ?_, across, ?_⟩
  · have bound : |j - 1| ≤ 2 * (r : ℤ) := by rw [abs_lt] at hj; rw [abs_le]; omega
    rw [← Bool.not_eq_true, pan (j - 1, 0) bound le_rfl (by simp)]
    simp
  · have right : colour he (lift f (j, 0) 2) = 0 := by
      rw [← across, ← left, colour_opp, colour_pass, hc]
      decide
    rw [← right, pass_checker, along_eq_lift]
    exact Prod.ext rfl ((show ∀ d : Fin 4, 2 + d + 1 + 1 = 3 + d + 1 by decide) f.2)

variable [NeZero M]

/-- Both wall flags beside a primal floor corner have its checker port. -/
theorem floor_step (hD : D.Regular r) (hc : D.Caps cap) (pan : Panel D f r)
    (colourFloor : ∀ j : ℤ, Primal (parity hD.even f) (j, 0) ↔
      colour hD.even (along f (j - 1)) = 0) :
    ∀ j : ℤ, |j| < 2 * r → Primal (parity hD.even f) (j, 0) →
      D.port cap (checker hD.even 0) (along f (j - 1)) = vertex D cap hD.even f (j, 0) ∧
      D.port cap (checker hD.even 0) (along f j) = vertex D cap hD.even f (j, 0) := by
  intro j hj hp
  obtain ⟨left, free, across, right⟩ := floor_path hD.even pan hj ((colourFloor j).mp hp)
  unfold vertex
  constructor
  · refine (port_pass hD.wall_opp hc _ _).trans ?_
    rw [left]
    exact port_eq hD.wall_opp hc (.inl (.inr ⟨free, across.symm⟩))
  · rw [← right]
    exact (port_pass hD.wall_opp hc _ _).symm

/-- A high-low pair closes the checker loop inside the two tiles above its corner. -/
theorem floor_short (hD : D.Regular r) (hc : D.Caps cap) (pan : Panel D f r)
    (colourFloor : ∀ j : ℤ, Primal (parity hD.even f) (j, 0) ↔
      colour hD.even (along f (j - 1)) = 0) :
    ∀ j : ℤ, |j| < 2 * r → Primal (parity hD.even f) (j, 0) →
      D.high (along f (j - 1)) → D.high (along f j) = false →
      ∀ g, D.port cap (checker hD.even 0) g = vertex D cap hD.even f (j, 0) →
        g.1 = place f (j - 1, 0) ∨ g.1 = place f (j, 0) := by
  intro j hj hp hh hl g hg
  obtain ⟨left, free, across, right⟩ := floor_path hD.even pan hj ((colourFloor j).mp hp)
  have wall (i : ℤ) (hi : |i| ≤ 2 * r) : D.wall (along f i) := by
    rw [along_eq_lift]
    exact (pan (i, 0) hi le_rfl (by simp) 3).mpr ⟨rfl, rfl⟩
  have wl := wall (j - 1) (by rw [abs_lt] at hj; rw [abs_le]; omega)
  have wr := wall j hj.le
  have join : cap (along f (j - 1)) = along f j := by
    have h := hc.next _ wl hh
    rw [along_add, sub_add_cancel] at h
    exact h wr hl
  have back : cap (along f j) = along f (j - 1) := by rw [← join, (hc.wall _ wl).2.1]
  let σ := checker hD.even 0
  have left' : pass σ (lift f (j - 1, 0) 0) = along f (j - 1) := by rw [← left, pass_pass]
  have right' : pass σ (along f j) = lift f (j, 0) 2 := by rw [← right, pass_pass]
  have across' : opp (lift f (j, 0) 2) = lift f (j - 1, 0) 0 := by rw [← across, opp_opp]
  have free' : D.wall (lift f (j, 0) 2) = false := by rw [← across, hD.wall_opp, free]
  unfold vertex at hg
  have path := mem_loopOf.mp ((port_eq_iff hD.wall_opp hc).mp hg.symm)
  have orbit : g = along f (j - 1) ∨ g = lift f (j - 1, 0) 0 ∨
      g = lift f (j, 0) 2 ∨ g = along f j := by
    clear hg
    induction path with
    | refl => exact .inr (.inr (.inl rfl))
    | @tail x y _ hxy ih =>
      change (y = pass σ x ∨ D.wall x = false ∧ y = opp x) ∨ D.wall x ∧ y = cap x at hxy
      rcases ih with rfl | rfl | rfl | rfl <;>
        simp only [σ, wl, wr, free, free', left, left', right, right', across, across', join,
          back, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, or_false] at hxy <;>
        rcases hxy with rfl | rfl <;> simp
  rcases orbit with rfl | rfl | rfl | rfl <;> simp [along_eq_lift, lift]

end StatMech.Tiles.BankChart
