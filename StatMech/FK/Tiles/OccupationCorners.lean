module

public import StatMech.FK.Tiles.Occupation

/-!
# The extreme odds of an occupation table

The reduction to the four corners is suggested by Chang, Liu, Ma and Xu's work on the
three-dimensional Ising CFT (UniqueCFT.Analysis.OddsExtreme, revision 556d506).
We multiply four ordered minors in pairs. This avoids dividing by any interior entry,
so only the two opposite corners used for cancellation need to be positive.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Occupation

variable {C : ℝ}

/-- On bounded preorders a single corner bound controls all pairs with the same constant.
The row and column types may differ, and neither needs to be finite. -/
theorem odds_of_bounded_corners {R S : Type*} [Preorder R] [BoundedOrder R] [Preorder S]
    [BoundedOrder S] {P : R → S → ℝ} (nn : ∀ a b, 0 ≤ P a b)
    (pos : 0 < P ⊥ ⊤ * P ⊤ ⊥)
    (ord : ∀ a u b v, a ≤ u → b ≤ v → P a v * P u b ≤ P a b * P u v)
    (h : P ⊥ ⊥ * P ⊤ ⊤ ≤ C * (P ⊥ ⊤ * P ⊤ ⊥)) :
    ∀ a b u v, P a b * P u v ≤ C * (P a v * P u b) := by
  intro a b u v
  have prod (i j k l) := mul_nonneg (nn i j) (nn k l)
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = P ⊥ ⊤ * P a b * (P u v * P ⊤ ⊥) := by ac_rfl
    _ ≤ P ⊥ b * P a ⊤ * (P u ⊥ * P ⊤ v) :=
      mul_le_mul (ord ⊥ a b ⊤ bot_le le_top) (ord u ⊤ ⊥ v le_top bot_le)
        (prod _ _ _ _) (prod _ _ _ _)
    _ = P a ⊤ * P ⊤ v * (P ⊥ b * P u ⊥) := by ac_rfl
    _ ≤ P a v * P ⊤ ⊤ * (P ⊥ ⊥ * P u b) :=
      mul_le_mul (ord a ⊤ v ⊤ le_top le_top) (ord ⊥ u ⊥ b bot_le bot_le)
        (prod _ _ _ _) (prod _ _ _ _)
    _ = P ⊥ ⊥ * P ⊤ ⊤ * (P a v * P u b) := by ac_rfl
    _ ≤ C * (P ⊥ ⊤ * P ⊤ ⊥) * (P a v * P u b) := mul_le_mul_of_nonneg_right h (prod _ _ _ _)
    _ = _ := by ac_rfl

/-- Testing the fully open and closed patterns suffices even for incomparable occupations. -/
theorem odds_of_corners {E : Type} [Fintype E] {P : Finset E → Finset E → ℝ}
    (pos : ∀ a b, 0 < P a b) (ord : Ordered P) (h : Corners P C) : Odds P C :=
  odds_of_bounded_corners (P := P) (fun a b ↦ (pos a b).le)
    (mul_pos (pos _ _) (pos _ _)) ord h

end StatMech.Tiles.Occupation
