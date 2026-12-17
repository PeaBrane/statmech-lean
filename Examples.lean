import StatMech

/-! Regression checks for easy-to-confuse cases of the finite identities. -/
open StatMech
open Classical
noncomputable section

namespace Examples

def twoSites : Network Bool Unit := ⟨fun _ => false, fun _ => true⟩

-- Zero bonds leave two singletons. Global charge zero is insufficient.
example : ¬ twoSites.Neutral ∅ ![false, false, true, true] ![(1 : ZMod 3), 1, -1, -1] := by
  have h : ¬ twoSites.Linked ∅ false true := by
    intro hxy
    have he := twoSites.eq_of_compatible ∅ (σ := id) (by simp [Network.Compatible]) hxy
    exact Bool.false_ne_true he
  simp [twoSites.neutral_four_three_state, h]

-- In a single cluster both pairings hold, but their union contributes one.
example :
    twoSites.colorMean {()} (spinWord ZMod.stdAddChar
      ![false, false, true, true] ![(1 : ZMod 3), 1, -1, -1]) = 1 := by
  have h : twoSites.Linked {()} false true := twoSites.edge_linked {()} (e := ()) (by simp)
  rw [twoSites.conditional_word (ZMod.isPrimitive_stdAddChar 3)]
  simp [twoSites.neutral_four_three_state, h]

-- The affine-line exclusion cannot start at two spins of opposite charge.
example : ThreeState.cost 8 ![false, true] = 0 := by
  norm_num [ThreeState.cost, ThreeState.pair, Fin.sum_univ_succ]

end Examples
