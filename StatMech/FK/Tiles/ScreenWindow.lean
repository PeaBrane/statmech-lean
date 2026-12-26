module

public import StatMech.FK.Tiles.NetworkSandwich
public import StatMech.FK.Tiles.ResidualDomination
public import StatMech.FK.Tiles.ScreenBound

/-!
# No crossing in a window of the occupation table

A wired comparison changes the weight, while the path test reads the sampled bonds
on the ordinary graph. A reference probability at least `1 / C` gives the same
constant `C` at the all-open corner, even with other exterior bonds unspecified.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Tiles.Occupation
open Network LocalLaw

variable {E F V W : Type} {R : Finset E} {g : E → F} {P : Finset E → Prop}

/-- The absence of an increasing crossing remains decreasing in the ambient occupations. -/
theorem antitone_no_crossing [DecidableEq F] (hP : Monotone P) :
    Antitone (fun A : Finset F ↦ ¬ P (R.filter fun e ↦ g e ∈ A)) := by
  intro A B hAB hn hp
  apply hn
  refine hP ?_ hp
  intro e he
  obtain ⟨hr, ha⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hr, hAB ha⟩

variable [Fintype E] [Fintype F] {μ : Weight (Finset F)} {ν : Weight (Finset E)}

private theorem no_crossing_joint {read : Finset F → Finset E} {Q : Finset F → Prop}
    (h : chance μ (fun A ↦ P (read A) ∧ Q A) ≤ chance ν P * chance μ Q) :
    chance ν (fun S ↦ ¬ P S) * chance μ Q ≤ chance μ (fun A ↦ Q A ∧ ¬ P (read A)) := by
  rw [chance_not, sub_mul, one_mul, sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [chance_eq, chance_eq, chance_eq, ← add_div, ← sum_add_distrib]
  refine le_of_eq (congrArg (· / ∑ A, μ.mass A) (sum_congr rfl fun A _ ↦ ?_))
  by_cases hp : P (read A) <;> simp [hp]

variable [DecidableEq F] {I O : Finset F} {C : ℝ}

private theorem screenBound_of_joint {S : Finset F} {read : Finset F → Finset E}
    (hd : Disjoint (I ∪ O) S) (hc : 0 < C)
    (hw : C⁻¹ ≤ chance ν (fun A ↦ ¬ P A))
    (h : let Q := fun A ↦ I ∪ O ⊆ A \ S
         chance ν (fun A ↦ ¬ P A) * chance μ Q ≤ chance μ (fun A ↦ Q A ∧ ¬ P (read A))) :
    ScreenBound μ.mass I O (fun A ↦ ¬ P (read A)) C := by
  let Q := fun A ↦ I ∪ O ⊆ A \ S
  have step := (inv_mul_le_iff₀ hc).mp
    ((mul_le_mul_of_nonneg_right hw (chance_nonneg μ Q)).trans h)
  rw [chance_eq, chance_eq, ← mul_div_assoc, div_le_div_iff_of_pos_right μ.pos] at step
  unfold ScreenBound
  rw [filter_congr_decidable _ (fun A ↦ ¬ P (read A)) (fun _ ↦ propDecidable _)]
  simpa only [table, cell, filter_filter, sum_filter, Q, subset_sdiff,
    and_iff_left hd, union_subset_iff, univ_inter, inter_eq_right, mul_ite, mul_one, mul_zero]
    using step

variable [Fintype V] [Fintype W] {G : Network V F} {H : Network W E}
  {u : F → ℝ} {v : E → ℝ} {q : ℝ}

/-- A residual window may have fewer bonds than the reference graph. Frozen bonds enter
the mass of the ambient configuration but never enter the path test. Any extra exterior
condition can be included in `Q`, even one of zero probability. -/
theorem residual_no_crossing [DecidableEq E] (hu : ∀ e, 0 ≤ u e) (hv : ∀ e, 0 ≤ v e)
    (huv : ∀ e ∈ R, u (g e) = v e) (hq : 1 ≤ q) (hP : Monotone P) (Q : Finset F → Prop)
    (maps : ∀ B, Disjoint B (R.image g) → Q B → ∃ f, ResidualMap G H R B g f) :
    let μ := G.fk u hu q (zero_lt_one.trans_le hq)
    let ν := H.fk v hv q (zero_lt_one.trans_le hq)
    chance ν (fun S ↦ ¬ P S) * chance μ (fun A ↦ Q (A \ R.image g)) ≤
      chance μ (fun A ↦ Q (A \ R.image g) ∧ ¬ P (R.filter fun e ↦ g e ∈ A)) :=
  no_crossing_joint (read := fun A ↦ R.filter fun e ↦ g e ∈ A)
    (residual_joint_le hu hv huv hq hP Q maps)

/-- Forcing both prescribed blocks open leaves all other exterior coordinates arbitrary.
A collapse map on each such exterior state suffices for the full corner estimate. -/
theorem screenBound_of_residual [DecidableEq E] (hu : ∀ e, 0 ≤ u e) (hv : ∀ e, 0 ≤ v e)
    (huv : ∀ e ∈ R, u (g e) = v e) (hq : 1 ≤ q) (hP : Monotone P)
    (hd : Disjoint (I ∪ O) (R.image g))
    (maps : ∀ B, Disjoint B (R.image g) → I ∪ O ⊆ B → ∃ f, ResidualMap G H R B g f)
    (hc : 0 < C) (hw : C⁻¹ ≤ chance (H.fk v hv q (zero_lt_one.trans_le hq)) (fun S ↦ ¬ P S)) :
    ScreenBound (G.fkMass u q) I O (fun A ↦ ¬ P (R.filter fun e ↦ g e ∈ A)) C :=
  screenBound_of_joint (μ := G.fk u hu q (zero_lt_one.trans_le hq))
    (read := fun A ↦ R.filter fun e ↦ g e ∈ A) hd hc hw
    (residual_no_crossing hu hv huv hq hP (I ∪ O ⊆ ·) maps)

open LocalLaw.NetworkWindow

omit [Fintype E] [Fintype W] in
private theorem joined_monotone (X : Network W E) (L U : Set W) :
    Monotone (X.Joined L U) :=
  fun _ _ hab ⟨x, hx, y, hy, hl⟩ ↦ ⟨x, hx, y, hy, X.linked_mono _ hab hl⟩

omit [Fintype F] [Fintype W] [DecidableEq F] in
/-- The window test is decreasing even if the geometry of other windows overlaps it. -/
theorem antitone_window_no_crossing (X : Network W E) (L U : Set W) (g : E → F) :
    Antitone (fun A ↦ ¬ X.Joined L U (restrict g A)) :=
  antitone_no_crossing (R := univ) (g := g) (joined_monotone X L U)

/-- In an embedded window the reference law wires `T`, but the crossing between
`L` and `U` uses the ordinary window `X` on both sides of the comparison. -/
theorem screenBound_of_window {X : Network W E} {T : Set W} {D : Set V} {f : W → V}
    {d : ℝ} {L U : Set W} (h : NetworkWindow X G T D f g) (hd : 1 ≤ d)
    (hout : Disjoint (I ∪ O) (univ.image g)) (hc : 0 < C)
    (hw : C⁻¹ ≤ chance (law (X.wireSet T) hd) (fun S ↦ ¬ X.Joined L U S)) :
    ScreenBound (G.fkMass (fun _ ↦ d) (d ^ 2)) I O
      (fun A ↦ ¬ X.Joined L U (restrict g A)) C := by
  have de : ‹DecidableEq F› = fun x y ↦ propDecidable (x = y) := Subsingleton.elim _ _
  subst de
  have hm := joined_monotone X L U
  exact screenBound_of_joint (μ := law G hd) (read := restrict g) hout hc hw
    (no_crossing_joint (read := restrict g) (h.sandwich hd hm (I ∪ O ⊆ ·)).2)

end StatMech.Tiles.Occupation
