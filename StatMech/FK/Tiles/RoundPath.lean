module

public import StatMech.FK.Tiles.RoundTree

/-!
# Rounding the retained end and column folds

All cuts of the terminal path keep the lower side. At any perturbed prefix we
check margins for the next cut, admissibility of the discarded child, and the
readout on the last frame. The actual integer choices and the string clearance
are conclusions.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram.BoxFrame

variable {M : ℕ} [NeZero M] {p : BoxFrame M} {F n r B : ℕ} {ε : ℝ}
  {empty : Comb M → Prop} {endAt : BoxFrame M → Prop}

/-- The continuing branch keeps the prefix, the discarded one the suffix. -/
def keep (M : ℕ) (a : Bool) (c : ℤ) : Seam M := (a, Diagram.Seam.key M true c)

/-- Every rounded coordinate is on the prescribed axis and the path uses
the chosen history (the positions are in spatial units). -/
def Follows (n : ℕ) (ε : ℝ) (targets : List (Bool × ℝ))
    (cs : List (Seam M × Bool)) : Prop :=
  List.Forall₂ (fun a s ↦ ∃ c : ℤ, |(c : ℝ) / n - a.2| ≤ ε ∧
    s = (keep M a.1 c, false)) targets cs

/-- Local geometric and leaf checks along the retained path. Only coordinates
avoiding the strings in the current frame need a continuation. -/
def Margins (r B n : ℕ) (ε : ℝ) (empty : Comb M → Prop) (endAt : BoxFrame M → Prop) :
    BoxFrame M → List (Bool × ℝ) → Prop
  | q, [] => endAt q
  | q, (a, x) :: xs => ∀ c : ℤ, |(c : ℝ) / n - x| ≤ ε →
      q.Clearance r B a c ∧ (q.Clear r (keep M a c) →
        empty (q.child (keep M a c) true).terms ∧
        Margins r B n ε empty endAt (q.child (keep M a c) false) xs)

/-- Integer seams for the entire prescribed path, starting from the actual
frame reached by the preliminary menu. -/
theorem round_path {xs : List (Bool × ℝ)} (he : Even M) (hn : 0 < n)
    (hF : ∀ a, (p.terms.stringLines a).card ≤ F)
    (hM : 2 ^ xs.length * F < M / 2)
    (mesh : ((2 ^ xs.length * F : ℕ) : ℝ) + 1 ≤ ε * n)
    (h : Margins r B n ε empty endAt p xs) :
    ∃ cs, Follows n ε xs cs ∧ p.Free r empty cs ∧ endAt (p.follow cs) := by
  induction xs generalizing p F with
  | nil => exact ⟨[], .nil, trivial, h⟩
  | cons head xs ih =>
    obtain ⟨a, x⟩ := head
    have le : F ≤ 2 ^ ((a, x) :: xs).length * F :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have hp : 0 < (n : ℝ) := by positivity
    have close (c : ℤ) (hc : |(c : ℝ) - x * n| ≤ (F : ℝ) + 1) :
        |(c : ℝ) / n - x| ≤ ε := by
      rw [div_sub' hp.ne', mul_comm (n : ℝ), abs_div, abs_of_pos hp, div_le_iff₀ hp]
      exact hc.trans ((add_le_add_left (Nat.cast_le.mpr le) 1).trans mesh)
    obtain ⟨c, hc, hs⟩ := round_clear he (x * n) (hF a) (le.trans_lt hM)
      (fun c hc ↦ (h c (close c hc)).1)
    obtain ⟨discard, next⟩ := (h c (close c hc)).2 (hs true)
    have hc' (b : Bool) : ((p.child (keep M a c) false).terms.stringLines b).card ≤ 2 * F :=
      (p.card_stringLines_child _ _ _).trans (Nat.mul_le_mul_left 2 (hF b))
    rw [List.length_cons, pow_succ, mul_assoc] at mesh hM
    obtain ⟨cs, hc₁, hc₂, hc₃⟩ := ih hc' hM mesh next
    exact ⟨(keep M a c, false) :: cs, .cons ⟨c, close c hc, rfl⟩ hc₁,
      ⟨hs true, discard, hc₂⟩, hc₃⟩

end StatMech.Tiles.Diagram.BoxFrame
