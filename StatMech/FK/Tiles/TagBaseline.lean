module

public import StatMech.FK.Tiles.Mirror
public import StatMech.FK.Tiles.Regular

/-!
# An additive baseline for reflected diagrams

The base of a flag away from the walls does not affect any arrow weight. Such flags can carry
real tags through cuts and reflections. Their sum gives a common baseline for the stencil and
obeys the cut identity on every even torus. Identifying tags with feature costs and bounding the
partition functions are separate steps.
-/
@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles

variable {M : ℕ}

namespace Diagram

/-- Set the tags away from the walls, leaving every wall base unchanged. -/
def retag (D : Diagram M) (t : Flag M → ℝ) : Diagram M :=
  { D with base := fun f ↦ if D.wall f then D.base f else t f }

variable (D : Diagram M) (t : Flag M → ℝ)

theorem mark_retag (lam : ℝ) (v : Tile M) (l : List ℤ) (a : ℤ) :
    (D.retag t).mark lam v l a = (D.mark lam v l a).retag t := rfl

/-- Only the bases of wall flags occur in the regularity conditions. -/
theorem Regular.retag {D : Diagram M} {r : ℕ} (hD : D.Regular r) (t : Flag M → ℝ) :
    (D.retag t).Regular r := by
  refine { hD with flat := ?_, tip := ?_ }
  · intro f hf hg hm
    change D.wall f = true at hf
    change D.wall (along f 1) = true at hg
    simpa only [Diagram.retag, hf, hg, ite_true] using hD.flat f hf hg hm
  · intro f hf ht
    change D.wall f = true at hf
    simpa only [Diagram.retag, hD.wall_opp, hf, ite_true] using hD.tip f hf ht

variable [NeZero M]

/-- Retagging leaves the entire sum over arrows unchanged. -/
theorem value_retag (lam : ℝ) : (D.retag t).value lam = D.value lam := by
  have hs : (D.retag t).sideWeight lam = D.sideWeight lam := by
    funext f b
    cases hf : D.wall f <;> simp only [sideWeight, phase, retag, hf, Bool.false_eq_true,
      ite_true, ite_false]
    rfl
  rw [value, value, hs]
  rfl

theorem stencil_retag (lam : ℝ) (v : Tile M) (l m : List ℤ) (a : Fin 2 → ℤ) (b : ℤ) :
    (D.retag t).stencil lam v l m a b = D.stencil lam v l m a b := by
  simp only [stencil, twoPaths, mark_retag, value_retag]

/-- A constant offset plus the sum of the tags on all flags away from the walls. -/
def tagCost (b : ℝ) (D : Diagram M) : ℝ := b + ∑ f, if D.wall f then 0 else D.base f

theorem tagCost_retag (b : ℝ) :
    tagCost b (D.retag t) = b + ∑ f, if D.wall f then 0 else t f := by
  refine congrArg (b + ·) (sum_congr rfl fun f _ ↦ ?_)
  cases hf : D.wall f <;> simp [retag, hf]

theorem tagCost_mark (c lam : ℝ) (v : Tile M) (l : List ℤ) (a : ℤ) :
    tagCost c (D.mark lam v l a) = tagCost c D := rfl

/-- All eight terms have the same baseline, regardless of the paths or marked steps. -/
theorem tagCost_stencil (c : ℝ) {lam : ℝ} {v : Tile M} {l m : List ℤ} {a : Fin 2 → ℤ} {b : ℤ}
    (p : ℂ × Diagram M) (hp : p ∈ D.stencilTerms lam v l m a b) :
    tagCost c p.2 = tagCost c D := by
  simp only [stencilTerms, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
  rfl

variable (b : ℝ) (axis : Bool) (k : ZMod M)

private theorem tagCost_swap (A B C E : Diagram M) :
    tagCost b (join axis k A B) + tagCost b (join axis k C E) =
      tagCost b (join axis k A E) + tagCost b (join axis k C B) := by
  unfold tagCost
  rw [add_add_add_comm, add_add_add_comm b _ b, ← sum_add_distrib, ← sum_add_distrib]
  refine congrArg (b + b + ·) (sum_congr rfl fun f _ ↦ ?_)
  by_cases hf : Half axis k f.1 <;> simp [join, hf, add_comm]

/-- Exact conservation in the two children of a cut, without a clearance assumption. -/
theorem tagCost_cut (heven : Even M) (A₁ A₂ B₁ B₂ : Diagram M) :
    tagCost b (join axis k A₁ (A₂.reflect axis k)) +
      tagCost b (join axis k (B₁.reflect axis k) B₂) =
      tagCost b (join axis k A₁ B₁) + tagCost b (join axis k A₂ B₂) := by
  rw [tagCost_swap b axis k A₁ _ _ _, tagCost_swap b axis k A₁ B₁ A₂ B₂]
  refine congrArg (_ + ·) (congrArg (b + ·) ?_)
  let e : Flag M ≃ Flag M :=
    ⟨mirror axis k, mirror axis k, mirror_mirror axis k, mirror_mirror axis k⟩
  refine Fintype.sum_equiv e _ _ fun f ↦ ?_
  have hm : Half axis k (e f).1 ↔ ¬Half axis k f.1 := by
    change Half axis k (mirror axis k f).1 ↔ _
    rw [mirror_eq]
    exact half_mirrorTile heven axis k f.1
  by_cases hf : Half axis k f.1 <;> simp [join, reflect, hm, hf] <;> rfl

end Diagram
end StatMech.Tiles
