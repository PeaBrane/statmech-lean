module

public import StatMech.FK.Tiles.JoinRegular

/-!
# The inputs of the power saving for mixed differences

What the proof in [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534) takes from the
preprint *Square-lattice FK interfaces and nested loops for `1 ≤ q < 4`*, for tile diagrams on a
torus. These are assumptions. They are not proved here.

* `Diagram.Scheme`: a tree of reflections at cuts and extractions.
* `Diagram.LeafInputs`: the assumptions for one leaf, (I1) to (I4).
* `Diagram.Inputs`: the assumptions for the whole scheme, (I4) to (I7).
* `Diagram.Ready`: what the terms of a mixed difference satisfy, and the function itself does not.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable (lam : ℝ) (r : ℕ) (D : Diagram M)

/-- A scheme of reflections and extractions, with the total logarithm of the extraction factors and
the weighted leaves. `Ext N e N₁ N₂` stands for an extraction which replaces `N` by `N₁` and `N₂`
with the factor `exp e`. At a cut the coefficients of `N`, `A` and `B` have norm at most `1`. If
those of `N` do, then `A` and `B` can be chosen in this way, since one may multiply `A` by `t` and
`B` by `1 / t`. -/
inductive Scheme (Ext : Comb M → ℝ → Comb M → Comb M → Prop) :
    Comb M → ℝ → List (ℝ × Comb M) → Prop
  | leaf (N : Comb M) : Scheme Ext N 0 [(1, N)]
  | cut {N A B : Comb M} {e₁ e₂ : ℝ} {L₁ L₂ : List (ℝ × Comb M)} (axis : Bool) (k : ZMod M)
      (hN : N.Perm (A.join axis k B)) (hk : ∀ p ∈ N ++ A ++ B, p.2.Clear r axis k ∧ ‖p.1‖ ≤ 1)
      (hA : ∀ p ∈ A, ∀ q ∈ A, p.2.Agree r axis k q.2)
      (hB : ∀ p ∈ B, ∀ q ∈ B, p.2.Agree r axis k q.2)
      (h₁ : Scheme Ext (A.join axis k (A.reflect axis k)) e₁ L₁)
      (h₂ : Scheme Ext ((B.reflect axis k).join axis k B) e₂ L₂) :
      Scheme Ext N ((e₁ + e₂) / 2) ((L₁ ++ L₂).map fun p ↦ (p.1 / 2, p.2))
  | extract {N N₁ N₂ : Comb M} {e e₁ e₂ : ℝ} {L₁ L₂ : List (ℝ × Comb M)} (h : Ext N e N₁ N₂)
      (h₁ : Scheme Ext N₁ e₁ L₁) (h₂ : Scheme Ext N₂ e₂ L₂) :
      Scheme Ext N (e + (e₁ + e₂) / 2) ((L₁ ++ L₂).map fun p ↦ (p.1 / 2, p.2))

/-- The capped weight of a choice of switches, in units of the empty torus. -/
def capWeight (cap : Flag M → Flag M) (σ : Tile M → Bool) : ℝ :=
  switchWeight lam ^ (M ^ 2) * (2 * cos lam) ^ D.loops cap σ / ‖(empty M).value lam‖

/-- The capped mean of `g`. -/
def capMean (cap : Flag M → Flag M) (g : (Tile M → Bool) → ℝ) : ℝ :=
  (∑ σ, D.capWeight lam cap σ * g σ) / ∑ σ, D.capWeight lam cap σ

/-- The number of marks, counted on each bank, whose arcs have the weight `w` here and `w'` in the
mirror image. -/
def markCount (w w' : ℝ) : ℕ :=
  #{f | D.Mark f ∧ arcWeight lam (D.drop lam f) = w ∧ arcWeight lam (-D.drop lam f) = w'}

/-- The number of distant points with the charge `x`. -/
def pointCount (x : ℝ) : ℕ := #{v | D.Point v ∧ D.charge v = x}

/-- The mean cost of the arcs over a mark: `P` for the weight `0`, `Q` for the weight `√q`. -/
def markCost (P Q : ℝ) (f : Flag M) : ℝ :=
  if arcWeight lam (D.drop lam f) = 0 then P else if arcWeight lam (D.drop lam f) = 1 then 0 else Q

/-- **What is taken from the preprint for one leaf**, at the mesh `1 / n`. `β D` is the logarithm of
the baseline and `G x` that of `F_±` for a distant point with the charge `x`. The constant `K` does
not depend on `n`, and `δ` is a loss as small as one likes. -/
structure LeafInputs (A δ K : ℝ) (n : ℕ) (cap : Flag M → Flag M) (P Q : ℝ) (G : ℝ → ℝ)
    (β : Diagram M → ℝ) : Prop where
  /-- (I1) The local factors are almost independent. -/
  indep : D.capMean lam cap (D.localFactor lam r) ≤ exp K *
    (∏ f with D.Mark f,
      D.capMean lam cap fun σ ↦ arcWeight lam (D.drop lam f) ^ D.arcsOver r σ f) *
    D.capMean lam cap (fun σ ↦ (cos lam / sin lam) ^ D.arcsAtTips r σ) *
    ∏ v with D.Point v, D.capMean lam cap
      fun σ ↦ (|cos (lam + D.charge v)| / cos lam) ^ D.loopsAround r σ v
  /-- (I2) The number of large strands has exponential moments. -/
  large : D.capMean lam cap (fun σ ↦ (2 / sin lam) ^ (4 / δ * D.passages r σ)) ≤ exp K
  /-- (I3) One mark, on one bank. -/
  mark : ∀ f, D.Mark f → D.capMean lam cap
    (fun σ ↦ arcWeight lam (D.drop lam f) ^ D.arcsOver r σ f) ≤ exp (D.markCost lam P Q f + K)
  /-- (I3) One distant point. -/
  point : ∀ v, D.Point v → D.capMean lam cap
    (fun σ ↦ (|cos (lam + D.charge v)| / cos lam) ^ D.loopsAround r σ v) ≤ exp (G (D.charge v) + K)
  /-- (I3) Second moments grow at most like a power, and the costs are at most powers. -/
  square : D.capMean lam cap (fun σ ↦ D.localFactor lam r σ ^ 2) ≤ exp (A * log n + K)
  mark_ge : ∀ f, D.Mark f → -(A * log n + K) ≤ D.markCost lam P Q f
  point_ge : ∀ v, D.Point v → -(A * log n + K) ≤ G (D.charge v)
  tips_ge : exp (-(A * log n + K)) ≤
    D.capMean lam cap (fun σ ↦ (cos lam / sin lam) ^ D.arcsAtTips r σ)
  /-- (I4) The partition function, with the tips and the original weights of the distant points. -/
  baseline : (∑ σ, D.capWeight lam cap σ) *
    D.capMean lam cap (fun σ ↦ (cos lam / sin lam) ^ D.arcsAtTips r σ) *
    exp (∑ v with D.Point v, G |D.charge v|) ≤ exp (β D + K)

/-- **What is taken from the preprint for the whole scheme.** `D₀` is the diagram without marked
steps, `N` the terms to be estimated, `B` the normalisation, and `J` bounds the size of the
scheme. -/
structure Inputs (lam c₀ A δ K : ℝ) (J n r : ℕ) (D₀ : Diagram M) (N : Comb M)
    (Ext : Comb M → ℝ → Comb M → Comb M → Prop) (P Q : ℝ) (G : ℝ → ℝ) (β : Diagram M → ℝ)
    (B : ℝ) : Prop where
  /-- (I6) An extraction, with the high rate or the low one in `e`. -/
  extract : ∀ N e N₁ N₂, Ext N e N₁ N₂ →
    ‖Comb.value lam N‖ ^ 2 ≤ exp (2 * e) * (‖Comb.value lam N₁‖ * ‖Comb.value lam N₂‖)
  /-- (I6) It removes a band without data and reflects the two sides. -/
  extract_regular : ∀ N e N₁ N₂, Ext N e N₁ N₂ → (∀ p ∈ N, p.2.Regular r ∧ ‖p.1‖ ≤ 1) →
    (∀ p ∈ N₁ ++ N₂, p.2.Regular r ∧ ‖p.1‖ ≤ 1) ∧ N₁.length ≤ N.length ^ 2 ∧
      N₂.length ≤ N.length ^ 2
  extract_copies : ∀ N e N₁ N₂, Ext N e N₁ N₂ → ∀ p ∈ N, ∀ p₁ ∈ N₁, ∀ p₂ ∈ N₂,
    β p₁.2 + β p₂.2 ≤ 2 * β p.2 + K ∧
    (∀ x, p₁.2.pointCount x + p₂.2.pointCount x = p.2.pointCount x + p.2.pointCount (-x) ∧
      p₁.2.pointCount (-x) = p₁.2.pointCount x ∧ p₂.2.pointCount (-x) = p₂.2.pointCount x) ∧
    ∀ w w', p₁.2.markCount lam w w' + p₂.2.markCount lam w w' =
        p.2.markCount lam w w' + p.2.markCount lam w' w ∧
      p₁.2.markCount lam w' w = p₁.2.markCount lam w w' ∧
      p₂.2.markCount lam w' w = p₂.2.markCount lam w w'
  /-- (I7) A scheme with at least one step extracts almost all copies of both markers. The inputs
  for one leaf are asked for the leaves of this scheme only. At each cut the coefficients of both
  parts have norm at most `1`. This is only a normalisation, since a factor `t` can be moved from
  one part to the other. -/
  scheme : ∃ e L, Scheme r Ext N e L ∧ 1 < L.length ∧ L.length ≤ J ∧
    e ≤ -(2 - c₀ / 2) * log n + K ∧ ∀ q ∈ L, ∀ p ∈ q.2, ∃ cap, p.2.Caps cap ∧
      p.2.LeafInputs lam r A δ K n cap P Q G β
  /-- (I4) The baselines of the two mirror images average to the baseline. -/
  baseline_cut : ∀ axis k, ∀ A₁ A₂ B₁ B₂ : Diagram M, (∀ D ∈ [A₁, A₂, B₁, B₂], D.Clear r axis k) →
    β (join axis k A₁ (A₂.reflect axis k)) + β (join axis k (B₁.reflect axis k) B₂) ≤
      β (join axis k A₁ B₁) + β (join axis k A₂ B₂) + K
  /-- (I4) and (I1): the lower bound (5.2) for the normalisation. -/
  normalisation : exp (β D₀) ≤ B * exp K
  /-- (I5) The arm at a mark, (3.4). -/
  arm : P ≤ -c₀ * log n + K
  /-- (I5) The inequality (3.6), without the corner costs, which are nonnegative. -/
  marks : 2 * P + 2 * Q ≤ δ * log n + K
  /-- (I5) The inequality (3.8) for both sets of distant points together. -/
  points : 2 * P + ∑ v with D₀.Point v, (G (-D₀.charge v) - G (D₀.charge v)) ≤ δ * log n + K

/-- The eight terms of a stencil are ready for the scheme. All marked steps are far from the walls
and from each other, and the strings at the marks are complete. The marks `p`, `b`, `d₀` and `c`
have two banks each, with the arc weights of an even copy. -/
def Ready (J r : ℕ) (D₀ : Diagram M) (N : Comb M) (β : Diagram M → ℝ) : Prop :=
  #{v | D₀.Point v} ≤ J ∧ (∀ v, D₀.Point v → 0 < D₀.charge v) ∧
  ∀ p ∈ N, p.2.Regular r ∧ β p.2 = β D₀ ∧ #{f | p.2.Mark f} = 8 ∧ p.2.markCount lam 1 0 = 6 ∧
    p.2.markCount lam 1 (2 * cos lam) = 2 ∧ ∀ x, p.2.pointCount x = D₀.pointCount x

end Diagram
end StatMech.Tiles
