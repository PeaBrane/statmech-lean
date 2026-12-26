module

public import StatMech.FK.Tiles.ScreenBound
public import StatMech.FK.Tiles.ScreenHub
public import StatMech.FK.Tiles.SlitEndpoints
public import StatMech.FK.Tiles.LeafAssembly

/-!
# Terminal tests in the coordinates of the physical slits

Keep the probability law on the original network. At a bank the path
test may detach a common vertex. The two products below range over the
actual terminal intervals, including both ends of every surviving slit.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace StatMech.Tiles
namespace Occupation

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

/-- Either ordinary separation or separation after cutting the incidences
at a single vertex. In both cases the same four masses are compared. -/
def Barrier (H : Network V E) (v : E → ℝ) (q : ℝ) (I O : Finset E) (C : ℝ) : Prop :=
  ScreenBound (H.fkMass v q) I O (screened H I O) C ∨
    ∃ z, ScreenBound (H.fkMass v q) I O (screened (detach H z) I O) C

theorem Barrier.split {H : Network V E} {v : E → ℝ} {q C : ℝ} {I O : Finset E}
    (h : Barrier H v q I O C) :
    ∃ key good, Split (H.fkMass v q) I O key good ∧ ScreenBound (H.fkMass v q) I O good C := by
  rcases h with direct | ⟨z, via⟩
  · exact ⟨_, _, split_of_cut H I O (fun _ _ cut ↦ cut_factor v q cut), direct⟩
  exact ⟨_, _, split_detach H v q z I O, via⟩

end Occupation

namespace Diagram
open Occupation

variable {M : ℕ} [NeZero M] {E D : Diagram M} {cap : Flag M → Flag M}
  {lam C L δ P Q : ℝ} {G : ℝ → ℝ} {T F : Flag M → ℝ} {S B J r : ℕ}
  {R : Finset (WallInterval M)} {a : WallInterval M → SlitCopy M}

/-- Remaining local estimates for a regular term. There is no choice of an
origin assignment or of a new weight at the terminal stage. -/
structure LeafEvents (D : Diagram M) (lam C L δ P Q : ℝ) (G : ℝ → ℝ) (T F : Flag M → ℝ)
    (S B J r : ℕ) (R : Finset (WallInterval M)) (a : WallInterval M → SlitCopy M)
    (regular : D.Regular r) (cap : Flag M → Flag M) : Prop where
  caps : D.Caps cap
  siteCount : D.sites.card + 1 ≤ S
  slitCount : 2 * R.card ≤ S
  shells : D.LeafShellTails lam cap (checker regular.even 0) r (leafShellRate lam S) C
  barrier : ∀ i ∈ D.sites, Barrier (D.network cap (checker regular.even 0))
    (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) (D.siteSupport r i) (siteBox r i)ᶜ (exp L)
  passage : ∀ centers : Fin J → Tile M,
    (∀ f, D.wall f ∨ D.string f ≠ 0 → ∃ j, Near (B * r) (centers j) f.1) →
    ∀ i (k : ℕ), D.bondMean lam cap (checker regular.even 0)
      (fun τ ↦ if k ≤ D.patchCount (patchGrid B r centers i) τ then 1 else 0) ≤
      exp L * exp (-((PassageCover.rate lam δ (patchGridCount B J) + log 2) * k))
  mark : ∀ f, D.Mark f → D.bondMean lam cap (checker regular.even 0)
    (D.siteFactor lam r (.inl f)) ≤ exp (D.markCost lam P Q f + L)
  point : ∀ v, D.Point v → D.bondMean lam cap (checker regular.even 0)
    (D.siteFactor lam r (.inr v)) ≤ exp (G (D.charge v) + L)
  tip : D.bondMean lam cap (checker regular.even 0)
    (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤ (∏ s ∈ R, ∏ b, exp (T ((a s).tipOrigin s b))) * exp L
  fragment : D.fkSum lam cap (checker regular.even 0) univ 1 ≤
    (2 * cos lam) ^ D.loops cap (checker regular.even 0) *
      ((∏ s ∈ R, exp (F (a s).origin)) * exp L * (empty M).loopMass lam id 1)

/-- The terminal choice of cap is independent of the centers used for passage.
The prices and the count of tips follow from the transported census. -/
def LeafEvents.tests {xs : List (FeatureLog M)} {regular : D.Regular r}
    (h : LeafEvents D lam C L δ P Q G T F S B J r R a regular cap)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (z : CopyRecord E D G T F xs)
    (hc : z.Census r R a) : LeafTests E D lam C L δ P Q G T F S B J r cap where
  regular := regular
  caps := h.caps
  siteCount := h.siteCount
  tipCount := (hc.separated.counts hc.wall).1.trans_le h.slitCount
  shells := h.shells
  collar := regular.collar_of_screen h₀ h₁ fun i hi ↦ (h.barrier i hi).split
  passage := h.passage
  mark := h.mark
  point := h.point
  labels := xs
  copies := z
  tip := by rw [hc.tip_prices]; exact h.tip
  fragment := by rw [hc.fragment_prices]; exact h.fragment

end Diagram
end StatMech.Tiles
