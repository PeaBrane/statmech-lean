module

public import StatMech.FK.Tiles.Menu
public import StatMech.FK.Tiles.StencilCut

/-!
# Local rules sufficient for (I7)

The word and the rate budget fix a finite set of cut requests. After the depth of the last
folds and an inventory bound are known we choose a common depth for median extractions and
a common leaf bound. None depends on the mesh or the size of the torus.

`Design.extraction` assembles the scheme, including both logarithmic rates, from local
geometric and analytic data. It does not assert that the lattice realizes those data.
-/

@[expose] public section
noncomputable section
open Real
namespace StatMech.Tiles

namespace Diagram

/-- A clear cut of the eight original summands is an available axis step. -/
theorem stencil_axis {M r : ℕ} {axis : Bool} {k : ZMod M} {v : Tile M} {l m : List ℤ}
    {a : Fin 2 → ℤ} {b : ℤ} {lam : ℝ} {D : Diagram M}
    (hc : ∀ p ∈ D.stencilTerms lam v l m a b, p.2.Clear r axis k) :
    ∃ L R, Axis r (D.stencilTerms lam v l m a b) L R := by
  obtain ⟨A, B, hN, hk, hA, hB⟩ := stencil_cut hc
  exact ⟨_, _, .cut axis k hN hk hA hB⟩

end Diagram

open Diagram Fold

/-- High and low rates for the two types of insertion. -/
def insertion (ρ : ℝ) (high : Bool) : ℝ := if high then 1 + ρ else 1 - ρ

theorem insertion_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (a : Bool) : insertion ρ a ≤ 2 := by
  obtain ⟨hp, hm⟩ := abs_le.mp hρ
  unfold insertion
  split <;> linarith

variable {α : Type*}

/-- First choose the expected error and the preliminary word cuts, then the maximum number
of additional folds and the inventory bound, and finally the median depth. -/
structure Design (f g : α → Bool) (w : List α) (ρ κ c₀ : ℝ) (H b : ℕ) where
  η : ℝ
  pos : 0 < η
  x : ℝ
  s : ℕ
  jobs : List (Request α)
  menu : Menu f g [] w x s jobs
  gain : 2 - c₀ / 4 ≤ rate f g ρ w - κ * x - η * w.length
  d : ℕ
  depth : 2 * b * residual b d ≤ c₀ / 4

variable {f g : α → Bool} {w : List α} {ρ κ c₀ : ℝ} {H b : ℕ}

/-- The error per cell can be fixed before the run length (which sets `κ`).
All requests can then be fixed before `H,b`, allowing both to depend on the finite plan. -/
theorem exists_design (hfg : ∀ a, f a = true → g a = false)
    (hf : marked f w = 1) (hg : marked g w = 1)
    (ρ : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ η > 0, ∀ κ : ℝ, 0 ≤ κ → ∃ jobs, ∀ H b,
      ∃ a : Design f g w ρ κ c₀ H b, a.η = η ∧ a.jobs = jobs := by
  obtain ⟨η, hη, choose⟩ := exists_menu hfg hf hg ρ hc₀
  refine ⟨η, hη, fun κ hκ ↦ ?_⟩
  obtain ⟨x, s, jobs, q, hq⟩ := choose κ hκ
  refine ⟨jobs, fun H b ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_depth b hc₀
  exact ⟨⟨η, hη, x, s, jobs, q, hq, d, hd⟩, rfl, rfl⟩

namespace Design

variable (a : Design f g w ρ κ c₀ H b)

/-- Bound on the number of terminal combinations. -/
def size : ℕ := 2 ^ (a.s + H + a.d)

variable {M : ℕ} {r n : ℕ} {N : Comb M} {C : ℝ}
  {Ext : Comb M → ℝ → Comb M → Comb M → Prop}

/-- Local rules on configurations carrying a word, then an abscissa schedule, then an
ordered inventory of favorable high and low insertions. The empty side of a whole-word
or abscissa fold must also be an admissible configuration. -/
structure Realization (r : ℕ) (N : Comb M) (live : ℕ → Comb M → List Bool → Prop) where
  atWord : List Bool → List α → Comb M → Prop
  atStage : ℕ → Comb M → ℝ → Prop
  start : atWord [] w N
  cuts : ∀ j ∈ a.jobs, Permit r H f g ρ κ a.η atWord atStage j
  last : FinalFolds r b a.d (Inventory.totals (insertion ρ) live) atStage

variable {a} {live : ℕ → Comb M → List Bool → Prop}

/-- **The quantitative scheme in (I7).** Only the median pivot needs a local extraction
rule. Both the leaf estimate and the small-cost rule concern the same live diagrams.
In particular no estimate is requested at leaves of an unrelated scheme. -/
theorem extraction {K : ℝ} {J : ℕ} {ok : Comb M → Prop}
    (z : a.Realization r N live) (hρ : |ρ| ≤ 1)
    (hJ : a.size ≤ J) (hC : 0 ≤ C) (hK : b * C ≤ K)
    (stop : ∀ {d N s}, live d N s → d = 0 ∨ s = [] → ok N)
    (step : ∀ {d N xs c ys}, live (d + 1) N (xs ++ c :: ys) →
      xs.length = (xs ++ c :: ys).length / 2 →
      ∃ e L R, Ext N e L R ∧ live d L (xs ++ xs.reverse) ∧ live d R (ys.reverse ++ ys) ∧
        e ≤ C - insertion ρ c * log n) :
    ∃ e L, Scheme r Ext N e L ∧ 1 < L.length ∧ L.length ≤ J ∧
      e ≤ -(2 - c₀ / 2) * log n + K ∧ ∀ q ∈ L, ok q.2 := by
  obtain ⟨t, u, q, ht, ht', hu⟩ := template_of_menu a.menu z.last z.cuts z.start
  have hs : 2 ^ (t + a.d) ≤ a.size :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right ht' _)
  exact q.extraction ht (hs.trans hJ) (a.gain.trans hu) a.depth
    (Inventory.median (insertion_le hρ) stop step) hC hK

end Design
end StatMech.Tiles
