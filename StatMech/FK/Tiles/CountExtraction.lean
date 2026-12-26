module

public import StatMech.FK.Tiles.CountFolds
public import StatMech.FK.Tiles.CountMedian
public import StatMech.FK.Tiles.CountMenu

/-!
# Simultaneous extraction of both markers

Keep the pivot type at every step. A common lower bound for all test parameters gives
the two count guarantees of the finite template lemma and the actual estimate of (I7)
for the very same scheme. There is no division by either marker's physical exponent.
-/

@[expose] public section
noncomputable section
open Real
namespace StatMech.Tiles.Design

open Diagram Fold

variable {α : Type*} {f g : α → Bool} {w : List α} {ρ κ c₀ : ℝ} {H b : ℕ}
  (a : Design f g w ρ κ c₀ H b) {M : ℕ}

/-- The marker labels are tied to the initial word and tracked through each local fold. -/
structure Labeled (r : ℕ) (N : Comb M) (live : ℕ → Comb M → List Bool → Prop) where
  high : marked f w = 1
  low : marked g w = 1
  apart : ∀ x, f x = true → g x = false
  atWord : List Bool → List α → Comb M → Prop
  atStage : ℕ → Comb M → (ℝ → ℝ) → Prop
  start : atWord [] w N
  cuts : ∀ j ∈ a.jobs, CountPermit r H f g κ a.η atWord atStage j
  last : LastFolds r b a.d live atStage

variable {a} {r n J : ℕ} {C K : ℝ} {N : Comb M} {ok : Comb M → Prop}
  {live : ℕ → Comb M → List Bool → Prop}
  {step : Bool → Comb M → ℝ → Comb M → Comb M → Prop}
  {Ext : Comb M → ℝ → Comb M → Comb M → Prop}

/-- Evaluate at ±1 to isolate the two counts. Evaluate at ρ to pay for the same tree. -/
theorem counted_extraction (z : a.Labeled r N live) (hρ : |ρ| ≤ 1)
    (hJ : a.size ≤ J) (hC : 0 ≤ C) (hK : b * C ≤ K)
    (stop : ∀ {d N s}, live d N s → d = 0 ∨ s = [] → ok N)
    (go : ∀ {d N xs c ys}, live (d + 1) N (xs ++ c :: ys) →
      xs.length = (xs ++ c :: ys).length / 2 →
      ∃ e L R, step c N e L R ∧ live d L (xs ++ xs.reverse) ∧ live d R (ys.reverse ++ ys))
    (cost : ∀ {c N e A B}, step c N e A B → Ext N e A B ∧ e ≤ C - insertion ρ c * log n) :
    ∃ e L u, Tally r step N e L u ∧ Scheme r Ext N e L ∧
      1 - c₀ / 4 ≤ u 1 / 2 ∧ 1 - c₀ / 4 ≤ u (-1) / 2 ∧
      1 < L.length ∧ L.length ≤ J ∧ e ≤ -(2 - c₀ / 2) * log n + K ∧ ∀ q ∈ L, ok q.2 := by
  obtain ⟨e, L, u, q, hl, hj, hb, hu, ho⟩ :=
    count_of_menu (b := b) (d := a.d) (step := step) (ok := ok) (atStage := z.atStage)
      a.menu (fun hz ↦ z.last.tally
        (fun ht hk ↦ count_median (live := live) (step := step) (ok := ok) stop go ht hk) hz)
      z.cuts z.start
  have hr (t : ℝ) : rate f g t w = 2 := by rw [rate, z.high, z.low]; ring
  have bound (t : ℝ) (ht : |t| ≤ 1) : 2 - c₀ / 2 ≤ u t := by
    linarith only [hu t ht, a.depth, a.gain, hr ρ, hr t]
  obtain ⟨hs, he⟩ := q.scheme cost
  refine ⟨e, L, u, q, hs, by linarith only [bound 1 (by norm_num)],
    by linarith only [bound (-1) (by norm_num)], hl, hj.trans hJ, he.trans ?_, ho⟩
  linarith only [hK, mul_le_mul_of_nonneg_right hb hC,
    mul_le_mul_of_nonneg_right (bound ρ hρ) (log_natCast_nonneg n)]

end StatMech.Tiles.Design
