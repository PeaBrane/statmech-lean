module

public import StatMech.FK.Tiles.CandidateLabels
public import StatMech.FK.Tiles.PlacedBand
public import StatMech.FK.Tiles.BoxFrame
public import StatMech.FK.Tiles.ProjectedCopies

/-!
# From a placed slab schedule to the joint inputs

Fix the design, including both depth bounds and the leaf budget, before receiving a mesh.
At each terminal word take the actual Cartesian grid of good columns and deep centres.
The local diagonal rule is on projected configurations. No bound on the rate, length
or ordering of the child inventories is required of the placement.
-/

@[expose] public section
noncomputable section

open Real
namespace StatMech.Tiles.SlabPlan

open Fold Diagram Inventory

variable {α : Type*} {f g : α → Bool} {w : List α} {ρ c₀ η : ℝ} {C : Bool → SlabCell}
  (p : SlabPlan f g w ρ c₀ η C)

/-- The design is independent of the mesh, torus and ordering of the inventories. -/
def fixed : Design f g w ρ (runCost p.k) c₀ p.stageBound p.inventoryBound :=
  (p.design p.stageBound p.inventoryBound).choose

theorem fixed_spec : p.fixed.η = η ∧ p.fixed.jobs = p.jobs :=
  (p.design p.stageBound p.inventoryBound).choose_spec

variable {M : ℕ} {r : ℕ} {N : Comb M} {live : ℕ → Comb M → List Bool → Prop}

/-- A placement of the requested interior seams and terminal runs. The terminal words
can use different displacements and either of the two schedules. -/
structure Placed (r : ℕ) (N : Comb M) (live : ℕ → Comb M → List Bool → Prop) where
  high : marked f w = 1
  low : marked g w = 1
  apart : ∀ x, f x = true → g x = false
  root : BoxFrame M
  start : root.terms = N
  seam : List Bool → BoxFrame.Seam M
  split : ∀ {h u j}, (h, u, some j) ∈ p.jobs → (root.node seam h).Clear r (seam h)
  finish : ∀ {h u}, (h, u, none) ∈ p.jobs → ∃ i x₀ X xs, ∃ cs : List (BoxFrame.Seam M × Bool),
    CandidateLabels f g (X - (C i).H) (C i).H (C i).width x₀ ((p.schedule i).cuts x₀ X)
      p.k p.d u xs ∧ cs.length = p.d + (p.schedule i).n ∧
      BoxFrame.Free r (fun R ↦ live p.fixed.d R []) (root.node seam h) cs ∧
      live p.fixed.d ((root.node seam h).follow cs).terms xs

variable {p}

/-- The terminal rates, the uniform inventory bound and all stage rules follow together. -/
def Placed.labeled (z : p.Placed r N live) : p.fixed.Labeled r N live where
  high := z.high
  low := z.low
  apart := z.apart
  atWord := fun h _ S ↦ (z.root.node z.seam h).terms = S
  atStage := TerminalRun.stage r p.inventoryBound p.fixed.d live
  start := z.start
  last := TerminalRun.last
  cuts := by
    rw [p.fixed_spec.1, p.fixed_spec.2]
    rintro ⟨h, u, _ | j⟩ hj S hs
    · obtain ⟨i, x₀, X, xs, cs, hxs, hcs, hfree, he⟩ := z.finish hj
      have hrun := BoxFrame.terminal (live := live) hfree he
      change (z.root.node z.seam h).terms = S at hs
      rw [hcs, hs] at hrun
      have hpos := Nat.add_pos_right p.d (p.schedule i).n_pos
      have hle : p.d + (p.schedule i).n ≤ p.stageBound := by
        unfold stageBound
        cases i <;> omega
      have hlen := hxs.length_le
      have hcost := hxs.cost_ge z.apart p.ends ((p.schedule i).misses x₀ X).le
      rw [(p.schedule i).length] at hlen hcost
      exact ⟨_, _, hpos, hle,
        ⟨xs, hlen.trans (p.copies_le hj hle), hrun, fun _ ↦ rfl⟩, hcost⟩
    · change (z.root.node z.seam h).terms = S at hs
      subst S
      exact ⟨_, _, (z.split hj).axis, rfl, rfl⟩

variable [NeZero M] {lam A δ K P Q : ℝ} {n : ℕ} {G : ℝ → ℝ}
  {Ext : Comb M → ℝ → Comb M → Comb M → Prop}

/-- Physical data in projection coordinates. The norm rule must realize the reflected
exterior configurations. Only the initial placement has to establish spacing and order. -/
structure ProjectedData (p : SlabPlan f g w ρ c₀ η C) (lam A δ K : ℝ) (n r : ℕ)
    (P Q : ℝ) (G : ℝ → ℝ) (N : Comb M) (Ext : Comb M → ℝ → Comb M → Comb M → Prop) where
  gap : ℝ
  width : ℝ
  pos : 0 < width
  small : width ≤ gap / 4
  realizes : ℕ → Comb M → Projected → Prop
  placed : p.Placed r N (Projected.live realizes gap)
  overhead : ℝ
  nonneg : 0 ≤ overhead
  cost : p.inventoryBound * overhead ≤ K
  B : ℕ
  T : ℕ
  radius : 8 ≤ r
  room : T * 2 ^ (p.fixed.size - 1) * (2 * (B * r) + 1) < M
  support : BoxSupported (B * r) T N
  growth : BoxGrowth (B * r) Ext
  stop : ∀ {d S U}, realizes d S U → U.Safe gap → d = 0 ∨ U.copies = [] →
    AtLeaf lam A δ K n r P Q G B (T * 2 ^ (p.fixed.size - 1)) S
  step : Projected.Rule realizes gap width fun c S e L R ↦
    Ext S e L R ∧ e ≤ overhead - insertion ρ c * log n
  band : ∀ S e L R, Ext S e L R → PlacedBand r S L R

/-- Construct the simultaneous local data used in the finite-volume theorem. -/
def ProjectedData.rules (z : p.ProjectedData lam A δ K n r P Q G N Ext) :
    p.fixed.Local lam A δ K n r P Q G N Ext where
  live := Projected.live z.realizes z.gap
  cuts := z.placed.labeled
  C := z.overhead
  nonneg := z.nonneg
  cost := z.cost
  B := z.B
  T := z.T
  radius := z.radius
  room := z.room
  support := z.support
  growth := z.growth
  stop := by
    rintro d S s ⟨U, hu, hsafe, rfl⟩ he
    exact z.stop hu hsafe (by simpa using he)
  step := Projected.Rule.step (realizes := z.realizes) (Ext := Ext) z.step z.pos z.small
  band := fun S e L R he ↦ ((z.band S e L R he).wallBand lam).toBand

end StatMech.Tiles.SlabPlan
