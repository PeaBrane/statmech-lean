module

public import StatMech.FK.Tiles.Candidates
public import StatMech.FK.Tiles.Slab

/-!
# A common menu for two marker slabs

Choose the loss per cell before the two abscissa schedules. Their run depths determine
the minority cost and the number of end folds. One menu then works for both markers.
The real slab and counting conclusions concern the same cuts. Realizing the resulting
stages by lattice diagrams is a separate requirement.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles

open Fold Diagram

/-- Data for one marker in the orientation with the first cut to its right. The half-period
`H`, right clearance, left support allowance `B`, residue width, primary gap radius and
slack in the wall-free interval may all depend on the marker. -/
structure SlabCell where
  H : ℝ
  right : ℝ
  B : ℝ
  width : ℝ
  gap : ℝ
  slack : ℝ
  height_pos : 0 < H
  right_pos : 0 < right
  support : 0 ≤ B
  width_pos : 0 < width
  fits : width < gap
  slack_pos : 0 < slack

/-- The number of abscissa folds, required run depth and slab radius are uniform in the
marker abscissa `x₀` and wall residue `X`. The cuts themselves can depend on both. -/
structure SlabSchedule (C : SlabCell) (η : ℝ) where
  n : ℕ
  depth : ℕ
  δ : ℝ
  n_pos : 0 < n
  depth_pos : 0 < depth
  radius_pos : 0 < δ
  radius_le : δ ≤ C.slack
  cuts : ℝ → ℝ → List ℝ
  length : ∀ x₀ X, (cuts x₀ X).length = n
  tail : ∀ x₀ X, ∃ m, RightCuts x₀ C.H C.right (cuts x₀ X) m ∧
    ∃ j : ℤ, m + x₀ = 2 * (X - C.H) + j * (2 * C.H)
  misses : ∀ x₀ X, failedFraction (X - C.H) C.H C.width x₀ (cuts x₀ X) < η / 4
  clear : ∀ x₀ X (walls : Set ℝ), (∀ x ∈ walls, ∃ j : ℤ, x = X + j * (2 * C.H)) →
    (∀ x ∈ walls, x ∉ Set.Icc (x₀ - C.H - C.slack) (x₀ + C.right + C.slack)) →
    ClearSlabs x₀ X C.H C.B C.width C.gap δ (cuts x₀ X) depth walls

private theorem exists_slab_schedule (C : SlabCell) {η : ℝ} (hη : 0 < η) :
    Nonempty (SlabSchedule C η) := by
  obtain ⟨n, t, δ, hn, ht, hδ, hδ', hs⟩ :=
    exists_slab_template C.H C.right C.B C.width C.gap (η / 4) C.slack
      C.height_pos C.right_pos C.support C.width_pos C.fits (by positivity) C.slack_pos
  choose cuts m h using hs
  refine ⟨⟨n, t, δ, hn, ht, hδ, hδ', cuts, fun x₀ X ↦ (h x₀ X).1,
    fun x₀ X ↦ ⟨m x₀ X, (h x₀ X).2.1, (h x₀ X).2.2.1⟩, ?_, fun x₀ X ↦ (h x₀ X).2.2.2.2⟩⟩
  intro x₀ X
  have hm := (h x₀ X).2.2.2.1
  simp only [length_abscissas, Nat.cast_pow, Nat.cast_ofNat] at hm
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (cuts x₀ X).length)).mpr hm

variable {α : Type*} {f g : α → Bool} {w : List α} {ρ c₀ η : ℝ} {C : Bool → SlabCell}

/-- The common run depth `k` controls which centers are deep. The extra `d` end folds
control the loss near the ends. The median depth in `Design` is chosen separately, after
the inventory bound `b`. The terminal rate estimate holds for every word. -/
structure SlabPlan (f g : α → Bool) (w : List α) (ρ c₀ η : ℝ) (C : Bool → SlabCell) where
  schedule : ∀ i, SlabSchedule (C i) η
  k : ℕ
  run : k = max (schedule true).depth (schedule false).depth
  d : ℕ
  ends : 2 * k / (2 : ℝ) ^ d ≤ η / 4
  jobs : List (Request α)
  design : ∀ H b, ∃ a : Design f g w ρ (runCost k) c₀ H b, a.η = η ∧ a.jobs = jobs
  bound : ∀ i x₀ X (u : List α),
    rate f g ρ u - runCost k * twoLoss f g u - η * u.length ≤
      candidateRate f g ρ (failedFraction (X - (C i).H) (C i).H (C i).width x₀
        ((schedule i).cuts x₀ X)) k d u

/-- For disjoint markers occurring once each, choose the per-cell error independently
of the real cell data. After fixing those data, choose two schedules and a single menu
before setting any inventory bound, mesh or torus size. -/
theorem exists_slab_plan (hfg : ∀ a, f a = true → g a = false)
    (hf : marked f w = 1) (hg : marked g w = 1) (hρ : |ρ| ≤ 1) (hc₀ : 0 < c₀) :
    ∃ η > 0, ∀ C : Bool → SlabCell, Nonempty (SlabPlan f g w ρ c₀ η C) := by
  obtain ⟨η, hη, plan⟩ := exists_design hfg hf hg ρ hc₀
  refine ⟨η, hη, fun C ↦ ?_⟩
  let S := fun i ↦ Classical.choice (exists_slab_schedule (C i) hη)
  let k := max (S true).depth (S false).depth
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (2 * (k : ℝ) / (η / 4)) one_lt_two
  have hend : 2 * k / (2 : ℝ) ^ d ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity), mul_comm (η / 4)]
    exact ((div_lt_iff₀ (by positivity : 0 < η / 4)).mp hd).le
  obtain ⟨jobs, hj⟩ := plan (runCost k) (by unfold runCost; positivity)
  refine ⟨⟨S, k, rfl, d, hend, jobs, hj, ?_⟩⟩
  intro i x₀ X u
  exact candidateRate_ge u hfg hρ hend (by unfold failedFraction; positivity)
    ((S i).misses x₀ X).le

namespace SlabPlan

variable (p : SlabPlan f g w ρ c₀ η C)

/-- The same deep-run test suffices for either marker. -/
theorem depth_le (i : Bool) : (p.schedule i).depth ≤ p.k := by
  rw [p.run]
  cases i
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- The clear slab for either schedule stays within the common run depth. -/
theorem clear (i : Bool) (x₀ X : ℝ) (walls : Set ℝ)
    (hw : ∀ x ∈ walls, ∃ j : ℤ, x = X + j * (2 * (C i).H))
    (hc : ∀ x ∈ walls, x ∉ Set.Icc (x₀ - (C i).H - (C i).slack)
      (x₀ + (C i).right + (C i).slack)) :
    ClearSlabs x₀ X (C i).H (C i).B (C i).width (C i).gap (p.schedule i).δ
      ((p.schedule i).cuts x₀ X) p.k walls := by
  intro a ha hi l c b y Y hm hl a' b' s t ha' hb' hst x hx hB
  obtain ⟨ht, hz⟩ := (p.schedule i).clear x₀ X walls hw hc
    a ha hi l c b y Y hm hl a' b' s t ha' hb' hst x hx hB
  exact ⟨ht.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (p.depth_le i))
    (C i).height_pos.le), hz⟩

/-- A bound for the end and abscissa folds together, valid for either marker. -/
def stageBound : ℕ := p.d + max (p.schedule true).n (p.schedule false).n

/-- For a terminal request it remains to realize a stage with the actual candidate count.
The positive depth, common upper bound and rate inequality in `Permit` then follow. -/
theorem permit {M r H : ℕ} [NeZero M] {hist : List Bool} {u : List α}
    {atWord : List Bool → List α → Comb M → Prop} {atStage : ℕ → Comb M → ℝ → Prop}
    (hH : p.stageBound ≤ H)
    (stage : ∀ N, atWord hist u N → ∃ i x₀ X, atStage (p.d + (p.schedule i).n) N
      (candidateRate f g ρ (failedFraction (X - (C i).H) (C i).H (C i).width x₀
        ((p.schedule i).cuts x₀ X)) p.k p.d u)) :
    Permit r H f g ρ (runCost p.k) η atWord atStage (hist, u, none) := by
  intro N hN
  obtain ⟨i, x₀, X, hs⟩ := stage N hN
  refine ⟨_, _, ?_, le_trans ?_ hH, hs, p.bound i x₀ X u⟩
  · exact Nat.add_pos_right p.d (p.schedule i).n_pos
  apply Nat.add_le_add_left
  cases i
  · exact le_max_right _ _
  · exact le_max_left _ _

end SlabPlan
end StatMech.Tiles
