module

public import StatMech.RandomCurrent.Magnetization
public import StatMech.RandomCurrent.PinBox

/-! Thermodynamic limit of the plus magnetization. Every fixed pointed box embeds
in a larger one once its observation site is sufficiently far from the boundary. -/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace StatMech.RandomCurrent.Box

variable {β K : ℝ}

/-- Both distances to each pair of opposite faces increase weakly. -/
theorem magnetization_le_of_margins (hβ : 0 ≤ β) {m n : ℕ} (x : Vertex m) (y : Vertex n)
    (h : ∀ i, (x i).val ≤ (y i).val ∧ m - (x i).val ≤ n - (y i).val) :
    magnetization β y ≤ magnetization β x := by
  let v := fun i ↦ (y i).val - (x i).val
  have hv : ∀ i, v i + m ≤ n := by
    intro i
    dsimp only [v]
    have := h i
    omega
  have heq : translate v hv x = y := by
    funext i
    exact Fin.ext (Nat.sub_add_cancel (h i).1)
  exact heq ▸ magnetization_translate_le v hv hβ x

theorem antitone_center (hβ : 0 ≤ β) : Antitone (fun n ↦ magnetization β (center n)) := by
  intro m n hmn
  apply magnetization_le_of_margins hβ
  intro i
  simp only [center]
  omega

/-- The limit is independent of the placement of the cube and of the choice of sites,
provided their distance from the boundary tends to infinity. -/
theorem tendsto_interior (hβ : 0 ≤ β) {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    (y : ∀ k, Vertex (n k))
    (h : ∀ m : ℕ, ∀ᶠ k in l, ∀ i, m ≤ (y k i).val ∧ (y k i).val + m < n k) :
    Tendsto (fun k ↦ magnetization β (y k)) l (𝓝 (spontaneous β)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · exact Eventually.of_forall fun k ↦ hb.trans_le (spontaneous_le hβ (y k))
  · obtain ⟨⟨m, x⟩, hx⟩ := exists_lt_of_ciInf_lt
      (f := fun p : PointedBox ↦ magnetization β p.2) hb
    filter_upwards [h m] with k hk
    refine (magnetization_le_of_margins hβ x (y k) ?_).trans_lt hx
    intro i
    have := hk i
    omega

theorem tendsto_center (hβ : 0 ≤ β) :
    Tendsto (fun n ↦ magnetization β (center n)) atTop (𝓝 (spontaneous β)) := by
  apply tendsto_interior hβ center
  intro m
  filter_upwards [eventually_ge_atTop m] with n hn
  intro i
  simp only [center]
  omega

/-- The positive-boundary magnetization at the center vanishes under the axial
free correlation estimate. -/
theorem tendsto_center_zero (hβ : 0 < β) (hK : 0 ≤ K) (hir : AxisBound β K) :
    Tendsto (fun n ↦ magnetization β (center n)) atTop (𝓝 0) := by
  rw [← spontaneous_eq_zero hβ hK hir]
  exact tendsto_center hβ.le

end StatMech.RandomCurrent.Box
