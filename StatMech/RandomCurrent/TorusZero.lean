module

public import StatMech.RandomCurrent.Magnetization
public import StatMech.RandomCurrent.TorusPin
public import StatMech.RandomCurrent.TorusTranslation

/-!
# Vanishing of the periodic zero mode

For ADCS (3.17), it suffices to know that the spontaneous magnetization is zero.
Fix an arbitrary finite pointed cube. Pinning bounds every correlation to its exterior by
the plus magnetization in that cube. The fraction of sites in the cube tends to zero.
-/
@[expose] public section
noncomputable section
open Filter Finset
open scoped Topology
namespace StatMech.RandomCurrent.Torus
open Box

variable {N m : ℕ} [NeZero N] {β : ℝ}

theorem zeroMode_nonneg (N : ℕ) [NeZero N] (hβ : 0 ≤ β) : 0 ≤ zeroMode N β := by
  unfold zeroMode
  refine div_nonneg (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_) (sq_nonneg _)
  exact corr_nonneg (net N) (J := coupling N β) (fun _ ↦ hβ) _

private theorem row_sum_bound (hβ : 0 ≤ β) (f : Vertex m → Vertex N) (x : Vertex m)
    (h : ∀ y, y ∉ Set.range f → two β (f x) y ≤ magnetization β x) :
    (∑ y, two β (f x) y) ≤ (N : ℝ) ^ 3 * magnetization β x + (m : ℝ) ^ 3 := by
  let B := univ.image f
  have hB : (B.card : ℝ) ≤ (m : ℝ) ^ 3 := by
    exact_mod_cast (show B.card ≤ m ^ 3 from card_image_le.trans_eq (by simp))
  calc
    _ ≤ ∑ y, (magnetization β x + if y ∈ B then (1 : ℝ) else 0) := by
      refine sum_le_sum fun y _ ↦ ?_
      split
      · exact (corr_le_one (net N) (J := coupling N β) (fun _ ↦ hβ) _).trans
          (le_add_of_nonneg_left (magnetization_nonneg hβ x))
      · rename_i hy
        rw [add_zero]
        exact h y (by simpa [B] using hy)
    _ = (N : ℝ) ^ 3 * magnetization β x + B.card := by
      rw [sum_add_distrib, ← sum_filter]
      simp
    _ ≤ _ := add_le_add_right hB _

/-- A volume ratio controls the error of replacing the zero mode by a plus box. -/
theorem zeroMode_le_magnetization_add (hβ : 0 ≤ β) (x : Vertex m) (hN : m + 2 ≤ N) :
    zeroMode N β ≤ magnetization β x + (m : ℝ) ^ 3 / (N : ℝ) ^ 3 := by
  let v : Fin 3 → ℕ := fun _ ↦ 1
  have hv : ∀ i, v i + m ≤ N := fun _ ↦ by dsimp [v]; omega
  let f := translate v hv
  have hpin := two_le_magnetization hβ f v (translate_val v hv)
    (fun _ ↦ ⟨by simp [v], by dsimp [v]; omega⟩) x
  have hpos : 0 < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) _
  rw [zeroMode_eq_row β (f x)]
  refine (div_le_div_of_nonneg_right (row_sum_bound hβ f x hpin) hpos.le).trans_eq ?_
  rw [add_div, mul_comm _ (magnetization β x), mul_div_cancel_right₀ _ hpos.ne']

/-- The conclusion holds along any family of tori whose side lengths tend to infinity. -/
theorem zeroMode_tendsto_of_tendsto {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    [∀ i, NeZero (n i)] (hn : Tendsto n l atTop)
    (hβ : 0 ≤ β) (hz : spontaneous β = 0) :
    Tendsto (fun i ↦ zeroMode (n i) β) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · exact Eventually.of_forall fun _ ↦ hb.trans_le (zeroMode_nonneg _ hβ)
  · obtain ⟨⟨m, x⟩, hx⟩ := exists_lt_of_ciInf_lt
      (f := fun p : PointedBox ↦ magnetization β p.2) (show spontaneous β < b by rwa [hz])
    have hvol : Tendsto (fun i ↦ (n i : ℝ) ^ 3) l atTop :=
      (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hn)
    have h := (hvol.const_div_atTop ((m : ℝ) ^ 3)).const_add (magnetization β x)
    rw [add_zero] at h
    filter_upwards [hn.eventually (eventually_ge_atTop (m + 2)),
      h.eventually (gt_mem_nhds hx)] with i hi hlt
    exact (zeroMode_le_magnetization_add hβ x hi).trans_lt hlt

/-- ADCS (3.17) for even three-dimensional tori. -/
theorem zeroMode_tendsto (hb : 0 < β) (hz : spontaneous β = 0) :
    Tendsto (fun n : ℕ ↦ zeroMode (2 * (n + 1)) β) atTop (𝓝 0) := by
  refine zeroMode_tendsto_of_tendsto (n := fun n ↦ 2 * (n + 1)) ?_ hb.le hz
  exact tendsto_atTop_mono (fun _ ↦ by dsimp; omega) tendsto_id

end StatMech.RandomCurrent.Torus
