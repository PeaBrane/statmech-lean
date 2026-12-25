module

public import StatMech.Percolation.LongRange.Supercritical

/-!
# Percolation at large `β` along two directions

If a kernel on `ℤ^d` charges two linearly independent vectors, then it percolates at some `β`
(`Kernel.exists_supercritical_of_independent`). The pairs along the two vectors contain a planar
block percolation, as for the unit vectors in `Kernel.exists_supercritical`.
-/

@[expose] public section

namespace Peapods.LongRange

open MeasureTheory ProbabilityTheory Classical OAI OAI.BlockPercolation OAI.PlanarBoundary

variable {d : ℕ} {v w : Vertex d}

/-- The combination of `v` and `w` with the coefficients `u`. -/
def combine (v w : Vertex d) (u : Point) : Vertex d := u.1 • v + u.2 • w

theorem combine_add (u u' : Point) : combine v w (u + u') = combine v w u + combine v w u' := by
  simp only [combine, Prod.fst_add, Prod.snd_add, add_smul]
  abel

/-- The pairs from the point of `u` in the directions `v` and `w`. -/
noncomputable def directedBlock (v w : Vertex d) (u : Point) : Finset (Pair d) :=
  {s(combine v w u, combine v w u + v), s(combine v w u, combine v w u + w)}

/-- Two vectors without a nontrivial integer relation. -/
def Independent (v w : Vertex d) : Prop := ∀ a b : ℤ, a • v + b • w = 0 → a = 0 ∧ b = 0

theorem Independent.injective (h : Independent v w) : Function.Injective (combine v w) := by
  intro u u' huu'
  have h₁ := h (u.1 - u'.1) (u.2 - u'.2) (by
    rw [sub_smul, sub_smul, sub_add_sub_comm]
    exact sub_eq_zero.mpr huu')
  exact Prod.ext (sub_eq_zero.mp h₁.1) (sub_eq_zero.mp h₁.2)

theorem Independent.left_ne (h : Independent v w) : v ≠ 0 := fun h₀ ↦
  one_ne_zero (h 1 0 (by rw [h₀, smul_zero, zero_smul, add_zero])).1

theorem Independent.right_ne (h : Independent v w) : w ≠ 0 := fun h₀ ↦
  one_ne_zero (h 0 1 (by rw [h₀, smul_zero, zero_smul, add_zero])).2

theorem Independent.disjoint (h : Independent v w) :
    Pairwise fun u u' ↦ Disjoint (directedBlock v w u) (directedBlock v w u') := by
  intro u u' huu'
  rw [Finset.disjoint_left]
  have key {a b : Vertex d} (hab : a + b ≠ 0)
      (h₁ : s(combine v w u, combine v w u + a) = s(combine v w u', combine v w u' + b)) :
      False := by
    rcases Sym2.eq_iff.mp h₁ with ⟨h₂, -⟩ | ⟨h₂, h₃⟩
    · exact huu' (h.injective h₂)
    · rw [h₂, add_assoc, add_eq_left, add_comm] at h₃
      exact hab h₃
  have hvv : v + v ≠ 0 := fun h₀ ↦ two_ne_zero (h 2 0 (by
    rw [two_smul, h₀, zero_smul, add_zero])).1
  have hww : w + w ≠ 0 := fun h₀ ↦ two_ne_zero (h 0 2 (by
    rw [two_smul, h₀, zero_smul, add_zero])).2
  have hvw : v + w ≠ 0 := fun h₀ ↦ one_ne_zero (h 1 1 (by rw [one_smul, one_smul, h₀])).1
  intro e he he'
  simp only [directedBlock, Finset.mem_insert, Finset.mem_singleton] at he he'
  rcases he with rfl | rfl <;> rcases he' with h₁ | h₁
  · exact key hvv h₁
  · exact key hvw h₁
  · exact key (by rwa [add_comm]) h₁
  · exact key hww h₁

/-- Neighboring open blocks are joined. -/
theorem Independent.adj (h : Independent v w) {ω : Config d} {u u' : Point}
    (huu' : BlockPercolation.Adj (directedBlock v w) ω u u') :
    Adj ω (combine v w u) (combine v w u') := by
  obtain ⟨⟨dir, rfl⟩, hu, hu'⟩ := huu'
  have h₁ {u : Point} (hu : active (directedBlock v w) ω u) :
      Adj ω (combine v w u) (combine v w (u + (1, 0))) := by
    have h₂ : combine v w (u + (1, 0)) = combine v w u + v := by
      rw [combine_add, combine, combine, one_smul, zero_smul, add_zero]
    rw [h₂]
    exact ⟨fun h₃ ↦ h.left_ne (add_eq_left.mp h₃.symm), hu _ (Finset.mem_insert_self _ _)⟩
  have h₂ {u : Point} (hu : active (directedBlock v w) ω u) :
      Adj ω (combine v w u) (combine v w (u + (0, 1))) := by
    have h₂ : combine v w (u + (0, 1)) = combine v w u + w := by
      rw [combine_add, combine, combine, one_smul, zero_smul, zero_add]
    rw [h₂]
    exact ⟨fun h₃ ↦ h.right_ne (add_eq_left.mp h₃.symm),
      hu _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  fin_cases dir
  · have h₃ := h₂ hu'
    rw [show u + outward (⟨0, by decide⟩ : Direction) + (0, 1) = u by
      ext <;> simp [outward]] at h₃
    exact adj_symm h₃
  · exact h₁ hu
  · exact h₂ hu
  · have h₃ := h₁ hu'
    rw [show u + outward (⟨3, by decide⟩ : Direction) + (1, 0) = u by
      ext <;> simp [outward]] at h₃
    exact adj_symm h₃

theorem Independent.infinite (h : Independent v w) {ω : Config d}
    (hω : (BlockPercolation.cluster (directedBlock v w) ω).Infinite) : ω ∈ InfiniteAt 0 := by
  refine (hω.image h.injective.injOn).mono ?_
  rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
  change Connected ω 0 (combine v w u)
  rw [show (0 : Vertex d) = combine v w (0, 0) by
    rw [combine, zero_smul, zero_smul, add_zero]]
  induction hu with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail (h.adj hab)

namespace Kernel

variable (K : Kernel d)

/-- A kernel that charges two linearly independent vectors percolates at some `β`. -/
theorem exists_supercritical_of_independent (h : Independent v w) (hv : 0 < K.J v)
    (hw : 0 < K.J w) : ∃ β, 0 ≤ β ∧ 0 < K.theta β := by
  set ε := CriticalScales.contourError
  have hε₀ : 0 < ε := CriticalScales.contourError_pos
  have hε₁ : ε < 1 / 2 := CriticalScales.contourError_lt_half
  set m := min (K.J v) (K.J w)
  have hm : 0 < m := lt_min hv hw
  have hlog : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε₀]; linarith)
  set β := Real.log (2 / ε) / m with hβ
  have hβ₀ : 0 ≤ β := (div_pos hlog hm).le
  refine ⟨β, hβ₀, ?_⟩
  have hp (u : Point) : ∀ e ∈ directedBlock v w u, 2 * (1 - (K.edgeProb β e : ℝ)) ≤ ε := by
    intro e he
    have h₁ : m ≤ K.pairWeight e := by
      simp only [directedBlock, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> rw [pairWeight_mk, sub_add_cancel_left, K.even]
      · exact min_le_left _ _
      · exact min_le_right _ _
    have h₂ : Real.log (2 / ε) ≤ β * K.pairWeight e :=
      (div_mul_cancel₀ _ hm.ne').symm.le.trans (mul_le_mul_of_nonneg_left h₁ hβ₀)
    have h₃ : Real.exp (-(max β 0 * K.pairWeight e)) ≤ ε / 2 := by
      rw [max_eq_left hβ₀]
      refine (Real.exp_le_exp.mpr (neg_le_neg h₂)).trans_eq ?_
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    simp only [edgeProb, StatMech.Bond.activation]
    linarith
  have hcard (u : Point) : (directedBlock v w u).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  exact ENNReal.toReal_pos (survival_of_le (K.edgeProb β) (directedBlock v w) h.disjoint hcard hp
    (InfiniteAt 0) fun ω hω ↦ h.infinite hω).ne' (measure_ne_top _ _)

end Kernel

end Peapods.LongRange
