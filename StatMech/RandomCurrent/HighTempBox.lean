module

public import StatMech.RandomCurrent.Center
public import StatMech.RandomCurrent.HighTemp

/-! High-temperature decay from the random-current first-step inequality.
An interior site has at most six incident lattice bonds and its ghost edge has zero
weight. Every step lowers the guaranteed distance from the boundary by at most one. -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology
namespace StatMech.RandomCurrent.Box

variable {n k : ℕ} {β : ℝ} {x : Vertex n}

private def back (i : Fin 3) (x : Vertex n) (j : Fin 3) : Fin n :=
  if j = i then ⟨(x i).val - 1, by have := (x i).isLt; omega⟩ else x j

private theorem back_step {i : Fin 3} {y : Vertex n} (hy : step i y = x)
    (hx : (x i).val + 1 < n) : back i x = y := by
  have h : (y i).val + 1 < n := by
    by_contra! h
    rw [step_of_ge h] at hy
    exact hx.not_ge (hy ▸ h)
  subst x
  funext j
  by_cases hj : j = i
  · subst j
    apply Fin.ext
    simp [back, step_of_lt h]
  · simp [back, hj]

private theorem card_lattice_incident (hx : ∀ i, (x i).val + 1 < n) :
    #((incident (fullGraph n) (some x)).filter fun e ↦ e ∈ interior n) ≤ 6 := by
  let f (i : Fin 3) : Edge n ⊕ Vertex n := Sum.inl (i, x)
  let g (i : Fin 3) : Edge n ⊕ Vertex n := Sum.inl (i, back i x)
  have hsub : ((incident (fullGraph n) (some x)).filter fun e ↦ e ∈ interior n) ⊆
      univ.image f ∪ univ.image g := by
    rintro (⟨i,y⟩ | y) he
    · have h : y = x ∨ step i y = x := by
        simpa [fullGraph, ghostNetwork, graph] using
          (mem_incident _).mp (mem_filter.mp he).1
      rcases h with h | h
      · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, by rw [h]⟩)
      · exact mem_union_right _ (mem_image.mpr
          ⟨i, mem_univ _, by unfold g; rw [back_step h (hx i)]⟩)
    · exact False.elim (inr_notMem_interior y (mem_filter.mp he).2)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (by simp)))

private theorem tanh_nonneg (hβ : 0 ≤ β) : 0 ≤ Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hβ) (Real.cosh_pos _).le

private theorem step_buffer (i : Fin 3) {y : Vertex n} (h : y = x ∨ step i y = x)
    (hx : ∀ j, k + 1 ≤ (x j).val ∧ (x j).val + (k + 1) < n) :
    ∀ j, k ≤ ((if y = x then step i y else y) j).val ∧
      ((if y = x then step i y else y) j).val + k < n := by
  intro j
  have hj := hx j
  split
  · rename_i he
    subst y
    by_cases he : j = i
    · subst j
      rw [step_of_lt (show (x i).val + 1 < n by omega)]
      omega
    · rw [step_of_ne _ he]
      omega
  · rename_i he
    have h' := h.resolve_left he
    have hi : (y i).val + 1 < n := by
      by_contra! hn
      rw [step_of_ge hn] at h'
      exact he h'
    rw [← h'] at hj
    by_cases he : j = i
    · subst j
      rw [step_of_lt hi] at hj
      omega
    · rw [step_of_ne _ he] at hj
      omega

/-- Explicit decay with the distance to the boundary at high temperature. -/
theorem magnetization_le_pow (hβ : 0 ≤ β)
    (hx : ∀ i, k ≤ (x i).val ∧ (x i).val + k < n) :
    magnetization β x ≤ (6 * Real.tanh β) ^ k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero]
    exact corr_le_one (fullGraph n) (fullCoupling_nonneg hβ) _
  | succ k ih =>
    have ht := tanh_nonneg hβ
    have hcard : ((incident (fullGraph n) (some x)).filter fun e ↦ e ∈ interior n).card ≤ 6 :=
      card_lattice_incident fun i ↦ by have := hx i; omega
    have hfield : field n β x = 0 := by
      apply field_eq_zero_of_notMem _ β
      intro h
      obtain ⟨i, hi⟩ := mem_boundary.mp h
      have := hx i
      omega
    let M := (6 * Real.tanh β) ^ k
    refine (corr_first_step_le (fullGraph n) (fullCoupling_nonneg hβ)
      (show some x ≠ none by simp)).trans ?_
    calc
      _ ≤ ∑ e ∈ incident (fullGraph n) (some x),
            if e ∈ interior n then Real.tanh β * M else 0 := by
          refine sum_le_sum ?_
          rintro (⟨i,y⟩ | y) he
          · have h : y = x ∨ step i y = x := by
              simpa [fullGraph, ghostNetwork, graph] using (mem_incident _).mp he
            have ho : other (fullGraph n) (some x) (Sum.inl (i,y)) =
                some (if y = x then step i y else y) := by
              by_cases hxy : y = x <;> simp [other, fullGraph, ghostNetwork, graph, hxy]
            rw [ho, ite_eq_left (inl_mem_interior _), fullCoupling_interior β (inl_mem_interior _)]
            exact mul_le_mul_of_nonneg_left (ih (step_buffer i h hx)) ht
          · have hy : y = x := by
              simpa [fullGraph, ghostNetwork, graph] using (mem_incident _).mp he
            subst y
            rw [ite_eq_right (inr_notMem_interior _)]
            change Real.tanh (field n β x) * _ ≤ 0
            simp [hfield]
      _ ≤ 6 * (Real.tanh β * M) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by unfold M; positivity)
      _ = _ := by rw [pow_succ', mul_assoc]

theorem spontaneous_eq_zero_of_high_temp (hβ : 0 ≤ β) (ht : 6 * Real.tanh β < 1) :
    spontaneous β = 0 := by
  have hn := tanh_nonneg hβ
  apply le_antisymm _ (spontaneous_nonneg hβ)
  apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ht)
  refine Eventually.of_forall fun k ↦ (spontaneous_le hβ (center k)).trans ?_
  apply magnetization_le_pow hβ
  intro i
  simp only [center]
  omega

theorem exists_high_temp_interval :
    ∃ ε : ℝ, 0 < ε ∧ ∀ β ∈ Set.Ioo 0 ε, spontaneous β = 0 := by
  have hc : Continuous (fun b : ℝ ↦ 6 * Real.tanh b) := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    exact continuous_const.mul (Real.continuous_sinh.div Real.continuous_cosh
      fun b ↦ (Real.cosh_pos b).ne')
  have he : ∀ᶠ b : ℝ in 𝓝 0, 6 * Real.tanh b < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨ε, hε, fun b hb ↦ spontaneous_eq_zero_of_high_temp hb.1.le (h ?_)⟩
  simpa [Real.dist_eq, abs_of_pos hb.1] using hb.2

end StatMech.RandomCurrent.Box
