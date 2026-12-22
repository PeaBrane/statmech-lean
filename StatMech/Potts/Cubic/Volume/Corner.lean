module

public import StatMech.Potts.Cubic.Volume.Density
public import StatMech.Potts.Cubic.Volume.Pressure
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A corner of the pressure where the free and wired bond densities differ

Two sequences of functions with a common convex limit, whose subgradients at one point stay a
fixed distance apart, force a corner of the limit there. This applies to the free and wired
pressures as functions of the logarithm of the activity.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic.Volume

section Convex

/-- A function with a supporting line at every point is convex. -/
theorem convexOn_of_subgradient {f : ℝ → ℝ} (h : ∀ s, ∃ u, ∀ x, f s + u * (x - s) ≤ f x) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨u, hu⟩ := h (a • x + b • y)
  have h₁ := mul_le_mul_of_nonneg_left (hu x) ha
  have h₂ := mul_le_mul_of_nonneg_left (hu y) hb
  simp only [smul_eq_mul] at *
  obtain rfl : b = 1 - a := by linarith
  nlinarith

theorem convexOn_of_tendsto {F : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ} (h : ∀ l, ConvexOn ℝ Set.univ (F l))
    (hF : ∀ x, Tendsto (fun l ↦ F l x) atTop (𝓝 (ψ x))) : ConvexOn ℝ Set.univ ψ :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ le_of_tendsto_of_tendsto' (hF _)
    (((hF x).const_smul a).add ((hF y).const_smul b))
    fun l ↦ (h l).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩

/-- Subgradients of two approximating sequences that stay apart produce a corner. -/
theorem exists_corner {F G : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ} {u v : ℕ → ℝ} {s c : ℝ}
    (hF : ∀ x, Tendsto (fun l ↦ F l x) atTop (𝓝 (ψ x)))
    (hG : ∀ x, Tendsto (fun l ↦ G l x) atTop (𝓝 (ψ x))) (hψ : ConvexOn ℝ Set.univ ψ)
    (hu : ∀ l x, F l s + u l * (x - s) ≤ F l x) (hv : ∀ l x, G l s + v l * (x - s) ≤ G l x)
    (huv : ∀ᶠ l in atTop, u l + c ≤ v l) :
    ∃ a b, a + c ≤ b ∧ HasDerivWithinAt ψ a (Set.Iic s) s ∧ HasDerivWithinAt ψ b (Set.Ici s) s := by
  have hs : s ∈ interior Set.univ := by simp
  have ha := hψ.hasDerivWithinAt_leftDeriv_of_mem_interior hs
  have hb := hψ.hasDerivWithinAt_rightDeriv_of_mem_interior hs
  refine ⟨_, _, ?_, ha.Iic_of_Iio, hb.Ici_of_Ioi⟩
  have hslope {x y : ℝ} (hx : x < s) (hy : s < y) : slope ψ s x + c ≤ slope ψ s y := by
    have h₁ : Tendsto (fun l ↦ slope (F l) s x) atTop (𝓝 (slope ψ s x)) := by
      simp only [slope_def_field]
      exact ((hF x).sub (hF s)).div_const _
    have h₂ : Tendsto (fun l ↦ slope (G l) s y) atTop (𝓝 (slope ψ s y)) := by
      simp only [slope_def_field]
      exact ((hG y).sub (hG s)).div_const _
    refine le_of_tendsto_of_tendsto (h₁.add_const c) h₂ (huv.mono fun l hl ↦ ?_)
    have h₃ : slope (F l) s x ≤ u l := by
      rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hx)]
      linarith [hu l x]
    have h₄ : v l ≤ slope (G l) s y := by
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hy)]
      linarith [hv l y]
    linarith
  have h₁ := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio).mp ha
  have h₂ := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hb
  refine ge_of_tendsto h₂ (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  exact le_of_tendsto (h₁.add_const c) (eventually_nhdsWithin_of_forall fun x hx ↦ hslope hx hy)

end Convex

variable {d q : ℕ} [NeZero q] {β : ℝ}

/-- The coupling with activity `exp s`. -/
def coupling (s : ℝ) : ℝ := Real.log (1 + Real.exp s)

theorem act_coupling (s : ℝ) : act (coupling s) = Real.exp s := by
  have h := Real.exp_pos s
  rw [coupling, act_of_nonneg (Real.log_nonneg (by linarith)), Real.exp_log (by linarith)]
  ring

theorem coupling_pos (s : ℝ) : 0 < coupling s := Real.log_pos (by linarith [Real.exp_pos s])

theorem coupling_log_act (h : 0 < β) : coupling (Real.log (act β)) = β := by
  rw [coupling, Real.exp_log (act_pos h), act_of_nonneg h.le, add_sub_cancel, Real.log_exp]

/-- The mean density of open edges is a subgradient of the pressure of a box, for any network
on its edges, in the logarithm of the activity. -/
theorem box_subgradient (hβ : 0 < β) {V : Type*} [Fintype V] {l : ℕ} (G : Network V (bonds d l))
    (x : ℝ) : Real.log (bondSum G q (act (coupling (Real.log (act β))))) / #(box d l) +
      ((G.fk (fun _ ↦ act β) (fun _ ↦ act_nonneg β) q (Nat.cast_pos.mpr (NeZero.pos q))).expect
        fun A ↦ (#A : ℝ)) / #(box d l) * (x - Real.log (act β)) ≤
      Real.log (bondSum G q (act (coupling x))) / #(box d l) := by
  have h := open_mul_le G (act_pos hβ) (Real.exp_pos x) (Nat.cast_pos.mpr (NeZero.pos q))
  rw [Real.log_exp] at h
  rw [act_coupling x, coupling_log_act hβ, div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (box_pos d l).le

/-- The pressure is a convex function of the logarithm of the activity. -/
theorem pressure_convexOn (d q : ℕ) [NeZero q] :
    ConvexOn ℝ Set.univ fun s ↦ pressure d q (coupling s) := by
  refine convexOn_of_tendsto (F := fun l s ↦ boxPressure d q (coupling s) l)
    (fun l ↦ convexOn_of_subgradient fun s ↦ ⟨freeOpen d q (coupling s) l / #(box d l), fun x ↦ ?_⟩)
    fun s ↦ pressure_tendsto d q _
  have h := box_subgradient (q := q) (coupling_pos s) (freeNet d l) x
  rw [show Real.log (act (coupling s)) = s by rw [act_coupling, Real.log_exp]] at h
  rw [boxPressure_eq, boxPressure_eq]
  exact h

/-- A gap between the wired and free bond densities is a corner of the pressure. -/
theorem corner_of_gap (hd : 0 < d) (hβ : 0 < β) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ l in atTop, freeOpen d q β l / #(box d l) + c ≤ wiredOpen d q β l / #(box d l)) :
    ∃ a b : ℝ, a < b ∧ HasDerivWithinAt (pressure d q) a (Set.Iic β) β ∧
      HasDerivWithinAt (pressure d q) b (Set.Ici β) β := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_corner (c := c)
    (F := fun l s ↦ boxPressure d q (coupling s) l)
    (G := fun l s ↦ wiredPressure d q (coupling s) l)
    (u := fun l ↦ freeOpen d q β l / #(box d l)) (v := fun l ↦ wiredOpen d q β l / #(box d l))
    (s := Real.log (act β)) (fun s ↦ pressure_tendsto d q _)
    (fun s ↦ wiredPressure_tendsto hd q _) (pressure_convexOn d q)
    (fun l x ↦ by
      simp only [boxPressure_eq]
      exact box_subgradient hβ (freeNet d l) x)
    (fun l x ↦ box_subgradient hβ (wiredNet d l) x) h
  -- Change variables from the logarithm of the activity to the coupling.
  let L (b : ℝ) : ℝ := Real.log (Real.exp b - 1)
  have hexp : 0 < Real.exp β - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hβ)
  have hL : HasDerivAt L (Real.exp β / (Real.exp β - 1)) β :=
    ((Real.hasDerivAt_exp β).sub_const 1).log hexp.ne'
  have hLβ : L β = Real.log (act β) := by rw [act_of_nonneg hβ.le]
  have hLmono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : L x ≤ L y :=
    Real.log_le_log (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))
      (sub_le_sub_right (Real.exp_le_exp.mpr hxy) 1)
  have hP {x : ℝ} (hx : 0 < x) : pressure d q x = pressure d q (coupling (L x)) := by
    have := coupling_log_act hx
    rw [act_of_nonneg hx.le] at this
    exact congrArg _ this.symm
  rw [← hLβ] at ha hb
  refine ⟨a * (Real.exp β / (Real.exp β - 1)), b * (Real.exp β / (Real.exp β - 1)),
    mul_lt_mul_of_pos_right (by linarith) (div_pos (Real.exp_pos β) hexp), ?_, ?_⟩
  · have h := ha.comp β (hL.hasDerivWithinAt (s := Set.Ioc 0 β)) fun x hx ↦ hLmono hx.1 hx.2
    exact (h.congr (fun x hx ↦ hP hx.1) (hP hβ)).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hβ)
  · have h := hb.comp β (hL.hasDerivWithinAt (s := Set.Ici β)) fun x hx ↦ hLmono hβ hx
    exact h.congr (fun x hx ↦ hP (hβ.trans_le hx)) (hP hβ)

end StatMech.Cubic.Volume
