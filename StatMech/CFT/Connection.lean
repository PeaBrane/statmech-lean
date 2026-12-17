module

public import StatMech.CFT.Doublets
import Mathlib.Tactic.FinCases

/-! Constant crossing maps obtained from the six explicit functions. -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix
namespace StatMech.ThreeState.FourSpin
open Channel Concrete

/-- The principal sheet of the six leading-coefficient-one modes. -/
def modes (z : ℂ) : Paths :=
  ![(altVacuum z + chart vacuum z) / 2, 1053 * (altVacuum z - chart vacuum z),
    (altEnergy z + chart energy z) / 2, 21 * (altEnergy z - chart energy z) / 2,
    chart spin z, chart parafermion z]

theorem modes_realize : RealizesSix modes := by
  filter_upwards [altVacuum_crossed, altEnergy_crossed] with z hv he _ i
  have hp (m : ℤ) : root15 z ^ m = z ^ ((m:ℂ)/15) := by
    rw [root15, ← Complex.cpow_mul_int, show (1/15:ℂ) * m = (m:ℂ)/15 by ring]
  rw [six, root15_pow, hp]
  fin_cases i <;>
    norm_num [modes, part, power, offset, scaledWeight, hv, he, neutral, chart,
      order, index, Matrix.cons_val_succ] <;> ring

private theorem observe {a b c d e f : ℂ}
    (h : ∀ z ∈ lens, a * modes z 0 + b * modes z 1 + c * modes z 2 +
      d * modes z 3 + e * modes z 4 + f * modes z 5 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have hv := modes_realize.independent ![a,b,c,d,e,f] (by
    intro z hz
    simpa [Fin.sum_univ_succ, add_assoc] using h z hz)
  exact ⟨hv 0, hv 1, hv 2, hv 3, hv 4, hv 5⟩

theorem charged_independent : ∀ a b : ℂ,
    (∀ z ∈ lens, a * chart parafermion z + b * chart spin z = 0) → a = 0 ∧ b = 0 := by
  intro a b h
  obtain ⟨_, _, _, _, hb, ha⟩ := observe (a := 0) (b := 0) (c := 0) (d := 0) (e := b)
    (f := a) (fun z hz ↦ by simpa [modes, add_comm] using h z hz)
  exact ⟨ha, hb⟩

theorem regular_independent : ∀ a b : ℂ,
    (∀ z ∈ lens, a * chart vacuum z + b * chart energy z = 0) → a = 0 ∧ b = 0 := by
  intro a b h
  obtain ⟨ha, _, hb, _⟩ := observe (a := a) (b := -a/2106) (c := b) (d := -b/21)
    (e := 0) (f := 0) (fun z hz ↦ by
      simp [modes]
      linear_combination h z hz)
  exact ⟨ha, hb⟩

theorem alternate_independent : ∀ a b : ℂ,
    (∀ z ∈ lens, a * altVacuum z + b * altEnergy z = 0) → a = 0 ∧ b = 0 := by
  intro a b h
  obtain ⟨ha, _, hb, _⟩ := observe (a := a) (b := a/2106) (c := b) (d := b/21)
    (e := 0) (f := 0) (fun z hz ↦ by
      simp [modes]
      linear_combination h z hz)
  exact ⟨ha, hb⟩

private def change (a b c d : ℂ) (h : a*d-b*c ≠ 0) : Doublet ≃ₗ[ℂ] Doublet where
  toFun x := (a*x.1 + b*x.2, c*x.1 + d*x.2)
  invFun x := ((d*x.1 - b*x.2)/(a*d-b*c), (a*x.2 - c*x.1)/(a*d-b*c))
  left_inv x := by ext <;> dsimp <;> rw [div_eq_iff h] <;> ring
  right_inv x := by
    ext <;> dsimp <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' r x := by ext <;> dsimp <;> ring

private theorem independent_reflect {f g : ℂ → ℂ}
    (h : ∀ a b : ℂ, (∀ z ∈ lens, a * f z + b * g z = 0) → a = 0 ∧ b = 0) :
    ∀ a b : ℂ, (∀ z ∈ lens, a * f (1-z) + b * g (1-z) = 0) → a = 0 ∧ b = 0 :=
  fun a b he ↦ h a b (fun z hz ↦ by simpa using he (1-z) (lens_reflect hz))

private theorem analytic_reflect {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f lens) :
    AnalyticOnNhd ℂ (fun z ↦ f (1-z)) lens :=
  fun z hz ↦ (hf _ (lens_reflect hz)).comp (f := fun z : ℂ ↦ 1-z) (by fun_prop)

theorem regular_change :
    ∃ W : Doublet ≃ₗ[ℂ] Doublet, ∀ z ∈ lens, chargedPair (1-z) = W (regularPair z) := by
  have hr (q : Channel) (hq : q = vacuum ∨ q = energy) :
      SolvesODEOn lens crossA crossB crossC (chart q) :=
    ⟨fun _ hz ↦ analytic_chart q hz.1 hz.2, fun _ hz ↦ chart_ode hq hz.1 hz.2⟩
  have hs (q : Channel) (hq : q = spin ∨ q = parafermion) :
      SolvesODEOn lens crossA crossB crossC (fun z ↦ chart q (1-z)) :=
    ⟨analytic_reflect (fun _ hz ↦ analytic_chart q hz.1 hz.2),
      fun _ hz ↦ chart_reflect_ode hq hz.1 hz.2⟩
  obtain ⟨a,b,c,d,hd,hf,hg⟩ := ode_change_basis lens_open lens_connected
    (fun _ hz ↦ crossA_ne_zero hz.1 hz.2) (hr vacuum (.inl rfl)) (hr energy (.inr rfl))
    (hs parafermion (.inr rfl)) (hs spin (.inl rfl)) regular_independent
    (independent_reflect charged_independent)
  have h : a * -d - -b * c ≠ 0 := by
    rw [show a * -d - -b * c = -(a*d-b*c) by ring]
    exact neg_ne_zero.mpr hd
  refine ⟨change a (-b) c (-d) h, fun z hz ↦ ?_⟩
  simp [change, chargedPair, regularPair, hf z hz, hg z hz]

theorem alternate_change :
    ∃ J : Doublet →ₗ[ℂ] Doublet, Function.Involutive J ∧
      ∀ z ∈ lens, alternatePair (1-z) = J (alternatePair z) := by
  have hv : SolvesODEOn lens altA altB altC altVacuum :=
    ⟨fun _ hz ↦ altVacuum_analytic hz.1 hz.2, fun _ hz ↦ altVacuum_ode hz.1 hz.2⟩
  have he : SolvesODEOn lens altA altB altC altEnergy :=
    ⟨fun _ hz ↦ altEnergy_analytic hz.1 hz.2, fun _ hz ↦ altEnergy_ode hz.1 hz.2⟩
  have hv' : SolvesODEOn lens altA altB altC (fun z ↦ altVacuum (1-z)) :=
    ⟨analytic_reflect hv.1, fun _ hz ↦ altVacuum_reflect_ode hz.1 hz.2⟩
  have he' : SolvesODEOn lens altA altB altC (fun z ↦ altEnergy (1-z)) :=
    ⟨analytic_reflect he.1, fun _ hz ↦ altEnergy_reflect_ode hz.1 hz.2⟩
  obtain ⟨a,b,c,d,hd,hf,hg⟩ := ode_change_basis lens_open lens_connected
    (fun _ hz ↦ altA_ne_zero hz.1 hz.2) hv he hv' he' alternate_independent
    (independent_reflect alternate_independent)
  have h1 := alternate_independent (a*a+b*c-1) (a*b+b*d) (by
    intro z hz
    have hx := hf (1-z) (lens_reflect hz)
    rw [sub_sub_cancel, hf z hz, hg z hz] at hx
    linear_combination -hx)
  have h2 := alternate_independent (c*a+d*c) (c*b+d*d-1) (by
    intro z hz
    have hx := hg (1-z) (lens_reflect hz)
    rw [sub_sub_cancel, hf z hz, hg z hz] at hx
    linear_combination -hx)
  refine ⟨(change a b c d hd).toLinearMap, ?_, fun z hz ↦ Prod.ext (hf z hz) (hg z hz)⟩
  intro x
  apply Prod.ext
  · change a * (a * x.1 + b * x.2) + b * (c * x.1 + d * x.2) = x.1
    linear_combination x.1 * h1.1 + x.2 * h1.2
  · change c * (a * x.1 + b * x.2) + d * (c * x.1 + d * x.2) = x.2
    linear_combination x.1 * h2.1 + x.2 * h2.2

/-- No connection coefficients are assumed. Both changes of basis come from
the analytic equations on the overlap. -/
theorem connection_exists : Nonempty Connection := by
  obtain ⟨W, hw⟩ := regular_change
  obtain ⟨J, hj, ha⟩ := alternate_change
  exact ⟨⟨W, J, hj, hw, ha⟩⟩

end StatMech.ThreeState.FourSpin
