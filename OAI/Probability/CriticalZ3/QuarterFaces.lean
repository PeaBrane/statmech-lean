/- Adapted for StatMech on Lean 4.36. See OAI/README.md for provenance and changes. -/
module

public import OAI.Probability.CriticalZ3.Basic

@[expose] public section

namespace OAI

universe uV uW uI
namespace CriticalZ3

theorem rtg_equiv_iff {V : Type uV} {W : Type uW} (e : V ≃ W) {r : V → V → Prop} {s : W → W → Prop}
    (h : ∀ x y, r x y ↔ s (e x) (e y)) (x y : V) :
    Relation.ReflTransGen r x y ↔ Relation.ReflTransGen s (e x) (e y) := by
  constructor
  · intro hp
    exact Relation.ReflTransGen.lift e (fun a b h' => (h a b).mp h') x y hp
  · intro hp
    have hp' := Relation.ReflTransGen.lift e.symm (fun a b h' =>
      (h (e.symm a) (e.symm b)).mpr (by simpa only [Equiv.apply_symm_apply] using h'))
      (e x) (e y) hp
    simpa only [Function.onFun,Equiv.symm_apply_apply] using hp'

/-- A single strictly lower parameter preserves simultaneous finite strict bounds. -/
theorem exists_lower_forall {I : Type uI} [Finite I] {p γ : ℝ} (hp : 0 < p)
    (g : I → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) (hgp : ∀ i, g i p < γ) :
    ∃ q ∈ Set.Ioo (p/2) p, ∀ i, g i q < γ := by
  have ho : IsOpen {q | ∀ i, g i q < γ} := by
    have he : {q | ∀ i, g i q < γ} = ⋂ i, (g i) ⁻¹' Set.Iio γ := by ext q; simp
    rw [he]
    exact isOpen_iInter_of_finite (fun i => isOpen_Iio.preimage (hg i))
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho p hgp
  let a : ℝ := min (p/4) (ε/2)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hap : a ≤ p/4 := min_le_left _ _
  have hae : a ≤ ε/2 := min_le_right _ _
  refine ⟨p-a,⟨by linarith,by linarith⟩,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos ha]
  linarith

end CriticalZ3

end OAI
