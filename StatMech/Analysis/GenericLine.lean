module

public import StatMech.Analysis.Divisor
import Mathlib.Algebra.Module.Submodule.Union

/-! Generic lines through configurations of distinct complex points. -/
@[expose] public section
noncomputable section
namespace StatMech

/-- Unordered vertex pairs, represented in increasing order. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)

/-- Time when a pair of coordinates meets along the affine line with direction `b`. -/
def collisionTime {n : ℕ} (x b : Fin n → ℂ) (p : Fin n × Fin n) : ℂ :=
  (x p.2 - x p.1) / (b p.1 - b p.2)

private def gap {n : ℕ} (p : Fin n × Fin n) : Module.Dual ℂ (Fin n → ℂ) :=
  let proj := LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ)
  proj p.1 - proj p.2

private def collisionForm {n : ℕ} (x : Fin n → ℂ) (p q : Fin n × Fin n) :
    Module.Dual ℂ (Fin n → ℂ) :=
  (x p.2 - x p.1) • gap q - (x q.2 - x q.1) • gap p

private theorem collisionForm_nontrivial {n : ℕ} (x : Fin n → ℂ) (hx : Function.Injective x)
    {p q : Fin n × Fin n} (hp : p ∈ pairs n) (hq : q ∈ pairs n) (hpq : p ≠ q) :
    ∃ b, collisionForm x p q b ≠ 0 := by
  have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
  -- Test a coordinate belonging to q but not p.
  have h : q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∨ q.2 ≠ p.1 ∧ q.2 ≠ p.2 := by
    have : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra! h
      exact hpq (Prod.ext h.1 h.2)
    omega
  have hne := hx.ne hp'.ne'
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨Pi.single q.1 1, ?_⟩
    simp [collisionForm, gap, hq'.ne', h₁.symm, h₂.symm, sub_ne_zero.mpr hne]
  · refine ⟨Pi.single q.2 1, ?_⟩
    simp [collisionForm, gap, hq'.ne, h₁.symm, h₂.symm, sub_ne_zero.mpr hne.symm]

/-- Through every configuration of distinct points there is an affine line with distinct
velocities and pairwise distinct collision times. -/
theorem generic_line {n : ℕ} (x : Fin n → ℂ) (hx : Function.Injective x) :
    ∃ b : Fin n → ℂ, Function.Injective b ∧ Set.InjOn (collisionTime x b) ↑(pairs n) := by
  let D := {p : Fin n × Fin n // p.1 ≠ p.2}
  let C := {r : (Fin n × Fin n) × (Fin n × Fin n) //
    r.1 ∈ pairs n ∧ r.2 ∈ pairs n ∧ r.1 ≠ r.2}
  let forms : D ⊕ C → Module.Dual ℂ (Fin n → ℂ) :=
    Sum.elim (fun p ↦ gap p.val) (fun r ↦ collisionForm x r.val.1 r.val.2)
  have hn : ∀ i, ∃ b, forms i b ≠ 0 := by
    rintro (p | ⟨r, hp, hq, hpq⟩)
    · exact ⟨x, sub_ne_zero.mpr (hx.ne p.property)⟩
    · exact collisionForm_nontrivial x hx hp hq hpq
  obtain ⟨b, hb⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists forms hn
  have hinj : Function.Injective b := by
    intro i j h
    by_contra hne
    exact hb (.inl ⟨(i, j), hne⟩) (sub_eq_zero.mpr h)
  refine ⟨b, hinj, ?_⟩
  intro p hp q hq he
  by_contra hpq
  have hgap (r : Fin n × Fin n) (hr : r ∈ pairs n) : b r.1 - b r.2 ≠ 0 :=
    sub_ne_zero.mpr (hinj.ne (Finset.mem_filter.mp hr).2.ne)
  exact hb (.inr ⟨(p, q), hp, hq, hpq⟩) (sub_eq_zero.mpr
    ((div_eq_div_iff (hgap p hp) (hgap q hq)).mp he))

end StatMech
