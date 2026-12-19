module

public import StatMech.Potts.NeutralPair
public import StatMech.Potts.Association

/-! Finite adaptive edge queries with a flag distinguishing successful stops. -/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.Reveal

variable {Ω : Type*} [Fintype Ω] (μ : Weight Ω)

def event (P : Ω → Prop) : ℝ :=
  μ.expect (fun x ↦ if P x then (1 : ℝ) else 0)

def cov (P Q : Ω → Prop) : ℝ :=
  event μ (fun x ↦ P x ∧ Q x) - event μ P * event μ Q

theorem event_sum (P : Ω → Prop) :
    event μ P = ∑ x, if P x then μ.prob x else 0 := by
  simp [event, Weight.expect_prob]

def condition (H : Ω → Prop) (h : 0 < event μ H) : Weight Ω where
  mass x := if H x then μ.prob x else 0
  nonneg x := by split; exact μ.prob_nonneg x; exact le_rfl
  pos := by rwa [← event_sum]

theorem condition_event (H : Ω → Prop) (h : 0 < event μ H) (P : Ω → Prop) :
    event (condition μ H h) P = event μ (fun x ↦ H x ∧ P x) / event μ H := by
  have ht : (condition μ H h).total = event μ H := (event_sum μ H).symm
  rw [event_sum, event_sum μ, div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Weight.prob, ht]
  by_cases hx : H x <;> by_cases hp : P x <;> simp [condition, hx, hp]

/-- Closed and open branches may ask entirely different subsequent questions. -/
inductive Tree (E : Type*) where
  | stop (flag : Bool)
  | test (e : E) (closed opened : Tree E)

namespace Tree

variable {E : Type*}

def success : Tree E → Finset E → Prop
  | .stop flag, _ => flag = true
  | .test e l r, A => if e ∈ A then r.success A else l.success A

/-- Every leaf stores the entire cylinder in the original edge space.
Repeated edge queries are allowed, including inconsistent branches. -/
def GoodFrom : Tree E → (Finset E → Prop) → (Finset E → Prop) → Prop
  | .stop flag, H, R => flag = true ∧ H = R
  | .test e l r, H, R =>
      l.GoodFrom (fun A ↦ H A ∧ e ∉ A) R ∨ r.GoodFrom (fun A ↦ H A ∧ e ∈ A) R

def Good (T : Tree E) (R : Finset E → Prop) : Prop := T.GoodFrom (fun _ ↦ True) R

end Tree
end StatMech.Reveal

namespace StatMech.ThreeState.SpinMesh
variable (M : SpinMesh)

def history (H : Finset M.E → Prop) (h : 0 < M.event 0 H) : Weight (Finset M.E) :=
  Reveal.condition (M.net.fk M.v M.nonneg 3 (by norm_num)) H
    (by simpa only [event, pow_zero, one_mul, Reveal.event] using h)

end StatMech.ThreeState.SpinMesh
