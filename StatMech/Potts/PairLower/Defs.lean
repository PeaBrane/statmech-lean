module

public import StatMech.Potts.StoppedCovariance.Defs
public import StatMech.Potts.Boosting

/-!
# Finite data for the reflected neutral-pair lower bound

Each successful leaf keeps its exterior on the full edge space. The two
spectators then serve as representatives of the two surviving petals, so
one can compare the two wirings without changing the sample space.
-/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.ThreeState.SpinMesh

variable (M : SpinMesh) (x y : ℂ) (z : Fin 2 → ℂ)

/-- The two possible assignments of the marked sites to the two spectators. -/
def pairArms (A : Finset M.E) : Prop :=
  M.linked x (z 0) A ∧ M.linked y (z 1) A ∨ M.linked x (z 1) A ∧ M.linked y (z 0) A

/-- Connection counting an extra identification of the two spectators. -/
abbrev wiredPair : Finset M.E → Prop :=
  Wiring.Wired M.net (M.site (z 0)) (M.site (z 1)) (M.site x) (M.site y)

/-- The marked sites make separate attachments to the two spectators. -/
def disjointArms (A : Finset M.E) : Prop := M.pairArms x y z A ∧ ¬ M.linked x y A

/-- Reweight the original FK law at a leaf by the single wiring change. -/
def joinedHistory (H : Finset M.E → Prop) (h : 0 < M.event 0 H) : Weight (Finset M.E) :=
  Wiring.joined (M.history H h) (M.linked (z 0) (z 1)) 3 (by norm_num)

theorem joinedHistory_spec (H : Finset M.E → Prop) (h : 0 < M.event 0 H) :
    Wiring.Join (M.history H h) (M.joinedHistory z H h) (M.linked (z 0) (z 1)) 3 :=
  Wiring.joined_spec _ _ _ _

/-- The exterior attachment and two inner extractions are separate hypotheses.
The additional test on the joined law is used only for a fixed orientation. -/
def PairData (s : Fin 2 → Bool) (x y : ℂ) (z : Fin 2 → ℂ) (outer boost : ℝ)
    (test : Weight (Finset M.E) → Prop) : Prop :=
  s 0 ≠ s 1 ∧ ∃ T : Reveal.Tree M.E, outer ≤ M.event 0 T.success ∧
    ∀ H, T.Good H → ∀ h : 0 < M.event 0 H,
      test (M.joinedHistory z H h) ∧ ∃ d f a : ℝ, boost ≤ d * f * a ∧
        Nonempty (Wiring.Boosting (M.history H h) (M.joinedHistory z H h)
          (M.linked x y) (M.wiredPair x y z) d f a)

/-- For one orientation, control the cost of disjoint attachments under the joined law. -/
def PairLower (s : Fin 2 → Bool) (x y : ℂ) (z : Fin 2 → ℂ) (outer boost err : ℝ) : Prop :=
  M.PairData s x y z outer boost fun ν ↦
    Wiring.event ν (M.disjointArms x y z) ≤ err

/-- For the sum over both orientations, no arm-error estimate is required. -/
def PairBoost (s : Fin 2 → Bool) (x y : ℂ) (z : Fin 2 → ℂ) (outer boost : ℝ) : Prop :=
  M.PairData s x y z outer boost fun _ ↦ True

theorem PairLower.toPairBoost {M : SpinMesh} {s : Fin 2 → Bool} {x y : ℂ} {z : Fin 2 → ℂ}
    {outer boost err : ℝ} (h : M.PairLower s x y z outer boost err) :
    M.PairBoost s x y z outer boost := by
  obtain ⟨hs, T, ho, ht⟩ := h
  refine ⟨hs, T, ho, fun H hg hp ↦ ?_⟩
  exact ⟨trivial, (ht H hg hp).2⟩

end StatMech.ThreeState.SpinMesh
