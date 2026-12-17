module

public import StatMech.CFT.SpinRule
public import StatMech.CFT.Endpoint
public import StatMech.CFT.KacSupport

/-!
# From reduced Ward tests to the spin fusion graph

The level-six relation tests an insertion. Null vectors at the two endpoints
remove the three extra unordered edges. The resulting necessary edges are
precisely the combinatorial minimal-model list. Realizing intertwiners or
showing that every edge has nonzero physical coupling is separate.
-/
@[expose] public section
noncomputable section
open scoped Matrix
namespace StatMech.ThreeState.Kac
open Generation

/-- Reduced three-point data for a nonzero spin insertion. Only its
descendants through level six are tested. -/
def SpinCheck (i j : Fin 10) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (R : Virasoro H (4 / 5)) (v : H) (φ : H →ₗ[ℂ] ℂ),
    R.IsUnitary ∧ R.HighestWeight (1/15) v ∧ φ v ≠ 0 ∧
    ReducedWard (weight i) (weight j) (fun w ↦ φ (R.word w v))

theorem SpinCheck.shift {i j : Fin 10} (h : SpinCheck i j) : SpinShift (label i) (weight j) := by
  obtain ⟨K, _, _, _, _, φ, hu, hv, hn, hw⟩ := h
  exact spin_rule hu hv φ hw hn

/-- The spin and endpoint tests are necessary on each chiral side.
Their use requires Ward transfer for the actual insertion. -/
structure Tests (i j : Fin 10) : Prop where
  spin : SpinCheck i j
  left : EndpointCheck (weight i) (weight j)
  right : EndpointCheck (weight j) (weight i)

private def extra (i j : Fin 6) : Prop :=
  (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1)

private instance (i j : Fin 6) : Decidable (extra i j) := by unfold extra; infer_instance

private theorem exclude {i j : Fin 6} (h : EndpointCheck (weight (emb i)) (weight (emb j))) :
    ¬ extra i j := by
  rw [weight_emb, weight_emb] at h
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · apply no_edge_one
    convert h using 1 <;> norm_num [scaledWeight]
  · apply no_edge_seven
    convert h using 1 <;> norm_num [scaledWeight]
  · apply no_edge_thirteen
    convert h using 1 <;> norm_num [scaledWeight]

theorem Tests.edge {i j : Fin 6} (h : Tests (emb i) (emb j)) : SpinEdge i j := by
  have he : ∀ a b, Step (label (emb a)) (label (emb b)) →
      ¬ extra a b → ¬ extra b a → SpinEdge a b := by decide
  exact he i j ((step_iff _ _).mpr h.spin.shift) (exclude h.left) (exclude h.right)

/-- Strict triangle, parity, and the upper bound in a minimal-model coordinate. -/
def triangle (x y z cap : ℕ) : Prop :=
  x + y > z ∧ y + z > x ∧ z + x > y ∧ (x+y+z)%2 = 1 ∧ x+y+z < cap

instance (x y z cap : ℕ) : Decidable (triangle x y z cap) := by unfold triangle; infer_instance

def row : Fin 6 → ℕ := ![1,4,2,3,2,1]
def col : Fin 6 → ℕ := ![1,1,1,1,3,3]

theorem coordinates (i : Fin 6) :
    (6 * (row i : ℤ) - 5 * (col i : ℤ)) ^ 2 = label (emb i) ^ 2 := by
  revert i
  decide

/-- The outgoing label can be represented by either (r,s) or (5-r,6-s). -/
def admissible (i j : Fin 6) : Prop :=
  (triangle (row i) 2 (row j) 10 ∧ triangle (col i) 3 (col j) 12) ∨
  (triangle (row i) 2 (5 - row j) 10 ∧ triangle (col i) 3 (6 - col j) 12)

instance (i j : Fin 6) : Decidable (admissible i j) := by unfold admissible; infer_instance

theorem graph_iff (i j : Fin 6) : SpinEdge i j ↔ admissible i j := by
  revert i j
  decide

namespace Radial
variable {I H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (A : Radial I H)

/-- A nonzero module-to-module transition can be detected by a primary
matrix element with the stated three local Ward tests in each chirality. -/
def Detected : Prop :=
  ∀ (s : I) (i j : Labels) (v : H), A.proj j (A.insert s (A.proj i v)) ≠ 0 →
    Tests i.1 j.1 ∧ Tests i.2 j.2

theorem allowed_of_detected (h : A.Detected) : A.Allowed := by
  intro s i j v hn
  obtain ⟨hl,hr⟩ := h s i j v hn
  exact ⟨hl.spin.shift,hr.spin.shift⟩

/-- Both endpoints of a nonzero transition lie in the six-label system,
and the two chiral edges pass the minimal-model triangle tests. -/
theorem fusion_graph (hd : A.Generated) (h : A.Detected) (s : I) (i j : Labels) (v : H)
    (hn : A.proj j (A.insert s (A.proj i v)) ≠ 0) :
    ∃ a b c d : Fin 6, i = (emb a, emb b) ∧ j = (emb c, emb d) ∧
      (NeutralLabel a b ∨ ChargedLabel a b) ∧ (NeutralLabel c d ∨ ChargedLabel c d) ∧
      admissible a c ∧ admissible b d := by
  have ha := A.allowed_of_detected h
  have hi : A.proj i ≠ 0 := by intro e; simp [e] at hn
  have hj : A.proj j ≠ 0 := by intro e; simp [e] at hn
  obtain ⟨a,b,rfl,hab⟩ := A.upper_list hd ha i hi
  obtain ⟨c,d,rfl,hcd⟩ := A.upper_list hd ha j hj
  obtain ⟨hl,hr⟩ := h _ _ _ _ hn
  exact ⟨a,b,c,d,rfl,rfl,hab,hcd,(graph_iff a c).mp hl.edge,(graph_iff b d).mp hr.edge⟩

end Radial
end StatMech.ThreeState.Kac
