module

public import StatMech.Potts.AnnularExploration
public import StatMech.Potts.TerminalResponse
public import StatMech.Potts.WiredResponse

/-!
# A geometric criterion for the common-disc comparison

Two targets use the same lower exploration and the same cut at a given lower
history. Successful leaves impose wiring and support conditions only. On
failure a single pair of fixed boundary laws controls all upper histories.
The inverse root bound uses another such pair.
-/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.ThreeState.SquareBox.Increasing
open Network Reveal SpinExhaustion

variable {m : ℕ} {u v R S ε b d : ℝ}

def disc (u : ℝ) (m : ℕ) : Set (Vertex m) := {x | ‖squarePoint 0 x.val‖ < u}

theorem point_box (v : ℝ) (A : Finset (Edge m)) :
    (point v).atBox m A ↔ armEvent v m A := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨z, rfl, hz⟩ := (global_reachable_iff m A (armOrigin m) y).mp h
    exact ⟨z, hy, hz⟩
  rintro ⟨z, hz, h⟩
  exact ⟨z.val, hz, (global_reachable m A (armOrigin m) z).mpr h⟩

theorem point_local (C : (net m).WiredCut) (h : disc v m ⊆ C.inside) :
    C.LocalTest ((point v).atBox m) := by
  let _ : DecidableEq (Edge m) := fun _ _ ↦ Classical.propDecidable _
  intro A
  rw [point_box, point_box]
  refine armEvent_restrict (n := m) (r := v) (A := A) ?_ ?_
  · exact fun _ he ↦ (Finset.mem_inter.mp he).1
  intro e he ht
  refine Finset.mem_inter.mpr ⟨he, ?_⟩
  by_contra hn
  exact ht.elim (fun hs ↦ (C.exterior e hn).1 (h hs)) (fun hd ↦ (C.exterior e hn).2 (h hd))

abbrev CutRule (m : ℕ) := (Finset (Edge m) → Prop) → (net m).WiredCut

/-- Geometry at each possible pair of ordered answer histories. The cut rule
only sees the lower answers. Neither target nor any upper answer selects it. -/
def Traces (u v : ℝ) (cut : CutRule m) (F : Reference (squareFK m) b) :
    Reveal.Tree (Edge m) → (Finset (Edge m) → Prop) → (Finset (Edge m) → Prop) → Prop
  | .stop flag, H, K => 0 < event (squareFK m) H → 0 < event (squareFK m) K →
      if flag then disc v m ⊆ (cut H).inside ∧ (cut H).History (disc u m) K
      else F.Covers (fun A ↦ K A ∧ (point v).atBox m A) K
  | .test e l r, H, K =>
      Traces u v cut F r (fun A ↦ H A ∧ e ∈ A) (fun A ↦ K A ∧ e ∈ A) ∧
      Traces u v cut F l (fun A ↦ H A ∧ e ∉ A) (fun A ↦ K A ∧ e ∈ A) ∧
      Traces u v cut F l (fun A ↦ H A ∧ e ∉ A) (fun A ↦ K A ∧ e ∉ A)

private theorem holley (m : ℕ) : Holley (squareFK m) (squareFK m) :=
  (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)

theorem Traces.leaves {cut : CutRule m} {F : Reference (squareFK m) b}
    {T : Reveal.Tree (Edge m)} {H K : Finset (Edge m) → Prop}
    (h : Traces u v cut F T H K) (hu : u ≤ v) (hb : 0 ≤ b) :
    T.LeafControl (squareFK m) (squareFK m)
      (fun L ↦ (cut L).value (squareFK m) (disc u m) ((point v).atBox m))
      0 b ((point v).atBox m) H K := by
  induction T generalizing H K with
  | stop flag =>
    rw [Reveal.Tree.LeafControl]
    rw [Traces] at h
    intro hh hk
    specialize h hh hk
    split
    · next he =>
      rw [ite_eq_left he] at h
      have hs : disc u m ⊆ (cut H).inside :=
        fun _ hx ↦ h.1 (lt_of_lt_of_le hx hu)
      exact h.2.response hs (point_local _ h.1) hk
    · next he =>
      rw [ite_eq_right he] at h
      exact h.terminal_response (holley m) hb hk
  | test e l r left right =>
    rw [Reveal.Tree.LeafControl]
    rw [Traces] at h
    exact ⟨right h.1, left h.2.1, left h.2.2⟩

/-- A failure cost b and inverse root cost d suffice. The strict probability
bound excludes an exploration which always announces failure. -/
theorem cuts_of_wires (hu : u ≤ v) (hp : 0 < event (squareFK m) ((cross u R).atBox m))
    (T : Reveal.Tree (Edge m)) (cut : CutRule m)
    (F : Reference (squareFK m) b) (D : Reference (squareFK m) d)
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hR : Traces u v cut F T (fun _ ↦ True) ((cross u R).atBox m))
    (hS : Traces u v cut F T (fun _ ↦ True) ((cross u S).atBox m))
    (root : D.Covers ((cross u R).atBox m) (((cross u R).both (point v)).atBox m))
    {η : ℝ} (he : η < 1) (hf : T.failureProbability (squareFK m) ≤ η)
    (cost : η * b * d ≤ ε) :
    Cuts u v R S ε m ∧ 0 < event (squareFK m) T.success := by
  have hr : 1 ≤ d * (cross u R).response (point v) m :=
    root.root_response (holley m) hd hp
  have hθ : 0 ≤ (cross u R).response (point v) m :=
    div_nonneg (event_nonneg _ _) hp.le
  have hn : 0 ≤ T.failureProbability (squareFK m) := event_nonneg _ _
  refine ⟨⟨T, _, 0, b, hS.leaves hu hb, hR.leaves hu hb, ?_⟩, ?_⟩
  · rw [sub_zero]
    calc
      _ ≤ η * b := mul_le_mul_of_nonneg_right hf hb
      _ ≤ η * b * (d * (cross u R).response (point v) m) :=
        le_mul_of_one_le_right (mul_nonneg (hn.trans hf) hb) hr
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right cost hθ
  · rw [Reveal.Tree.failureProbability_eq] at hf
    simpa using sub_lt_comm.mp (hf.trans_lt he)

end StatMech.ThreeState.SquareBox.Increasing
