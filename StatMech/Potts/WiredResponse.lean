module

public import StatMech.Potts.SwapResponse
public import StatMech.Potts.WiredArm
public import StatMech.Potts.WiredMass

/-!
# The response on a successful exploration

Keep the whole bond space. The joint history can include an arbitrary
exterior test and an arm to an exterior target. Two samples exchange the
unrevealed interiors without changing the product of their FK weights.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network.WiredCut
open Reveal

variable {V E : Type*} {G : Network V E} (C : G.WiredCut)
  (S : Set V) (P : Finset E → Prop)

/-- The observed event only uses bonds on the protected side. -/
def LocalTest : Prop := ∀ A, P A ↔ P (A ∩ C.edges)

/-- The exterior test can specify closed answers and the target can differ
from one history to the next. The wire uses only bonds outside the cut. -/
def History (K : Finset E → Prop) : Prop :=
  ∃ (T : Set V) (J : Finset E → Prop), Disjoint T C.inside ∧
    ∀ A, K A ↔ J (A \ C.edges) ∧ C.Wired A ∧ Arm G S T A

/-- Reference event at the cut, with no additional exterior requirements. -/
def reach (A : Finset E) : Prop := C.Wired A ∧ Arm G S C.insideᶜ A

theorem history_reach : C.History S (C.reach S) := by
  refine ⟨C.insideᶜ, fun _ ↦ True, disjoint_compl_left, ?_⟩
  simp [reach]

variable {C S P} {H K : Finset E → Prop}

theorem History.implies (hk : C.History S K) (A : Finset E) (ha : K A) :
    C.reach S A := by
  obtain ⟨T, J, ht, h⟩ := hk
  obtain ⟨_, hw, x, hx, y, hy, hxy⟩ := (h A).mp ha
  exact ⟨hw, x, hx, y, Set.disjoint_left.mp ht hy, hxy⟩

theorem History.exchange (hh : C.History S H) (hk : C.History S K)
    (hs : S ⊆ C.inside) {A B : Finset E} (ha : H A) (hb : K B) : K (C.splice A B) := by
  obtain ⟨T, _, ht, h⟩ := hh
  obtain ⟨U, _, hu, k⟩ := hk
  obtain ⟨hj, hw, hb'⟩ := (k B).mp hb
  rw [k, splice_out, wired_splice]
  exact ⟨hj, hw, C.arm_splice hs ht hu hw ((h A).mp ha).2.2 hb'⟩

variable [Fintype V] [Fintype E] {v : E → ℝ} {hv : ∀ e, 0 ≤ v e} {q : ℝ} {hq : 0 < q}

/-- The conditional law of every local test is the same for both targets.
No conditioning is performed on a null event. -/
theorem response_eq (hs : S ⊆ C.inside) (hp : C.LocalTest P)
    (hh : C.History S H) (hk : C.History S K)
    (hH : 0 < event (G.fk v hv q hq) H) (hK : 0 < event (G.fk v hv q hq) K) :
    Reveal.joint (G.fk v hv q hq) H P / event (G.fk v hv q hq) H =
      Reveal.joint (G.fk v hv q hq) K P / event (G.fk v hv q hq) K := by
  let swap := fun z : Finset E × Finset E ↦ (C.splice z.2 z.1, C.splice z.1 z.2)
  have hi : Function.Involutive swap := by
    rintro ⟨A, B⟩
    simp [swap]
  refine swap_response _ swap hi H K P hH hK ?_
  intro A B ha hb
  refine ⟨hk.exchange hh hs hb ha, hh.exchange hk hs ha hb, ?_, ?_⟩
  · exact (C.fkMass_splice v q (hk.implies B hb).1 (hh.implies A ha).1).trans
      (mul_comm _ _)
  · change P (C.splice A B) ↔ P A
    rw [hp (C.splice A B), splice_in, ← hp A]

/-- This value depends on the lower history only through its selected cut. -/
def value (C : G.WiredCut) (μ : Weight (Finset E)) (S : Set V) (P : Finset E → Prop) : ℝ :=
  Reveal.joint μ (C.reach S) P / event μ (C.reach S)

theorem History.response (hk : C.History S K) (hs : S ⊆ C.inside) (hp : C.LocalTest P)
    (hK : 0 < event (G.fk v hv q hq) K) :
    Reveal.joint (G.fk v hv q hq) K P / event (G.fk v hv q hq) K =
      C.value (G.fk v hv q hq) S P := by
  apply response_eq hs hp hk (C.history_reach S) hK
  apply hK.trans_le
  rw [event_sum, event_sum]
  apply sum_le_sum
  intro A _
  by_cases ha : K A
  · simp [ha, hk.implies A ha]
  simp only [ite_eq_right ha]
  split
  · exact Weight.prob_nonneg _ _
  exact le_rfl

end StatMech.Network.WiredCut
