module

public import StatMech.Potts.PairDecoupling
public import StatMech.Potts.RingTransfer
import Mathlib.Tactic.Linarith

/-!
# The response of an inner test forgets the distant target

Fix a set of distant sites and condition on one open cluster joining all of them to an
inner disc. Every test inside a larger disc then has nearly the same conditional
probability for any two sets of distant sites. The two conditioned laws follow a common
exploration of the free law from outside. A successful record fixes the response through
its cut. On failure two local laws bound the response relative to its typical size.
-/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.Network.WiredCut

variable {V E : Type*} {G : Network V E} {C : G.WiredCut} {S T : Set V} {K : Finset E → Prop}

/-- Links between outside vertices and the anchor belong to the exterior history. -/
theorem History.and_anchor (h : C.History S K) (ht : ∀ t ∈ T, t ∉ C.inside) :
    C.History S (fun A ↦ K A ∧ ∀ t ∈ T, G.Linked A t C.anchor) := by
  obtain ⟨U, J, hu, hk⟩ := h
  refine ⟨U, fun B ↦ J B ∧ ∀ t ∈ T, G.Linked B t C.anchor, hu, fun A ↦ ?_⟩
  have he (hw : C.Wired A) (t : V) (hn : t ∈ T) :
      G.Linked (A \ C.edges) t C.anchor ↔ G.Linked A t C.anchor := by
    have hs := linked_splice_outside (A := ∅) hw (ht t hn) C.anchor_out
    rwa [show C.splice ∅ A = A \ C.edges by simp [splice]] at hs
  simp only [hk]
  constructor
  · rintro ⟨⟨hj, hw, ha⟩, hl⟩
    exact ⟨⟨hj, fun t hn ↦ (he hw t hn).mpr (hl t hn)⟩, hw, ha⟩
  rintro ⟨⟨hj, hl⟩, hw, ha⟩
  exact ⟨⟨hj, hw, ha⟩, fun t hn ↦ (he hw t hn).mp (hl t hn)⟩

end StatMech.Network.WiredCut

namespace StatMech.ThreeState.SquareBox.Increasing.PairFusion
open DualFlood Network Reveal SpinExhaustion

variable {m r n N : ℕ} {u v R a b δ : ℝ} {S T T' : Set (Vertex m)} {A : Finset (Edge m)}
  {X Y H : Finset (Edge m) → Prop}

/-- One open cluster joins the inner disc to every distant site in the set. -/
def target (u : ℝ) (T : Set (Vertex m)) (A : Finset (Edge m)) : Prop :=
  ∃ x ∈ disc u m, ∀ t ∈ T, (net m).Linked A x t

/-- Every site in the set is joined to the outside of the disc of radius `v`. -/
def exits (v : ℝ) (S : Set (Vertex m)) (A : Finset (Edge m)) : Prop :=
  ∀ s ∈ S, ∃ y ∉ disc v m, (net m).Linked A s y

theorem target_mono (u : ℝ) (T : Set (Vertex m)) : Monotone (target u T) := by
  rintro A B h ⟨x, hx, ht⟩
  exact ⟨x, hx, fun t hn ↦ (net m).linked_mono A h (ht t hn)⟩

theorem exits_mono (v : ℝ) (S : Set (Vertex m)) : Monotone (exits v S) := by
  intro A B h ha s hs
  obtain ⟨y, hy, hl⟩ := ha s hs
  exact ⟨y, hy, (net m).linked_mono A h hl⟩

/-- The exit test is decided by the bonds incident to the larger disc. -/
theorem exits_local (S : Set (Vertex m)) (C : (net m).WiredCut) (h : disc v m ⊆ C.inside) :
    C.LocalTest (exits v S) := by
  let _ : DecidableEq (Edge m) := fun _ _ ↦ Classical.propDecidable _
  intro A
  refine ⟨fun ha s hs ↦ ?_, exits_mono v S inter_subset_left⟩
  obtain ⟨y, hy, hl⟩ := ha s hs
  by_contra hn
  let reach := (net m).Linked (A ∩ C.edges) s
  have hin (z : Vertex m) (hz : reach z) : z ∈ C.inside :=
    h (byContradiction fun hz' ↦ hn ⟨z, hz', hz⟩)
  have hc : (net m).Compatible A reach := by
    intro e he
    by_cases hi : e ∈ C.edges
    · exact congrArg (fun b ↦ (net m).block (A ∩ C.edges) s = b)
        ((net m).edge_linked (A ∩ C.edges) (mem_inter.mpr ⟨he, hi⟩))
    exact propext (iff_of_false (fun hz ↦ (C.exterior e hi).1 (hin _ hz))
      (fun hz ↦ (C.exterior e hi).2 (hin _ hz)))
  exact hn ⟨y, hy, ((net m).eq_of_compatible A hc hl).mp rfl⟩

theorem exits_cross (hu : u ≤ v) (hS : S.Nonempty) (hs : S ⊆ disc u m) (h : exits v S A) :
    (cross u v).atBox m A := by
  obtain ⟨s, hn⟩ := hS
  obtain ⟨y, hy, hl⟩ := h s hn
  exact (outer_cross_box hu A).mpr ⟨s, hs hn, y, hy, hl⟩

theorem target_cross (hu : u ≤ v) (hT : T.Nonempty) (ht : ∀ t ∈ T, t ∉ disc v m)
    (h : target u T A) : (cross u v).atBox m A := by
  obtain ⟨t, hn⟩ := hT
  obtain ⟨x, hx, hl⟩ := h
  exact (outer_cross_box hu A).mpr ⟨x, hx, t, ht t hn, hl t hn⟩

/-! ### The two local laws -/

private theorem high_pos (B : Band m v) (hX : Monotone X) (h : X univ) : 0 < event B.high X := by
  rw [Band.high, condition_event]
  refine div_pos ((Band.open_pos (univ : Finset (Edge m))).trans_le ?_) B.wired
  refine PairDecoupling.event_le fun A ha ↦ ⟨(subset_univ _).trans ha, hX ha h⟩

/-- Uniform rings compare the wired and free local laws of any increasing test in the
disc of radius `n`, with a constant depending on the ring probability alone. -/
theorem laws_compare (h : FreeRings δ N m) (B : Band m (n : ℝ)) (hd : 0 < δ) (hu : 0 < u)
    (hp : u ≤ ((n/2 : ℕ) : ℝ)) (hn : 24 ≤ n) (hN : N ≤ n/2) (hm : 4*n ≤ m)
    (hX : Monotone X) (hl : ∀ C : (net m).WiredCut, disc n m ⊆ C.inside → C.LocalTest X)
    (h1 : X univ) : B.Comparison (δ⁻¹ / δ^3) (joinedBands u n m) X := by
  have hv := B.pos
  have hp' : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
  have h₁ := h.low B hN (by omega) (by linarith)
  have h₂ := h.low (n := n) B (by omega) (by omega) (by linarith)
  have h₃ := h.low (n := 2*n) B (by omega) (by omega) (by push_cast; linarith)
  have hg := B.joinedBands_of_shortArm hu hp hd h₁ h₃ (h.short B hn (by omega) hm)
  have hc := (squareFlood_middle B (shellRadius_sq n)).compare hd h₂ hX hl
  refine B.comparison_of_fkg hX (joinedBands_mono _ _ _) (inv_nonneg.mpr hd.le) (pow_pos hd 3)
    ?_ hg hc
  exact pos_of_mul_pos_right ((high_pos B hX h1).trans_le hc) (inv_nonneg.mpr hd.le)

/-- The local wired law of one test against the local free law of another. -/
def reference (B : Band m v) (hX : Monotone X) (hY : Monotone Y)
    (cx : B.Comparison a (joinedBands u v m) X) (cy : B.Comparison a (joinedBands u v m) Y) :
    Reference (squareFK m) (a * event B.low (fun A ↦ X A ∧ joinedBands u v m A) /
      event B.low (fun A ↦ Y A ∧ joinedBands u v m A)) where
  far := beyond (4*v) m
  near := beyond (2*v) m
  necessary := X
  glue A := Y A ∧ joinedBands u v m A
  increasing := hX
  gluing := fun _ _ h ha ↦ ⟨hY h ha.1, joinedBands_mono u v m h ha.2⟩
  free := B.free
  wired := B.wired
  bound := by
    change event B.high X ≤ a * event B.low (fun A ↦ X A ∧ joinedBands u v m A) /
      event B.low (fun A ↦ Y A ∧ joinedBands u v m A) *
        event B.low (fun A ↦ Y A ∧ joinedBands u v m A)
    rw [div_mul_cancel₀ _ cy.1.ne']
    exact cx.2

/-! ### The part of the target beyond the band -/

/-- Each distant site reaches a neighbor of the disc of radius `2*v` from outside. -/
def outerTarget (v : ℝ) (T : Set (Vertex m)) (A : Finset (Edge m)) : Prop :=
  ∀ t ∈ T, ∃ z ∈ (net m).fringe (disc (2*v) m), (net m).Linked (A ∩ beyond (2*v) m) z t

theorem outerTarget_part (v : ℝ) (T : Set (Vertex m)) :
    OuterPart (beyond (4*v) m) (beyond (2*v) m) (outerTarget v T) := by
  constructor
  · intro A B h _ t ht
    obtain ⟨z, hz, hl⟩ := h t ht
    refine ⟨z, hz, (net m).linked_mono _ ?_ hl⟩
    intro e he
    obtain ⟨ha, hd⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨mem_union_left _ ha, hd⟩
  intro A B ha hb
  unfold outerTarget
  rwa [inter_assoc, inter_eq_right.mpr (show beyond (2*v) m ⊆ B from hb)]

theorem target_outer (hu : u ≤ 2*v) (ht : ∀ t ∈ T, t ∉ disc (2*v) m) (h : target u T A) :
    outerTarget v T A := by
  obtain ⟨x, hx, hl⟩ := h
  intro t hn
  obtain ⟨e, _, z, hz, hzt⟩ := (net m).last_exit (show x ∈ disc (2*v) m from lt_of_lt_of_le hx hu)
    (ht t hn) (hl t hn) (D := beyond (2*v) m)
    (fun e _ hs hd ↦ mem_filter.mpr ⟨mem_univ e, hs, hd⟩)
  exact ⟨z, ⟨e, hz⟩, hzt⟩

/-- The local arm meets the inner boundary. Every distant arm meets the outer one. -/
theorem target_of_joined (hu : u ≤ v) (ht : ∀ t ∈ T, t ∉ disc (4*v) m)
    (hg : joinedBands u v m A) (hi : (cross u v).atBox m A) (ho : outerTarget v T A) :
    target u T A := by
  obtain ⟨D, W, hd, hd', hw, hw', hl⟩ := hg
  obtain ⟨x, hx, y, hy, hxy⟩ := (outer_cross_box hu A).mp hi
  obtain ⟨z, hz, hxz, _⟩ := (net m).meets_fringe (hd hx) (fun h ↦ hy (hd' h)) hxy
  refine ⟨x, hx, fun t hn ↦ ?_⟩
  obtain ⟨s, hs, hst⟩ := ho t hn
  obtain ⟨w, hw, hwt⟩ := (net m).meets_larger_fringe hw hs (fun h ↦ ht t hn (hw' h)) hst
  exact Eq.trans hxz (Eq.trans ((net m).linked_mono _ sdiff_subset (hl z hz w hw))
    ((net m).linked_mono _ inter_subset_left hwt))

/-! ### A common exploration -/

/-- Follow the free exploration under the law conditioned on a distant target. The
response at a successful record depends only on its cut. -/
theorem leaves (hu : u ≤ v) (hv : 0 < v) (hR : 4*v ≤ R) (hr : 2 * (r : ℝ)^2 ≤ R^2)
    (hT : T.Nonempty) (ht : ∀ t ∈ T, t ∉ disc R m)
    (hX : ∀ C : (net m).WiredCut, disc v m ⊆ C.inside → C.LocalTest X)
    (W : Reference (squareFK m) b) (hb : 0 ≤ b)
    (cover : ∀ {N U : Finset (Edge m)}, (∀ e ∉ N, e ∈ beyond (4*v) m) →
      W.Covers (fun A ↦ (target u T A ∧ Answers N U A) ∧ X A)
        (fun A ↦ target u T A ∧ Answers N U A)) :
    (squareFlood (4*v) r m).LeafControl (squareFK m) (squareFK m)
      (fun H ↦ (squareRule r m H).value (squareFK m) (disc u m) X) 0 b X
      (fun _ ↦ True) (target u T) := by
  have holley : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  refine paired_induction (dualNet m) (exteriorSeeds r m) (protectedFaces (4*v) m) _
    (fun T H K ↦ T.LeafControl (squareFK m) (squareFK m)
      (fun H ↦ (squareRule r m H).value (squareFK m) (disc u m) X) 0 b X H K) ?_ ?_
  · intro N L U flag h hU
    rw [Reveal.Tree.LeafControl]
    intro _ hK
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (cover fun e he ↦ ?_).terminal_response holley hb hK
      by_contra hf
      have hp := dual_mem_protectedFaces (v := 4*v) (e := e) hf
      exact he (h.untouched _ hp.1 hp.2)
    simp only [↓reduceIte, squareRule, h.toPrefix.visited_eq]
    have geom := squareFlood_geometry (v := 4*v) (by linarith) (by linarith) hr L
      (h.outcome.mp rfl)
    let C := floodCut (faceAt m (0, 0)) (reach (dualNet m) (exteriorSeeds r m) L)
    have hin : disc v m ⊆ C.inside :=
      fun _ hx ↦ geom.1 (lt_of_lt_of_le hx (show v ≤ 4*v by linarith))
    have hs : disc u m ⊆ C.inside := fun _ hx ↦ hin (lt_of_lt_of_le hx hu)
    have hto (t : Vertex m) (hn : t ∈ T) : t ∉ C.inside := fun h ↦ ht t hn (geom.2.1 h)
    have hist := (h.history (dualNet m) (exteriorSeeds r m) (protectedFaces (4*v) m) C hU
      geom.2.2.1 geom.2.2.2.1 (X := disc u m) (T := C.insideᶜ) disjoint_compl_left
      (Z := WiredCut.Arm (net m) (disc u m) C.insideᶜ) (fun _ ↦ Iff.rfl)).and_anchor hto
    have he : (fun A ↦ target u T A ∧ Answers N U A) = fun A ↦
        (WiredCut.Arm (net m) (disc u m) C.insideᶜ A ∧ Answers N U A) ∧
          ∀ t ∈ T, (net m).Linked A t C.anchor := by
      funext A
      apply propext
      constructor
      · rintro ⟨⟨x, hx, hl⟩, ha⟩
        have hw : C.Wired A := WiredCut.wired_of_exterior_subset geom.2.2.2.1
          fun e hi _ ↦ h.open_interface _ _ _ rfl hU ha hi
        obtain ⟨t, hn⟩ := hT
        refine ⟨⟨⟨x, hx, t, hto t hn, hl t hn⟩, ha⟩, fun s hs' ↦ ?_⟩
        exact Eq.trans (Eq.symm (hl s hs')) (hw.crossing_anchor (hs hx) (hto t hn) (hl t hn))
      rintro ⟨⟨⟨x, hx, y, hy, hxy⟩, ha⟩, hl⟩
      have hw : C.Wired A := WiredCut.wired_of_exterior_subset geom.2.2.2.1
        fun e hi _ ↦ h.open_interface _ _ _ rfl hU ha hi
      exact ⟨⟨x, hx, fun t hn ↦ Eq.trans (hw.crossing_anchor (hs hx) hy hxy)
        (Eq.symm (hl t hn))⟩, ha⟩
    rw [he] at hK ⊢
    exact hist.response hs (hX C hin) hK
  intro e l r H K op mix cl
  rw [Reveal.Tree.LeafControl]
  exact ⟨op, mix, cl⟩

end StatMech.ThreeState.SquareBox.Increasing.PairFusion
