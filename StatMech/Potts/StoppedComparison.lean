module

public import StatMech.Potts.OuterCover
public import StatMech.Potts.DualFlood

/-!
# Local wired/free comparison from an exterior exploration

At each successful stop, the observed answers wire a cut without examining its interior.
Opening the entire exterior of this cut dominates the high law. Swapping interiors then
identifies the resulting local law with that of the low sample given its answers.
The stopping probability pays for the comparison once, for either local arm test.
-/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.Network.WiredCut
open Reveal

variable {V E : Type*} {G : Network V E} (C : G.WiredCut)

/-- The record wires the interface and is stable under arbitrary interior changes.
It need not be an increasing event. -/
def WiredRecord (H : Finset E → Prop) : Prop :=
  ∀ A, H A → C.Wired A ∧ ∀ B, H (C.splice B A)

variable {C} {H K P : Finset E → Prop}

/-- Closing additional exterior edges preserves the two properties, even if the
resulting record has zero mass. -/
theorem WiredRecord.shut [d : DecidableEq E] (h : C.WiredRecord H)
    {D : Finset E} (hd : Disjoint D C.edges) :
    C.WiredRecord (fun A ↦ shutEdges D A ∧ H A) := by
  have he : d = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
  subst d
  rintro A ⟨ha, hh⟩
  refine ⟨(h A hh).1, fun B ↦ ⟨disjoint_iff_inter_eq_empty.mp ?_, (h A hh).2 B⟩⟩
  refine Finset.disjoint_left.mpr fun e he hed ↦ ?_
  rcases mem_union.mp he with hi | ho
  · exact Finset.disjoint_left.mp hd hed (mem_inter.mp hi).2
  exact Finset.disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr ha) (mem_sdiff.mp ho).1 hed

theorem wired_of_exterior_subset {A B : Finset E} (ha : C.Wired A)
    (h : ∀ e ∈ A, e ∉ C.edges → e ∈ B) : C.Wired B := by
  have hsub : A \ C.edges ⊆ B \ C.edges := by
    intro e he
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨h e he hn, hn⟩
  intro e he
  exact ⟨fun hs ↦ G.linked_mono _ hsub ((ha e he).1 hs),
    fun ht ↦ G.linked_mono _ hsub ((ha e he).2 ht)⟩

variable [Fintype E]

/-- One possible wiring suffices to justify the fully open exterior as a wired record. -/
theorem allOpen_record [d : DecidableEq E] {A : Finset E} (ha : C.Wired A) :
    C.WiredRecord (openEdges (univ \ C.edges)) := by
  have he : d = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
  subst d
  intro B hb
  constructor
  · exact wired_of_exterior_subset ha fun e _ hn ↦ hb (mem_sdiff.mpr ⟨mem_univ e, hn⟩)
  intro D e he
  exact mem_union_right _ (mem_sdiff.mpr ⟨hb he, (mem_sdiff.mp he).2⟩)

variable [Fintype V] {v : E → ℝ} {hv : ∀ e, 0 ≤ v e} {q : ℝ} {hq : 0 < q}

/-- The conditional interior law agrees for two positive wired records.
Neither record has an arm requirement. -/
theorem wired_record_response_eq (hp : C.LocalTest P) (h : C.WiredRecord H)
    (k : C.WiredRecord K) (hH : 0 < event (G.fk v hv q hq) H)
    (hK : 0 < event (G.fk v hv q hq) K) :
    event (condition (G.fk v hv q hq) H hH) P =
      event (condition (G.fk v hv q hq) K hK) P := by
  rw [condition_event, condition_event]
  let s := fun z : Finset E × Finset E ↦ (C.splice z.2 z.1, C.splice z.1 z.2)
  refine swap_response _ s (by rintro ⟨A, B⟩; simp [s]) H K P hH hK ?_
  intro A B ha hb
  refine ⟨(h A ha).2 B, (k B hb).2 A, ?_, ?_⟩
  · exact (C.fkMass_splice v q (k B hb).1 (h A ha).1).trans (mul_comm _ _)
  · change P (C.splice A B) ↔ P A
    rw [hp (C.splice A B), splice_in, ← hp A]

end StatMech.Network.WiredCut

namespace StatMech.Reveal.Tree

variable {E : Type*} [Fintype E] {μ : Weight (Finset E)} {P H : Finset E → Prop} {c : ℝ}

private theorem stopped_from (T : Tree E)
    (h : ∀ K, T.GoodFrom H K → ∀ hk : 0 < event μ K, c ≤ event (condition μ K hk) P) :
    c * joint μ H T.success ≤ joint μ H P := by
  induction T generalizing H with
  | stop flag =>
    cases flag
    · have hz : joint μ H (stop false).success = 0 := by simp [joint, event_sum, success]
      rw [hz, mul_zero]
      exact event_nonneg μ _
    · have ht : joint μ H (stop true).success = event μ H := by simp [joint, success]
      rw [ht]
      rcases (event_nonneg μ H).eq_or_lt with he | he
      · rw [joint_zero μ he.symm, ← he, mul_zero]
      have hl := h H ⟨rfl, rfl⟩ he
      rw [condition_event, le_div_iff₀ he] at hl
      exact hl
  | test e l r il ir =>
    have hs : joint μ H (test e l r).success =
        joint μ (fun A ↦ H A ∧ e ∉ A) l.success + joint μ (fun A ↦ H A ∧ e ∈ A) r.success := by
      unfold joint
      rw [event_sum, event_sum, event_sum, ← sum_add_distrib]
      refine sum_congr rfl fun A _ ↦ ?_
      by_cases he : e ∈ A <;> simp [success, he]
    rw [hs, mul_add, split_joint μ H P e]
    exact add_le_add (il fun K hk ↦ h K (.inl hk)) (ir fun K hk ↦ h K (.inr hk))

/-- Sum a conditional lower bound over successful leaves of any finite decision tree. -/
theorem stopped_event (T : Tree E)
    (h : ∀ H, T.Good H → ∀ hh : 0 < event μ H, c ≤ event (condition μ H hh) P) :
    c * event μ T.success ≤ event μ P := by
  simpa only [joint, true_and] using T.stopped_from (H := fun _ ↦ True) h

theorem exists_positive_good (T : Tree E) (h : 0 < event μ T.success) :
    ∃ H, T.Good H ∧ 0 < event μ H := by
  by_contra! hn
  have hs := T.stopped_event (μ := μ) (P := fun _ ↦ False) (c := 1)
    (fun H hg hh ↦ False.elim ((hn H hg).not_gt hh))
  exact h.not_ge (by simpa [event_sum] using hs)

end StatMech.Reveal.Tree

namespace StatMech.ThreeState.SquareBox.Increasing
open Network Reveal SpinExhaustion

variable {m : ℕ} {u v γ δ : ℝ} {H P : Finset (Edge m) → Prop}

/-- The disc-to-circle test is decided by the bonds incident to the larger disc.
The starting vertex may vary from path to path. -/
theorem cross_local (C : (net m).WiredCut) (hu : u ≤ v) (h : disc v m ⊆ C.inside) :
    C.LocalTest ((cross u v).atBox m) := by
  let _ : DecidableEq (Edge m) := fun _ _ ↦ Classical.propDecidable _
  intro A
  refine ⟨?_, (cross u v).mono m inter_subset_left⟩
  rw [outer_cross_box hu, outer_cross_box hu]
  rintro ⟨x, hx, y, hy, hxy⟩
  by_contra hn
  let reach := (net m).Linked (A ∩ C.edges) x
  have hin (z : Vertex m) (hz : reach z) : z ∈ C.inside :=
    h (byContradiction fun hz' ↦ hn ⟨x, hx, z, hz', hz⟩)
  have hc : (net m).Compatible A reach := by
    intro e he
    by_cases hi : e ∈ C.edges
    · exact congrArg (fun b ↦ (net m).block (A ∩ C.edges) x = b)
        ((net m).edge_linked (A ∩ C.edges) (mem_inter.mpr ⟨he, hi⟩))
    exact propext (iff_of_false (fun hz ↦ (C.exterior e hi).1 (hin _ hz))
      (fun hz ↦ (C.exterior e hi).2 (hin _ hz)))
  exact hn ⟨x, hx, y, hy, ((net m).eq_of_compatible A hc hxy).mp rfl⟩

namespace Band
variable (B : Band m v)

/-- A comparison at one positive record. The far closed edges are part of the exterior. -/
theorem high_le_record {C : (net m).WiredCut} (hp : Monotone P) (ht : C.LocalTest P)
    (he : beyond (2*v) m ⊆ univ \ C.edges) (hr : C.WiredRecord H) (hh : 0 < event B.low H) :
    event B.high P ≤ event (condition B.low H hh) P := by
  let K := fun A ↦ shutEdges (beyond (4*v) m) A ∧ H A
  have hk : 0 < event (squareFK m) K := by
    have h := hh
    rw [low, condition_event, div_pos_iff_of_pos_right B.free] at h
    exact h
  have hw : ∃ A, C.Wired A := by
    by_contra! hn
    have h : ∀ A, ¬ K A := fun A ha ↦ hn A (hr A ha.2).1
    simp [event_sum, h] at hk
  obtain ⟨A, ha⟩ := hw
  have hd : Disjoint (beyond (4*v) m) C.edges :=
    Finset.disjoint_left.mpr fun _ h ↦ (mem_sdiff.mp (he (B.nested h))).2
  have ho : OrderedHistories (openEdges (beyond (2*v) m)) (openEdges (univ \ C.edges)) := by
    intro X Y hx hy
    exact ⟨fun _ h ↦ mem_inter.mpr ⟨hx h, hy (he h)⟩, fun _ h ↦ mem_union_right _ (hy h)⟩
  have hl : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  have hext := open_pos (univ \ C.edges)
  refine ((hl.under ho B.wired hext).event_le hp).trans_eq ?_
  refine (WiredCut.wired_record_response_eq ht (WiredCut.allOpen_record ha)
    (hr.shut hd) hext hk).trans ?_
  change event (condition (squareFK m) K hk) P = _
  simp only [low, condition_event, K, and_assoc]
  rw [div_div_div_cancel_right₀ B.free.ne']

/-- Each successful cylinder can select its own cut. No lower bound on an individual
cylinder probability, nor any ordering of cuts, is needed. -/
theorem high_mul_success_le (T : Reveal.Tree (Edge m)) (hp : Monotone P)
    (cuts : ∀ H, T.Good H → 0 < event B.low H → ∃ C : (net m).WiredCut,
      C.LocalTest P ∧ beyond (2*v) m ⊆ univ \ C.edges ∧ C.WiredRecord H) :
    event B.high P * event B.low T.success ≤ event B.low P := by
  apply T.stopped_event
  intro H good hh
  obtain ⟨C, ht, he, hr⟩ := cuts H good hh
  exact B.high_le_record hp ht he hr hh

/-- A successful record protects the disc of radius `v` while leaving the bonds
outside the disc of radius `2*v` on the exterior side. -/
def MiddleCuts (T : Reveal.Tree (Edge m)) : Prop :=
  ∀ H, T.Good H → 0 < event B.low H → ∃ C : (net m).WiredCut,
    disc v m ⊆ C.inside ∧ beyond (2*v) m ⊆ univ \ C.edges ∧ C.WiredRecord H

variable {B} {T : Reveal.Tree (Edge m)}

theorem MiddleCuts.compare (cuts : B.MiddleCuts T) (hg : 0 < γ)
    (hs : γ ≤ event B.low T.success) (hp : Monotone P)
    (ht : ∀ C : (net m).WiredCut, disc v m ⊆ C.inside → C.LocalTest P) :
    event B.high P ≤ γ⁻¹ * event B.low P := by
  rw [inv_mul_eq_div, le_div_iff₀ hg]
  refine (mul_le_mul_of_nonneg_left hs (event_nonneg B.high P)).trans
    (B.high_mul_success_le T hp ?_)
  intro H good hh
  obtain ⟨C, hi, he, hr⟩ := cuts H good hh
  exact ⟨C, ht C hi, he, hr⟩

/-- A successful cut supplies an exterior vertex. Hence the point test is possible
even without a separate hypothesis on box size. -/
theorem MiddleCuts.high_point_pos (cuts : B.MiddleCuts T) (hs : 0 < event B.low T.success) :
    0 < event B.high ((point v).atBox m) := by
  obtain ⟨H, good, hh⟩ := T.exists_positive_good hs
  obtain ⟨C, hi, _⟩ := cuts H good hh
  have ha : C.anchor ∉ disc v m := fun x ↦ C.anchor_out (hi x)
  have hp : (point v).atBox m univ :=
    (point_box v _).mpr ⟨C.anchor, le_of_not_gt ha, connected _ _⟩
  rw [high, condition_event]
  refine div_pos ((open_pos (univ : Finset (Edge m))).trans_le ?_) B.wired
  rw [event_sum, event_sum]
  apply sum_le_sum
  intro A _
  by_cases h : openEdges univ A
  · have h₁ : openEdges (beyond (2*v) m) A := (subset_univ _).trans h
    have h₂ := (point v).mono m h hp
    simp [h, h₁, h₂]
  rw [ite_eq_right h]
  split
  · exact Weight.prob_nonneg _ _
  exact le_rfl

end Band

/-- One successful-stopping bound and one gluing bound suffice for both local comparisons.
The stopping tree is independent of the later exploration against distant targets. -/
def LocalGluing.of_stopped (B : Band m v) (hu : 0 < u) (hv : u < v)
    (T : Reveal.Tree (Edge m)) (cuts : B.MiddleCuts T)
    (hγ : 0 < γ) (hs : γ ≤ event B.low T.success)
    (G : Finset (Edge m) → Prop) (hg : Monotone G)
    (hsupp : ∀ A, G A ↔ G (A \ beyond (4*v) m))
    (hδ : 0 < δ) (hG : δ ≤ event B.low G) : LocalGluing m u v (γ⁻¹ / δ) := by
  have wx := cuts.compare hγ hs ((point v).mono m) (fun C ↦ point_local C)
  have wy := cuts.compare hγ hs ((cross u v).mono m) (fun C ↦ cross_local C hv.le)
  have hx := (cuts.high_point_pos (hγ.trans_le hs)).trans_le wx
  rw [inv_mul_eq_div, lt_div_iff₀ hγ, zero_mul] at hx
  exact LocalGluing.of_fkg B hu hv G hg hsupp (inv_nonneg.mpr hγ.le) hδ hG hx wx wy

/-- Bound the concrete cost of joining the two bands without any separate arm estimates. -/
theorem Band.joinedCost_le_of_stopped (B : Band m v) (hu : 0 < u) (hv : u < v)
    (T : Reveal.Tree (Edge m)) (cuts : B.MiddleCuts T)
    (hγ : 0 < γ) (hs : γ ≤ event B.low T.success)
    (hδ : 0 < δ) (hG : δ ≤ event B.low (joinedBands u v m)) :
    B.joinedCost u ≤ γ⁻¹ / δ := by
  let L := LocalGluing.of_stopped B hu hv T cuts hγ hs (joinedBands u v m)
    (joinedBands_mono u v m) (joinedBands_support u v m) hδ hG
  exact max_le ((div_le_iff₀ L.point_cmp.1).mpr L.point_cmp.2)
    ((div_le_iff₀ L.disc_cmp.1).mpr L.disc_cmp.2)

end StatMech.ThreeState.SquareBox.Increasing
