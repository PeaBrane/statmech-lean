module

public import StatMech.FK.Tiles.Inputs

/-!
# Sums over the marks and the distant points of a diagram

* `Diagram.total`: a sum over the marks, by their drops, and over the distant points, by their
  charges.
* `Diagram.total_join_reflect`: a reflection replaces the data of one half by those of the other,
  with the opposite signs.
* `Diagram.total_eq_marks`: the sum depends only on the numbers of marks and points of each kind.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

/-- A sum over the marks and the distant points. -/
def total (lam : ℝ) (D : Diagram M) (g h : ℝ → ℝ) : ℝ :=
  ∑ f with D.Mark f, g (D.drop lam f) + ∑ v with D.Point v, h (D.charge v)

/-- The part of the sum in one half: the first half for `s = True`, the other for `s = False`. -/
def halfTotal (lam : ℝ) (D : Diagram M) (axis : Bool) (k : ZMod M) (g h : ℝ → ℝ) (s : Prop) : ℝ :=
  ∑ f with D.Mark f ∧ (Half axis k f.1 ↔ s), g (D.drop lam f) +
    ∑ v with D.Point v ∧ (Half axis k v ↔ s), h (D.charge v)

variable {lam : ℝ} {r : ℕ} {axis : Bool} {k : ZMod M} {D E A : Diagram M} {g h : ℝ → ℝ}

theorem total_eq_add (axis : Bool) (k : ZMod M) (g h : ℝ → ℝ) : D.total lam g h =
    D.halfTotal lam axis k g h True + D.halfTotal lam axis k g h False := by
  have e₁ := sum_filter_add_sum_filter_not (univ.filter D.Mark) (fun f ↦ Half axis k f.1)
    fun f ↦ g (D.drop lam f)
  have e₂ := sum_filter_add_sum_filter_not (univ.filter D.Point) (fun v ↦ Half axis k v)
    fun v ↦ h (D.charge v)
  rw [filter_filter, filter_filter] at e₁ e₂
  simp only [total, halfTotal, iff_true, iff_false]
  rw [← e₁, ← e₂]
  ring

/-- The sum over one half depends only on the data of this half. -/
theorem halfTotal_congr {s : Prop} (hr : 0 < r) (kA : A.WeakClear r axis k)
    (e : ∀ f : Flag M, (Half axis k f.1 ↔ s) → E.Same A f)
    (hc : ∀ v, OnCut axis k (cutSide axis v) → E.charge v = 0) :
    E.halfTotal lam axis k g h s = A.halfTotal lam axis k g h s := by
  have far : ∀ f, A.wall f = true → ∀ g : Flag M, OnCut axis k g →
      ¬Near (4 * r + 1) g.1 f.1 := fun f hf g hg hn ↦ by
    rw [(kA.flag f g hg hn).1] at hf; exact absurd hf (by simp)
  have next : ∀ f, (Half axis k f.1 ↔ s) → A.wall f = true →
      E.Same A (along f 1) ∧ E.Same A (stem f) := fun f hs hf ↦ by
    have := half_iff_of_near (far f hf) (near_along f (x := 1) (by rw [abs_one]; push_cast; omega))
    exact ⟨e _ (this.trans hs), e _ (this.trans hs)⟩
  have mark : ∀ f, (Half axis k f.1 ↔ s) → (E.Mark f ↔ A.Mark f) ∧
      (A.Mark f → E.drop lam f = A.drop lam f) := fun f hs ↦ by
    have e₀ := e f hs
    by_cases hf : A.wall f = true
    · obtain ⟨e₁, e₂⟩ := next f hs hf
      rw [Mark, Mark, drop, drop, e₀.wall, e₀.high, e₀.base, e₁.wall, e₁.high, e₁.base, e₂.string]
      exact ⟨Iff.rfl, fun _ ↦ rfl⟩
    · exact ⟨iff_of_false (fun h ↦ hf (e₀.wall ▸ h.1)) fun h ↦ hf h.1, fun h ↦ absurd h.1 hf⟩
  have point : ∀ v, (Half axis k v ↔ s) → (E.Point v ↔ A.Point v) ∧
      (A.Point v → E.charge v = A.charge v) := fun v hs ↦ by
    by_cases hv : OnCut axis k (cutSide axis v)
    · have h₁ := hc v hv
      have h₂ := kA.charge_eq_zero hr hv
      exact ⟨iff_of_false (fun h ↦ h.1 h₁) fun h ↦ h.1 h₂, fun _ ↦ h₁.trans h₂.symm⟩
    · have e' := fun a ↦ e _ ((half_sideAt hv a).trans hs)
      have hch : E.charge v = A.charge v := sum_congr rfl fun a _ ↦ (e' a).string
      refine ⟨?_, fun _ ↦ hch⟩
      rw [Point, Point, hch]
      exact and_congr_right fun _ ↦ forall_congr' fun a ↦ by rw [(e' a).wall, (e' a).source]
  refine congrArg₂ _ (sum_congr (filter_congr fun f _ ↦ and_congr_left fun hs ↦ (mark f hs).1)
    fun f hf ↦ ?_) (sum_congr (filter_congr fun v _ ↦ and_congr_left fun hs ↦ (point v hs).1)
    fun v hv ↦ ?_)
  · obtain ⟨hf, hs⟩ := (mem_filter.1 hf).2
    rw [(mark f hs).2 hf]
  · obtain ⟨hv, hs⟩ := (mem_filter.1 hv).2
    rw [(point v hs).2 hv]

/-- In a mirror image the halves are exchanged and all signs change. -/
theorem halfTotal_reflect (hD : D.Regular r) (kD : D.WeakClear r axis k) {s s' : Prop}
    (hs : s' ↔ ¬s) : (D.reflect axis k).halfTotal lam axis k g h s' =
      D.halfTotal lam axis k (fun x ↦ g (-x)) (fun x ↦ h (-x)) s := by
  have half : ∀ t : Tile M, Half axis k (mirrorTile axis k t) ↔ ¬Half axis k t :=
    half_mirrorTile hD.even axis k
  have hr := hD.pos
  -- The marks.
  have back : ∀ f : Flag M, mirror axis k (along (along (mirror axis k f) (-1)) 1) = f := fun f ↦ by
    rw [along_add, neg_add_cancel, along_zero, mirror_mirror]
  have forth : ∀ f : Flag M, along (mirror axis k (mirror axis k (along f 1))) (-1) = f :=
    fun f ↦ by
    rw [mirror_mirror, along_add, add_neg_cancel, along_zero]
  have hmark : ∀ f, D.Mark f → (Half axis k (mirror axis k (along f 1)).1 ↔ ¬Half axis k f.1) := by
    intro f hf
    rw [mirror_eq]
    refine (half _).trans (not_congr (half_iff_of_near (R := 4 * r + 1) (fun g hg hn ↦ ?_)
      (near_along f (by rw [abs_one]; push_cast; omega))))
    have := (kD.flag f g hg hn).1
    rw [hf.1] at this
    exact absurd this (by simp)
  -- The points.
  have corner : ∀ v : Tile M, ∃ u, Near 1 v u ∧ mirrorCorner axis k v = mirrorTile axis k u := by
    intro v
    cases axis
    · exact ⟨move v (-1) 0, ⟨-1, 0, by simp, by simp, rfl⟩,
        Prod.ext (by simp [mirrorCorner, mirrorTile, move]; ring) (by
          simp [mirrorCorner, mirrorTile, move])⟩
    · exact ⟨move v 0 (-1), ⟨0, -1, by simp, by simp, rfl⟩,
        Prod.ext (by simp [mirrorCorner, mirrorTile, move]) (by
          simp [mirrorCorner, mirrorTile, move]; ring)⟩
  have hpoint : ∀ v, D.Point v → (Half axis k (mirrorCorner axis k v) ↔ ¬Half axis k v) := by
    intro v hv
    obtain ⟨u, ⟨a, b, ha, hb, hu⟩, e⟩ := corner v
    rw [e]
    push_cast at ha hb
    exact (half _).trans (not_congr (half_iff_of_near (fun g hg hn ↦ kD.point v g hg hn hv)
      ⟨a, b, by push_cast; omega, by push_cast; omega, hu⟩))
  have pr := fun v ↦ point_reflect axis k hD.string_opp hD.wall_opp hD.source_opp v
  refine congrArg₂ _ (sum_nbij' (fun f ↦ along (mirror axis k f) (-1))
    (fun f ↦ mirror axis k (along f 1)) (fun f hf ↦ ?_) (fun f hf ↦ ?_) (fun f _ ↦ back f)
    (fun f _ ↦ forth f) fun f _ ↦ ?_) (sum_nbij' (mirrorCorner axis k) (mirrorCorner axis k)
    (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v _ ↦ mirrorCorner_mirrorCorner axis k v)
    (fun v _ ↦ mirrorCorner_mirrorCorner axis k v) fun v _ ↦ ?_)
  · obtain ⟨hf, h'⟩ := (mem_filter.1 hf).2
    rw [mark_reflect] at hf
    have := hmark _ hf
    rw [back] at this
    exact mem_filter.2 ⟨mem_univ _, hf, by tauto⟩
  · obtain ⟨hf, h'⟩ := (mem_filter.1 hf).2
    have := hmark _ hf
    refine mem_filter.2 ⟨mem_univ _, ?_, by tauto⟩
    rw [mark_reflect, forth]
    exact hf
  · conv_lhs => rw [← back f]
    rw [drop_reflect lam D hD.string_opp]
  · obtain ⟨hv, h'⟩ := (mem_filter.1 hv).2
    rw [pr] at hv
    have := hpoint _ hv
    rw [mirrorCorner_mirrorCorner] at this
    exact mem_filter.2 ⟨mem_univ _, hv, by tauto⟩
  · obtain ⟨hv, h'⟩ := (mem_filter.1 hv).2
    have := hpoint _ hv
    refine mem_filter.2 ⟨mem_univ _, ?_, by tauto⟩
    rw [pr, mirrorCorner_mirrorCorner]
    exact hv
  · rw [charge_reflect axis k hD.string_opp]

/-- **A reflection** replaces the data of one half by those of the other, with the opposite
signs. -/
theorem total_join_reflect {D' : Diagram M} (hD : D.Regular r) (hD' : D'.Regular r)
    (hk : D.Clear r axis k) (hk' : D'.Clear r axis k) (h' : D.Agree r axis k D') :
    (join axis k D (D'.reflect axis k)).total lam g h = D.halfTotal lam axis k g h True +
        D'.halfTotal lam axis k (fun x ↦ g (-x)) (fun x ↦ h (-x)) True ∧
      (join axis k (D'.reflect axis k) D).total lam g h =
        D'.halfTotal lam axis k (fun x ↦ g (-x)) (fun x ↦ h (-x)) False +
          D.halfTotal lam axis k g h False := by
  obtain ⟨⟨-, c₁⟩, -, c₂⟩ := join_reflect_aux hD hD' hk hk' h'
  have kR := hk'.weak_reflect hD'
  constructor
  · rw [total_eq_add axis k, halfTotal_congr hD.pos hk.weak
      (fun f hf ↦ same_join_left _ _ f (hf.2 trivial)) c₁,
      halfTotal_congr hD.pos kR (fun f hf ↦ same_join_right _ _ f hf.1) c₁,
      halfTotal_reflect hD' hk'.weak (s := True) (by simp)]
  · rw [total_eq_add axis k, halfTotal_congr hD.pos kR
      (fun f hf ↦ same_join_left _ _ f (hf.2 trivial)) c₂,
      halfTotal_congr hD.pos hk.weak (fun f hf ↦ same_join_right _ _ f hf.1) c₂,
      halfTotal_reflect hD' hk'.weak (s := False) (by simp)]

/-! ### Kinds of marks and points -/

/-- The marks with the weights of their arcs, here and in the mirror image. -/
def marks (lam : ℝ) (D : Diagram M) : Multiset (ℝ × ℝ) := (univ.filter D.Mark).val.map fun f ↦
  (arcWeight lam (D.drop lam f), arcWeight lam (-D.drop lam f))

def charges (D : Diagram M) : Multiset ℝ := (univ.filter D.Point).val.map D.charge

theorem count_marks (w w' : ℝ) : (D.marks lam).count (w, w') = D.markCount lam w w' := by
  rw [marks, Multiset.count_map, markCount, ← Finset.filter_val, filter_filter]
  refine congrArg card (filter_congr fun f _ ↦ ?_)
  rw [Prod.mk.injEq, eq_comm, eq_comm (a := w')]

theorem count_charges (x : ℝ) : D.charges.count x = D.pointCount x := by
  rw [charges, Multiset.count_map, pointCount, ← Finset.filter_val, filter_filter]
  exact congrArg card (filter_congr fun f _ ↦ by rw [eq_comm])

theorem card_marks : (D.marks lam).card = #{f | D.Mark f} := Multiset.card_map _ _

/-- The sum depends only on the numbers of marks and points of each kind. -/
theorem total_eq_marks (g₀ h : ℝ → ℝ) : D.total lam (fun x ↦ g₀ (arcWeight lam x)) h =
    ((D.marks lam).map fun p ↦ g₀ p.1).sum + (D.charges.map h).sum := by
  rw [marks, charges, Multiset.map_map, Multiset.map_map]
  rfl

theorem total_neg_eq_marks (g₀ h : ℝ → ℝ) :
    D.total lam (fun x ↦ g₀ (arcWeight lam (-x))) (fun x ↦ h (-x)) =
      ((D.marks lam).map fun p ↦ g₀ p.2).sum + (D.charges.map fun x ↦ h (-x)).sum := by
  rw [marks, charges, Multiset.map_map, Multiset.map_map]
  rfl

end Diagram
end StatMech.Tiles
