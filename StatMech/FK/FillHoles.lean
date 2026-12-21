module

public import StatMech.Finite.Bonds

/-!
# Filling an exterior region up to a protected component

Keep only the component of a protected point outside the exterior region. All other components
join the exterior. This gives two connected sides without introducing any new crossing edges.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E : Type*} [Fintype E] (D : Network V E)

/-- All bonds with both endpoints in the vertex set. -/
def inducedBonds (R : Set V) : Finset E :=
  univ.filter fun e ↦ D.src e ∈ R ∧ D.dst e ∈ R

@[simp] theorem mem_inducedBonds {R : Set V} {e : E} :
    e ∈ D.inducedBonds R ↔ D.src e ∈ R ∧ D.dst e ∈ R := by
  simp [inducedBonds]

theorem inducedBonds_mono {R T : Set V} (h : R ⊆ T) :
    D.inducedBonds R ⊆ D.inducedBonds T := by
  intro e he
  obtain ⟨hx, hy⟩ := D.mem_inducedBonds.mp he
  exact D.mem_inducedBonds.mpr ⟨h hx, h hy⟩

/-- Any two members are linked using only bonds internal to the set. -/
def ConnectedOn (R : Set V) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, D.Linked (D.inducedBonds R) x y

/-- An open component stays connected when only its own vertices are retained. -/
theorem component_connected (A : Finset E) (p : V) :
    D.ConnectedOn {x | D.Linked A p x} := by
  let S := {x | D.Linked A p x}
  have h : D.Compatible A (fun x ↦ x ∈ S ∧ D.Linked (D.inducedBonds S) p x) := by
    intro e he
    have hxy := D.edge_linked A he
    apply propext
    constructor
    · rintro ⟨hx, hp⟩
      have hy : D.dst e ∈ S := Eq.trans hx hxy
      exact ⟨hy, Eq.trans hp (D.edge_linked _ (D.mem_inducedBonds.mpr ⟨hx, hy⟩))⟩
    rintro ⟨hy, hp⟩
    have hx : D.src e ∈ S := Eq.trans hy (Eq.symm hxy)
    have hl := D.edge_linked (D.inducedBonds S) (D.mem_inducedBonds.mpr ⟨hx, hy⟩)
    exact ⟨hx, Eq.trans hp (Eq.symm hl)⟩
  have link : ∀ x ∈ S, D.Linked (D.inducedBonds S) p x :=
    fun _ hx ↦ ((D.eq_of_compatible A h hx).mp ⟨rfl, rfl⟩).2
  exact fun x hx y hy ↦ Eq.trans (Eq.symm (link x hx)) (link y hy)

variable (R : Set V) (p : V)

/-- The component of the protected point in the graph remaining after removing the exterior. -/
def hole : Set V := {x | D.Linked (D.inducedBonds Rᶜ) p x}

theorem mem_hole : p ∈ D.hole R p := rfl

theorem hole_subset_compl (hp : p ∉ R) : D.hole R p ⊆ Rᶜ := by
  have h : D.Compatible (D.inducedBonds Rᶜ) (fun x ↦ x ∈ Rᶜ) := by
    intro e he
    obtain ⟨hx, hy⟩ := D.mem_inducedBonds.mp he
    exact propext (iff_of_true hx hy)
  exact fun _ hx ↦ (D.eq_of_compatible _ h hx).mp hp

theorem hole_connected (_hp : p ∉ R) : D.ConnectedOn (D.hole R p) :=
  D.component_connected (D.inducedBonds Rᶜ) p

/-- A connected protected region avoiding the exterior survives the filling operation. -/
theorem subset_hole {P : Set V} (hp : p ∈ P) (hPR : Disjoint P R) (hP : D.ConnectedOn P) :
    P ⊆ D.hole R p := by
  have hsub : P ⊆ Rᶜ := fun _ hx ↦ Set.disjoint_left.mp hPR hx
  exact fun x hx ↦ D.linked_mono _ (D.inducedBonds_mono hsub) (hP p hp x hx)

/-- Filling can discard interface bonds, but it cannot create new ones. -/
theorem hole_across (hp : p ∉ R) {e : E}
    (he : ¬ (D.src e ∈ D.hole R p ↔ D.dst e ∈ D.hole R p)) :
    ¬ (D.src e ∈ R ↔ D.dst e ∈ R) := by
  intro hr
  apply he
  by_cases hs : D.src e ∈ R
  · exact iff_of_false (fun hx ↦ D.hole_subset_compl R p hp hx hs)
      (fun hy ↦ D.hole_subset_compl R p hp hy (hr.mp hs))
  have h := D.edge_linked (D.inducedBonds Rᶜ) (D.mem_inducedBonds.mpr ⟨hs, mt hr.mpr hs⟩)
  exact ⟨fun hx ↦ Eq.trans hx h, fun hy ↦ Eq.trans hy (Eq.symm h)⟩

theorem hole_dst_mem (hp : p ∉ R) {e : E} (hs : D.src e ∈ D.hole R p)
    (hd : D.dst e ∉ D.hole R p) : D.dst e ∈ R := by
  by_contra hn
  exact D.hole_across R p hp (e := e) (fun h ↦ hd (h.mp hs))
    (iff_of_false (D.hole_subset_compl R p hp hs) hn)

theorem hole_src_mem (hp : p ∉ R) {e : E} (hs : D.src e ∉ D.hole R p)
    (hd : D.dst e ∈ D.hole R p) : D.src e ∈ R := by
  by_contra hn
  exact D.hole_across R p hp (e := e) (fun h ↦ hs (h.mpr hd))
    (iff_of_false hn (D.hole_subset_compl R p hp hd))

/-- Filling every other component preserves connectivity of the exterior. -/
theorem hole_compl_connected (hp : p ∉ R) (hD : ∀ x y, D.Linked univ x y)
    {o : V} (ho : o ∈ R) (hR : ∀ x ∈ R, D.Linked (D.inducedBonds R) o x) :
    D.ConnectedOn (D.hole R p)ᶜ := by
  let S := D.hole R p
  let B := D.inducedBonds Sᶜ
  have hsub : R ⊆ Sᶜ := fun _ hx hs ↦ D.hole_subset_compl R p hp hs hx
  have extLink : ∀ x ∈ R, D.Linked B o x :=
    fun x hx ↦ D.linked_mono _ (D.inducedBonds_mono hsub) (hR x hx)
  -- Collapse S to the exterior component's color. Crossing edges land in R on the other side.
  have h : D.Compatible univ (fun x ↦ x ∈ S ∨ D.Linked B o x) := by
    intro e _
    apply propext
    by_cases hs : D.src e ∈ S
    · apply iff_of_true (.inl hs)
      by_cases hd : D.dst e ∈ S
      · exact .inl hd
      exact .inr (extLink _ (D.hole_dst_mem R p hp hs hd))
    by_cases hd : D.dst e ∈ S
    · exact iff_of_true (.inr (extLink _ (D.hole_src_mem R p hp hs hd))) (.inl hd)
    have hxy := D.edge_linked B (D.mem_inducedBonds.mpr ⟨hs, hd⟩)
    exact ⟨fun hx ↦ .inr (Eq.trans (hx.resolve_left hs) hxy),
      fun hy ↦ .inr (Eq.trans (hy.resolve_left hd) (Eq.symm hxy))⟩
  have link : ∀ x ∈ Sᶜ, D.Linked B o x := by
    intro x hx
    exact ((D.eq_of_compatible univ h (hD o x)).mp (.inr (extLink o ho))).resolve_left hx
  exact fun x hx y hy ↦ Eq.trans (Eq.symm (link x hx)) (link y hy)


end StatMech.Network
