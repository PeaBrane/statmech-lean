module

public import StatMech.Potts.LocalGluing

/-!
# Square separators for the finite FK exploration

The cut protects precisely the bonds incident to the strict interior of a concentric square.
The perimeter belongs to the exterior. When it is open, every boundary vertex can walk to
the southwest corner without using a protected bond. The conditional point-arm probability
on these histories is independent of the distant target and is strictly between zero and one
when the source disc contains the first neighbour of zero and the radii are separated.
No uniform lower bound on the probability of an open perimeter is asserted.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox.SquareSeparator
open SpinExhaustion Increasing Network Reveal

variable {m r : ℕ} {u v R S : ℝ}

/-- The strict interior in lattice units. -/
def interior (r m : ℕ) : Set (Vertex m) :=
  {x | |x.val.1| < (r : ℤ) ∧ |x.val.2| < (r : ℤ)}

/-- The boundary includes the four corners. -/
def boundary (r m : ℕ) : Set (Vertex m) :=
  {x | x.val ∈ box r ∧ x ∉ interior r m}

def perimeter (r m : ℕ) : Finset (Edge m) :=
  univ.filter fun e ↦ (net m).src e ∈ boundary r m ∧ (net m).dst e ∈ boundary r m

def corner (h : r ≤ m) : Vertex m :=
  ⟨(-(r : ℤ), -(r : ℤ)), box_mono h (by simp [box])⟩

/-- All bonds touching the strict interior are protected, including those exiting it. -/
def cut (h : r ≤ m) : (net m).WiredCut where
  inside := interior r m
  edges := univ.filter fun e ↦ (net m).src e ∈ interior r m ∨ (net m).dst e ∈ interior r m
  anchor := corner h
  anchor_out := by simp [corner, interior]
  exterior := by
    intro e he
    simpa using he

theorem mem_edges (h : r ≤ m) (e : Edge m) :
    e ∈ (cut h).edges ↔ (net m).src e ∈ interior r m ∨ (net m).dst e ∈ interior r m := by
  simp [cut]

theorem perimeter_outside (h : r ≤ m) : Disjoint (perimeter r m) (cut h).edges := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hi
  obtain ⟨_, hs, hd⟩ := mem_filter.mp he
  exact ((mem_edges h e).mp hi).elim hs.2 hd.2

private def depth (r : ℕ) (x : Vertex m) : ℕ :=
  (x.val.1 + r).toNat + (x.val.2 + r).toNat

-- A vertical step down a vertical side, or a horizontal step along the top or bottom.
private theorem predecessor (h : r ≤ m) (x : Vertex m) (hx : x ∈ boundary r m)
    (hne : x ≠ corner h) :
    ∃ y ∈ boundary r m, Forward y.val x.val ∧ depth r y < depth r x := by
  have hn : ¬(x.val.1 = -(r : ℤ) ∧ x.val.2 = -(r : ℤ)) :=
    fun e ↦ hne (Subtype.ext (Prod.ext e.1 e.2))
  simp only [boundary, Set.mem_ofPred_eq, box, mem_product, mem_Icc, interior, abs_lt] at hx
  by_cases hv : (x.val.1 = -(r : ℤ) ∨ x.val.1 = (r : ℤ)) ∧ -(r : ℤ) < x.val.2
  · have ho : ¬|x.val.1| < (r : ℤ) := by rw [abs_lt]; omega
    refine ⟨⟨(x.val.1, x.val.2 - 1), ?_⟩, ⟨?_, fun hi ↦ ho hi.1⟩, .inr ⟨rfl, ?_⟩, ?_⟩ <;>
      simp [box, depth] <;> omega
  have ho : ¬|x.val.2| < (r : ℤ) := by rw [abs_lt]; omega
  refine ⟨⟨(x.val.1 - 1, x.val.2), ?_⟩, ⟨?_, fun hi ↦ ho hi.2⟩, .inl ⟨?_, rfl⟩, ?_⟩ <;>
    simp [box, depth] <;> omega

/-- Connectivity on the perimeter alone, including when the square fills the whole box. -/
theorem boundary_linked (h : r ≤ m) (x : Vertex m) (hx : x ∈ boundary r m) :
    (net m).Linked (perimeter r m) x (corner h) := by
  induction x using (measure (depth (m := m) r)).wf.induction with
  | h x ih =>
    by_cases he : x = corner h
    · subst x
      rfl
    obtain ⟨y, hy, hf, hl⟩ := predecessor h x hx he
    let e : Edge m := ⟨(y, x), hf⟩
    have hem : e ∈ perimeter r m := mem_filter.mpr ⟨mem_univ _, hy, hx⟩
    exact Eq.trans (Eq.symm ((net m).edge_linked _ hem)) (ih y hl hy)

theorem exterior_linked [DecidableEq (Edge m)] (h : r ≤ m)
    {A : Finset (Edge m)} (ha : perimeter r m ⊆ A)
    (x : Vertex m) (hx : x ∈ boundary r m) :
    (net m).Linked (A \ (cut h).edges) x (cut h).anchor := by
  refine (net m).linked_mono _ ?_ (boundary_linked h x hx)
  exact fun _ he ↦ mem_sdiff.mpr ⟨ha he, Finset.disjoint_left.mp (perimeter_outside h) he⟩

private theorem endpoints (h : r ≤ m) (e : Edge m) (he : e ∈ (cut h).edges) :
    ((net m).src e).val ∈ box r ∧ ((net m).dst e).val ∈ box r := by
  have hf : Forward ((net m).src e).val ((net m).dst e).val := e.property
  rw [mem_edges h e] at he
  simp only [interior, Set.mem_ofPred_eq, abs_lt] at he
  unfold Forward at hf
  simp only [box, mem_product, mem_Icc]
  omega

/-- The nearest-neighbour property forces every exterior endpoint onto the open perimeter. -/
theorem wired (h : r ≤ m) {A : Finset (Edge m)} (ha : perimeter r m ⊆ A) :
    (cut h).Wired A := by
  let _ : DecidableEq (Edge m) := fun _ _ ↦ Classical.propDecidable _
  intro e he
  obtain ⟨hs, hd⟩ := endpoints h e he
  exact ⟨fun hx ↦ exterior_linked h ha _ ⟨hs, hx⟩, fun hx ↦ exterior_linked h ha _ ⟨hd, hx⟩⟩

private theorem coord_lt {p : ℤ × ℤ} (hp : ‖squarePoint 0 p‖ < (r : ℝ)) :
    |p.1| < (r : ℤ) ∧ |p.2| < (r : ℤ) := by
  have hx : |(p.1 : ℝ)| < (r : ℝ) := by
    simpa [squarePoint] using (Complex.abs_re_le_norm _).trans_lt hp
  have hy : |(p.2 : ℝ)| < (r : ℝ) := by
    simpa [squarePoint] using (Complex.abs_im_le_norm _).trans_lt hp
  exact_mod_cast And.intro hx hy

theorem disc_subset (h : r ≤ m) (hv : v ≤ (r : ℝ)) : disc v m ⊆ (cut h).inside :=
  fun _ hx ↦ coord_lt (lt_of_lt_of_le hx hv)

theorem point_local (h : r ≤ m) (hv : v ≤ (r : ℝ)) :
    (cut h).LocalTest ((point v).atBox m) :=
  Increasing.point_local _ (disc_subset h hv)

theorem inside_subset_disc (h : r ≤ m) (hR : 2 * (r : ℝ) ≤ R) :
    (cut h).inside ⊆ disc R m := by
  intro x hx
  change |x.val.1| < (r : ℤ) ∧ |x.val.2| < (r : ℤ) at hx
  have h₁ : |(x.val.1 : ℝ)| < (r : ℝ) := by exact_mod_cast hx.1
  have h₂ : |(x.val.2 : ℝ)| < (r : ℝ) := by exact_mod_cast hx.2
  apply lt_of_lt_of_le _ hR
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  simpa [squarePoint, two_mul] using add_lt_add h₁ h₂

/-- All possible starting sites are in the finite box. -/
theorem cross_iff_arm (hu : u ≤ (m : ℝ)) (R : ℝ) (A : Finset (Edge m)) :
    (cross u R).atBox m A ↔ WiredCut.Arm (net m) (disc u m) (disc R m)ᶜ A := by
  constructor
  · rintro ⟨x, y, hx, hy, hl⟩
    have hxm : x ∈ box m := by
      have ht := coord_lt (hx.trans_le hu)
      simp only [abs_lt] at ht
      simp only [box, mem_product, mem_Icc]
      omega
    obtain ⟨z, rfl, hz⟩ := (global_reachable_iff m A ⟨x, hxm⟩ y).mp hl
    exact ⟨⟨x, hxm⟩, hx, z, not_lt.mpr hy, hz⟩
  rintro ⟨x, hx, y, hy, hl⟩
  exact ⟨x.val, y.val, hx, le_of_not_gt hy, (global_reachable m A x y).mpr hl⟩

/-- A successful exterior transcript may impose other conditions, including closed bonds. -/
theorem history [d : DecidableEq (Edge m)] (h : r ≤ m) (hu : u ≤ (r : ℝ))
    (hR : 2 * (r : ℝ) ≤ R) {J : Finset (Edge m) → Prop}
    (hJ : ∀ A, J A ↔ J (A \ (cut h).edges)) (ho : ∀ A, J A → perimeter r m ⊆ A) :
    (cut h).History (disc u m) (fun A ↦ (cross u R).atBox m A ∧ J A) := by
  have hd : d = (fun _ _ ↦ Classical.propDecidable _) := Subsingleton.elim _ _
  subst d
  refine ⟨(disc R m)ᶜ, J, Set.disjoint_left.mpr (fun _ hx hi ↦ hx (inside_subset_disc h hR hi)),
    fun A ↦ ?_⟩
  change (cross u R).atBox m A ∧ J A ↔ _
  rw [cross_iff_arm (m := m) (hu.trans (by exact_mod_cast h))]
  exact ⟨fun ha ↦ ⟨(hJ A).mp ha.2, wired h (ho A ha.2), ha.1⟩,
    fun ha ↦ ⟨ha.2.2, (hJ A).mpr ha.1⟩⟩

/-- The upper leaf obtained by finding every perimeter bond open. -/
theorem success (h : r ≤ m) (hu : u ≤ v) (hv : v ≤ (r : ℝ)) (hR : 2 * (r : ℝ) ≤ R) :
    disc v m ⊆ (cut h).inside ∧
    (cut h).History (disc u m) (fun A ↦ (cross u R).atBox m A ∧ perimeter r m ⊆ A) := by
  refine ⟨disc_subset h hv, history h (hu.trans hv) hR ?_ (fun _ ↦ id)⟩
  intro A
  exact ⟨fun ha _ he ↦ mem_sdiff.mpr ⟨ha he, Finset.disjoint_left.mp (perimeter_outside h) he⟩,
    fun ha ↦ ha.trans sdiff_subset⟩

private theorem point_univ (hR : R ≤ (m : ℝ)) : (point R).atBox m univ := by
  have hy : (m : ℝ) ≤ ‖squarePoint 0 (corner (le_refl m)).val‖ := by
    simpa [squarePoint, corner] using
      Complex.abs_re_le_norm (squarePoint 0 (corner (le_refl m)).val)
  exact (point_box R univ).mpr ⟨_, hR.trans hy, connected _ _⟩

private theorem prob_pos (A : Finset (Edge m)) : 0 < (squareFK m).prob A := by
  rw [Weight.prob]
  refine mul_pos (inv_pos.mpr (squareFK m).total_pos) ?_
  exact mul_pos (Finset.prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by norm_num))
    (pow_pos (by norm_num) _)

private theorem event_pos {P : Finset (Edge m) → Prop} (hp : P univ) :
    0 < event (squareFK m) P := by
  rw [event_sum]
  refine sum_pos' (fun A _ ↦ ?_) ⟨univ, mem_univ _, ?_⟩
  · split
    · exact (prob_pos _).le
    exact le_rfl
  rw [ite_eq_left hp]
  exact prob_pos _

/-- An all-open configuration witnesses the joint event at any target radius up to m. -/
theorem success_pos (r : ℕ) (hu : 0 < u) (hR : R ≤ (m : ℝ)) :
    0 < event (squareFK m) (fun A ↦ (cross u R).atBox m A ∧ perimeter r m ⊆ A) :=
  event_pos ⟨point_subset hu (point_univ hR), subset_univ _⟩

/-- Changing the outer target preserves the point-arm response on these positive histories. -/
theorem response_eq (h : r ≤ m) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ (r : ℝ))
    (hR : 2 * (r : ℝ) ≤ R) (hmR : R ≤ (m : ℝ))
    (hS : 2 * (r : ℝ) ≤ S) (hmS : S ≤ (m : ℝ)) :
    event (condition (squareFK m) _ (success_pos r hu hmR)) ((point v).atBox m) =
      event (condition (squareFK m) _ (success_pos r hu hmS)) ((point v).atBox m) := by
  rw [condition_event, condition_event]
  exact WiredCut.response_eq (disc_subset h (huv.trans hv)) (point_local h hv)
    (success h huv hv hR).2 (success h huv hv hS).2 (success_pos r hu hmR) (success_pos r hu hmS)

private def axis {i : ℕ} (h : i ≤ m) : Vertex m :=
  ⟨((i : ℤ), 0), by simp only [box, mem_product, mem_Icc]; omega⟩

private theorem axis_norm {i : ℕ} (h : i ≤ m) : ‖squarePoint 0 (axis h).val‖ = (i : ℝ) := by
  simp [axis, squarePoint]

private theorem axis_linked (hm : 1 ≤ m) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    (net m).Linked (beyond 1 m) (axis hm) (axis him) := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have h := (Nat.le_succ i).trans him
    have hf : Forward (axis h).val (axis him).val := .inl ⟨by simp [axis], rfl⟩
    let e : Edge m := ⟨(axis h, axis him), hf⟩
    have he : e ∈ beyond 1 m := by
      have out {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) : axis hj' ∉ disc 1 m := by
        change ¬‖squarePoint 0 (axis hj').val‖ < 1
        rw [axis_norm, not_lt]
        exact_mod_cast hj
      exact mem_filter.mpr ⟨mem_univ _, out hi h, out (hi.trans (Nat.le_succ i)) him⟩
    exact Eq.trans (ih h) ((net m).edge_linked _ he)

/-- The arm can start one step east of zero while the origin is isolated. -/
theorem isolated_origin (h : r ≤ m) (hu : 1 < u) (huv : u ≤ v) (hv : v ≤ (r : ℝ))
    (hR : R ≤ (m : ℝ)) :
    ((cross u R).atBox m (beyond 1 m) ∧ perimeter r m ⊆ beyond 1 m) ∧
      ¬ (point v).atBox m (beyond 1 m) := by
  have hr := (hu.le.trans huv).trans hv
  have hm : 1 ≤ m := Nat.le_trans (by exact_mod_cast hr) h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨(axis hm).val, (axis (le_refl m)).val, ?_, ?_,
      (global_reachable m _ _ _).mpr (axis_linked hm hm (le_refl m))⟩
    · simpa only [axis_norm, Nat.cast_one] using hu
    rwa [axis_norm]
  · intro e he
    obtain ⟨_, hs, hd⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, fun ht ↦ hs.2 (disc_subset h hr ht),
      fun ht ↦ hd.2 (disc_subset h hr ht)⟩
  intro hp
  obtain ⟨z, hz, hl⟩ := (point_box v _).mp hp
  have hc : (net m).Compatible (beyond 1 m) (fun x ↦ x ∈ disc 1 m) := by
    intro e he
    obtain ⟨_, hs, hd⟩ := mem_filter.mp he
    simp [hs, hd]
  have ho : armOrigin m ∈ disc 1 m := by simp [armOrigin, disc, squarePoint]
  exact not_lt.mpr ((hu.le.trans huv).trans hz) (((net m).eq_of_compatible _ hc hl).mp ho)

/-- Once the source disc contains a neighbour, the response is strictly between zero and one. -/
theorem response_mem_Ioo (h : r ≤ m) (hu : 1 < u) (huv : u ≤ v) (hv : v ≤ (r : ℝ))
    (hR : R ≤ (m : ℝ)) :
    event (condition (squareFK m) _ (success_pos r (zero_lt_one.trans hu) hR))
      ((point v).atBox m) ∈ Set.Ioo 0 1 := by
  have hu' := zero_lt_one.trans hu
  have hp := success_pos r hu' hR
  rw [condition_event]
  refine ⟨div_pos (event_pos ⟨⟨point_subset hu' (point_univ hR), subset_univ _⟩,
    point_univ (hv.trans (by exact_mod_cast h))⟩) hp, (div_lt_one hp).mpr ?_⟩
  rw [event_sum, event_sum]
  refine sum_lt_sum (fun A _ ↦ ?_) ⟨beyond 1 m, mem_univ _, ?_⟩
  · split
    · next ha => rw [ite_eq_left ha.1]
    split
    · exact (prob_pos _).le
    exact le_rfl
  obtain ⟨ha, hn⟩ := isolated_origin h hu huv hv hR
  rw [ite_eq_right (fun e ↦ hn e.2), ite_eq_left ha]
  exact prob_pos _

/-- Any path exiting a wired cut lies in the open component of its anchor. -/
theorem linked_anchor {V E : Type*} {G : Network V E} {C : G.WiredCut}
    {A : Finset E} (hw : C.Wired A) {x y : V} (hx : x ∈ C.inside) (hy : y ∉ C.inside)
    (hxy : G.Linked A x y) : G.Linked A x C.anchor := by
  -- Color the inside by its open clusters, and all exterior vertices by the anchor color.
  let f := fun z ↦ if z ∈ C.inside then G.block A z else G.block A C.anchor
  have hc : G.Compatible A f := by
    intro e he
    by_cases hi : e ∈ C.edges
    · have agree (z : V) (hz : z ∉ C.inside → G.Linked (A \ C.edges) z C.anchor) :
          f z = G.block A z :=
        ite_eq_left_iff.mpr fun hn ↦ Eq.symm (G.linked_mono _ sdiff_subset (hz hn))
      rw [agree _ (hw e hi).1, agree _ (hw e hi).2]
      exact G.edge_linked A he
    simp only [f, ite_eq_right (C.exterior e hi).1, ite_eq_right (C.exterior e hi).2]
  simpa only [Linked, f, ite_eq_left hx, ite_eq_right hy] using G.eq_of_compatible A hc hxy

/-- Two arms leaving the square meet in the open component containing the perimeter. -/
theorem join (h : r ≤ m) (hu : 0 < u) (hur : u ≤ (r : ℝ))
    (hv : 2 * (r : ℝ) ≤ v) (hR : 2 * (r : ℝ) ≤ R) (A : Finset (Edge m))
    (hp : (point v).atBox m A) (hc : (cross u R).atBox m A) (ha : perimeter r m ⊆ A) :
    (point R).atBox m A := by
  obtain ⟨z, hz, hl⟩ := (point_box v A).mp hp
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    (cross_iff_arm (m := m) (hur.trans (by exact_mod_cast h)) R A).mp hc
  have ho : armOrigin m ∈ disc u m := by simpa [disc, armOrigin, squarePoint] using hu
  have hw := wired h ha
  have h₁ := linked_anchor hw (disc_subset h hur ho)
    (fun hi ↦ not_lt.mpr hz (inside_subset_disc h hv hi)) hl
  have h₂ := linked_anchor hw (disc_subset h hur hx)
    (fun hi ↦ hy (inside_subset_disc h hR hi)) hxy
  exact (point_box R A).mpr ⟨y, le_of_not_gt hy, Eq.trans h₁ (Eq.trans (Eq.symm h₂) hxy)⟩

/-- A finite bridge with the exact error for the single prescribed perimeter. -/
theorem bridge (h : r ≤ m) (hu : 0 < u) (hur : u ≤ (r : ℝ))
    (hv : 2 * (r : ℝ) ≤ v) (hR : 2 * (r : ℝ) ≤ R) :
    Bridge u v R (1 - event (squareFK m) (openEdges (perimeter r m))) m := by
  refine ⟨openEdges (perimeter r m), fun _ _ hab ha ↦ Finset.Subset.trans ha hab, ?_,
    join h hu hur hv hR⟩
  rw [sub_sub_cancel]

end StatMech.ThreeState.SquareBox.SquareSeparator
