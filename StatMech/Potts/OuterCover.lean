module

public import StatMech.Potts.LocalGluing
import Mathlib.Tactic.Linarith

/-!
# Last exits and outer covers for square-box arms

At radius `2*v`, retain an exterior arm starting at an exterior neighbor of the disc.
Its entrance edge need not stay open. The two local separators can depend on the
configuration. If one open cluster contains both boundaries, it joins the local
arm to the exterior arm. Exact answers beyond `4*v` can be retained throughout.
-/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.Network

variable {V E : Type*} (G : Network V E)

/-- The outside endpoint of a boundary edge, in either orientation. -/
def ExitsAt (U : Set V) (e : E) (z : V) : Prop :=
  z ∉ U ∧ ((G.src e ∈ U ∧ G.dst e = z) ∨ (G.dst e ∈ U ∧ G.src e = z))

/-- The outer vertex boundary does not depend on the open edges. -/
def fringe (U : Set V) : Set V := {z | ∃ e, G.ExitsAt U e z}

variable {U : Set V} {A D : Finset E} {x y : V}

/-- An open edge out of `U` followed by a connection using only open edges in `D`.
Take `D` to consist of the edges with both endpoints outside `U`. -/
theorem last_exit [DecidableEq E] (hx : x ∈ U) (hy : y ∉ U) (h : G.Linked A x y)
    (hd : ∀ e ∈ A, G.src e ∉ U → G.dst e ∉ U → e ∈ D) :
    ∃ e ∈ A, ∃ z, G.ExitsAt U e z ∧ G.Linked (A ∩ D) z y := by
  by_contra hn
  let reach (z : V) := z ∉ U ∧ G.Linked (A ∩ D) z y
  have hc : G.Compatible A reach := by
    intro e he
    apply propext
    constructor
    · rintro ⟨hs, hl⟩
      have ht : G.dst e ∉ U :=
        fun ht ↦ hn ⟨e, he, _, ⟨hs, .inr ⟨ht, rfl⟩⟩, hl⟩
      have he' := G.edge_linked (A ∩ D) (mem_inter.mpr ⟨he, hd e he hs ht⟩)
      exact ⟨ht, Eq.trans (Eq.symm he') hl⟩
    rintro ⟨ht, hl⟩
    have hs : G.src e ∉ U :=
      fun hs ↦ hn ⟨e, he, _, ⟨ht, .inl ⟨hs, rfl⟩⟩, hl⟩
    have he' := G.edge_linked (A ∩ D) (mem_inter.mpr ⟨he, hd e he hs ht⟩)
    exact ⟨hs, Eq.trans he' hl⟩
  exact ((G.eq_of_compatible A hc h).mpr ⟨hy, rfl⟩).1 hx

/-- Every crossing of a region meets its outer vertex boundary. -/
theorem meets_fringe (hx : x ∈ U) (hy : y ∉ U) (h : G.Linked A x y) :
    ∃ z ∈ G.fringe U, G.Linked A x z ∧ G.Linked A z y := by
  obtain ⟨e, _, z, hz, hl⟩ := G.last_exit hx hy h (D := A) (fun _ he _ _ ↦ he)
  have hzy := G.linked_mono _ inter_subset_left hl
  exact ⟨z, ⟨e, hz⟩, Eq.trans h (Eq.symm hzy), hzy⟩

/-- The starting neighbor can already be on the larger boundary. -/
theorem meets_larger_fringe {W : Set V} (hw : U ⊆ W) (hx : x ∈ G.fringe U)
    (hy : y ∉ W) (h : G.Linked A x y) : ∃ z ∈ G.fringe W, G.Linked A z y := by
  by_cases hx' : x ∈ W
  · obtain ⟨z, hz, _, hl⟩ := G.meets_fringe hx' hy h
    exact ⟨z, hz, hl⟩
  refine ⟨x, ?_, h⟩
  obtain ⟨e, _, he⟩ := hx
  refine ⟨e, hx', ?_⟩
  exact he.imp (fun h ↦ ⟨hw h.1, h.2⟩) (fun h ↦ ⟨hw h.1, h.2⟩)

end StatMech.Network

namespace StatMech.Reveal

/-- Retaining arbitrary observations on the far edges preserves the outer conditions. -/
theorem OuterPart.with_far {E : Type*} [DecidableEq E] {far near : Finset E}
    {H : Finset E → Prop} (ho : OuterPart far near H) (hn : far ⊆ near)
    (J : Finset E → Prop) : OuterPart far near (fun A ↦ H A ∧ J (A ∩ far)) := by
  constructor
  · rintro A B ⟨ha, hj⟩ hb
    refine ⟨ho.1 A B ha hb, ?_⟩
    rwa [union_inter_distrib_right, show B ∩ far = ∅ from hb, union_empty]
  rintro A B ⟨ha, hj⟩ hb
  refine ⟨ho.2 A B ha hb, ?_⟩
  have hsub : far ⊆ B := hn.trans hb
  rwa [inter_assoc, inter_eq_right.mpr hsub]

end StatMech.Reveal

namespace StatMech.ThreeState.SquareBox.Increasing
open Network Reveal SpinExhaustion

variable {m : ℕ} {u v R a : ℝ} {A : Finset (Edge m)}

private theorem start_mem {x y : ℤ × ℤ} (hne : x ≠ y)
    (h : (openGraph squareLattice (globalBonds m A)).Reachable x y) : x ∈ box m := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => exact (hne rfl).elim
  | cons h _ =>
    obtain ⟨e, _, he⟩ := (global_adj m A _ _).mp h
    rcases Sym2.eq_iff.mp he with ⟨hx, _⟩ | ⟨_, hx⟩
    · exact hx ▸ e.val.1.property
    · exact hx ▸ e.val.2.property

/-- Disjoint radii rule out a trivial path at an isolated site outside the box. -/
theorem outer_cross_box (hr : u ≤ R) (A : Finset (Edge m)) :
    (cross u R).atBox m A ↔ WiredCut.Arm (net m) (disc u m) (disc R m)ᶜ A := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    have hne : x ≠ y := by
      rintro rfl
      exact (not_lt.mpr (hr.trans hy)) hx
    let z : Vertex m := ⟨x, start_mem hne h⟩
    obtain ⟨w, rfl, hl⟩ := (global_reachable_iff m A z y).mp h
    exact ⟨z, hx, w, not_lt.mpr hy, hl⟩
  rintro ⟨x, hx, y, hy, h⟩
  exact ⟨x.val, y.val, hx, le_of_not_gt hy, (global_reachable m A x y).mpr h⟩

/-- The start need only be a neighbor. The edge entering it is dropped. -/
def outerArm (v R : ℝ) (m : ℕ) (A : Finset (Edge m)) : Prop :=
  WiredCut.Arm (net m) ((net m).fringe (disc (2*v) m)) (disc R m)ᶜ (A ∩ beyond (2*v) m)

theorem outerArm_of_cross (hu : u ≤ 2*v) (hr : 2*v ≤ R) (h : (cross u R).atBox m A) :
    outerArm v R m A := by
  obtain ⟨x, hx, y, hy, hxy⟩ := (outer_cross_box (hu.trans hr) A).mp h
  have hx' : x ∈ disc (2*v) m := lt_of_lt_of_le hx hu
  have hy' : y ∉ disc (2*v) m := fun h ↦ hy (lt_of_lt_of_le h hr)
  obtain ⟨e, _, z, hz, hl⟩ := (net m).last_exit hx' hy' hxy (D := beyond (2*v) m)
    (fun e _ hs ht ↦ mem_filter.mpr ⟨mem_univ e, hs, ht⟩)
  exact ⟨z, ⟨e, hz⟩, y, hy, hl⟩

theorem outerArm_outerPart (v R : ℝ) (m : ℕ) :
    OuterPart (beyond (4*v) m) (beyond (2*v) m) (outerArm v R m) := by
  constructor
  · rintro A B ⟨x, hx, y, hy, h⟩ _
    refine ⟨x, hx, y, hy, (net m).linked_mono _ ?_ h⟩
    intro e he
    obtain ⟨ha, hd⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨mem_union_left _ ha, hd⟩
  intro A B ha hb
  unfold outerArm
  rwa [inter_assoc, inter_eq_right.mpr (show beyond (2*v) m ⊆ B from hb)]

/-- Two separating boundaries linked by local open paths. Their shapes may depend on
the configuration and no bonds are individually prescribed. -/
def joinedBands (u v : ℝ) (m : ℕ) (A : Finset (Edge m)) : Prop :=
  ∃ D W : Set (Vertex m), disc u m ⊆ D ∧ D ⊆ disc v m ∧
    disc (2*v) m ⊆ W ∧ W ⊆ disc (4*v) m ∧
    ∀ z ∈ (net m).fringe D, ∀ w ∈ (net m).fringe W,
      (net m).Linked (A \ beyond (4*v) m) z w

theorem joinedBands_mono (u v : ℝ) (m : ℕ) : Monotone (joinedBands u v m) := by
  rintro A B hab ⟨D, W, hd, hd', hw, hw', hl⟩
  exact ⟨D, W, hd, hd', hw, hw', fun z hz w hw ↦
    (net m).linked_mono _ (sdiff_subset_sdiff_left _ hab) (hl z hz w hw)⟩

theorem joinedBands_support (u v : ℝ) (m : ℕ) (A : Finset (Edge m)) :
    joinedBands u v m A ↔ joinedBands u v m (A \ beyond (4*v) m) := by
  unfold joinedBands
  rw [Finset.sdiff_sdiff_left', inter_self]

/-- The local arm reaches the first boundary. The retained arm reaches the second,
even if it starts there. Concatenation gives the full arm from the inner disc. -/
theorem joinedBands_cross (hu : u ≤ v) (hr : 4*v ≤ R) (hg : joinedBands u v m A)
    (hi : (cross u v).atBox m A) (ho : outerArm v R m A) : (cross u R).atBox m A := by
  obtain ⟨D, W, hd, hd', hw, hw', hl⟩ := hg
  obtain ⟨x, hx, t, ht, hxt⟩ := (outer_cross_box hu A).mp hi
  obtain ⟨z, hz, hxz, _⟩ := (net m).meets_fringe (hd hx) (fun h ↦ ht (hd' h)) hxt
  obtain ⟨s, hs, y, hy, hsy⟩ := ho
  have hy' : y ∉ W := fun h ↦ hy (lt_of_lt_of_le (hw' h) hr)
  obtain ⟨w, hw, hwy⟩ := (net m).meets_larger_fringe hw hs hy' hsy
  have hzw := (net m).linked_mono _ sdiff_subset (hl z hz w hw)
  refine ⟨x.val, y.val, hx, le_of_not_gt hy, (global_reachable m A x y).mpr ?_⟩
  exact Eq.trans hxz (Eq.trans hzw ((net m).linked_mono _ inter_subset_left hwy))

namespace LocalGluing

variable (L : LocalGluing m u v a)

/-- A local geometric condition, independent of the distant target and all answers. -/
def JoinsBands : Prop := ∀ A, L.glue A → joinedBands u v m A

theorem root_covers (hj : L.JoinsBands) (hr : 4*v ≤ R) :
    L.root.Covers ((cross u R).atBox m) (((cross u R).both (point v)).atBox m) := by
  have hv := L.pos
  refine ⟨outerArm v R m, outerArm_outerPart v R m, ?_, ?_⟩
  · intro A ha
    refine ⟨outerArm_of_cross (by have := L.radius.2; linarith) (by linarith) ha, ?_⟩
    obtain ⟨x, y, hx, hy, h⟩ := ha
    exact ⟨x, y, hx, (show v ≤ R by linarith).trans hy, h⟩
  intro A ho hg
  exact ⟨joinedBands_cross L.radius.2.le hr (hj A hg.2) (point_subset L.radius.1 hg.1) ho,
    hg.1⟩

/-- The entire far observation is preserved, including any negative answers. -/
theorem failure_covers (hj : L.JoinsBands) (hr : 4*v ≤ R)
    {K : Finset (Edge m) → Prop} (J : Finset (Edge m) → Prop)
    (hk : ∀ A, K A ↔ (cross u R).atBox m A ∧ J (A ∩ beyond (4*v) m)) :
    L.failure.Covers (fun A ↦ K A ∧ (point v).atBox m A) K := by
  have hv := L.pos
  refine ⟨_, (outerArm_outerPart v R m).with_far L.nested J, ?_, ?_⟩
  · rintro A ⟨ha, hp⟩
    obtain ⟨hc, hJ⟩ := (hk A).mp ha
    exact ⟨⟨outerArm_of_cross (by have := L.radius.2; linarith) (by linarith) hc, hJ⟩, hp⟩
  rintro A ⟨ho, hJ⟩ hg
  exact (hk A).mpr ⟨joinedBands_cross L.radius.2.le hr (hj A hg.2) hg.1 ho, hJ⟩

/-- In the upper history, `N` is the unseen set and `U` records the closed answers. -/
theorem failure_covers_answers (hj : L.JoinsBands) (hr : 4*v ≤ R)
    {N U : Finset (Edge m)} {K : Finset (Edge m) → Prop}
    (hn : ∀ e ∉ N, e ∈ beyond (4*v) m)
    (hk : ∀ A, K A ↔ (cross u R).atBox m A ∧ (∀ e ∉ N, e ∉ A ↔ e ∈ U)) :
    L.failure.Covers (fun A ↦ K A ∧ (point v).atBox m A) K := by
  apply L.failure_covers hj hr (fun A ↦ ∀ e ∉ N, e ∉ A ↔ e ∈ U)
  intro A
  rw [hk]
  refine and_congr_right fun _ ↦ forall_congr' fun e ↦ forall_congr' fun he ↦ ?_
  simp [hn e he]

end LocalGluing

namespace Band

/-- A single configuration witnessing strict positivity for the local law. -/
def fullLocal (v : ℝ) (m : ℕ) := (univ : Finset (Edge m)) \ beyond (4*v) m

private theorem interior_linked {x : Vertex m} (hx : x ∈ disc (2*v) m) :
    (net m).Linked (fullLocal v m) x (armOrigin m) := by
  -- The smallest concentric square containing x lies inside the disc of radius 4v.
  let k := max x.val.1.natAbs x.val.2.natAbs
  have hm : k ≤ m := by
    have h := x.property
    simp only [box, mem_product, mem_Icc] at h
    unfold k
    omega
  have hk : (k : ℝ) < 2*v := by
    have h₁ : |(x.val.1 : ℝ)| < 2*v := by
      simpa [squarePoint] using (Complex.abs_re_le_norm _).trans_lt hx
    have h₂ : |(x.val.2 : ℝ)| < 2*v := by
      simpa [squarePoint] using (Complex.abs_im_le_norm _).trans_lt hx
    simpa [k] using max_lt h₁ h₂
  let f (z : Vertex k) : Vertex m := ⟨z.val, box_mono hm z.property⟩
  have hsub (z : Vertex k) : f z ∈ disc (4*v) m := by
    have hz := z.property
    simp only [box, mem_product, mem_Icc] at hz
    have h₁ : |(z.val.1 : ℝ)| ≤ (k : ℝ) := by
      exact_mod_cast (abs_le.mpr hz.1 : |z.val.1| ≤ (k : ℤ))
    have h₂ : |(z.val.2 : ℝ)| ≤ (k : ℝ) := by
      exact_mod_cast (abs_le.mpr hz.2 : |z.val.2| ≤ (k : ℤ))
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    simp only [f, squarePoint, Nat.cast_zero, zero_add, div_one, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re,
      Complex.mul_I_im, neg_zero, add_zero]
    linarith
  have hc : (net k).Compatible univ (fun z ↦ (net m).block (fullLocal v m) (f z)) := by
    intro e _
    let g : Edge m := ⟨(f e.val.1, f e.val.2), e.property⟩
    refine (net m).edge_linked (fullLocal v m) (e := g) (mem_sdiff.mpr ⟨mem_univ _, ?_⟩)
    exact fun he ↦ (mem_filter.mp he).2.1 (hsub _)
  have hxk : x.val ∈ box k := by
    simp only [box, mem_product, mem_Icc, k]
    omega
  exact (net k).eq_of_compatible _ hc (connected ⟨x.val, hxk⟩ (armOrigin k))

private theorem fringe_linked {D : Set (Vertex m)} (hd : D ⊆ disc (2*v) m)
    (hv : 0 < v) {x : Vertex m} (hx : x ∈ (net m).fringe D) :
    (net m).Linked (fullLocal v m) x (armOrigin m) := by
  obtain ⟨e, _, he⟩ := hx
  have hs : D ⊆ disc (4*v) m :=
    fun _ h ↦ lt_of_lt_of_le (hd h) (show 2*v ≤ 4*v by linarith)
  rcases he with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have he' : e ∈ fullLocal v m :=
      mem_sdiff.mpr ⟨mem_univ _, fun he ↦ (mem_filter.mp he).2.1 (hs h)⟩
    exact Eq.trans (Eq.symm ((net m).edge_linked _ he')) (interior_linked (hd h))
  have he' : e ∈ fullLocal v m :=
    mem_sdiff.mpr ⟨mem_univ _, fun he ↦ (mem_filter.mp he).2.2 (hs h)⟩
  exact Eq.trans ((net m).edge_linked _ he') (interior_linked (hd h))

private theorem fullLocal_joined (hv : 0 < v) (hu : u ≤ v) :
    joinedBands u v m (fullLocal v m) := by
  apply (joinedBands_support u v m univ).mp
  have hd : disc u m ⊆ disc (2*v) m :=
    fun _ h ↦ lt_of_lt_of_le h (show u ≤ 2*v by linarith)
  refine ⟨disc u m, disc (2*v) m, Set.Subset.rfl, fun _ h ↦ lt_of_lt_of_le h hu,
    Set.Subset.rfl, fun _ h ↦ lt_of_lt_of_le h (show 2*v ≤ 4*v by linarith), ?_⟩
  intro z hz w hw
  exact Eq.trans (fringe_linked hd hv hz) (Eq.symm (fringe_linked Set.Subset.rfl hv hw))

theorem fullLocal_point (hv : 0 < v) (hm : v ≤ (m : ℝ)) :
    (point v).atBox m (fullLocal v m) := by
  rw [point_box]
  refine (armEvent_restrict (A := univ) (Finset.subset_univ _) ?_).mp ?_
  · intro e he h
    refine mem_sdiff.mpr ⟨he, fun hn ↦ ?_⟩
    obtain ⟨_, hs, ht⟩ := mem_filter.mp hn
    exact h.elim (fun h ↦ hs (lt_of_lt_of_le h (by linarith)))
      (fun h ↦ ht (lt_of_lt_of_le h (by linarith)))
  let y : Vertex m := ⟨(m, 0), by simp [box]⟩
  refine ⟨y, ?_, connected _ _⟩
  simpa [squarePoint, y] using hm

variable (B : Band m v)

private theorem low_pos {P : Finset (Edge m) → Prop} (hp : P (fullLocal v m)) :
    0 < event B.low P := by
  rw [low, condition_event]
  refine div_pos ?_ B.free
  rw [event_sum]
  apply sum_pos'
  · intro A _
    split
    · exact Weight.prob_nonneg _ _
    exact le_rfl
  have hs : shutEdges (beyond (4*v) m) (fullLocal v m) := by
    exact disjoint_iff_inter_eq_empty.mp sdiff_disjoint
  refine ⟨fullLocal v m, mem_univ _, ?_⟩
  rw [ite_eq_left (And.intro hs hp), Weight.prob]
  exact mul_pos (inv_pos.mpr (squareFK m).total_pos)
    (mul_pos (Finset.prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by norm_num)) (pow_pos (by norm_num) _))

/-- Local comparison ratio for one test. -/
def joinedRatio (u : ℝ) (P : Finset (Edge m) → Prop) : ℝ :=
  event B.high P / event B.low (fun A ↦ P A ∧ joinedBands u v m A)

/-- This cost depends only on the two local tests and the local separators. -/
def joinedCost (u : ℝ) : ℝ :=
  max (B.joinedRatio u ((point v).atBox m)) (B.joinedRatio u ((cross u v).atBox m))

theorem compare_joined (hu : u ≤ v) {P : Finset (Edge m) → Prop}
    (hp : P (fullLocal v m)) (h : B.joinedRatio u P ≤ a) :
    B.Comparison a (joinedBands u v m) P := by
  have hpos := B.low_pos (P := fun A ↦ P A ∧ joinedBands u v m A)
    ⟨hp, fullLocal_joined B.pos hu⟩
  exact ⟨hpos, (div_le_iff₀ hpos).mp h⟩

/-- A gluing law in every box reaching radius `v`. The witness used to prove positivity
does not constrain the gluing event. No scale-uniform bound on the cost is claimed. -/
def joinedGluing (hu : 0 < u) (hv : u < v) (hm : v ≤ (m : ℝ)) :
    LocalGluing m u v (B.joinedCost u) where
  toBand := B
  radius := ⟨hu, hv⟩
  cost := (div_nonneg (event_nonneg _ _) (event_nonneg _ _)).trans (le_max_left _ _)
  glue := joinedBands u v m
  increasing := joinedBands_mono u v m
  support := joinedBands_support u v m
  point_cmp := B.compare_joined hv.le (fullLocal_point B.pos hm) (le_max_left _ _)
  disc_cmp := B.compare_joined hv.le (point_subset hu (fullLocal_point B.pos hm))
    (le_max_right _ _)

theorem joinedGluing_joins (hu : 0 < u) (hv : u < v) (hm : v ≤ (m : ℝ)) :
    (B.joinedGluing hu hv hm).JoinsBands := fun _ h ↦ h

end Band

end StatMech.ThreeState.SquareBox.Increasing
