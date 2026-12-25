module

public import StatMech.FK.Gluing.Few

/-!
# Opening links

For a set `T` of vertices with a link we open the links at the vertices of `T`, and we close all
other edges at the inner vertices of these links (`rewire`). At the vertices of `T` where the first
edge of the link has a smaller number than the next edge of the path, we exchange the two numbers
(`reorder`).

* `Gluing.isPath_rewire`: the smallest path does not change.
* `Gluing.mem_iff`: the set `T` can be found from the new configuration.
* `rewire_sdiff`, `reorder_inj`: the old configuration can be found from the new one, from the state
  of the edges near `T`, and from the set of the vertices with an exchange.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E : Type*} [Fintype V] [Fintype E] {G : Network V E} {v : E → ℝ} {a b : ℝ} {c : ℕ}
variable {B₁ B₂ DA DB D A₀ K : Set V} {A : Finset E} {u u' : V → Equiv.Perm V} {l : List V}
variable [PseudoMetricSpace V] {r R : ℝ} {T : Finset V} {g : V}

/-! ### The new configuration -/

variable (G) in
/-- A link at `g`, if there is one. -/
def linkOf (v : E → ℝ) (a R : ℝ) (D B₁ K : Set V) (l : List V) (g : V) :
    V × V × Set V × Finset E :=
  if h : ∃ d, G.LinkAt v a R D B₁ {w | w ∈ l} K g d then h.choose else (g, g, ∅, ∅)

theorem linkOf_spec (h : g ∈ G.links v a R D B₁ K l) :
    G.LinkAt v a R D B₁ {w | w ∈ l} K g (G.linkOf v a R D B₁ K l g) := by
  have h := (mem_filter.mp h).2.2
  rw [linkOf, dite_eq_left h]
  exact h.choose_spec

variable (G) in
/-- The inner vertices of the links at the vertices of `T`. -/
def innerOf (v : E → ℝ) (a R : ℝ) (D B₁ K : Set V) (l : List V) (T : Finset V) : Set V :=
  {x | ∃ g ∈ T, x ∈ (G.linkOf v a R D B₁ K l g).2.2.1}

variable (G) in
/-- The links at the vertices of `T` are opened, and all other edges at their inner vertices are
closed. -/
def rewire (v : E → ℝ) (a R : ℝ) (D B₁ K : Set V) (l : List V) (T : Finset V) (A : Finset E) :
    Finset E :=
  {e ∈ A | G.src e ∉ G.innerOf v a R D B₁ K l T ∧ G.dst e ∉ G.innerOf v a R D B₁ K l T} ∪
    T.biUnion fun g ↦ (G.linkOf v a R D B₁ K l g).2.2.2

/-- The vertex after `g`, or `g` itself. -/
def nextOf (l : List V) (g : V) : V := (next l g).getD g

variable (G) in
/-- The vertices at which the link comes before the next edge of the path. -/
def early (v : E → ℝ) (a R : ℝ) (D B₁ K : Set V) (l : List V) (u : V → Equiv.Perm V)
    (T : Finset V) : Finset V :=
  {g ∈ T | order u g (G.linkOf v a R D B₁ K l g).1 < order u g (nextOf l g)}

variable (G) in
/-- At the vertices in `early` the numbers of the link and of the next edge are exchanged. -/
def reorder (v : E → ℝ) (a R : ℝ) (D B₁ K : Set V) (l : List V) (T : Finset V)
    (u : V → Equiv.Perm V) (g : V) : Equiv.Perm V :=
  if g ∈ G.early v a R D B₁ K l u T then
    (Equiv.swap (G.linkOf v a R D B₁ K l g).1 (nextOf l g)).trans (u g) else u g

theorem reorder_inj (h : G.reorder v a R D B₁ K l T u = G.reorder v a R D B₁ K l T u')
    (he : G.early v a R D B₁ K l u T = G.early v a R D B₁ K l u' T) : u = u' := by
  funext g
  have h := congrFun h g
  rw [reorder, reorder, he] at h
  split_ifs at h
  · refine Equiv.ext fun x ↦ ?_
    have h' := Equiv.congr_fun h (Equiv.swap (G.linkOf v a R D B₁ K l g).1 (nextOf l g) x)
    simpa only [Equiv.trans_apply, Equiv.swap_apply_self] using h'
  · exact h

/-- The order after the exchange has the properties that are needed for `Surgery.least`. -/
theorem reorder_spec {y : V} (hy : next l g = some y) :
    (∀ y', order u g y ≤ order u g y' → order (G.reorder v a R D B₁ K l T u) g y ≤
      order (G.reorder v a R D B₁ K l T u) g y') ∧
    (g ∈ T → order (G.reorder v a R D B₁ K l T u) g y ≤
      order (G.reorder v a R D B₁ K l T u) g (G.linkOf v a R D B₁ K l g).1) := by
  have hn : nextOf l g = y := by rw [nextOf, hy, Option.getD_some]
  set w := (G.linkOf v a R D B₁ K l g).1 with hw
  by_cases hg : g ∈ G.early v a R D B₁ K l u T
  · have hlt : order u g w < order u g y := hn ▸ (mem_filter.mp hg).2
    have key (x : V) : order (G.reorder v a R D B₁ K l T u) g x =
        order u g (Equiv.swap w y x) := by
      rw [order, reorder, ite_eq_left hg, hn]
      rfl
    refine ⟨fun y' hy' ↦ ?_, fun _ ↦ ?_⟩
    · rw [key, key, Equiv.swap_apply_right]
      by_cases h₁ : y' = y
      · rw [h₁, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ (h ▸ hy').not_gt hlt) h₁]
        exact hlt.le.trans hy'
    · rw [key, key, Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact hlt.le
  · have key (x : V) : order (G.reorder v a R D B₁ K l T u) g x = order u g x := by
      rw [order, reorder, ite_eq_right hg]
      rfl
    refine ⟨fun y' hy' ↦ by rwa [key, key], fun hT ↦ ?_⟩
    rw [key, key]
    exact not_lt.mp fun h ↦ hg (mem_filter.mpr ⟨hT, by rwa [hn]⟩)

/-! ### The edges that are changed -/

theorem mem_near_of_inner (hT : T ⊆ G.links v a R D B₁ K l) {e : E} (he : v e ≠ 0)
    (h : G.src e ∈ G.innerOf v a R D B₁ K l T ∨ G.dst e ∈ G.innerOf v a R D B₁ K l T) :
    e ∈ T.biUnion (G.near v R) := by
  obtain ⟨g, hg, h⟩ | ⟨g, hg, h⟩ := h
  · exact mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨mem_univ _, he,
      .inl ((linkOf_spec (hT hg)).2.2 _ h).1⟩⟩
  · exact mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨mem_univ _, he,
      .inr ((linkOf_spec (hT hg)).2.2 _ h).1⟩⟩

/-- The new edges have activity at least `a`, and they have an inner vertex. -/
theorem of_mem_links (hT : T ⊆ G.links v a R D B₁ K l) {e : E}
    (he : e ∈ T.biUnion fun g ↦ (G.linkOf v a R D B₁ K l g).2.2.2) : a ≤ v e ∧
      (G.src e ∈ G.innerOf v a R D B₁ K l T ∨ G.dst e ∈ G.innerOf v a R D B₁ K l T) := by
  obtain ⟨g, hg, he⟩ := mem_biUnion.mp he
  have h := linkOf_spec (hT hg)
  exact ⟨h.2.1 e he, (h.1.inner e he).imp (fun h ↦ ⟨g, hg, h⟩) fun h ↦ ⟨g, hg, h⟩⟩

/-- Only edges near `T` are changed. -/
theorem rewire_sdiff (ha : 0 < a) (hT : T ⊆ G.links v a R D B₁ K l) (hA : ∀ e ∈ A, v e ≠ 0) :
    G.rewire v a R D B₁ K l T A \ T.biUnion (G.near v R) = A \ T.biUnion (G.near v R) := by
  ext e
  simp only [mem_sdiff, and_congr_left_iff]
  intro hN
  constructor
  · intro he
    obtain he | he := mem_union.mp he
    · exact (mem_filter.mp he).1
    · obtain ⟨h₁, h₂⟩ := of_mem_links hT he
      exact absurd (mem_near_of_inner hT (ha.trans_le h₁).ne' h₂) hN
  · intro he
    refine mem_union_left _ (mem_filter.mpr ⟨he, ?_, ?_⟩)
    · exact fun h ↦ hN (mem_near_of_inner hT (hA e he) (.inl h))
    · exact fun h ↦ hN (mem_near_of_inner hT (hA e he) (.inr h))

theorem rewire_symmDiff_subset (ha : 0 < a) (hT : T ⊆ G.links v a R D B₁ K l)
    (hA : ∀ e ∈ A, v e ≠ 0) :
    A \ G.rewire v a R D B₁ K l T A ∪ G.rewire v a R D B₁ K l T A \ A ⊆
      T.biUnion (G.near v R) := by
  intro e he
  by_contra hN
  have h := congrArg (e ∈ ·) (rewire_sdiff ha hT hA)
  simp only [mem_sdiff, hN, not_false_eq_true, and_true, eq_iff_iff] at h
  simp only [mem_union, mem_sdiff] at he
  tauto

/-! ### The path does not change -/

namespace Gluing
variable (h : G.Gluing v a b c r R DA DB D A₀ B₁ B₂)
include h

/-- The new configuration fits the set-up of `Surgery`. -/
theorem surgery (hl : G.IsPath B₁ B₂ DB A u l) (hno : ¬ G.Joined A₀ B₁ (A ∩ G.within D))
    (hT : T ⊆ G.links v a R D B₁ (G.core r DA A₀ A l) l) :
    G.Surgery A
      {e ∈ A | G.src e ∉ G.innerOf v a R D B₁ (G.core r DA A₀ A l) l T ∧
        G.dst e ∉ G.innerOf v a R D B₁ (G.core r DA A₀ A l) l T}
      (T.biUnion fun g ↦ (G.linkOf v a R D B₁ (G.core r DA A₀ A l) l g).2.2.2)
      {w | w ∈ l} (G.core r DA A₀ A l) (G.innerOf v a R D B₁ (G.core r DA A₀ A l) l T) T DB D
      (fun g ↦ (G.linkOf v a R D B₁ (G.core r DA A₀ A l) l g).1) := by
  set K := G.core r DA A₀ A l with hK
  have hlink {x y : V} (hxy : G.Touch (T.biUnion fun g ↦ (G.linkOf v a R D B₁ K l g).2.2.2) x y) :
      ∃ g ∈ T, G.Touch (G.linkOf v a R D B₁ K l g).2.2.2 x y := by
    obtain ⟨e, he, hee⟩ := hxy
    obtain ⟨g, hg, he⟩ := mem_biUnion.mp he
    exact ⟨g, hg, e, he, hee⟩
  refine ⟨filter_subset _ _, ?_, ?_, ?_, ?_, ?_, ?_, hl.subset, h.right_subset⟩
  · rintro x y ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [(mem_filter.mp he).2.1, (mem_filter.mp he).2.2]
  · rintro x y hx hy ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨e, mem_filter.mpr ⟨he, hx, hy⟩, .inl ⟨rfl, rfl⟩⟩,
      ⟨e, mem_filter.mpr ⟨he, hy, hx⟩, .inr ⟨rfl, rfl⟩⟩]
  · intro x y hxy
    obtain ⟨g, hg, hxy⟩ := hlink hxy
    have hd := (linkOf_spec (hT hg)).1
    obtain h₁ | rfl | rfl := hd.ends x y hxy
    exacts [.inl ⟨g, hg, h₁⟩, .inr (.inl hd.left_mem), .inr (.inr hd.right_mem)]
  · intro x y hxy hx
    obtain ⟨g, hg, hxy⟩ := hlink hxy
    have hd := (linkOf_spec (hT hg)).1
    obtain h₁ | rfl | rfl := hd.ends x y hxy
    · exact absurd hx (hd.notMem x h₁).1
    · exact ⟨hg, hd.first y hxy⟩
    · exact absurd hx (h.not_mem_core hl.subset _ hd.right_mem)
  · rintro x ⟨g, hg, hx⟩
    exact (linkOf_spec (hT hg)).1.notMem x hx
  · rintro x hx y ⟨x', hx', hy⟩ hxy
    obtain ⟨x₀, hx₀, hl', -⟩ := hl
    refine hno ⟨x', hx', x₀, hx₀, ?_⟩
    refine (linked_within_mono subset_rfl (Set.sdiff_subset.trans h.left_subset) hy).trans
      (hxy.symm.trans (linked_within_mono subset_rfl ?_ (hl'.linked x hx)).symm)
    exact fun w hw ↦ h.right_subset (hl'.mem w hw)

/-- **The smallest path is the same.** -/
theorem isPath_rewire (hl : G.IsPath B₁ B₂ DB A u l) (hno : ¬ G.Joined A₀ B₁ (A ∩ G.within D))
    (hT : T ⊆ G.links v a R D B₁ (G.core r DA A₀ A l) l) :
    G.IsPath B₁ B₂ DB (G.rewire v a R D B₁ (G.core r DA A₀ A l) l T A)
      (G.reorder v a R D B₁ (G.core r DA A₀ A l) l T u) l := by
  have hS := h.surgery hl hno hT
  obtain ⟨x₀, hx₀, hl', hmin⟩ := hl
  refine ⟨x₀, hx₀, hS.least hl' fun g y hy ↦ ?_, fun x hx hr ↦ hmin x hx ?_⟩
  · obtain ⟨h₁, h₂⟩ := reorder_spec (G := G) (v := v) (a := a) (R := R) (D := D) (B₁ := B₁)
      (K := G.core r DA A₀ A l) (T := T) (u := u) hy
    exact ⟨fun y' _ ↦ h₁ y', h₂⟩
  · refine hS.reaches (fun w hw _ ↦ hl'.reaches w hw) ?_ ?_ hr
    · rintro ⟨g, hg, hxI⟩
      exact ((linkOf_spec (hT hg)).2.2 x hxI).2.2 hx
    · rintro k ⟨x', hx', hk⟩ hxk
      exact hno ⟨x', hx', x, hx,
        (linked_within_mono subset_rfl (Set.sdiff_subset.trans h.left_subset) hk).trans
          (linked_within_mono subset_rfl h.right_subset hxk).symm⟩

/-- **The set `T` can be found from the new configuration.** -/
theorem mem_iff (hl : G.IsPath B₁ B₂ DB A u l) (hno : ¬ G.Joined A₀ B₁ (A ∩ G.within D))
    (hT : T ⊆ G.links v a R D B₁ (G.core r DA A₀ A l) l) :
    g ∈ T ↔ g ∈ l ∧ ∃ x ∈ A₀, G.Linked (G.rewire v a R D B₁ (G.core r DA A₀ A l) l T A ∩
      G.within ((D \ {w | w ∈ l}) ∪ {g})) g x := by
  have hS := h.surgery hl hno hT
  have hgl (hg : g ∈ T) : g ∈ l := (mem_filter.mp (hT hg)).2.1
  have key (hg : g ∈ l) := hS.mem_iff (A₀ := A₀) (fun x hx ↦ ⟨x, hx, rfl⟩) (fun k hk ↦ ?_)
    (fun k hk ↦ h.left_subset (h.core_subset hl.subset k hk).1) (h.not_mem_core hl.subset) ?_ ?_ hg
  · exact ⟨fun hg ↦ ⟨hgl hg, (key (hgl hg)).mpr hg⟩, fun ⟨hg, hx⟩ ↦ (key hg).mp hx⟩
  · obtain ⟨x, hx, hk⟩ := hk
    have hsub : {w | G.Linked (A ∩ G.within (DA \ halo r l)) x w} ⊆ G.core r DA A₀ A l :=
      fun w hw ↦ ⟨x, hx, hw⟩
    exact ⟨x, hx, (linked_within_mono subset_rfl hsub (linked_in_cluster hk)).symm⟩
  · rintro x ⟨g, hg, hx⟩
    exact ((linkOf_spec (hT hg)).2.2 x hx).2.1
  · intro g hg
    have hd := (linkOf_spec (hT hg)).1
    refine ⟨hd.left_mem, _, hd.right_mem, G.linked_mono _ (fun e he ↦ ?_) hd.linked⟩
    refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨g, hg, he⟩, mem_within.mpr ⟨?_, ?_⟩⟩
    · obtain h₁ | h₁ | h₁ := hd.ends _ _ ⟨e, he, .inl ⟨rfl, rfl⟩⟩
      exacts [.inl (.inl ⟨g, hg, h₁⟩), .inl (.inr h₁), .inr (h₁ ▸ hd.right_mem)]
    · obtain h₁ | h₁ | h₁ := hd.ends _ _ ⟨e, he, .inr ⟨rfl, rfl⟩⟩
      exacts [.inl (.inl ⟨g, hg, h₁⟩), .inl (.inr h₁), .inr (h₁ ▸ hd.right_mem)]

end Gluing

end StatMech.Network
