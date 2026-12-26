module

public import StatMech.FK.Tiles.CheckerNetwork
public import StatMech.FK.Tiles.CylinderBounds
public import StatMech.FK.Tiles.TraceWindows

/-!
# Finite FK comparisons in an embedded window

The window contains exactly the edges incident to its interior. Free comparison deletes
the other edges. After the exterior vertices are wired, those edges become loops, so the
wired comparison also lives on the reference window. Both comparisons hold jointly with
an arbitrary exterior event, including a null event.

For a square of radius `r` in the plane, the incident edges embed in every even torus
of period greater than `2 * (r + 2)`. Thus agreement of the two reference limits on
all-open events gives the local law criterion at every even translate.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter MeasureTheory Real
open scoped Topology
namespace StatMech.Tiles.LocalLaw
open Network

variable {V E V' E' : Type*} {X : Network V E} {G : Network V' E'}
  {T : Set V} {W : Set V'} {f : V → V'} {g : E → E'} {d : ℝ}

/-- An embedding of a reference window with boundary `T`. The exterior `W` includes
the image of the boundary. All edges meeting the interior must be represented,
and distinct edges must remain distinct even when wiring makes them parallel. -/
structure NetworkWindow (X : Network V E) (G : Network V' E') (T : Set V) (W : Set V')
    (f : V → V') (g : E → E') : Prop where
  graph : Lumps X G f (fun e ↦ some (g e))
  inj : Function.Injective g
  boundary : ∀ x, f x ∈ W ↔ x ∈ T
  incident : ∀ e, e ∉ Set.range g ↔ G.src e ∈ W ∧ G.dst e ∈ W

namespace NetworkWindow

variable (h : NetworkWindow X G T W f g)
include h in
private theorem wired_graph :
    ∃ ψ, Lumps (X.wireSet T) (G.wireSet W) ψ (fun e ↦ some (g e)) := by
  let i : {x // x ∉ T} → {y // y ∉ W} :=
    fun x ↦ ⟨f x, fun hy ↦ x.property ((h.boundary x).mp hy)⟩
  have hi : Function.Injective i :=
    fun _ _ e ↦ Subtype.ext (h.graph.inj (congrArg Subtype.val e))
  let project (x : V) : Option {x // x ∉ T} := if hx : x ∈ T then none else some ⟨x, hx⟩
  let project' (x : V') : Option {y // y ∉ W} := if hx : x ∈ W then none else some ⟨x, hx⟩
  have he (x : V) : Option.map i (project x) = project' (f x) := by
    by_cases hx : x ∈ T
    · simp [project, project', hx, (h.boundary x).mpr hx]
    · simp [project, project', i, hx, mt (h.boundary x).mp hx]
  refine ⟨Option.map i, Option.map_injective hi, by simp, ?_⟩
  intro e e' he'
  change (Option.map i (project (X.src e)) = project' (G.src e') ∧
      Option.map i (project (X.dst e)) = project' (G.dst e')) ∨
    (Option.map i (project (X.src e)) = project' (G.dst e') ∧
      Option.map i (project (X.dst e)) = project' (G.src e'))
  rw [he, he]
  rcases h.graph.ends e e' he' with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨congrArg project' a, congrArg project' b⟩
  · exact .inr ⟨congrArg project' a, congrArg project' b⟩

variable [Fintype E] [Fintype V] [Fintype E'] [Fintype V']

/-- FK at uniform self-dual odds `d` with cluster weight `d²`. -/
def law (X : Network V E) (hd : 1 ≤ d) : Weight (Finset E) :=
  X.fk (fun _ ↦ d) (fun _ ↦ zero_le_one.trans hd) (d ^ 2) (pow_pos (zero_lt_one.trans_le hd) _)

private def cutLaw (G : Network V' E') (hd : 1 ≤ d) (R : Finset E') : Weight (Finset E') :=
  G.fk (fun e ↦ if e ∈ R then d else 0) (fun _ ↦ ite_nonneg (zero_le_one.trans hd) le_rfl)
    (d ^ 2) (pow_pos (zero_lt_one.trans_le hd) _)

/-- Open reference edges in an ambient configuration. -/
def restrict (g : E → E') (A : Finset E') : Finset E := univ.filter fun e ↦ g e ∈ A

private theorem embed_chance (hg : Function.Injective g)
    (hf : Lumps X G f (fun e ↦ some (g e))) (hd : 1 ≤ d) (P : Finset E → Prop) :
    chance (law X hd) P = chance (cutLaw G hd (univ.image g)) (P ∘ restrict g) := by
  let φ := fun e ↦ some (g e)
  have ha : lumpAct φ (fun _ ↦ d) univ = fun e ↦ if e ∈ univ.image g then d else 0 := by
    funext e
    by_cases he : e ∈ univ.image g
    · obtain ⟨a, _, rfl⟩ := mem_image.mp he
      have hs : (univ.filter fun b ↦ φ b = some (g a)) = {a} := by
        ext b
        simp [φ, hg.eq_iff]
      rw [ite_eq_left he, lumpAct, hs, prod_singleton]
      ring
    have hs : (univ.filter fun b ↦ φ b = some e) = ∅ := by
      ext b
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun hb ↦ he (mem_image.mpr ⟨b, hb.1, Option.some.inj hb.2⟩)
    rw [ite_eq_right he, lumpAct, hs, prod_empty, sub_self]
  have hr (A : Finset E) : restrict g (lump φ A) = A := by
    ext e
    simp [restrict, mem_lump, φ, hg.eq_iff]
  have hc := hf.chance_eq (v := fun _ ↦ d) (fun _ ↦ zero_le_one.trans hd)
    (pow_pos (zero_lt_one.trans_le hd) 2) (P ∘ restrict g)
  unfold φ at ha hr
  simpa only [hr, ha, cutLaw, law, Function.comp_def] using hc

private theorem remove_loops (hd : 1 ≤ d) (R : Finset E')
    (hl : ∀ e ∉ R, G.src e = G.dst e) (P : Finset E' → Prop)
    (hp : ∀ A, P (A ∩ R) = P A) :
    chance (law G hd) P = chance (cutLaw G hd R) P := by
  let φ := fun e ↦ if e ∈ R then some e else none
  have hf : Lumps G G id φ := by
    refine ⟨Function.injective_id, fun e he ↦ hl e ?_, ?_⟩
    · simpa [φ] using he
    intro e e' he
    by_cases h : e ∈ R
    · obtain rfl : e = e' := by simpa [φ, h] using he
      exact .inl ⟨rfl, rfl⟩
    simp [φ, h] at he
  have hu (e e' : E') : φ e = some e' ↔ e = e' ∧ e' ∈ R := by
    by_cases he : e ∈ R
    · simp [φ, he, and_iff_left_of_imp (show e = e' → e' ∈ R by rintro rfl; exact he)]
    simp [φ, he]
    exact fun h ↦ h ▸ he
  have ha : lumpAct φ (fun _ ↦ d) univ = fun e ↦ if e ∈ R then d else 0 := by
    funext e
    by_cases he : e ∈ R
    · have hs : (univ.filter fun b ↦ φ b = some e) = {e} := by ext; simp [hu, he]
      rw [ite_eq_left he, lumpAct, hs, prod_singleton]
      ring
    simp [lumpAct, hu, he]
  have hr (A : Finset E') : lump φ A = A ∩ R := by ext; simp [mem_lump, hu]
  have hc := hf.chance_eq (v := fun _ ↦ d) (fun _ ↦ zero_le_one.trans hd)
    (pow_pos (zero_lt_one.trans_le hd) 2) P
  simpa only [hr, hp, ha, cutLaw, law] using hc

omit [Fintype E'] in
private theorem restrict_inter (A : Finset E') :
    restrict g (A ∩ univ.image g) = restrict g A := by
  ext e
  simp [restrict]

include h

omit [Fintype V] [Fintype V'] [Fintype E'] in
private theorem outside (e : E') :
    e ∉ univ.image g ↔ G.src e ∈ W ∧ G.dst e ∈ W := by
  simpa [Set.mem_range] using h.incident e

private theorem wired_chance (hd : 1 ≤ d) (P : Finset E → Prop) :
    chance (law (X.wireSet T) hd) P = chance (law (G.wireSet W) hd) (P ∘ restrict g) := by
  obtain ⟨_, hf⟩ := h.wired_graph
  rw [embed_chance h.inj hf hd P]
  refine (remove_loops hd _ ?_ _ ?_).symm
  · intro e he
    obtain ⟨hs, ht⟩ := (h.outside e).mp he
    simp [wireSet, hs, ht]
  intro A
  simp only [Function.comp_apply, restrict_inter]

/-- The two reference probabilities are admissible bounds in the cylinder limit
criterion for any buffer containing the embedded window. -/
theorem bounds (hd : 1 ≤ d) (S : Finset E) {U : Finset E'} (hu : univ.image g ⊆ U) :
    FreeWiredBounds G d (S.image g) U
      (chance (law X hd) (S ⊆ ·)) (chance (law (X.wireSet T) hd) (S ⊆ ·)) := by
  have hs : ((S ⊆ ·) ∘ restrict g) = (S.image g ⊆ ·) := by
    funext A
    simp [restrict, subset_iff]
  refine ⟨hd, univ.image g, W, image_mono g (subset_univ _), hu, h.outside, ?_, ?_⟩
  · exact le_of_eq ((embed_chance h.inj h.graph hd (S ⊆ ·)).trans (congrArg _ hs))
  exact le_of_eq ((h.wired_chance hd (S ⊆ ·)).trans (congrArg _ hs)).symm

omit h in
private theorem split_chance {Ω : Type*} [Fintype Ω] (p : Weight Ω) (P Q : Ω → Prop) :
    chance p (fun A ↦ P A ∧ Q A) + chance p (fun A ↦ P A ∧ ¬ Q A) = chance p P := by
  rw [chance_eq, chance_eq, chance_eq, ← add_div, ← sum_add_distrib]
  refine congrArg (· / ∑ a, p.mass a) (sum_congr rfl fun A _ ↦ ?_)
  by_cases h : Q A <;> simp [h]

/-- Joint comparison for an increasing event in the window and any exterior event.
There is no positivity or monotonicity requirement on the exterior event. -/
theorem sandwich (hd : 1 ≤ d) {F : Finset E → Prop} (hm : Monotone F)
    (H : Finset E' → Prop) :
    let p := law G hd
    let P := F ∘ restrict g
    let Q := fun A ↦ H (A \ univ.image g)
    chance (law X hd) F * chance p Q ≤ chance p (fun A ↦ P A ∧ Q A) ∧
      chance p (fun A ↦ P A ∧ Q A) ≤ chance (law (X.wireSet T) hd) F * chance p Q := by
  intro p P Q
  let R := univ.image g
  have hq : 1 ≤ d ^ 2 := one_le_pow₀ hd
  have hv : ∀ _ : E', 0 ≤ d := fun _ ↦ zero_le_one.trans hd
  have hP : Monotone P := by
    intro A B hAB
    apply hm
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, hAB (mem_filter.mp he).2⟩
  have hp (A : Finset E') : P (A ∩ R) = P A := congrArg F (restrict_inter A)
  rw [embed_chance h.inj h.graph hd F, h.wired_chance hd F]
  constructor
  · have hl := FKDomain.chance_and_not_le (G := G) hv
      (w := fun e ↦ if e ∈ R then d else 0)
      (fun _ ↦ ite_nonneg (zero_le_one.trans hd) le_rfl) hq
      (fun _ he ↦ ite_eq_left he) (fun _ he ↦ ite_eq_right he) hP H
    simp only [hp, chance_not] at hl
    change chance p (fun A ↦ Q A ∧ ¬ P A) ≤ (1 - chance (cutLaw G hd R) P) * chance p Q at hl
    change chance (cutLaw G hd R) P * chance p Q ≤ _
    have he := split_chance p Q P
    simp only [show ∀ A, Q A ∧ P A ↔ P A ∧ Q A from fun _ ↦ and_comm] at he
    linarith
  have hu := G.chance_and_le_wire hv hq W (R := Rᶜ)
    (fun e ↦ mem_compl.trans (h.outside e)) hP H
  have h₁ (A : Finset E') : A \ Rᶜ = A ∩ R := by ext; simp
  have h₂ (A : Finset E') : A ∩ Rᶜ = A \ R := by ext; simp
  simp only [h₁, h₂, hp] at hu
  exact hu


/-- Uniform control of exterior covariance by the error of the free approximation.
The proof uses only the lower comparison, for the event and its complement. -/
theorem covariance (hd : 1 ≤ d) {F : Finset E → Prop} (hm : Monotone F)
    (H : Finset E' → Prop) :
    let p := law G hd
    let P := F ∘ restrict g
    let Q := fun A ↦ H (A \ univ.image g)
    |chance p (fun A ↦ P A ∧ Q A) - chance p P * chance p Q| ≤
      chance p P - chance (law X hd) F := by
  intro p P Q
  have hl := (h.sandwich hd hm H).1
  have hu := (h.sandwich hd hm (fun A ↦ ¬ H A)).1
  let a := chance (law X hd) F
  change a * chance p Q ≤ chance p (fun A ↦ P A ∧ Q A) at hl
  change a * chance p (fun A ↦ ¬ Q A) ≤ chance p (fun A ↦ P A ∧ ¬ Q A) at hu
  rw [chance_not] at hu
  have hs := split_chance p P Q
  have ha : 0 ≤ chance p P - a := by linarith
  change _ ≤ chance p P - a
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [mul_nonneg ha (sub_nonneg.mpr (chance_le_one p Q))]
  linarith [mul_nonneg ha (chance_nonneg p Q)]


end NetworkWindow
namespace CheckerBox
open Diagram PlaneTrace NetworkWindow

/-- The primal corner on the right of a plane tile. -/
def source (x : ℤ × ℤ) : ℤ × ℤ :=
  if (x.1 : ZMod 2) + x.2 = 0 then (x.1 + 1, x.2 + 1) else (x.1 + 1, x.2)

/-- The primal corner on the left of a plane tile. -/
def target (x : ℤ × ℤ) : ℤ × ℤ :=
  if (x.1 : ZMod 2) + x.2 = 0 then x else (x.1, x.2 + 1)

/-- All primal edges touching the closed square of radius `r`, including edges
crossing its boundary. The one-step enlargement only bounds the finite search. -/
def edges (r : ℕ) : Finset (ℤ × ℤ) :=
  (box (r + 1)).filter fun e ↦ source e ∈ box r ∨ target e ∈ box r

/-- Endpoints of the retained edges. -/
def vertices (r : ℕ) := (edges r).image source ∪ (edges r).image target

/-- Reference graph on plane coordinates, before any periodic identification. -/
def graph (r : ℕ) : Network ↥(vertices r) ↥(edges r) where
  src e := ⟨source e, mem_union_left _ (mem_image_of_mem _ e.property)⟩
  dst e := ⟨target e, mem_union_right _ (mem_image_of_mem _ e.property)⟩

/-- Wire all endpoints strictly outside the square together. -/
def boundary (r : ℕ) : Set ↥(vertices r) := {v | v.val ∉ box r}

variable {r m : ℕ}

private theorem box_succ {x : ℤ × ℤ} (h : x ∈ box r) : x ∈ box (r + 1) := by
  simp only [box, mem_product, mem_Icc] at *
  omega

private theorem near {x : ℤ × ℤ} (h : x ∈ box r) :
    source x ∈ box (r + 1) ∧ target x ∈ box (r + 1) := by
  simp only [box, mem_product, mem_Icc, source, target] at *
  split <;> simp only <;> omega

/-- No incident edge is lost by the finite search. -/
theorem mem_edges (x : ℤ × ℤ) :
    x ∈ edges r ↔ source x ∈ box r ∨ target x ∈ box r := by
  rw [edges, mem_filter, and_iff_right_of_imp]
  simp only [box, mem_product, mem_Icc, source, target]
  split <;> simp only <;> omega

private theorem within {x : ℤ × ℤ} (h : x ∈ vertices r) : x ∈ box (r + 2) := by
  rcases mem_union.mp h with hs | ht
  · obtain ⟨e, he, rfl⟩ := mem_image.mp hs
    exact (near (mem_filter.mp he).1).1
  obtain ⟨e, he, rfl⟩ := mem_image.mp ht
  exact (near (mem_filter.mp he).1).2

private theorem reduce_inj (i : ℕ × ℕ) (hm : 2 * r < m) :
    Set.InjOn (reduceAt m i) (box r) := by
  intro x hx y hy he
  apply tile_injOn hm hx hy
  simpa [reduceAt, translate, tile] using he

variable (he : Even m) (i : ℕ × ℕ)

private theorem colour_eq (x : ℤ × ℤ) :
    colour he (reduceAt m i x, 0) = (x.1 : ZMod 2) + x.2 := by
  simp only [colour, reduceAt, translate, map_add, map_intCast]
  simp [show (2 : ZMod 2) = 0 by decide]

variable [NeZero m]

private theorem src_eq (e : ℤ × ℤ) :
    ((checkerNetwork he).src (reduceAt m i e)).val = reduceAt m i (source e) := by
  rw [checkerNetwork_src, colour_eq, source]
  split <;> simp [reduceAt, translate, add_right_comm]

private theorem dst_eq (e : ℤ × ℤ) :
    ((checkerNetwork he).dst (reduceAt m i e)).val = reduceAt m i (target e) := by
  rw [checkerNetwork_dst, colour_eq, target]
  split <;> simp [reduceAt, translate, add_right_comm]

/-- The even corner of the torus over a reference vertex. -/
def liftedCorner (v : ↥(vertices r)) : CheckerVertex he :=
  ⟨reduceAt m i v, by
    obtain ⟨x, hx⟩ := v
    rcases mem_union.mp hx with hs | ht
    · obtain ⟨e, _, rfl⟩ := mem_image.mp hs
      change colour he (reduceAt m i (source e), 0) = 0
      rw [← src_eq he i]
      exact ((checkerNetwork he).src (reduceAt m i e)).property
    obtain ⟨e, _, rfl⟩ := mem_image.mp ht
    change colour he (reduceAt m i (target e), 0) = 0
    rw [← dst_eq he i]
    exact ((checkerNetwork he).dst (reduceAt m i e)).property⟩

/-- Each vertex of the reference graph is sent to the empty loop around its corner. -/
def vertexMap (r : ℕ) (v : ↥(vertices r)) : (Diagram.empty m).Loop id (checker he 0) :=
  checkerVertexEquiv he (liftedCorner he i v)

/-- The label of an embedded edge is its translated tile, reduced modulo the period. -/
def edgeMap (m : ℕ) (i : ℕ × ℕ) (r : ℕ) (e : ↥(edges r)) : Tile m := reduceAt m i e

/-- The complement in the torus of the translated square of primal corners. -/
def exterior (r : ℕ) : Set ((Diagram.empty m).Loop id (checker he 0)) :=
  {L | ((checkerVertexEquiv he).symm L).val ∉ (box r).image (reduceAt m i)}

private theorem graph_map (hm : 2 * (r + 2) < m) :
    Lumps (graph r) ((Diagram.empty m).network id (checker he 0)) (vertexMap he i r)
      (fun e ↦ some (edgeMap m i r e)) := by
  refine ⟨?_, by simp, ?_⟩
  · intro x y e
    have eq := (checkerVertexEquiv he).injective e
    exact Subtype.ext (reduce_inj i hm (within x.property) (within y.property)
      (congrArg Subtype.val eq))
  intro e t h
  obtain rfl := Option.some.inj h
  left
  constructor
  · rw [← checkerVertexEquiv_src]
    apply congrArg (checkerVertexEquiv he)
    exact Subtype.ext (src_eq he i e.val).symm
  rw [← checkerVertexEquiv_dst]
  apply congrArg (checkerVertexEquiv he)
  exact Subtype.ext (dst_eq he i e.val).symm

omit [NeZero m] in
private theorem reduce_mem (hm : 2 * (r + 2) < m) {x : ℤ × ℤ} (hx : x ∈ box (r + 2)) :
    reduceAt m i x ∈ (box r).image (reduceAt m i) ↔ x ∈ box r := by
  refine ⟨fun h ↦ ?_, mem_image_of_mem _⟩
  obtain ⟨y, hy, e⟩ := mem_image.mp h
  exact (reduce_inj i hm (box_succ (box_succ hy)) hx e) ▸ hy

private theorem preimage_tile {t : Tile m}
    (ht : ((checkerNetwork he).src t).val ∈ (box r).image (reduceAt m i) ∨
      ((checkerNetwork he).dst t).val ∈ (box r).image (reduceAt m i)) :
    ∃ e ∈ box (r + 1), reduceAt m i e = t := by
  have lift (x : ℤ × ℤ) (hx : x ∈ box r) (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
      (h : reduceAt m i x = (t.1 + a, t.2 + b)) :
      ∃ e ∈ box (r + 1), reduceAt m i e = t := by
    refine ⟨(x.1 - a, x.2 - b), ?_, ?_⟩
    · simp only [box, mem_product, mem_Icc] at *
      omega
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [reduceAt, translate, Int.cast_add, Int.cast_sub] at h₁ h₂ ⊢
    apply Prod.ext
    · simp only
      linear_combination h₁
    simp only
    linear_combination h₂
  rw [checkerNetwork_src, checkerNetwork_dst] at ht
  split at ht
  · rcases ht with hs | hd
    · obtain ⟨x, hx, h⟩ := mem_image.mp hs
      exact lift x hx 1 1 (by omega) (by omega) (by simpa)
    obtain ⟨x, hx, h⟩ := mem_image.mp hd
    exact ⟨x, box_succ hx, h⟩
  rcases ht with hs | hd
  · obtain ⟨x, hx, h⟩ := mem_image.mp hs
    exact lift x hx 1 0 (by omega) (by omega) (by simpa)
  obtain ⟨x, hx, h⟩ := mem_image.mp hd
  exact lift x hx 0 1 (by omega) (by omega) (by simpa)

private theorem in_range (hm : 2 * (r + 2) < m) (t : Tile m) :
    t ∈ Set.range (edgeMap m i r) ↔
      ((checkerNetwork he).src t).val ∈ (box r).image (reduceAt m i) ∨
      ((checkerNetwork he).dst t).val ∈ (box r).image (reduceAt m i) := by
  constructor
  · rintro ⟨⟨e, he'⟩, rfl⟩
    unfold edgeMap
    rw [src_eq, dst_eq]
    exact ((mem_edges e).mp he').imp (mem_image_of_mem _) (mem_image_of_mem _)
  intro ht
  obtain ⟨e, he', rfl⟩ := preimage_tile he i ht
  rw [src_eq, dst_eq, reduce_mem i hm (near he').1, reduce_mem i hm (near he').2] at ht
  exact ⟨⟨e, (mem_edges e).mpr ht⟩, rfl⟩

/-- Every translated square gives an actual incident-edge window, even if it
straddles the periodic seam. The size threshold is independent of the translate. -/
theorem embedding (hm : 2 * (r + 2) < m) :
    NetworkWindow (graph r) ((Diagram.empty m).network id (checker he 0)) (boundary r)
      (exterior he i r) (vertexMap he i r) (edgeMap m i r) := by
  refine ⟨graph_map he i hm, ?_, ?_, ?_⟩
  · intro x y h
    exact Subtype.ext (reduce_inj i hm (box_succ (mem_filter.mp x.property).1)
      (box_succ (mem_filter.mp y.property).1) h)
  · intro x
    simp only [vertexMap, exterior, Set.mem_ofPred_eq, Equiv.symm_apply_apply, boundary]
    exact not_congr (reduce_mem i hm (within x.property))
  intro t
  simp only [in_range he i hm, exterior, Set.mem_ofPred_eq, ← checkerVertexEquiv_src,
    ← checkerVertexEquiv_dst, Equiv.symm_apply_apply, not_or]

/-- Tested edges of the plane cylinder in the reference graph. For every fixed
support, all its edges are present for sufficiently large `r`. -/
def tested (s : Finset (ℤ × ℤ)) (r : ℕ) : Finset ↥(edges r) :=
  univ.filter fun e ↦ e.val ∈ s

/-- Probability that all tested edges are open in the free reference box. -/
def free (hd : 1 ≤ d) (s : Finset (ℤ × ℤ)) (r : ℕ) : ℝ :=
  chance (law (graph r) hd) (tested s r ⊆ ·)

/-- Probability of the same event after wiring the exterior endpoints together. -/
def wired (hd : 1 ≤ d) (s : Finset (ℤ × ℤ)) (r : ℕ) : ℝ :=
  chance (law ((graph r).wireSet (boundary r)) hd) (tested s r ⊆ ·)

omit [NeZero m] in
private theorem tested_image {s : Finset (ℤ × ℤ)} (hs : s ⊆ edges r) :
    (tested s r).image (edgeMap m i r) = s.image (reduceAt m i) := by
  ext t
  constructor
  · intro ht
    obtain ⟨e, he', rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨e.val, (mem_filter.mp he').2, rfl⟩
  intro ht
  obtain ⟨e, he', rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨⟨e, hs he'⟩, mem_filter.mpr ⟨mem_univ _, he'⟩, rfl⟩

/-- The finite cylinder sandwich for the actual checkerboard torus. -/
theorem bounds (hd : 1 ≤ d) {s : Finset (ℤ × ℤ)} (hs : s ⊆ edges r)
    (hm : 2 * (r + 2) < m) :
    FreeWiredBounds ((Diagram.empty m).network id (checker he 0)) d
      (s.image (reduceAt m i)) ((edges r).image (reduceAt m i)) (free hd s r) (wired hd s r) := by
  have de : (inferInstance : DecidableEq (Tile m)) = (fun a b ↦ propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hb := (embedding he i hm).bounds hd (tested s r) (U := (edges r).image (reduceAt m i))
  rw [← de] at hb
  rw [← tested_image i hs]
  refine hb ?_
  intro t ht
  obtain ⟨e, _, rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨e.val, e.property, rfl⟩

/-- The reference windows exhaust all finite cylinder supports. -/
theorem eventually_subset (s : Finset (ℤ × ℤ)) : ∀ᶠ r in atTop, s ⊆ edges r := by
  let size (e : ℤ × ℤ) := (source e).1.natAbs + (source e).2.natAbs
  filter_upwards [eventually_ge_atTop (s.sup size)] with r hr e he'
  have hx := (le_sup (f := size) he').trans hr
  apply (mem_edges e).mpr
  left
  simp only [size] at hx
  simp only [box, mem_product, mem_Icc]
  omega

/-- Agreement of the two reference limits on the given plane law suffices for
the torus criterion. The reference probabilities do not depend on the torus
size or the translate. -/
theorem freeWiredLimit {α : Type*} {l : Filter α} {M : α → ℕ} [∀ k, NeZero (M k)]
    {lam : ℝ} {μ : Measure Plane} (even : ∀ k, Even (M k)) (hM : Tendsto M l atTop)
    (hd : 1 ≤ 2 * cos lam)
    (agree : ∀ s, Tendsto (free hd s) atTop (𝓝 (∫ ω, allOpen s ω ∂μ)) ∧
      Tendsto (wired hd s) atTop (𝓝 (∫ ω, allOpen s ω ∂μ))) :
    FreeWiredLimit l M lam even μ := by
  intro s
  refine ⟨edges, free hd s, wired hd s, (agree s).1, (agree s).2, ?_⟩
  filter_upwards [eventually_subset s] with r hr i
  filter_upwards [hM.eventually (eventually_gt_atTop (2 * (r + 2)))] with k hk
  exact bounds (even k) i hd hr hk

end CheckerBox

end StatMech.Tiles.LocalLaw
