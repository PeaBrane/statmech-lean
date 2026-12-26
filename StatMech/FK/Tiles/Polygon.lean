module

public import StatMech.FK.Tiles.FeatureBudget
public import StatMech.FK.Tiles.PolygonMarks
public import StatMech.FK.Tiles.Route
import Mathlib.Tactic.FinCases

/-!
# Root geometry of a gapped polygon with exterior strings

On one diagram, the routes determine both the charge at each wire change and the two lists
of distant charges. We use separated straight fragments and the placement of these routes
to prove regularity before the primitive paths are inserted. The point budget in
`Diagram.Polygon.geometry` depends only on the two fixed lists in `Diagram.Polygon.partition`.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M r J : ℕ} {ι : Type*} [Fintype ι] {lam : ℝ} {D : Diagram M}
  {P : PolygonRoutes M ι} {a : Fin 4 → Fin 4} {A B : ChargeList lam}

/-- A neighbourhood of a wall flag sees just one uninterrupted straight fragment. The
offset on the other bank can differ by one tile. -/
def StraightFragment (r : ℕ) (D : Diagram M) (f : Flag M) : Prop :=
  ∃ L R : ℕ, 8 * r ≤ L + R ∧
    (∀ k : ℤ, -L ≤ k → k ≤ R → D.wall (along f k)) ∧
    ∀ g, D.wall g → Near (4 * r) f.1 g.1 →
      ∃ k : ℤ, -L ≤ k ∧ k ≤ R ∧ |k| ≤ 4 * r + 1 ∧
        (g = along f k ∨ g = opp (along f k))

/-- Wall data of the paired polygon and placement of its pure strings. Vertex order is
`p, b, c, d₀`. The lists `A, B` are specified independently of the torus and the paths. -/
structure Polygon (lam : ℝ) (r : ℕ) (D : Diagram M) (P : PolygonRoutes M ι)
    (a : Fin 4 → Fin 4) (A B : ChargeList lam) : Prop where
  even : Even M
  size : 16 * r ≤ M
  pos : 0 < r
  wall_opp : ∀ f, D.wall (opp f) = D.wall f
  fragment : ∀ f, D.wall f → D.StraightFragment r f
  paired : ∀ f, D.wall f → D.SameBanks f
  buffer : ∀ i, ∀ k : ℤ, -(4 * r) < k → k ≤ 4 * r →
    D.wall (along (polygonBank P.vertex a i false) k)
  separate : ∀ i j, Near (4 * r) (P.vertex i) (P.vertex j) → i = j
  change : ∀ i, D.high (polygonBank P.vertex a i true) = D.high (polygonBank P.vertex a i false)
  base : ∀ i, ∃ θ : ℝ,
    D.base (polygonBank P.vertex a i false) =
      polygonBase lam (i + 3) + θ + (if i = 0 then 1 else 0) ∧
    D.base (polygonBank P.vertex a i true) = polygonBase lam i + θ
  ordinary : ∀ f, D.wall f → D.wall (along f 1) → (∀ i b, f ≠ polygonBank P.vertex a i b) →
    D.high (along f 1) ≠ D.high f ∧ D.base (along f 1) = D.base f
  source : ∀ f, D.source f = none
  string : D.string = routeString (P.routes lam (polygonShort lam))
  walls : ∀ f, D.wall f → AvoidSide (P.routes lam (polygonShort lam)) f
  stems : ∀ f, D.wall f → D.wall (along f 1) → (∀ i, f ≠ polygonBank P.vertex a i true) →
    AvoidSide (P.routes lam (polygonShort lam)) (stem f)
  clear : ∀ j g, Near (4 * r) (P.point j) g.1 → D.wall g = false
  distant : ∀ i j, Near (4 * r) (P.point i) (P.point j) → i = j
  left : P.entries true = A.entries
  right : P.entries false = B.entries

namespace Polygon

/-- The offset `k` seen on the exterior bank is `1 - k` on the interior bank. -/
theorem buffer_bank (h : D.Polygon lam r P a A B) (i : Fin 4) (b : Bool) (k : ℤ)
    (hl : -(4 * r : ℤ) < k) (hr : k ≤ 4 * r) :
    D.wall (along (polygonBank P.vertex a i b) k) := by
  cases b
  · exact h.buffer i k hl hr
  have e := PolygonMarks.along_bank (v := P.vertex) (a := a) i false
  rw [Bool.not_false] at e
  rw [← opp_opp (polygonBank P.vertex a i true), ← e, along_opp_along, h.wall_opp]
  exact h.buffer i _ (by omega) (by omega)

theorem bank_wall (h : D.Polygon lam r P a A B) (i : Fin 4) (b : Bool) :
    D.wall (polygonBank P.vertex a i b) := by
  have := h.pos
  simpa only [along_zero] using h.buffer_bank i b 0 (by omega) (by omega)

/-- The interior stem is unused. The short and distant path ends give the charge at
each mark, including the contribution of both lists at `p`. -/
theorem marks (h : D.Polygon lam r P a A B) : PolygonMarks lam D P.vertex a := by
  refine ⟨P.vertex_inj, h.bank_wall, fun i b ↦ h.paired _ (h.bank_wall i b), h.change,
    fun f hf hg hn ↦ (h.ordinary f hf hg hn).1, h.base, ?_, PolygonRoutes.charge_vertex h.string⟩
  intro i
  rw [h.string]
  have := h.pos
  apply AvoidSide.zero (h.stems _ (h.bank_wall i false)
    (h.buffer_bank i false 1 (by omega) (by omega)) ?_)
  intro j e
  obtain ⟨hv, hd⟩ := sideAt_inj.mp e
  obtain rfl := P.vertex_inj hv
  exact (by decide : ∀ d : Fin 4, d ≠ d + 2) (a i) hd

/-- The endpoints are clear of walls, and the four starts of short paths are marks. -/
theorem located (h : D.Polygon lam r P a A B) : P.Located D := by
  have := h.pos
  exact ⟨h.marks.anchor h.wall_opp,
    fun j d ↦ ⟨h.clear j _ (near_sideAt (by omega) _ d), h.source _⟩⟩

private theorem translate (v : Tile M) (d : Fin 4) (k : ℤ) :
    along (sideAt v d) k = sideAt (along (v, d + 1) k).1 d := by
  fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [sideAt, along, move] <;> ring

private theorem isolated (h : D.Polygon lam r P a A B) (f : Flag M) (hf : D.Mark f)
    (k : ℤ) (hn : k ≠ 0) (hk : |k| ≤ 4 * r) : ¬D.Mark (along f k) := by
  intro hg
  obtain ⟨i, b, rfl⟩ := (h.marks.mark_iff h.wall_opp f).mp hf
  obtain ⟨j, c, e⟩ := (h.marks.mark_iff h.wall_opp _).mp hg
  unfold polygonBank at e
  rw [translate] at e
  obtain ⟨ev, ed⟩ := sideAt_inj.mp e
  have he := near_along (P.vertex i, (if b then a i + 2 else a i) + 1)
    (R := 4 * r) (x := k) (by simpa using hk)
  rw [ev] at he
  obtain rfl := h.separate i j he
  rw [← ed, ← translate] at e
  have := h.size
  have := h.pos
  exact hn (along_inj (e.trans (along_zero _).symm) (by rw [zero_sub, abs_neg]; omega))

private theorem gap (h : D.Polygon lam r P a A B) (f : Flag M) (hf : D.wall f)
    (s : ℤ) (hs : s ∈ ({1, -1} : Finset ℤ)) (ht : D.wall (along f s) = false)
    (k : ℕ) (hk : 1 ≤ k) (hr : k ≤ 4 * r) : D.wall (along f (s * k)) = false := by
  by_contra hw
  simp at hw
  obtain ⟨L, R, -, hall, hnear⟩ := h.fragment f hf
  have hsk : |s * k| ≤ ((4 * r : ℕ) : ℤ) := by
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp <;> omega
  obtain ⟨t, hl, hu, hb, e | e⟩ := hnear _ hw (near_along f hsk)
  · have := h.size
    have eq := along_inj e (by rw [abs_le] at hb hsk; rw [abs_lt]; omega)
    subst t
    apply Bool.false_ne_true (ht.symm.trans (hall s ?_ ?_)) <;>
      simp only [mem_insert, mem_singleton] at hs <;> rcases hs with rfl | rfl <;>
      simp at hl hu ⊢ <;> omega
  · exact (by decide : ∀ d : Fin 4, d ≠ d + 2) f.2 (congrArg Prod.snd e)

variable [NeZero M]

/-- The actual distant endpoints realize the two prescribed lists with multiplicity. -/
def partition (h : D.Polygon lam r P a A B) (h₀ : 0 < lam) : D.ChargePartition A B where
  left := P.groupPoints true
  right := P.groupPoints false
  disjoint := P.groupPoints_disjoint
  cover := h.located.groupPoints_cover h.string h₀
  left_eq := by rw [PolygonRoutes.groupPoints_charges h.string, h.left]
  right_eq := by rw [PolygonRoutes.groupPoints_charges h.string, h.right]

omit [NeZero M] in
/-- The polygon is regular before insertion of either primitive. -/
theorem regular (h : D.Polygon lam r P a A B) (h₀ : 0 < lam) : D.Regular r where
  even := h.even
  size := h.size
  pos := h.pos
  wall_opp := h.wall_opp
  source_opp f := (h.source _).trans (h.source f).symm
  string_opp f := by rw [h.string, routeString_opp]
  string_wall f hf := by rw [h.string]; exact (h.walls f hf).zero
  string_source f hf := (hf (h.source f)).elim
  straight f g hf hg hn := by
    obtain ⟨_, _, -, -, near⟩ := h.fragment f hf
    obtain ⟨k, -, -, hk, he⟩ := near g hg hn
    exact ⟨k, hk, he⟩
  long f hf := by
    obtain ⟨L, R, len, hall, -⟩ := h.fragment f hf
    by_cases hr : 4 * r ≤ R
    · exact .inl fun k hk ↦ hall k (by omega) (by omega)
    · exact .inr fun k hk ↦ hall (-k) (by omega) (by omega)
  gap := h.gap
  flat f hf hg hn := by
    have ne : ∀ i b, f ≠ polygonBank P.vertex a i b :=
      fun i b e ↦ hn ((h.marks.mark_iff h.wall_opp _).mpr ⟨i, b, e⟩)
    rw [h.string]
    exact ⟨(h.ordinary f hf hg ne).2, (h.stems f hf hg (fun i ↦ ne i true)).zero⟩
  tip f hf _ := h.paired f hf
  mark_tip f hf k hl hr := by
    obtain ⟨i, b, rfl⟩ := (h.marks.mark_iff h.wall_opp _).mp hf
    exact h.buffer_bank i b k hl hr
  mark_mark := h.isolated
  ends := h.located.ends h.string
  source_far f _ hf := (hf (h.source f)).elim
  point_wall v g hv x y hx hx' hy hy' he := by
    obtain ⟨j, rfl⟩ := (h.located.point_iff h.string h₀ v).mp hv
    exact ⟨h.clear j g ⟨x, y, by rw [abs_le]; omega, by rw [abs_le]; omega, he⟩, h.source g⟩
  point_point v w hv hw hn := by
    obtain ⟨i, rfl⟩ := (h.located.point_iff h.string h₀ v).mp hv
    obtain ⟨j, rfl⟩ := (h.located.point_iff h.string h₀ w).mp hw
    exact congrArg P.point (h.distant i j hn)

/-- Root geometry for the mixed stencil. Only the primitive corridors and the size of
the two lists remain to be checked once the polygon and routes are placed. -/
theorem geometry (h : D.Polygon lam r P a A B) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    {l m : List ℤ} {u : Fin 2 → ℤ} {w : ℤ}
    (left : ∀ e i : Fin 2, D.Leaves r (P.vertex 0) (l ++ List.replicate i (u e)) (u e)
      (polygonBank P.vertex a 0 false))
    (right : ∀ j : Fin 2, D.Leaves r (P.vertex 0) (m ++ List.replicate j w) w
      (polygonBank P.vertex a 0 true))
    (apart : ∀ e i j : Fin 2, Apart r (P.vertex 0) (l ++ List.replicate i (u e)) (u e)
      (m ++ List.replicate j w) w)
    (hJ : A.entries.card + B.entries.card ≤ J) :
    Geometry lam J r D (P.vertex 0) l m u w (polygonBank P.vertex a 0 false)
      (polygonBank P.vertex a 0 true) := by
  have p := h.partition h₀
  exact h.marks.geometry (h.regular h₀) h₀ h₁ h.source left right apart
    (p.card.trans_le hJ) (p.charge_pos h₀)

end Polygon
end StatMech.Tiles.Diagram
