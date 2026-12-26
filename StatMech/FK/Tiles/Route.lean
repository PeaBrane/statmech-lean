module

public import StatMech.FK.Tiles.Geometry
import Mathlib.Tactic.FinCases

/-!
# Pure strings on the paired polygon

The charge of a sum of directed paths counts each start positively and each end negatively.
Apply this to the exterior strings before the two source prefixes are inserted. Short strings
run in exterior order from `p` to `d₀`, `c`, `b` and back to `p`. Two groups of distant strings
also start at `p`. Shared edges and repeated visits do not affect the endpoint calculation.
-/
@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles
namespace Diagram

variable {M : ℕ} {ι : Type*} [Fintype ι] {D : Diagram M}

/-- A directed path of tile sides with a signed angle in radians. -/
structure Route (M : ℕ) where
  start : Tile M
  steps : List ℤ
  angle : ℝ

/-- The string field of a finite family of paths, including multiplicities. -/
def routeString (R : ι → Route M) (f : Flag M) : ℝ :=
  ∑ i, pathString (R i).angle (R i).start (R i).steps f

/-- No route of nonzero angle uses this side in either direction. -/
def AvoidSide (R : ι → Route M) (f : Flag M) : Prop :=
  ∀ i, (R i).angle ≠ 0 →
    f ∉ sides (R i).start (R i).steps ∧ opp f ∉ sides (R i).start (R i).steps

variable {R : ι → Route M}

theorem routeString_opp (R : ι → Route M) (f : Flag M) :
    routeString R (opp f) = -routeString R f := by
  simp only [routeString, pathString_opp, sum_neg_distrib]

theorem AvoidSide.zero {f : Flag M} (h : AvoidSide R f) : routeString R f = 0 := by
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : (R i).angle = 0
  · rw [pathString_eq_count, hi, zero_mul]
  · exact pathString_eq_zero_of_notMem (h i hi).1 (h i hi).2

/-- If the exterior stem is the only side at this corner that routes can use, it carries
the entire charge. No restriction on the number of visits or their directions is needed. -/
theorem string_stem_of_routes (h : D.string = routeString R) {w : Tile M} {f : Flag M}
    (hs : stem f = sideAt w (f.2 + 2))
    (ha : ∀ a, a ≠ f.2 + 2 → AvoidSide R (sideAt w a)) : D.string (stem f) = D.charge w := by
  rw [hs, charge, sum_eq_single_of_mem _ (mem_univ (f.2 + 2))]
  exact fun a _ ne ↦ h ▸ (ha a ne).zero

/-- Each path contributes its angle at its start and the opposite angle at its end. -/
theorem charge_of_routes (h : D.string = routeString R) (w : Tile M) :
    D.charge w = ∑ i, ((if w = (R i).start then (R i).angle else 0) -
      if w = pathEnd (R i).start (R i).steps then (R i).angle else 0) := by
  simp only [charge, h, routeString]
  rw [sum_comm]
  simp only [sum_pathString]

theorem total_charge_of_routes [NeZero M] (h : D.string = routeString R) :
    ∑ w, D.charge w = 0 := by
  simp_rw [charge_of_routes h]
  rw [sum_comm]
  simp [sum_sub_distrib]

/-- Vertices are indexed in the order `p, b, c, d₀`. The two groups of positive magnitudes
can have different cardinalities. -/
structure PolygonRoutes (M : ℕ) (ι : Type*) [Fintype ι] where
  vertex : Fin 4 → Tile M
  short : Fin 4 → List ℤ
  short_end : ∀ i, pathEnd (vertex i) (short i) = vertex (i + 3)
  point : ι → Tile M
  distant : ι → List ℤ
  distant_end : ∀ j, pathEnd (vertex 0) (distant j) = point j
  vertex_inj : Function.Injective vertex
  point_inj : Function.Injective point
  apart : ∀ i j, vertex i ≠ point j
  weight : ι → ℝ
  pos : ∀ j, 0 < weight j
  group : ι → Bool
  unit : ∀ b, ∑ j with group j = b, weight j = 1

namespace PolygonRoutes

variable (P : PolygonRoutes M ι) {lam : ℝ} {q : Fin 4 → ℝ}

/-- The four exterior routes and both groups of paths from `p` to the distant points.
The short charges `q` are indexed by interval `A, B, C, D` in interior order. -/
def routes (lam : ℝ) (q : Fin 4 → ℝ) : Fin 4 ⊕ ι → Route M
  | .inl i => ⟨P.vertex i, P.short i, lam * q (i + 3)⟩
  | .inr j => ⟨P.vertex 0, P.distant j, -lam * P.weight j⟩

theorem sum_weight : ∑ j, P.weight j = 2 := by
  rw [← sum_filter_add_sum_filter_not univ (fun j ↦ P.group j = true), P.unit]
  simp only [Bool.not_eq_true, P.unit]
  norm_num

/-- The list of magnitudes in one group, with repetitions. -/
def entries (b : Bool) : Multiset ℝ := (univ.filter fun j ↦ P.group j = b).val.map P.weight

theorem entries_sum (b : Bool) : (P.entries b).sum = 1 := P.unit b

theorem entries_admissible (h : ∀ j, P.weight j < 1 ∧ (1 + P.weight j) * lam < Real.pi / 2)
    (b : Bool) : ∀ a ∈ P.entries b, 0 < a ∧ a < 1 ∧ (1 + a) * lam < Real.pi / 2 := by
  intro a ha
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp ha
  exact ⟨P.pos j, h j⟩

/-- The endpoints of the paths in one group. -/
def groupPoints (b : Bool) : Finset (Tile M) :=
  (univ.filter fun j ↦ P.group j = b).map ⟨P.point, P.point_inj⟩

theorem groupPoints_disjoint : Disjoint (P.groupPoints true) (P.groupPoints false) := by
  apply (disjoint_map _).mpr
  simpa only [Bool.not_eq_true] using
    disjoint_filter_filter_not univ univ (fun j ↦ P.group j = true)

variable {P}

/-- At `p` the outgoing distant paths contribute `-2 * lam` in addition to the short strings. -/
theorem charge_vertex (h : D.string = routeString (P.routes lam q)) (i : Fin 4) :
    D.charge (P.vertex i) = lam * (q (i + 3) - q i - (if i = 0 then 2 else 0)) := by
  have prev : ∀ i j : Fin 4, i = j + 3 ↔ i + 1 = j := by decide
  rw [charge_of_routes h, Fintype.sum_sum_type]
  simp only [routes, P.short_end, P.distant_end, P.vertex_inj.eq_iff, prev, P.apart,
    ite_false, sub_zero, sum_sub_distrib]
  have next : ∀ a : Fin 4, a + 1 + 3 = a := by decide
  by_cases hi : i = 0 <;> simp [hi, ← mul_sum, P.sum_weight, next] <;> ring

/-- The four wall charges for the exterior intervals with `t = 1 - s`. -/
theorem charge_marks {s t : ℝ} (ht : t = 1 - s)
    (h : D.string = routeString (P.routes lam ![-2 * (2 * s + t), -2 * (s + t), -2 * s, 0]))
    (i : Fin 4) : D.charge (P.vertex i) = lam * ![2 * s, -2 * s, -2 * t, -2 * s] i := by
  rw [charge_vertex h]
  apply congrArg (lam * ·)
  fin_cases i <;> norm_num [ht] <;> ring

/-- At a mark where routes can meet only the exterior stem, the string angle is precisely
the outgoing short charge less the incoming one and the two distant charges at `p`. -/
theorem string_stem (h : D.string = routeString (P.routes lam q)) {i : Fin 4} {f : Flag M}
    (hs : stem f = sideAt (P.vertex i) (f.2 + 2))
    (ha : ∀ a, a ≠ f.2 + 2 → AvoidSide (P.routes lam q) (sideAt (P.vertex i) a)) :
    D.string (stem f) = lam * (q (i + 3) - q i - (if i = 0 then 2 else 0)) :=
  (string_stem_of_routes h hs ha).trans (charge_vertex h i)

/-- The negative angle on a distant path gives a positive charge at its terminal point. -/
theorem charge_distant (h : D.string = routeString (P.routes lam q)) (j : ι) :
    D.charge (P.point j) = lam * P.weight j := by
  have ne (i : Fin 4) := (P.apart i j).symm
  rw [charge_of_routes h, Fintype.sum_sum_type]
  simp [routes, P.short_end, P.distant_end, ne, P.point_inj.eq_iff]

/-- Each group realizes its prescribed multiset of angles, even for repeated magnitudes. -/
theorem groupPoints_charges (h : D.string = routeString (P.routes lam q)) (b : Bool) :
    (P.groupPoints b).val.map D.charge = (P.entries b).map (lam * ·) := by
  rw [groupPoints, entries, map_val, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ ↦ charge_distant h j

theorem charge_elsewhere (h : D.string = routeString (P.routes lam q)) {w : Tile M}
    (hv : ∀ i, w ≠ P.vertex i) (hp : ∀ j, w ≠ P.point j) : D.charge w = 0 := by
  rw [charge_of_routes h, Fintype.sum_sum_type]
  simp [routes, P.short_end, P.distant_end, hv, hp]

/-- The four vertices are actual marks and the distant endpoints are clear of walls and
marked steps. These local incidences do not require regularity of the whole diagram. -/
structure Located (P : PolygonRoutes M ι) (D : Diagram M) : Prop where
  anchor : ∀ i, ∃ f, D.Mark f ∧ stem f = sideAt (P.vertex i) (f.2 + 2)
  clear : ∀ j a, D.wall (sideAt (P.point j) a) = false ∧ D.source (sideAt (P.point j) a) = none

namespace Located

theorem support (h : P.Located D) (hs : D.string = routeString (P.routes lam q))
    {w : Tile M} (hw : D.charge w ≠ 0) :
    (∃ f, D.Mark f ∧ stem f = sideAt w (f.2 + 2)) ∨ ∃ j, P.point j = w := by
  by_cases hv : ∃ i, P.vertex i = w
  · obtain ⟨i, rfl⟩ := hv
    exact .inl (h.anchor i)
  right
  by_contra hp
  exact hw (charge_elsewhere hs (fun i e ↦ hv ⟨i, e.symm⟩) (fun j e ↦ hp ⟨j, e.symm⟩))

/-- The endpoint condition in `Regular` follows from the route endpoints. -/
theorem ends (h : P.Located D) (hs : D.string = routeString (P.routes lam q))
    (w : Tile M) (hw : D.charge w ≠ 0) :
    D.Point w ∨ (∃ f, D.Mark f ∧ stem f = sideAt w (f.2 + 2)) ∨
      ∃ a, D.source (sideAt w a) ≠ none := by
  rcases h.support hs hw with hm | ⟨j, rfl⟩
  · exact .inr (.inl hm)
  · exact .inl ⟨hw, h.clear j⟩

/-- A point of the diagram is precisely one of the designated distant endpoints. -/
theorem point_iff (h : P.Located D) (hs : D.string = routeString (P.routes lam q))
    (hl : 0 < lam) (w : Tile M) : D.Point w ↔ ∃ j, P.point j = w := by
  constructor
  · intro hw
    rcases h.support hs hw.1 with ⟨f, hf, he⟩ | hp
    · have hwall := (hw.2 (f.2 + 3)).1
      rw [← (eq_sideAt_of_stem he).2, hf.1] at hwall
      contradiction
    · exact hp
  · rintro ⟨j, rfl⟩
    refine ⟨?_, h.clear j⟩
    rw [charge_distant hs]
    exact (mul_pos hl (P.pos j)).ne'

theorem charge_pos (h : P.Located D) (hs : D.string = routeString (P.routes lam q))
    (hl : 0 < lam) (w : Tile M) (hw : D.Point w) : 0 < D.charge w := by
  obtain ⟨j, rfl⟩ := (h.point_iff hs hl w).1 hw
  rw [charge_distant hs]
  exact mul_pos hl (P.pos j)

variable [NeZero M]

theorem points (h : P.Located D) (hs : D.string = routeString (P.routes lam q))
    (hl : 0 < lam) : univ.filter D.Point = univ.image P.point := by
  ext w
  simp [h.point_iff hs hl]

theorem groupPoints_cover (h : P.Located D) (hs : D.string = routeString (P.routes lam q))
    (hl : 0 < lam) : P.groupPoints true ∪ P.groupPoints false = univ.filter D.Point := by
  rw [h.points hs hl, groupPoints, groupPoints, ← map_union]
  simp only [← Bool.not_eq_true, filter_union_filter_not_eq, map_eq_image]
  rfl

theorem point_card (h : P.Located D) (hs : D.string = routeString (P.routes lam q))
    (hl : 0 < lam) : #{w | D.Point w} = Fintype.card ι := by
  rw [h.points hs hl, card_image_of_injective _ P.point_inj, card_univ]

/-- Sum any point cost over the two groups, evaluating each cost at its actual angle. -/
theorem point_sum (h : P.Located D) (hs : D.string = routeString (P.routes lam q))
    (hl : 0 < lam) (G : ℝ → ℝ) :
    ∑ w with D.Point w, G (D.charge w) =
      ∑ j with P.group j = true, G (lam * P.weight j) +
      ∑ j with P.group j = false, G (lam * P.weight j) := by
  rw [h.points hs hl, sum_image P.point_inj.injOn,
    ← sum_filter_add_sum_filter_not univ (fun j ↦ P.group j = true)]
  simp only [Bool.not_eq_true, charge_distant hs]

end Located

end PolygonRoutes
end Diagram
end StatMech.Tiles
