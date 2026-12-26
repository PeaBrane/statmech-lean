module

public import StatMech.FK.Tiles.CandidateLabels
public import StatMech.FK.Tiles.ProjectedCopies
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# A common gap and projection order at the terminal branches

Sort the selected copies by intercept, retaining the index of every copy. Distinctness
and exclusion are tested only inside a single branch. A finite family admits a common
positive gap and the same orders still work after rounding. The protected set may shrink,
as when additional wall openings are made.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace StatMech.Tiles.Diagram.Inventory.Projected

/-- A terminal branch before sorting. Indices distinguish copies even when labels repeat.
The point exclusions can include every unselected stencil as well as endpoints and marks. -/
structure Markers (ι : Type*) where
  selected : Finset ι
  time : ι → ℝ
  tag : ι → Bool
  walls : Set ℝ
  points : Finset ℝ

namespace Markers

variable {ι : Type*} (A : Markers ι)

/-- All forbidden intercepts, including the projections of entire solid fragments. -/
def protectedLevels : Set ℝ := A.walls ∪ ↑A.points

/-- Branch-local geometric tests. A wall slab need only have a positive radius at
each selected copy. Point exclusions need no separation from one another. -/
structure Separated : Prop where
  distinct : Set.InjOn A.time ↑A.selected
  off : ∀ i ∈ A.selected, A.time i ∉ A.points
  slab : ∀ i ∈ A.selected, ∃ r > (0 : ℝ), ∀ y ∈ A.walls, r ≤ |A.time i - y|

/-- Keep the original indices in the chosen order and read their possibly rounded times. -/
def readout (order : List ι) (t : ι → ℝ) (S : Set ℝ) : Projected where
  copies := order.map fun i ↦ (t i, A.tag i)
  solid := S

@[simp] theorem readout_labels (order : List ι) (t : ι → ℝ) (S : Set ℝ) :
    (A.readout order t S).copies.map Prod.snd = order.map A.tag := by
  simp [readout, Function.comp_def]

/-- Every rounded forbidden level has an original witness. The reverse inclusion is
unnecessary because deleting solids or redundant point exclusions improves clearance. -/
structure Rounding (g : ℝ) (t : ι → ℝ) (S : Set ℝ) : Prop where
  markers : ∀ i ∈ A.selected, |t i - A.time i| ≤ g / 4
  levels : ∀ s ∈ S, ∃ y ∈ A.protectedLevels, |s - y| ≤ g / 4

/-- A single permutation of the physical indices certifies every allowed rounding. -/
structure Stable (g : ℝ) (order : List ι) : Prop where
  perm : order.Perm A.selected.toList
  pos : 0 < g
  safe : ∀ {t S}, A.Rounding g t S → (A.readout order t S).Safe g

variable {A} {g : ℝ} {order : List ι} {t : ι → ℝ} {S : Set ℝ}

theorem unrounded (A : Markers ι) (hg : 0 < g) : A.Rounding g A.time A.protectedLevels := by
  have h : 0 ≤ g / 4 := by linarith
  exact ⟨fun i _ ↦ by simpa using h, fun s hs ↦ ⟨s, hs, by simpa using h⟩⟩

theorem Stable.nominal (h : A.Stable g order) :
    (A.readout order A.time A.protectedLevels).Safe g :=
  h.safe (A.unrounded h.pos)

private theorem small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), 2 * g < a := by
  have h : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < a / 2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos ha))
  exact h.mono fun _ hg ↦ by linarith

private theorem Separated.margins (h : A.Separated) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ i ∈ A.selected,
      (∀ j ∈ A.selected, i ≠ j → 2 * g < |A.time i - A.time j|) ∧
      ∀ y ∈ A.protectedLevels, 2 * g < |A.time i - y| := by
  refine A.selected.eventually_all.mpr fun i hi ↦ Eventually.and ?_ ?_
  · refine A.selected.eventually_all.mpr fun j hj ↦ eventually_all.mpr fun hij ↦ ?_
    exact small (abs_pos.mpr (sub_ne_zero.mpr fun e ↦ hij (h.distinct hi hj e)))
  obtain ⟨r, hr, hw⟩ := h.slab i hi
  have hp : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ y ∈ A.points, 2 * g < |A.time i - y| := by
    refine A.points.eventually_all.mpr fun y hy ↦ ?_
    exact small (abs_pos.mpr (sub_ne_zero.mpr fun e ↦ h.off i hi (e.symm ▸ hy)))
  exact ((small hr).and hp).mono fun _ hg y hy ↦
    hy.elim (fun h' ↦ hg.1.trans_le (hw y h')) (hg.2 y)

/-- A gap of twice the target size before rounding leaves room for independent
displacements of both the selected copies and the protected set. -/
theorem exists_stable_of_margins (hg : 0 < g)
    (hm : ∀ i ∈ A.selected,
      (∀ j ∈ A.selected, i ≠ j → 2 * g < |A.time i - A.time j|) ∧
      ∀ y ∈ A.protectedLevels, 2 * g < |A.time i - y|) :
    ∃ order, A.Stable g order := by
  let f := fun i ↦ (A.time i, A.tag i)
  have sep : (A.selected.toList.map f).Pairwise fun x y ↦ 2 * g ≤ |x.1 - y.1| := by
    rw [List.pairwise_map]
    exact A.selected.nodup_toList.pairwise_of_forall_ne fun i hi j hj hij ↦
      ((hm i (Finset.mem_toList.mp hi)).1 j (Finset.mem_toList.mp hj) hij).le
  have clear : ∀ x ∈ A.selected.toList.map f, ∀ y ∈ A.protectedLevels,
      2 * g / 4 < |x.1 - y| := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact lt_trans (by linarith : 2 * g / 4 < 2 * g) ((hm i (Finset.mem_toList.mp hi)).2 y hy)
  obtain ⟨P, hp, _, hs⟩ := exists_ordered _ _ (by linarith : 0 < 2 * g) sep clear
  have lift : Relation.Comp (· = List.map f ·) List.Perm P.copies A.selected.toList := by
    rwa [List.eq_map_comp_perm]
  obtain ⟨order, ho, perm⟩ := lift
  have mem {i} (hi : i ∈ order) : i ∈ A.selected := Finset.mem_toList.mp (perm.mem_iff.mp hi)
  refine ⟨order, perm, hg, fun {t S} h ↦ ⟨hg, ?_, ?_⟩⟩
  · have gap := hs.gap
    rw [ho, List.pairwise_map] at gap
    rw [readout, List.pairwise_map]
    apply gap.imp_of_mem
    intro i j hi hj hij
    change A.time i + 2 * g ≤ A.time j at hij
    change t i + g ≤ t j
    linarith only [hij, hg, (abs_le.mp (h.markers i (mem hi))).2,
      (abs_le.mp (h.markers j (mem hj))).1]
  intro x hx s hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hy, hsy⟩ := h.levels s hs
  have hi' := h.markers i (mem hi)
  rw [abs_sub_comm] at hi'
  change g / 4 < |t i - s|
  linarith only [hg, (hm i (mem hi)).2 y hy, hi', hsy, abs_sub_le (A.time i) (t i) y,
    abs_sub_le (t i) s y]

/-- **Simultaneous initial inventories for diagonal extraction.** The gap and the
half-width `g / 8` are fixed before any rounding. Branches may have different index
types, empty selections or coincident intercepts across branches. -/
theorem exists_stable {L : Type*} [Finite L] {I : L → Type*} (B : ∀ l, Markers (I l))
    (h : ∀ l, (B l).Separated) :
    ∃ g > (0 : ℝ), 0 < g / 8 ∧ g / 8 ≤ g / 4 ∧
      ∃ orders : ∀ l, List (I l), ∀ l, (B l).Stable g (orders l) := by
  obtain ⟨g, hg, hm⟩ :=
    (eventually_mem_nhdsWithin.and (eventually_all.mpr fun l ↦ (h l).margins)).exists
  change 0 < g at hg
  choose orders ho using fun l ↦ exists_stable_of_margins (A := B l) hg (hm l)
  exact ⟨g, hg, by linarith, by linarith, orders, ho⟩

section Plane

variable [DecidableEq ι] {full chosen : Finset ι} {p p' : ι → ℝ × ℝ} {tag : ι → Bool}
  {walls walls' : Set (ℝ × ℝ)} {points points' : Finset (ℝ × ℝ)}

/-- The diagonal through a point has equation `y = x + intercept p`. -/
def intercept (p : ℝ × ℝ) : ℝ := p.2 - p.1

/-- Project plane data, protecting all stencil copies outside the successful inventory.
The two index sets refer to copies present on this branch alone. -/
def ofPlane (full chosen : Finset ι) (p : ι → ℝ × ℝ) (tag : ι → Bool)
    (walls : Set (ℝ × ℝ)) (points : Finset (ℝ × ℝ)) : Markers ι where
  selected := chosen
  time := intercept ∘ p
  tag := tag
  walls := intercept '' walls
  points := points.image intercept ∪ (full \ chosen).image (intercept ∘ p)

theorem protectedLevels_ofPlane :
    (ofPlane full chosen p tag walls points).protectedLevels =
      intercept '' (walls ∪ ↑points ∪ p '' (↑(full \ chosen) : Set ι)) := by
  simp [ofPlane, protectedLevels, Set.image_union, Set.image_image, Function.comp_def,
    Set.union_assoc]

/-- Each successful marker must miss all other concurrent copies. Two unselected
markers need not be separated. The slab test uses tile coordinates. -/
theorem separated_ofPlane (sub : chosen ⊆ full)
    (hd : ∀ i ∈ chosen, ∀ j ∈ full, i ≠ j → intercept (p i) ≠ intercept (p j))
    (hp : ∀ i ∈ chosen, ∀ q ∈ points, intercept (p i) ≠ intercept q)
    (hw : ∀ i ∈ chosen, ∃ r > (0 : ℝ), ∀ q ∈ walls,
      r ≤ |(q.2 - (p i).2) - (q.1 - (p i).1)|) :
    (ofPlane full chosen p tag walls points).Separated := by
  constructor
  · intro i hi j hj he
    by_contra h
    exact hd i hi j (sub hj) h he
  · intro i hi h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨q, hq, e⟩ := Finset.mem_image.mp h
      exact hp i hi q hq e.symm
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp h
    obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp hj
    exact hd i hi j hj (fun he ↦ hn (he ▸ hi)) e.symm
  intro i hi
  obtain ⟨r, hr, h⟩ := hw i hi
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  change r ≤ |intercept (p i) - intercept q|
  rw [abs_sub_comm, show intercept q - intercept (p i) =
    (q.2 - (p i).2) - (q.1 - (p i).1) by unfold intercept; linarith]
  exact h q hq

private theorem intercept_dist {u v : ℝ × ℝ} (h : dist u v ≤ g / 8) :
    |intercept u - intercept v| ≤ g / 4 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at h
  obtain ⟨hx, hx'⟩ := abs_le.mp h.1
  obtain ⟨hy, hy'⟩ := abs_le.mp h.2
  unfold intercept
  rw [abs_le]
  constructor <;> linarith

/-- The maximum coordinate error may be `g / 8`. Unselected stencils are rounded as
part of the full family, and every remaining wall or point needs only a nearby witness. -/
theorem rounding_ofPlane (sub : chosen ⊆ full)
    (hm : ∀ i ∈ full, dist (p' i) (p i) ≤ g / 8)
    (hs : ∀ q ∈ walls' ∪ ↑points', ∃ y ∈ walls ∪ ↑points, dist q y ≤ g / 8) :
    (ofPlane full chosen p tag walls points).Rounding g (intercept ∘ p')
      (ofPlane full chosen p' tag walls' points').protectedLevels := by
  refine ⟨fun i hi ↦ intercept_dist (hm i (sub hi)), ?_⟩
  rw [protectedLevels_ofPlane, protectedLevels_ofPlane]
  rintro _ ⟨q, hq | ⟨i, hi, rfl⟩, rfl⟩
  · obtain ⟨y, hy, he⟩ := hs q hq
    exact ⟨_, ⟨y, Or.inl hy, rfl⟩, intercept_dist he⟩
  exact ⟨_, ⟨p i, Or.inr ⟨i, hi, rfl⟩, rfl⟩, intercept_dist (hm i (Finset.mem_sdiff.mp hi).1)⟩

end Plane

variable {M d : ℕ} {N : Comb M} {realizes : ℕ → Comb M → Projected → Prop}

/-- To start the median recursion it remains to realize the ordered readout in the
diagram. No further order, gap or label hypotheses are needed. -/
theorem Stable.live (h : A.Stable g order) (hr : A.Rounding g t S)
    (hz : realizes d N (A.readout order t S)) :
    Projected.live realizes g d N (order.map A.tag) :=
  ⟨_, hz, h.safe hr, A.readout_labels ..⟩

open Fold

/-- A tag-preserving bijection from successful histories to the candidate grid
transports projection order. It need only be injective on selected copies. -/
theorem Stable.candidate_live_of_bijOn {α : Type*} {f k : α → Bool} {w : List α}
    {a H width x₀ : ℝ} {cuts : List ℝ} {r m : ℕ}
    (h : A.Stable g order) (hr : A.Rounding g t S)
    (index : ι → (ℕ × Fin (abscissas x₀ cuts).length) × Bool)
    (hb : Set.BijOn index ↑A.selected ↑(candidateGrid f k a H width x₀ cuts r m w))
    (ht : ∀ i ∈ A.selected, A.tag i = (index i).2) (hz : realizes d N (A.readout order t S)) :
    CandidateLabels f k a H width x₀ cuts r m w (order.map A.tag) ∧
      Projected.live realizes g d N (order.map A.tag) := by
  have mem {i} : i ∈ order ↔ i ∈ A.selected := h.perm.mem_iff.trans Finset.mem_toList
  have nd := h.perm.symm.nodup A.selected.nodup_toList
  have nd' : (order.map index).Nodup :=
    nd.map_on fun _ hi _ hj ↦ hb.injOn (mem.mp hi) (mem.mp hj)
  refine ⟨⟨order.map index, ?_, ?_⟩, h.live hr hz⟩
  · refine (List.perm_ext_iff_of_nodup nd' (Finset.nodup_toList _)).mpr fun j ↦ ?_
    rw [List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hb.mapsTo (mem.mp hi)
    intro hj
    obtain ⟨i, hi, e⟩ := hb.surjOn hj
    exact ⟨i, mem.mpr hi, e⟩
  rw [List.map_map]
  exact List.map_congr_left fun i hi ↦ ht i (mem.mp hi)

/-- The same order supplies both pieces of the terminal inventory when the selected
indices are the deep row and successful column pairs with their insertion types. -/
theorem Stable.candidate_live {α : Type*} {f k : α → Bool} {w : List α} {a H width x₀ : ℝ}
    {cuts : List ℝ} {r m : ℕ}
    {B : Markers ((ℕ × Fin (abscissas x₀ cuts).length) × Bool)} {xs t' S'}
    (h : B.Stable g xs) (hr : B.Rounding g t' S')
    (hs : B.selected = candidateGrid f k a H width x₀ cuts r m w)
    (ht : ∀ i ∈ B.selected, B.tag i = i.2) (hz : realizes d N (B.readout xs t' S')) :
    CandidateLabels f k a H width x₀ cuts r m w (xs.map B.tag) ∧
      Projected.live realizes g d N (xs.map B.tag) := by
  exact h.candidate_live_of_bijOn hr id (by rw [hs]; exact Set.bijOn_id _) ht hz

end Markers
end StatMech.Tiles.Diagram.Inventory.Projected
