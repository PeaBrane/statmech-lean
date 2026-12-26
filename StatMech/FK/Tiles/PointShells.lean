module

public import StatMech.FK.Tiles.CollarBox
public import StatMech.FK.Tiles.PatchGrid
public import Mathlib.Data.Nat.Log

/-!
# Dyadic passage bounds for loops around a point

A loop surrounding a distant point meets the east ray and also reaches the west side.
Two square cores cover each dyadic interval of the ray beyond the first four flags.
Their enlarged buffers stay inside the point box and away from the point. The resulting
bound counts distinct strands for each patch, before any probabilistic estimate.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M r s : ℕ} {v t : Tile M}

/-- The two centers for the east-ray interval `[4s, 8s)`, clipped at the cutoff. -/
def pointShellCenter (r : ℕ) (v : Tile M) (s : ℕ) (b : Bool) : Tile M :=
  move v (min r (if b then 7 * s else 5 * s) : ℕ) 0

/-- Square core of radius `s` with buffer of radius `2s`. -/
def pointShellPatch (r : ℕ) (v : Tile M) (s : ℕ) (b : Bool) : PassagePatch M :=
  .square (pointShellCenter r v s b) s

private theorem pointShell_coords (hs : 4 * s ≤ r) {b : Bool}
    (ht : Near (3 * s) (pointShellCenter r v s b) t) :
    ∃ x y : ℤ, s ≤ x ∧ x ≤ 10 * s ∧ x ≤ r + 3 * s ∧ |y| ≤ 3 * s ∧ t = move v x y := by
  obtain ⟨a, c, ha, hc, rfl⟩ := ht
  rw [abs_le] at ha
  refine ⟨↑(min r (if b then 7 * s else 5 * s)) + a, c, ?_, ?_, ?_, by omega, ?_⟩
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · omega
  · simp [pointShellCenter, move, add_assoc]

-- Within a single lift of the point box, even the extra collar is east of x = s - 1.
private theorem pointShell_east (hM : 16 * r ≤ M) (hs : 4 * s ≤ r) (hp : 0 < s)
    {b : Bool} {x y : ℤ} (hx : |x| ≤ r) (hy : |y| ≤ r)
    (ht : Near (3 * s) (pointShellCenter r v s b) (move v x y)) : ↑s ≤ x := by
  obtain ⟨a, c, h₁, -, h₂, hc, e⟩ := pointShell_coords hs ht
  have eq : (x, y) = (a, c) := PassagePatch.square_embedded (s := r) (by omega) v
    (show |x| ≤ 3 * (r : ℤ) ∧ |y| ≤ 3 * (r : ℤ) by omega)
    (show |a| ≤ 3 * (r : ℤ) ∧ |c| ≤ 3 * (r : ℤ) by rw [abs_le]; omega) e
  exact h₁.trans_eq (Prod.mk.inj eq).1.symm

variable [NeZero M] {D : Diagram M} {σ : Tile M → Bool} {S : Finset (Flag M)}

/-- The extra collar embeds, stays inside the point box and misses the central square
of radius `s - 1`. Its outer radius about the point is at most `10s`. -/
theorem pointShell_geometry (hM : 16 * r ≤ M) (hs : 4 * s ≤ r) (hp : 0 < s) (v : Tile M)
    (b : Bool) :
    6 * s < M ∧ ∀ t, Near (3 * s) (pointShellCenter r v s b) t →
      t ∈ pointBox r v ∧ Near (10 * s) v t ∧ ¬Near (s - 1) v t := by
  refine ⟨by omega, fun t ht ↦ ?_⟩
  obtain ⟨x, y, h₁, h₂, h₃, hy, e⟩ := pointShell_coords hs ht
  refine ⟨mem_filter.mpr ⟨mem_univ _, x, y, by rw [abs_le]; omega, by omega, e⟩,
    ⟨x, y, by rw [abs_le]; omega, by omega, e⟩, ?_⟩
  rintro ⟨a, c, ha, hc, he⟩
  rw [he] at ht
  have := pointShell_east hM hs hp (x := a) (y := c) (by omega) (by omega) ht
  rw [abs_le] at ha
  omega

/-- Every enlarged patch at a distant point is free of walls and marked steps. -/
theorem pointShell_free (hD : D.Regular r) (hv : D.Point v) (hs : 4 * s ≤ r) (hp : 0 < s)
    {b : Bool} {f : Flag M} (ht : Near (3 * s) (pointShellCenter r v s b) f.1) :
    D.wall f = false ∧ D.source f = none := by
  obtain ⟨x, y, hx, hy, e⟩ := near_of_pointBox ((pointShell_geometry hD.size hs hp v b).2 _ ht).1
  rw [abs_le] at hx hy
  exact hD.point_wall v f hv x y (by omega) (by omega) (by omega) (by omega) e

/-- All scales in the truncated sum fit, including when the cutoff is a power of two. -/
theorem pointShell_scale {j : ℕ} (hj : j < Nat.log 2 r - 1) : 4 * 2 ^ j ≤ r := by
  have hr : r ≠ 0 := by rintro rfl; simp at hj
  have h := Nat.pow_le_of_le_log (b := 2) (x := j + 2) hr (by omega)
  rw [pow_add, Nat.mul_comm] at h
  exact h

private theorem pointShell_disjoint_of_gap (hM : 16 * r ≤ M) {i j : ℕ}
    (hj : j < Nat.log 2 r - 1) (hij : i + 4 ≤ j) (v : Tile M) (b c : Bool) :
    Disjoint {t | Near (3 * 2 ^ i) (pointShellCenter r v (2 ^ i) b) t}
      {t | Near (3 * 2 ^ j) (pointShellCenter r v (2 ^ j) c) t} := by
  have hi := pointShell_scale (r := r) (j := i) (by omega)
  have hgap : 2 ^ (i + 4) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hij
  rw [pow_add] at hgap
  have hp : 0 < 2 ^ i := by positivity
  refine Set.disjoint_left.mpr fun t ht ht' ↦ ?_
  obtain ⟨x, y, hx, hy, he⟩ := ((pointShell_geometry hM hi hp v b).2 _ ht).2.1
  exact ((pointShell_geometry hM (pointShell_scale hj) (by positivity) v c).2 _ ht').2.2
    ⟨x, y, by omega, by omega, he⟩

/-- At distinct scales of the same color modulo four, all outer collars are disjoint. -/
theorem pointShell_disjoint (hM : 16 * r ≤ M) {i j : ℕ} (hi : i < Nat.log 2 r - 1)
    (hj : j < Nat.log 2 r - 1) (hne : i ≠ j) (hc : i % 4 = j % 4) (v : Tile M) (b c : Bool) :
    Disjoint {t | Near (3 * 2 ^ i) (pointShellCenter r v (2 ^ i) b) t}
      {t | Near (3 * 2 ^ j) (pointShellCenter r v (2 ^ j) c) t} := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact pointShell_disjoint_of_gap hM hj (by omega) v b c
  · exact (pointShell_disjoint_of_gap hM hi (by omega) v c b).symm

/-- A loop counted at a distant point reaches a tile strictly west of that point
in its local coordinates. -/
theorem Around.west (h : D.Around r S v) (hS : S ∈ D.strands σ) (hD : D.Regular r)
    (hv : D.Point v) :
    ∃ g ∈ S, ∃ x y : ℤ, x < 0 ∧ |x| ≤ r ∧ |y| ≤ r ∧ g.1 = move v x y := by
  obtain ⟨f, -, rfl⟩ := mem_image.mp hS
  have hfree : ∀ g ∈ D.strand σ f, D.wall g = false ∧ D.source g = none := by
    intro g hg
    obtain ⟨-, x, y, hx, hy, e⟩ := h.2.1 g hg
    rw [abs_le] at hx hy
    have := hD.pos
    exact hD.point_wall v g hv x y (by omega) (by omega) (by omega) (by omega) e
  obtain ⟨A, d, b, n, hl⟩ := exists_smallLoop hD hfree h.1
  obtain ⟨w, hw, hn⟩ := hl.around_iff.mp h
  obtain ⟨i, hi, he⟩ := (hl.loop.exists_of_wind_ne hn).2.1
  refine ⟨_, hl.mem hi, (A i).1 - w.1, (A i).2 - w.2, sub_neg.mpr he,
    (hl.near hn hi).1, (hl.near hn hi).2, ?_⟩
  rw [hl.lift.fst_eq, ← hw, place_abs, place_abs]
  refine Prod.ext ?_ ?_ <;> simp only [move] <;> push_cast <;> ring

omit [NeZero M] in
private theorem ray_in_pointShell {k : ℕ} (hk : 4 ≤ k) (hr : k ≤ r) (v : Tile M) :
    ∃ j < Nat.log 2 r - 1, ∃ b, move v k (-1) ∈ (pointShellPatch r v (2 ^ j) b).core := by
  have hl : 2 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hk
  have hu : Nat.log 2 k ≤ Nat.log 2 r := Nat.log_mono_right hr
  let j := Nat.log 2 k - 2
  have he : Nat.log 2 k = j + 2 := by omega
  have h₁ := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h₂ := Nat.lt_pow_succ_log_self (b := 2) (by decide) k
  rw [he, pow_add] at h₁
  rw [he, pow_succ, pow_add] at h₂
  have hp : 0 < 2 ^ j := by positivity
  have h : ∃ b : Bool, |(k : ℤ) - ↑(min r (if b then 7 * 2 ^ j else 5 * 2 ^ j))| ≤
      ↑(2 ^ j : ℕ) := by
    by_cases hm : k ≤ 6 * 2 ^ j
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, abs_le]
      omega
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte, abs_le]
      omega
  obtain ⟨b, hb⟩ := h
  refine ⟨j, by omega, b, _, -1, hb, by rw [abs_le]; omega, ?_⟩
  simp [pointShellCenter, move, add_assoc]

/-- Beyond the initial four east-ray flags, every counted loop crosses a dyadic patch. -/
theorem Around.crosses_pointShell (h : D.Around r S v) (hS : S ∈ D.strands σ)
    (hD : D.Regular r) (hv : D.Point v) :
    (∃ k < 4, D.strand σ (move v (k : ℕ) (-1), 1) = S) ∨
      ∃ j < Nat.log 2 r - 1, ∃ b, (pointShellPatch r v (2 ^ j) b).Crosses S := by
  obtain ⟨k, hk⟩ := card_pos.mp h.2.2.pos
  obtain ⟨hk, hf⟩ := mem_filter.mp hk
  have hr := mem_range.mp hk
  rcases lt_or_ge k 4 with h₄ | h₄
  · exact .inl ⟨k, h₄, (strand_eq_iff hD.wall_opp hS).mpr hf⟩
  obtain ⟨j, hj, b, hb⟩ := ray_in_pointShell (r := r) h₄ (by omega) v
  obtain ⟨g, hg, x, y, hx, h₁, h₂, e⟩ := h.west hS hD hv
  refine .inr ⟨j, hj, b, ⟨_, hf, hb⟩, g, hg, ?_⟩
  rw [e]
  rintro ⟨p, q, hp, hq, he⟩
  have := pointShell_east (v := v) (b := b) hD.size (pointShell_scale hj) (by positivity) h₁ h₂
    ⟨p, q, by omega, by omega, he⟩
  omega

/-- The actual point-loop count is bounded by four plus the sum of two patch counts per
dyadic scale. The same patches work for every choice of switches. -/
theorem loopsAround_le_pointShells (hD : D.Regular r) (hv : D.Point v) (σ : Tile M → Bool) :
    D.loopsAround r σ v ≤ 4 + ∑ j ∈ range (Nat.log 2 r - 1), ∑ b : Bool,
      D.patchCount (pointShellPatch r v (2 ^ j) b) σ := by
  let inner := (range 4).image fun k ↦ D.strand σ (move v (k : ℕ) (-1), 1)
  let hits := fun j b ↦ (D.strands σ).filter (pointShellPatch r v (2 ^ j) b).Crosses
  let rest := (range (Nat.log 2 r - 1)).biUnion fun j ↦ univ.biUnion (hits j)
  refine le_trans (b := #(inner ∪ rest)) (card_le_card ?_)
    ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · intro S hS
    obtain ⟨hm, ha⟩ := mem_filter.mp hS
    rcases Around.crosses_pointShell ha hm hD hv with ⟨k, hk, e⟩ | ⟨j, hj, b, hb⟩
    · exact mem_union_left _ (mem_image.mpr ⟨k, mem_range.mpr hk, e⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_range.mpr hj,
        mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨hm, hb⟩⟩⟩)
  · exact card_image_le.trans (card_range _).le
  · exact card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le)

end StatMech.Tiles.Diagram
