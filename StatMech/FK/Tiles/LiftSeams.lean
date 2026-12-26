module

public import StatMech.FK.Tiles.NearCut
public import StatMech.FK.Tiles.SplitBoxes
public import StatMech.FK.Tiles.Histories
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lifting ordered cuts to an even torus

A cut at an integer vertex line has two torus seams. Starting the half at the opposite
seam keeps the lower coordinates with the same reflection. A bound on the support including
the collar keeps the opposite seam out of range. The primary seam still has to be free
of strings running along it.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram.Seam

variable {M B R r : ℕ} {a : Bool} {c t : ℤ} {u : Tile M} {f : Flag M}

/-- Coordinate normal to the cut, with the axis convention of `Half`. -/
def normal {α : Type} (a : Bool) (p : α × α) : α := if a then p.2 else p.1

/-- Choose which side comes first. The lower side starts at the opposite seam. -/
def key (M : ℕ) (lower : Bool) (c : ℤ) : ZMod M :=
  if lower then c + ((M / 2 : ℕ) : ZMod M) else c

private theorem double_half (he : Even M) :
    ((M / 2 : ℕ) : ZMod M) + ((M / 2 : ℕ) : ZMod M) = 0 := by
  obtain ⟨m, hm⟩ := he
  rw [← Nat.cast_add, show M / 2 + M / 2 = M by omega, ZMod.natCast_self]

theorem double_key (he : Even M) (lower : Bool) (c : ℤ) :
    2 * key M lower c = 2 * (c : ZMod M) := by
  cases lower
  · rfl
  · simp only [key, ite_true]
    linear_combination double_half he

/-- Reduce an integral lower left corner modulo the torus size. -/
def lift (M : ℕ) (p : ℤ × ℤ) : Tile M := (p.1, p.2)

/-- Reflect the unit square, recording its new lower left corner. -/
def reflectTile (a : Bool) (c : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if a then (p.1, 2 * c - 1 - p.2) else (2 * c - 1 - p.1, p.2)

theorem mirrorTile_lift (he : Even M) (a lower : Bool) (c : ℤ) (p : ℤ × ℤ) :
    mirrorTile a (key M lower c) (lift M p) = lift M (reflectTile a c p) := by
  cases a <;> simp [mirrorTile, lift, reflectTile, double_key he]

/-- The real center of a lifted square before reduction. -/
def center (p : ℤ × ℤ) : ℝ × ℝ := (p.1 + (1 : ℝ) / 2, p.2 + (1 : ℝ) / 2)

/-- In the history convention a vertical line has flag `true`, so its tile axis is `false`. -/
theorem center_reflectTile (a : Bool) (c : ℤ) (p : ℤ × ℤ) :
    center (reflectTile a c p) = AxisHistory.step (!a) true c (center p) := by
  cases a <;> simp [reflectTile, center, AxisHistory.step] <;> ring

variable [NeZero M]

private theorem val_lift (n : ℤ) (h₀ : 0 ≤ n) (h₁ : n < M) :
    ((n : ZMod M).val : ℤ) = n := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h₀ h₁]

/-- In the centered chart the two keys implement the prefix and suffix, including
the tile with coordinate exactly `c` in the suffix. -/
theorem half_iff (he : Even M) (lower : Bool) (hu : normal a u = (t : ZMod M))
    (hl : -((M / 2 : ℕ) : ℤ) ≤ t - c) (hr : t - c < (M / 2 : ℕ)) :
    Half a (key M lower c) u ↔ if lower then t < c else c ≤ t := by
  change (normal a u - key M lower c).val < M / 2 ↔ _
  rw [hu]
  have hm : M / 2 + M / 2 = M := by obtain ⟨m, hm⟩ := he; omega
  cases lower
  · change ((t : ZMod M) - c).val < M / 2 ↔ c ≤ t
    by_cases h : c ≤ t
    · rw [← Int.cast_sub]
      have := val_lift (M := M) (t - c) (by omega) (by omega)
      omega
    · rw [show (t : ZMod M) - c = ((t - c + M : ℤ) : ZMod M) by simp]
      have := val_lift (M := M) (t - c + M) (by omega) (by omega)
      omega
  · change ((t : ZMod M) - (c + ((M / 2 : ℕ) : ZMod M))).val < M / 2 ↔ t < c
    rw [show (t : ZMod M) - (c + ((M / 2 : ℕ) : ZMod M)) =
        ((t - c + (M / 2 : ℕ) : ℤ) : ZMod M) by
          rw [Int.cast_add, Int.cast_sub, Int.cast_natCast]
          linear_combination -double_half he]
    have := val_lift (M := M) (t - c + (M / 2 : ℕ)) (by omega) (by omega)
    omega

/-- The same comparison works simultaneously on the full interval `[-B, B]`. -/
theorem half_iff_of_bound (he : Even M) (lower : Bool) (hM : (B : ℤ) + |c| < (M / 2 : ℕ))
    (hu : normal a u = (t : ZMod M)) (ht : |t| ≤ B) :
    Half a (key M lower c) u ↔ if lower then t < c else c ≤ t := by
  have := abs_le.mp ht
  have := abs_le.mp (le_refl |c|)
  exact half_iff he lower hu (by omega) (by omega)

omit [NeZero M] in
private theorem normal_opp (h : normal a f.1 = (t : ZMod M)) :
    normal a (opp f).1 = ((t + normal a (dir f.2) : ℤ) : ZMod M) := by
  cases a <;> simp [normal, opp, move] at h ⊢ <;> rw [h]

private theorem normal_dir (a : Bool) (d : Fin 4) : |normal a (dir d)| ≤ 1 := by
  cases a <;> fin_cases d <;> decide

/-- In the interior of the chart only the primary seam is visible. The sign records
which of the two adjacent tiles supplies the flag. -/
theorem onCut_iff (he : Even M) (lower : Bool) (hf : normal a f.1 = (t : ZMod M))
    (h : |t - c| + 1 < (M / 2 : ℕ)) :
    OnCut a (key M lower c) f ↔
      t = c - 1 ∧ normal a (dir f.2) = 1 ∨ t = c ∧ normal a (dir f.2) = -1 := by
  have hd := abs_le.mp (normal_dir a f.2)
  have ht := abs_lt.mp (show |t - c| < ((M / 2 : ℕ) : ℤ) - 1 by omega)
  rw [OnCut, half_iff he lower hf (by omega) (by omega),
    half_iff he lower (normal_opp hf) (by omega) (by omega)]
  cases lower <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- A lift of the tested coordinate in the support, at least `d` from the primary seam. -/
def Away (a : Bool) (c : ℤ) (B d : ℕ) (u : Tile M) : Prop :=
  ∃ t : ℤ, normal a u = (t : ZMod M) ∧ |t| ≤ B ∧ (d : ℤ) ≤ |t - c|

omit [NeZero M] in
private theorem normal_near {v : Tile M} (hu : normal a u = (t : ZMod M)) (hn : Near R u v) :
    ∃ z : ℤ, normal a v = (z : ZMod M) ∧ |z - t| ≤ R := by
  obtain ⟨i, j, hi, hj, rfl⟩ := hn
  cases a
  · exact ⟨t + i, by simp [normal, move] at hu ⊢; rw [hu], by simpa using hi⟩
  · exact ⟨t + j, by simp [normal, move] at hu ⊢; rw [hu], by simpa using hj⟩

/-- A radius `R` collar and the one-step test of a seam flag both fit within the
available room. This excludes proximity to either seam. -/
theorem not_near (he : Even M) (lower : Bool) (hM : (B : ℤ) + |c| + R + 2 ≤ (M / 2 : ℕ))
    (hu : Away a c B (R + 2) u) (hf : OnCut a (key M lower c) f) : ¬Near R f.1 u := by
  intro hn
  obtain ⟨t, ht, htB, htc⟩ := hu
  obtain ⟨z, hz, hzt⟩ := normal_near ht (near_symm hn)
  have hzB : |z - c| + 1 < (M / 2 : ℕ) := by
    have := abs_le.mp htB
    have := abs_le.mp hzt
    have := abs_le.mp (le_refl |c|)
    rw [← lt_sub_iff_add_lt, abs_lt]
    omega
  have := (onCut_iff he lower hz hzB).mp hf
  rw [abs_le] at hzt
  rw [le_abs] at htc
  omega

/-- Flags of sides lying on the primary vertex line, in either orientation. -/
def Primary (a : Bool) (c : ℤ) (f : Flag M) : Prop :=
  normal a f.1 = ((c - 1 : ℤ) : ZMod M) ∧ normal a (dir f.2) = 1 ∨
  normal a f.1 = (c : ZMod M) ∧ normal a (dir f.2) = -1

/-- Lift a vacant cut to a clear torus cut. Only nonzero strings need a support
bound, and their exclusion is required just on the primary vertex line. -/
theorem clear {D : Diagram M} (he : Even M) (lower : Bool)
    (hM : (B : ℤ) + |c| + 4 * r + 3 ≤ (M / 2 : ℕ))
    (hs : ∀ f, D.string f ≠ 0 → ∃ t : ℤ, normal a f.1 = (t : ZMod M) ∧ |t| ≤ B)
    (hp : ∀ f, Primary a c f → D.string f = 0)
    (hf : ∀ f, D.wall f = true ∨ D.source f ≠ none → Away a c B (4 * r + 3) f.1)
    (hv : ∀ v, D.Point v → Away a c B (4 * r + 3) v) :
    D.Clear r a (key M lower c) where
  string f h := by
    by_contra hne
    obtain ⟨t, ht, htB⟩ := hs f hne
    have htc : |t - c| + 1 < (M / 2 : ℕ) := by
      have := abs_le.mp htB
      have := abs_le.mp (le_refl |c|)
      rw [← lt_sub_iff_add_lt, abs_lt]
      omega
    apply hne
    apply hp
    rcases (onCut_iff he lower ht htc).mp h with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · exact Or.inl ⟨ht, hd⟩
    · exact Or.inr ⟨ht, hd⟩
  flag f g hg hn := by
    have h : ¬(D.wall f = true ∨ D.source f ≠ none) := fun h ↦
      not_near he lower (by omega) (hf f h) hg hn
    simpa using h
  point v g hg hn h := not_near he lower (by omega) (hv v h) hg hn

/-- Two extra steps at the centers suffice for the stencil margin. -/
theorem margin {ι : Type} {p : Boxes M ι} (he : Even M) (lower : Bool)
    (hM : (B : ℤ) + |c| + 4 * r + 5 ≤ (M / 2 : ℕ))
    (h : ∀ i, Away a c B (4 * r + 5) (p.center i)) : p.Margin r a (key M lower c) :=
  fun i _ hg ↦ not_near he lower (by omega) (h i) hg

open Classical in
/-- An ordered cut on integer box coordinates gives the actual two torus children.
Use `lower = true` for a first child retaining the prefix. Each diagram needs support
and clearance only along the tested coordinate. -/
theorem axis {ι : Type} [Fintype ι] {p : Boxes M ι} {N : Comb M}
    (he : Even M) (lower : Bool) (hM : (B : ℤ) + |c| + 4 * r + 5 ≤ (M / 2 : ℕ))
    (hN : N.Perm p.terms) (t : ι → ℤ)
    (ht : ∀ i, normal a (p.center i) = (t i : ZMod M) ∧ |t i| ≤ B ∧ 4 * (r : ℤ) + 5 ≤ |t i - c|)
    (hs : ∀ x f, (p.diagram x).string f ≠ 0 → ∃ z : ℤ, normal a f.1 = (z : ZMod M) ∧ |z| ≤ B)
    (hp : ∀ x f, Primary a c f → (p.diagram x).string f = 0)
    (hf : ∀ x f, (p.diagram x).wall f = true ∨ (p.diagram x).source f ≠ none →
      Away a c B (4 * r + 3) f.1)
    (hv : ∀ x v, (p.diagram x).Point v → Away a c B (4 * r + 3) v) :
    let k := key M lower c
    let split := fun S : ι → Prop ↦
      let L := (p.restrict S).terms
      let U := (p.restrict fun i ↦ ¬S i).terms
      Axis r N (L.join a k (L.reflect a k)) ((U.reflect a k).join a k U)
    split fun i ↦ if lower then t i < c else c ≤ t i := by
  intro k split
  have hm : p.Margin r a k := margin he lower hM fun i ↦
    ⟨t i, (ht i).1, (ht i).2.1, by simpa using (ht i).2.2⟩
  have hc : ∀ q ∈ N, q.2.Clear r a k := by
    intro q hq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (hN.mem_iff.mp hq)
    exact clear he lower (by omega) (hs x) (hp x) (hf x) (hv x)
  have hS : p.inside a k = fun i ↦ if lower then t i < c else c ≤ t i := by
    funext i
    exact propext (half_iff_of_bound he lower (by omega) (ht i).1 (ht i).2.1)
  rw [← hS]
  exact p.split_axis hm hN hc

end StatMech.Tiles.Diagram.Seam
