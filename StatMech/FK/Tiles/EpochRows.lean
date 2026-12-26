module

public import StatMech.FK.Tiles.CutDrawing
import StatMech.FK.Tiles.FiniteCover

/-!
# Axis seams and fixed diagonal rows on one sequence of tori

At a fixed mesh, keep one signed pair of rows per diagonal split. Axis seams
can still move with the period. Index the two tables separately so that the
axis alphabet can even be empty. All histories then use a single sequence of
coordinates, and the diagonal entries cost no additional rounding reserve.
-/

@[expose] public section
noncomputable section
open Filter
namespace StatMech.Tiles
open Diagram

namespace PlaneTrace

variable {J K : Type*} {n : ℕ} {ε : ℝ} {L : ℕ → ℕ}

/-- Enlarge or relabel the seam table without changing any of the actual products. -/
theorem Along.reindex {z : ℕ → J → ℤ} {w : ℕ → K → ℤ} {P Q : ∀ j, BoxFrame (L j)}
    (h : Along z P Q) (e : J → K) (eq : ∀ j i, z j i = w j (e i)) : Along w P Q := by
  induction h with
  | root => exact .root
  | axis _ a low i right ih =>
    simp only [eq]
    exact ih.axis a low (e i) right
  | band _ i s tags ih =>
    simp only [eq]
    exact ih.band (e i) s tags

/-- Period-dependent axis entries on the left, fixed signed intercepts on the right. -/
def epoch (z : ℕ → J → ℤ) (rows : K → ℤ) (j : ℕ) : J ⊕ K → ℤ := Sum.elim (z j) rows

/-- The diagonal targets are the exact intercepts of the lattice construction. -/
def epochTarget (n : ℕ) (x : J → ℝ) (rows : K → ℤ) : J ⊕ K → ℝ :=
  Sum.elim x fun k ↦ (rows k : ℝ) / n

/-- The threshold may depend on the axis entry. No independence of the choices is needed. -/
theorem epoch_round [Finite J] {z : ℕ → J → ℤ} {x : J → ℝ} (rows : K → ℤ) (hε : 0 ≤ ε)
    (close : ∀ i, ∀ᶠ j in atTop, |(z j i : ℝ) / n - x i| ≤ ε) :
    ∀ᶠ j in atTop, ∀ i, |(epoch z rows j i : ℝ) / n - epochTarget n x rows i| ≤ ε := by
  filter_upwards [eventually_all.mpr close] with j hj
  rintro (i | k)
  · exact hj i
  · simpa [epoch, epochTarget] using hε

/-- Given the forbidden residues for each axis, choose the entire table. Each forbidden
set and modulus may change with the period. A zero modulus excludes individual lines. -/
theorem exists_epoch_avoiding [Finite J] (hn : 0 < n) (hε : 0 ≤ ε) (x : J → ℝ)
    (rows : K → ℤ) (F : ℕ → J → Finset ℤ) (m : ℕ → J → ℤ)
    (room : ∀ i, ∀ᶠ j in atTop, (m j i = 0 ∨ ((F j i).card : ℤ) < m j i) ∧
      ((F j i).card : ℝ) + 1 ≤ ε * n) :
    ∃ z : ℕ → J → ℤ, ∀ᶠ j in atTop, (∀ i, z j i % m j i ∉ F j i) ∧
      ∀ i, |(epoch z rows j i : ℝ) / n - epochTarget n x rows i| ≤ ε := by
  have pick (j : ℕ) (i : J) : ∃ z : ℤ, (m j i = 0 ∨ ((F j i).card : ℤ) < m j i) →
      z % m j i ∉ F j i ∧ |(z : ℝ) - x i * n| ≤ ((F j i).card : ℝ) + 1 := by
    by_cases hm : m j i = 0 ∨ ((F j i).card : ℤ) < m j i
    · obtain ⟨z, hz⟩ := CutTemplate.round_avoiding (x i * n) (F j i) hm
      exact ⟨z, fun _ ↦ hz⟩
    exact ⟨0, fun he ↦ (hm he).elim⟩
  choose z hz using pick
  refine ⟨z, (eventually_all.mpr fun i ↦ (room i).mono fun j h ↦ (hz j i h.1).1).and
    (epoch_round rows hε fun i ↦ ?_)⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  filter_upwards [room i] with j h
  rw [div_sub' hn'.ne', mul_comm (n : ℝ), abs_div, abs_of_pos hn', div_le_iff₀ hn']
  exact (hz j i h.1).2.trans h.2

end PlaneTrace

namespace AngularFamily.Schedule
open Diagram.Inventory PlaneTrace

variable {J α : Type} {h d n r M : ℕ} {L : ℕ → ℕ} (S : Schedule J α h d)

/-- One signed intercept for each parent and choice of norm child. -/
abbrev RowKey (J α : Type) (h d : ℕ) := Address J α h d × Bool

variable (B : BoxFrame M) (x : J → ℤ) (rows : RowKey J α h d → ℤ) (t : Logs J α h M)

/-- Follow an axis history, then read each diagonal cut from its bounded parent address. -/
def rowFrame (a : Base J α h) : (ys : List Bool) → ys.length ≤ d → BoxFrame M
  | [], _ => trunk B x a.1.val
  | s :: ys, len =>
    let hy := Nat.le_of_succ_le len
    (rowFrame a ys hy).bandSide (rows ((a, ⟨ys, hy⟩), s)) s (t a ys s)

/-- All actual terms, retaining the multiplicity of every exterior assignment. -/
def rowSums (a : Address J α h d) : Comb M :=
  (rowFrame B x rows t a.1 a.2.val a.2.property).terms

theorem rowSums_entry (a : Base J α h) :
    rowSums B x rows t (entry a) = (trunk B x a.1.val).terms := rfl

/-- The axis readout is unchanged by the choice of the diagonal table. -/
theorem rowSums_realizes {a : Base J α h} {U : Projected}
    (ok : S.Allowed a.1.val) (base : a.1.val = [] → a.2 = S.home)
    (seed : S.initial a = some U) :
    S.family.realizes (rowSums B x rows t) d
      (B.follow (a.1.val.reverse.map fun z ↦ (seam M x z.1, z.2))).terms U := by
  refine ⟨entry a, S.start ok base seed, ?_⟩
  rw [rowSums_entry, trunk_follow]

/-- At a split, the product uses the signed intercept at that parent and side. -/
theorem rowFrame_child {a : Address J α h d} {c : Bool} (act : S.family.Active a c) (s : Bool) :
    rowFrame B x rows t (S.family.child a s).1 (S.family.child a s).2.val
        (S.family.child a s).2.property =
      (rowFrame B x rows t a.1 a.2.val a.2.property).bandSide (rows (a, s)) s
        (t a.1 a.2.val s) := by
  obtain ⟨base, sides⟩ := S.cons_next act s
  have len := (S.family.child a s).2.property
  rw [sides] at len
  rw [show S.family.child a s = (a.1, ⟨s :: a.2.val, len⟩) from
    Prod.ext base (Subtype.ext sides)]
  rfl

theorem rowSums_child {a : Address J α h d} {c : Bool} (act : S.family.Active a c) (s : Bool) :
    rowSums B x rows t (S.family.child a s) =
      ((rowFrame B x rows t a.1 a.2.val a.2.property).bandSide (rows (a, s)) s
        (t a.1 a.2.val s)).terms :=
  congrArg BoxFrame.terms (S.rowFrame_child B x rows t act s)

variable (P : ∀ j, BoxFrame (L j)) (z : ℕ → J → ℤ) (logs : ∀ j, Logs J α h (L j))

/-- The same axis and diagonal tables present every address, with arbitrary changing logs. -/
theorem rowSums_presented (a : Address J α h d) :
    Presented (epoch z rows) P (fun j ↦ rowSums (P j) (z j) rows (logs j) a) := by
  refine .inr ⟨fun j ↦ rowFrame (P j) (z j) rows (logs j) a.1 a.2.val a.2.property, ?_,
    Eventually.of_forall fun _ ↦ .refl _⟩
  rcases a with ⟨a, ys, hy⟩
  change Along (epoch z rows) P (fun j ↦ rowFrame (P j) (z j) rows (logs j) a ys hy)
  induction ys with
  | nil => exact (along_trunk P z a.1.val).reindex Sum.inl fun _ _ ↦ rfl
  | cons s ys ih =>
    have len := Nat.le_of_succ_le hy
    exact (ih len).band (.inr ((a, ⟨ys, len⟩), s)) s (fun j ↦ logs j a ys s)

/-- Axis cuts only examine the trunk, independently of all diagonal labels. -/
theorem rowSums_cuts [∀ j, NeZero (L j)] (even : ∀ᶠ j in atTop, Even (L j))
    (clear : ∀ xs i, xs.length < h → S.enabled xs i →
      ∀ᶠ j in atTop, (trunk (P j) (z j) xs).Clear r (seam (L j) (z j) i)) :
    S.family.Cuts (fun j ↦ rowSums (P j) (z j) rows (logs j)) atTop := by
  rintro a b f ⟨ha, hb, hf, i, en, eb, ef⟩
  have len := b.1.1.property
  rw [eb, List.length_cons] at len
  filter_upwards [even, clear _ _ len en] with j hj hc
  refine ⟨hj, r, ?_⟩
  have eq (p : Address J α h d) (hp : p.2.val = []) :
      p = entry p.1 := Prod.ext rfl (Subtype.ext hp)
  rw [eq a ha, eq b hb, eq f hf, rowSums_entry, rowSums_entry, rowSums_entry, eb, ef, trunk,
    trunk]
  exact hc.axis

variable [Finite J] [Finite α] {seq : ℕ → TorusStencil} {R : Routes} {U : Finset Port}
  {ε lam : ℝ} {cost : FeatureCosts} {T V : ∀ j, Flag (seq j).M → ℝ}

/-- At fixed mesh, one subsequence fixes all axis coordinates in their windows and
all sums of the scheduled products. The diagonal entries already agree at every period. -/
theorem row_tree_sums (proj : R.Projects seq) (hn : 0 < n)
    (hg : Tendsto (fun j ↦ ((seq j).M : ℕ)) atTop atTop)
    (he : ∀ j, Even ((seq j).M : ℕ)) (hd : FixedData (fun j ↦ (seq j).D) U)
    (target : J → ℝ) (hε : 0 ≤ ε) (close : ∀ i, ∀ᶠ j in atTop, |(z j i : ℝ) / n - target i| ≤ ε)
    (labels : ∀ j, Logs J α h (seq j).M) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∃ c : J → ℤ, (∀ j i, z (f j) i = c i) ∧ ∀ i, |(c i : ℝ) / n - target i| ≤ ε) ∧
      ∀ a, Nonempty (FixedSum (L := fun j ↦ ((seq (f j)).M : ℕ)) (fun j ↦
        rowSums ((seq (f j)).initial lam (cost.G lam n) (T (f j)) (V (f j)))
          (z (f j)) rows (labels (f j)) a)) := by
  let : Finite (Address J α h d) := finite
  let root := fun j ↦ (seq j).initial lam (cost.G lam n) (T j) (V j)
  obtain ⟨f, hf, ⟨c, hc, near⟩, sums⟩ := proj.tree_sums (B := cost) (T := T) (V := V)
    (lam := lam) (D := fun j ↦ rowSums (root j) (z j) rows (labels j))
    hn hg he hd (epochTarget n target rows) (epoch_round rows hε close).frequently
    (rowSums_presented rows root z labels)
  exact ⟨f, hf, ⟨c ∘ Sum.inl, fun j i ↦ hc j (.inl i), fun i ↦ near (.inl i)⟩, sums⟩

end AngularFamily.Schedule
end StatMech.Tiles
