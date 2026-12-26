module

public import StatMech.FK.Tiles.CutAddresses
public import StatMech.FK.Tiles.TreeSums

/-!
# Drawing the scheduled graph on square tori

Evaluate the addresses by taking the actual products. The signed seam table
may vary with the period. The choice of which entry to read is fixed at the
mesh. In particular, all the axis cuts and the support growth of both norm
children follow from local tests, without prescribing a family of combinations.
-/

@[expose] public section
noncomputable section
open Filter
namespace StatMech.Tiles.AngularFamily.Schedule
open Diagram Diagram.Inventory PlaneTrace

variable {J α : Type} {h d M r : ℕ} {L : ℕ → ℕ}

/-- The physical axis seam at one volume. -/
def seam (M : ℕ) (x : J → ℤ) (i : CutId J) : BoxFrame.Seam M :=
  (i.1, Diagram.Seam.key M i.2.1 (x i.2.2))

/-- Evaluate just the axis history in chronological order. -/
def trunk (B : BoxFrame M) (x : J → ℤ) : List (CutId J × Bool) → BoxFrame M
  | [] => B
  | (i,s) :: xs => (trunk B x xs).child (seam M x i) s

theorem trunk_follow (B : BoxFrame M) (x : J → ℤ) (xs : List (CutId J × Bool)) :
    trunk B x xs = B.follow (xs.reverse.map fun z ↦ (seam M x z.1, z.2)) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [trunk, ih]
    simp only [BoxFrame.follow, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Index of each signed diagonal intercept, including at unused addresses. -/
abbrev Diagonals (J α : Type) (h : ℕ) := Base J α h → List Bool → Bool → J

/-- Feature logs may depend on the period. -/
abbrev Logs (J α : Type) (h M : ℕ) :=
  Base J α h → List Bool → Bool → List (FeatureLog M)

variable (B : BoxFrame M) (x : J → ℤ) (k : Diagonals J α h) (t : Logs J α h M)

/-- The two children use the true exterior products with independent assignments. -/
def draw (a : Base J α h) : List Bool → BoxFrame M
  | [] => trunk B x a.1.val
  | s :: ys => (draw a ys).bandSide (x (k a ys s)) s (t a ys s)

/-- The actual combination at an address, with repetitions. -/
def sums (a : Address J α h d) : Comb M := (draw B x k t a.1 a.2.val).terms

variable (S : Schedule J α h d)

theorem root : sums B x k t S.family.root = B.terms := rfl

theorem realizes {a : Base J α h} {U : Projected}
    (ok : S.Allowed a.1.val) (base : a.1.val = [] → a.2 = S.home)
    (seed : S.initial a = some U) :
    S.family.realizes (sums B x k t) d
      (B.follow (a.1.val.reverse.map fun z ↦ (seam M x z.1, z.2))).terms U := by
  refine ⟨entry a, S.start ok base seed, ?_⟩
  rw [← trunk_follow]
  rfl

theorem child {a : Address J α h d} {c : Bool} (act : S.family.Active a c) (s : Bool) :
    sums B x k t (S.family.child a s) =
    ((draw B x k t a.1 a.2.val).bandSide (x (k a.1 a.2.val s)) s (t a.1 a.2.val s)).terms := by
  rw [sums, (S.cons_next act s).1, (S.cons_next act s).2, draw]

/-- Support growth needs no band geometry or angular estimate. -/
theorem growth {a : Address J α h d} {c : Bool} (act : S.family.Active a c)
    {R j : ℕ} (supp : BoxSupported R j (sums B x k t a)) (s : Bool) :
    BoxSupported R (2 * j) (sums B x k t (S.family.child a s)) := by
  rw [child B x k t S act]
  exact BoxFrame.bandSide_support _ _ _ _ supp

section Periods
variable (P : ∀ j, BoxFrame (L j)) (z : ℕ → J → ℤ) (logs : ∀ j, Logs J α h (L j))

theorem along_trunk (xs : List (CutId J × Bool)) :
    Along z P (fun j ↦ trunk (P j) (z j) xs) := by
  induction xs with
  | nil => exact .root
  | cons w xs ih =>
    rcases w with ⟨⟨a, low, i⟩, s⟩
    exact ih.axis a low i s

theorem along (a : Base J α h) (ys : List Bool) :
    Along z P (fun j ↦ draw (P j) (z j) k (logs j) a ys) := by
  induction ys with
  | nil => exact along_trunk P z _
  | cons s ys ih =>
    exact ih.band (k a ys s) s (fun j ↦ logs j a ys s)

/-- All the sums have presentations on the same coordinate sequence. -/
theorem presented (a : Address J α h d) :
    Presented z P (fun j ↦ sums (P j) (z j) k (logs j) a) :=
  .inr ⟨_, along k P z logs a.1 a.2.val, Eventually.of_forall fun _ ↦ .refl _⟩

/-- Eventual clearance is needed only at enabled prefixes of bounded length.
The threshold may depend on the prefix and seam. -/
theorem cuts [∀ j, NeZero (L j)] (even : ∀ᶠ j in atTop, Even (L j))
    (clear : ∀ xs i, xs.length < h → S.enabled xs i →
      ∀ᶠ j in atTop, (trunk (P j) (z j) xs).Clear r (seam (L j) (z j) i)) :
    S.family.Cuts (fun j ↦ sums (P j) (z j) k (logs j)) atTop := by
  rintro a b f ⟨ha, hb, hf, i, en, eb, ef⟩
  have len := b.1.1.property
  rw [eb, List.length_cons] at len
  filter_upwards [even, clear _ _ len en] with j hj hc
  refine ⟨hj, r, ?_⟩
  simp only [sums, ha, hb, hf, draw, eb, ef, trunk]
  exact hc.axis

end Periods
end StatMech.Tiles.AngularFamily.Schedule
