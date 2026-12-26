module

public import StatMech.FK.Tiles.ScheduleScale
public import StatMech.FK.Tiles.ScheduledReadout

/-!
# A schedule from a table of axis entries

Each row names a bounded axis history and a projected inventory. Enable a cut whenever
it occurs after the given prefix in a row. Both sides then exist in the schedule, but
only listed entries can supply seeds. The schedule itself uses no torus data.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.AngularFamily.Schedule
open Diagram Diagram.BoxFrame Diagram.Inventory Diagram.Inventory.Projected

variable {J α : Type} {h d M n r : ℕ} {g : ℝ}

/-- A history may have several readouts, distinguished by their labels. -/
abbrev Table (J α : Type) (h : ℕ) := Set (Base J α h)

namespace Table

/-- At fixed depth the set of possible tables is finite for finite alphabets. -/
theorem finite [Finite J] [Finite α] : Finite (Table J α h) := by
  let : Finite (Words (CutId J × Bool) h) := List.finite_length_le _ h
  unfold Table Base
  infer_instance

/-- Physical tests on the listed rows at one period. Every history must contain a cut
because the empty history has only the designated root label. -/
structure Valid (A : Table J α h) (V : α → Projected) (B : BoxFrame M) (x : J → ℤ)
    (I : AxisInventory M) (n r d : ℕ) (g : ℝ) : Prop where
  nonempty : ∀ a ∈ A, a.1.val ≠ []
  clear : ∀ a ∈ A, B.ClearAlong r (route x a)
  ready : ∀ a ∈ A, Ready (B.follow (route x a)) (V a.2) n r d (bandRows n g)
    (I.follow (route x a)).logs

variable (A : Table J α h) (V : α → Projected) (d : ℕ)

/-- Reserve the label `none` for the root and unlabelled intermediate vertices. -/
def lookup (b : Base J (Option α) h) : Option Projected := by
  classical
  exact match b.2 with
    | none => none
    | some u => if (b.1, u) ∈ A then some (V u) else none

/-- Read each history latest cut first, with a common rounded width for all periods. -/
def schedule (hg : 0 < g) (m : Scale n r g) : Schedule J (Option α) h d :=
  m.adjust {
    home := none
    enabled xs i := ∃ a ∈ A, ∃ ys s, a.1.val = ys ++ (i, s) :: xs
    initial := A.lookup V
    gap := g
    width := g / 4
    pos := div_pos hg (by norm_num)
    small := le_rfl
  } le_rfl

variable (hg : 0 < g) (m : Scale n r g)

theorem initial_iff {b : Base J (Option α) h} {U : Projected} :
    (A.schedule V d hg m).initial b = some U ↔
      ∃ a ∈ A, b = (a.1, some a.2) ∧ U = V a.2 := by
  change A.lookup V b = _ ↔ _
  constructor
  · rcases b with ⟨w, _ | u⟩
    · simp [lookup]
    by_cases hu : (w, u) ∈ A
    · intro eq
      exact ⟨(w, u), hu, rfl, by simpa [lookup, hu] using eq.symm⟩
    simp [lookup, hu]
  rintro ⟨⟨w, u⟩, ha, rfl, rfl⟩
  simp [lookup, ha]

/-- Each row enables the entire path to its entry. -/
theorem allowed {a : Base J α h} (ha : a ∈ A) : (A.schedule V d hg m).Allowed a.1.val := by
  suffices ∀ xs ys, a.1.val = ys ++ xs → (A.schedule V d hg m).Allowed xs from
    this _ [] rfl
  intro xs
  induction xs with
  | nil => exact fun _ _ ↦ .nil
  | cons z xs ih =>
    obtain ⟨i, s⟩ := z
    intro ys eq
    refine .add s (ih (ys ++ [(i, s)]) ?_) ⟨a, ha, ys, s, eq⟩
    simpa using eq

variable {A V d} {B : BoxFrame M} {x : J → ℤ} {I : AxisInventory M}

private theorem initial_of_live {S : Schedule J α h d} {p : Address J α h d} {U : Projected}
    (live : S.family.Live p d U) : S.initial p.1 = some U := by
  cases live with
  | start _ seed => exact (S.seed_iff.mp seed).2.2
  | step prev _ _ _ =>
    have := S.length_add prev
    omega

namespace Valid

variable (z : A.Valid V B x I n r d g)
include z

theorem entries (hg : 0 < g) (m : Scale n r g) : (A.schedule V d hg m).Entries B x I n r := by
  intro b U _ init
  obtain ⟨a, ha, rfl, rfl⟩ := (A.initial_iff V d hg m).mp init
  exact z.ready a ha

theorem fine (hg : 0 < g) (m : Scale n r g) : (A.schedule V d hg m).Fine n r :=
  m.fine_of_entries (S := A.schedule V d hg m) le_rfl (z.entries hg m)

/-- A suffix of a stored word is a physical prefix after decoding. The caller need
not supply reachability of the parent. -/
theorem clear_enabled (hg : 0 < g) (m : Scale n r g) :
    ∀ xs i, xs.length < h → (A.schedule V d hg m).enabled xs i →
      (trunk B x xs).Clear r (seam M x i) := by
  rintro xs i _ ⟨a, ha, ys, s, eq⟩
  rw [trunk_follow]
  apply z.clear a ha (xs := axisCuts M x xs) (c := (seam M x i, s))
  exact ⟨axisCuts M x ys, by simp [route, axisCuts, eq]⟩

/-- At full remaining depth the actual terms and inventory are realized together
exactly when a single row of the table supplies both. -/
theorem realizes_iff (hg : 0 < g) (m : Scale n r g) {C : Comb M} {U : Projected} :
    (A.schedule V d hg m).family.realizes
      (fun p ↦ ((A.schedule V d hg m).frame B x I n p).terms) d C U ↔
      ∃ a ∈ A, C = (B.follow (route x a)).terms ∧ U = V a.2 := by
  let S := A.schedule V d hg m
  rw [S.realizes_iff_entry]
  constructor
  · rintro ⟨b, live, eq⟩
    have init : S.initial b = some U := initial_of_live live
    obtain ⟨a, ha, rfl, rfl⟩ := (A.initial_iff V d hg m).mp init
    rw [frame_entry] at eq
    exact ⟨a, ha, eq, rfl⟩
  rintro ⟨a, ha, rfl, rfl⟩
  refine ⟨(a.1, some a.2), S.start (A.allowed V d hg m ha) ?_ ?_, ?_⟩
  · exact fun eq ↦ (z.nonempty a ha eq).elim
  · exact (A.initial_iff V d hg m).mpr ⟨a, ha, rfl, rfl⟩
  · rw [frame_entry]
    rfl

end Valid
end Table
end StatMech.Tiles.AngularFamily.Schedule
