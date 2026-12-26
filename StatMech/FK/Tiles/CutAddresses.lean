module

public import StatMech.FK.Tiles.MedianUniqueness
public import Mathlib.Data.Set.Finite.List

/-!
# Addresses for the finite family of norm diagrams

Index cuts by a finite alphabet of signed seams. An axis history may have several
terminal readouts, including different sets of protected levels. The additional
index is free at each nonempty history. Only the designated copy of the root is
reachable. The diagonal descendants remember the sides in reverse time order.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.AngularFamily
open Diagram.Inventory

/-- The axis, choice of half-period and index of the signed coordinate. -/
abbrev CutId (J : Type) := Bool × Bool × J

/-- Latest step first, with a fixed depth bound. -/
abbrev Words (X : Type) (h : ℕ) := {w : List X // w.length ≤ h}

/-- Index of a possible readout at a bounded axis history. -/
abbrev Base (J α : Type) (h : ℕ) := Words (CutId J × Bool) h × α

/-- Each readout has a separate binary tree of norm descendants. -/
abbrev Address (J α : Type) (h d : ℕ) := Base J α h × Words Bool d

/-- Only the indicated cuts belong to the schedule. Enabled cuts need not
be unique, and an axis history without a readout needs no fictitious inventory. -/
structure Schedule (J α : Type) (h d : ℕ) where
  home : α
  enabled : List (CutId J × Bool) → CutId J → Prop
  initial : Base J α h → Option Projected
  gap : ℝ
  width : ℝ
  pos : 0 < width
  small : width ≤ gap / 4

namespace Schedule
variable {J α : Type} {h d n : ℕ} (S : Schedule J α h d)
  {p : Address J α h d} {U : Projected} {c : Bool}

theorem finite [Finite J] [Finite α] : Finite (Address J α h d) := by
  let : Finite (Words (CutId J × Bool) h) := List.finite_length_le _ h
  let : Finite (Words Bool d) := List.finite_length_le _ d
  unfold Address Base
  infer_instance

/-- The entry into the diagonal tree for one axis history. -/
def entry (a : Base J α h) : Address J α h d := (a, ⟨[], Nat.zero_le _⟩)

/-- The fallback at maximum depth is never taken by an active split. -/
def next (a : Address J α h d) (s : Bool) : Address J α h d :=
  if e : a.2.val.length < d then (a.1, ⟨s :: a.2.val, Nat.succ_le_of_lt e⟩) else a

/-- A finite graph with all cut choices and both norm children. -/
def family : AngularFamily (Address J α h d) where
  root := entry (⟨[], Nat.zero_le _⟩, S.home)
  axis p a b := p.2.val = [] ∧ a.2.val = [] ∧ b.2.val = [] ∧
    ∃ i, S.enabled p.1.1.val i ∧ a.1.1.val = (i, false) :: p.1.1.val ∧
      b.1.1.val = (i, true) :: p.1.1.val
  seed a := if a.2.val = [] then (S.initial a.1).map (d, ·) else none
  child := next
  gap := S.gap
  width := S.width
  pos := S.pos
  small := S.small

theorem seed_iff : S.family.seed p = some (n, U) ↔
    p.2.val = [] ∧ n = d ∧ S.initial p.1 = some U := by
  change (if p.2.val = [] then (S.initial p.1).map (d, ·) else none) = _ ↔ _
  cases e : S.initial p.1 <;> by_cases h' : p.2.val = [] <;> simp [h', eq_comm]

theorem length_add (live : S.family.Live p n U) : p.2.val.length + n = d := by
  induction live with
  | start _ seed =>
    obtain ⟨e, rfl, _⟩ := (S.seed_iff.mp seed)
    simp [e]
  | @step a m _ _ _ _ _ s ih =>
    have ht : a.2.val.length < d := by omega
    change (next a s).2.val.length + m = d
    simp only [next, dite_eq_left ht, List.length_cons]
    omega

theorem cons_next (active : S.family.Active p c) (s : Bool) :
    (S.family.child p s).1 = p.1 ∧ (S.family.child p s).2.val = s :: p.2.val := by
  obtain ⟨_, _, _, live, _⟩ := active
  have := S.length_add live
  have lt : p.2.val.length < d := by omega
  change (next p s).1 = _ ∧ (next p s).2.val = _
  simp only [next, dite_eq_left lt, and_self]

/-- The median and its two signed rows are unambiguous on this finite graph. -/
theorem splitIndex : S.family.SplitIndex := by
  refine SplitIndex.of_histories (fun a ↦ (a.1, a.2.val)) ?_ ?_ ?_
  · exact fun _ _ _ _ seed ↦ (S.seed_iff.mp seed).1
  · exact fun _ _ active s ↦ Prod.ext (S.cons_next active s).1 (S.cons_next active s).2
  · intro a b _ _ _ _ eq
    exact Prod.ext (Prod.mk.inj eq).1 (Subtype.ext (Prod.mk.inj eq).2)

/-- Every seam is enabled at its actual prefix. -/
inductive Allowed : List (CutId J × Bool) → Prop
  | nil : Allowed []
  | add {xs i} (s : Bool) : Allowed xs → S.enabled xs i → Allowed ((i, s) :: xs)

/-- Both copies of an axis cut are present, even if one has no further use. -/
theorem reach {xs : List (CutId J × Bool)} (ok : S.Allowed xs) (len : xs.length ≤ h)
    (u : α) (base : xs = [] → u = S.home) :
    S.family.AxisReach (entry (⟨xs, len⟩, u)) := by
  induction ok generalizing u with
  | nil =>
    rw [base rfl]
    exact .refl
  | @add ys i s _ en ih =>
    have hl : ys.length ≤ h := Nat.le_of_succ_le len
    let a : Address J α h d := entry (⟨(i, false) :: ys, len⟩, u)
    let b : Address J α h d := entry (⟨(i, true) :: ys, len⟩, u)
    apply Relation.ReflTransGen.tail (ih hl S.home (fun _ ↦ rfl))
    refine ⟨0, a, b, ⟨rfl, rfl, rfl, rfl, i, en, rfl, rfl⟩, ?_⟩
    cases s
    · exact .inl rfl
    · exact .inr rfl

theorem start {a : Base J α h} (ok : S.Allowed a.1.val)
    (base : a.1.val = [] → a.2 = S.home) (seed : S.initial a = some U) :
    S.family.Live (entry a) d U :=
  .start (S.reach ok a.1.property a.2 base) (S.seed_iff.mpr ⟨rfl, rfl, seed⟩)

theorem gridSeeds (grid : ∀ a V, S.initial a = some V → V.OnGrid n) :
    S.family.GridSeeds n := by
  intro a k V _ seed
  exact grid a.1 V (S.seed_iff.mp seed).2.2

end Schedule
end StatMech.Tiles.AngularFamily
