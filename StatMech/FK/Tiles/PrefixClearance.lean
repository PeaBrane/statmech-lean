module

public import StatMech.FK.Tiles.PhysicalTree

/-!
# Clearance along reachable axis histories

An address stores its newest cut first. Recover the enabled parent of each chronological
prefix before evaluating its seam on the torus. Thus the local tests for the axis products
also suffice for the census, even when distinct cut indices give the same physical seam.
-/

@[expose] public section
noncomputable section
open Filter
namespace StatMech.Tiles.AngularFamily.Schedule
open Diagram Diagram.BoxFrame Diagram.FeatureLog Diagram.Inventory

variable {J α : Type} {h d M r : ℕ} (S : Schedule J α h d) {B : BoxFrame M} {x : J → ℤ}

/-- Axis reachability checks the designated root label only at the empty word.
Every other axis step allows either child and any readout label. -/
theorem axisReach_iff (p : Address J α h d) :
    S.family.AxisReach p ↔ p.2.val = [] ∧ S.Allowed p.1.1.val ∧
      (p.1.1.val = [] → p.1.2 = S.home) := by
  constructor
  · intro hp
    induction hp with
    | refl => exact ⟨rfl, .nil, fun _ ↦ rfl⟩
    | tail _ step ih =>
      obtain ⟨_, a, b, ⟨_, _, ha, hb, i, en, ea, eb⟩, side⟩ := step
      rcases side with rfl | rfl
      · rw [ea]
        exact ⟨ha, .add false ih.2.1 en, by simp⟩
      · rw [eb]
        exact ⟨hb, .add true ih.2.1 en, by simp⟩
  · rintro ⟨he, ok, home⟩
    have eq : p = entry p.1 := Prod.ext rfl (Subtype.ext he)
    rw [eq]
    exact S.reach ok p.1.1.property p.1.2 home

private theorem allowed_suffix {ys xs : List (CutId J × Bool)}
    (ok : S.Allowed (ys ++ xs)) : S.Allowed xs := by
  induction ys with
  | nil => exact ok
  | cons a ys ih =>
    cases ok with
    | add _ prev _ => exact ih prev

/-- A physical prefix ending in a cut comes from the actual stored history. Its parent
is reachable, has room for another cut, and enables that exact cut index. -/
theorem prefix_of_axisReach {b : Base J α h} (reach : S.family.AxisReach (entry b))
    {ds : List (BoxFrame.Seam M × Bool)} {c : BoxFrame.Seam M × Bool}
    (hp : List.IsPrefix (ds ++ [c]) (route x b)) :
    ∃ (a : Base J α h) (i : CutId J), S.family.AxisReach (entry a) ∧
      a.1.val.length < h ∧ S.enabled a.1.val i ∧ (∃ ys, b.1.val = ys ++ (i, c.2) :: a.1.val) ∧
      route x a = ds ∧ seam M x i = c.1 := by
  obtain ⟨ys, eq⟩ := hp
  rw [List.append_assoc, List.singleton_append, route, axisCuts] at eq
  obtain ⟨us, vs, hu, rfl, hv⟩ := List.map_eq_append_iff.mp eq.symm
  obtain ⟨⟨i, s⟩, ws, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hv
  have hist : b.1.val = ws.reverse ++ (i, s) :: us.reverse := by
    simpa only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
      List.append_assoc, List.singleton_append] using congrArg List.reverse hu
  have len := b.1.property
  rw [hist, List.length_append, List.length_cons] at len
  have lt : us.reverse.length < h := by omega
  have ok : S.Allowed b.1.val := ((S.axisReach_iff _).mp reach).2.1
  rw [hist] at ok
  cases S.allowed_suffix ok with
  | add _ prev en =>
    refine ⟨(⟨us.reverse, lt.le⟩, S.home), i, S.reach prev lt.le S.home (fun _ ↦ rfl),
      lt, en, ⟨_, hist⟩, ?_, rfl⟩
    simp only [route, axisCuts, List.reverse_reverse]

/-- The local clearance tests for the scheduled products cover every reachable route. -/
theorem clearAlong_of_axisReach
    (clear : ∀ xs i, xs.length < h → S.enabled xs i →
      (trunk B x xs).Clear r (seam M x i))
    (b : Base J α h) (reach : S.family.AxisReach (entry b)) :
    B.ClearAlong r (route x b) := by
  intro ds c hp
  obtain ⟨a, i, _, lt, en, _, path, cut⟩ := S.prefix_of_axisReach reach hp
  rw [← cut, ← trunk_of_axisCuts B (x := x) (xs := a.1.val) path]
  exact clear _ _ lt en

/-- At fixed depth, a finite seam alphabet gives one threshold for all reachable histories.
The readout labels need not be finite. -/
theorem eventually_clearAlong_of_axisReach [Finite J] {L : ℕ → ℕ}
    (P : ∀ j, BoxFrame (L j)) (z : ℕ → J → ℤ)
    (clear : ∀ xs i, xs.length < h → S.enabled xs i →
      ∀ᶠ j in atTop, (trunk (P j) (z j) xs).Clear r (seam (L j) (z j) i)) :
    ∀ᶠ j in atTop, ∀ b, S.family.AxisReach (entry b) → (P j).ClearAlong r (route (z j) b) := by
  let : Finite (Words (CutId J × Bool) h) := List.finite_length_le _ h
  have allTests : ∀ᶠ j in atTop, ∀ w : Words (CutId J × Bool) h, ∀ i,
      w.val.length < h → S.enabled w.val i →
      (trunk (P j) (z j) w.val).Clear r (seam (L j) (z j) i) :=
    eventually_all.mpr fun w ↦ eventually_all.mpr fun i ↦ eventually_all.mpr fun lt ↦
      eventually_all.mpr fun en ↦ clear w.val i lt en
  exact allTests.mono fun _ hj ↦ S.clearAlong_of_axisReach fun xs i lt ↦ hj ⟨xs, lt.le⟩ i lt

variable {S} [NeZero M] {a : AxisInventory M} {n e : ℕ} {p : Address J α h d} {U : Projected}

/-- A single root inventory and local prefix tests give the census on every live branch. -/
theorem Entries.census_of_prefixes (z : S.Entries B x a n r) (fine : S.Fine n r)
    {E : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ} (root : a.Realized E G T F r B)
    (clear : ∀ xs i, xs.length < h → S.enabled xs i →
      (trunk B x xs).Clear r (seam M x i))
    (live : S.family.Live p e U) :
    ∃ (R : Finset (WallInterval M)) (A : WallInterval M → SlitCopy M)
      (w : SharedCopies E G T F (S.frame B x a n p).terms (S.labels x a n p)),
      R.card ≤ a.slits.card * 2 ^ (h + d) ∧
      ∀ q, ∀ hq : q ∈ (S.frame B x a n p).terms,
        q.2.Regular r ∧ (w.record q hq).Census r R A :=
  z.census fine root (S.clearAlong_of_axisReach clear) live

end StatMech.Tiles.AngularFamily.Schedule
