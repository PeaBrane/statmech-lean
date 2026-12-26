module

public import StatMech.FK.Tiles.ProjectedBand

/-!
# Unique median splits in an angular family

A node reached by a diagonal split remembers the parent and the chosen side.
Only edges out of active parents matter. In particular the two unused child
slots at a terminal node can both point back to that node.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.AngularFamily
open Diagram.Inventory

variable {ν : Type*} {F : AngularFamily ν} {p : ν} {d e : ℕ} {U V : Projected}
  {x y : ℝ × Bool} {c c' : Bool}

/-- The selected occurrence is the upper median, with zero-based indexing. -/
theorem Median.getElem? (h : Median U x) : U.copies[U.copies.length / 2]? = some x := by
  obtain ⟨xs, ys, split, len⟩ := h
  rw [← len, split, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

theorem median_iff_getElem? : Median U x ↔ U.copies[U.copies.length / 2]? = some x := by
  refine ⟨Median.getElem?, fun h ↦ ?_⟩
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨U.copies.take (U.copies.length / 2), U.copies.drop (U.copies.length / 2 + 1),
    ?_, List.length_take_of_le hi.le⟩
  rw [← hx, ← List.drop_eq_getElem_cons hi, List.take_append_drop]

theorem Median.unique (hx : Median U x) (hy : Median U y) : x = y :=
  Option.some.inj (hx.getElem?.symm.trans hy.getElem?)

/-- Starts are disjoint from diagonal successors. A used successor has one incoming
parent and side. Neither condition constrains outgoing edges of inactive nodes. -/
structure SplitIndex (F : AngularFamily ν) : Prop where
  disjoint : ∀ ⦃p c⦄, F.Active p c → ∀ side, ∀ ⦃d U⦄, F.AxisReach (F.child p side) →
    F.seed (F.child p side) = some (d, U) → False
  incoming : ∀ ⦃p q c c'⦄, F.Active p c → F.Active q c' → ∀ ⦃side side'⦄,
    F.child p side = F.child q side' → p = q ∧ side = side'

/-- Use a seed identifier and a reversed list of sides as a concrete history.
Only active parents need to be distinguished by their histories. -/
theorem SplitIndex.of_histories {ι : Type*} (code : ν → ι × List Bool)
    (start : ∀ ⦃p d U⦄, F.AxisReach p → F.seed p = some (d, U) → (code p).2 = [])
    (step : ∀ ⦃p c⦄, F.Active p c → ∀ side,
      code (F.child p side) = ((code p).1, side :: (code p).2))
    (inj : ∀ ⦃p q c c'⦄, F.Active p c → F.Active q c' → code p = code q → p = q) :
    F.SplitIndex where
  disjoint _ _ hp side _ _ reach seed := by
    have h := start reach seed
    rw [step hp side] at h
    contradiction
  incoming _ _ _ _ hp hq _ _ eq := by
    have h := congrArg code eq
    rw [step hp, step hq] at h
    obtain ⟨hi, hs⟩ := Prod.mk.inj h
    obtain ⟨side, rest⟩ := List.cons.inj hs
    exact ⟨inj hp hq (Prod.ext hi rest), side⟩

/-- Rounding the common half-width preserves the same indexing. -/
theorem SplitIndex.changeWidth (index : F.SplitIndex) (w : ℝ) (hw : 0 < w)
    (hs : w ≤ F.gap / 4) : (F.changeWidth w hw hs).SplitIndex where
  disjoint _ _ h := index.disjoint ((active_changeWidth w hw hs).mp h)
  incoming _ _ _ _ hp hq := index.incoming ((active_changeWidth w hw hs).mp hp)
    ((active_changeWidth w hw hs).mp hq)

/-- The remaining depth and the full projected inventory are determined by the
node. Induction on the first derivation avoids any global acyclicity requirement. -/
theorem Live.unique (h : F.Live p d U) (k : F.Live p e V) (index : F.SplitIndex) :
    d = e ∧ U = V := by
  suffices ∀ q e V, F.Live q e V → p = q → d = e ∧ U = V from this p e V k rfl
  clear k
  induction h with
  | start reach seed =>
    intro q e V k eq
    cases k with
    | start _ seed' =>
      subst q
      exact Prod.mk.inj (Option.some.inj (seed.symm.trans seed'))
    | step live safe mid side =>
      rw [eq] at reach seed
      exact (index.disjoint ⟨_, _, _, live, safe, mid, rfl⟩ side reach seed).elim
  | step live safe mid side ih =>
    intro q e V k eq
    cases k with
    | start reach seed =>
      subst q
      exact (index.disjoint ⟨_, _, _, live, safe, mid, rfl⟩ side reach seed).elim
    | step live' safe' mid' side' =>
      obtain ⟨rfl, rfl⟩ := index.incoming ⟨_, _, _, live, safe, mid, rfl⟩
        ⟨_, _, _, live', safe', mid', rfl⟩ eq
      obtain ⟨he, rfl⟩ := ih _ _ _ live' rfl
      obtain rfl := mid.unique mid'
      exact ⟨Nat.succ.inj he, rfl⟩

/-- At a split, the pivot is determined along with the parent state. -/
theorem Live.split_unique (h : F.Live p (d + 1) U) (k : F.Live p (e + 1) V)
    (hx : Median U x) (hy : Median V y) (index : F.SplitIndex) : d = e ∧ U = V ∧ x = y := by
  obtain ⟨he, rfl⟩ := h.unique k index
  exact ⟨Nat.succ.inj he, rfl, hx.unique hy⟩

/-- At positive mesh denominator the integer row and label are also unique. -/
theorem Live.row_unique {n : ℕ} {t t' : ℤ} (h : F.Live p (d + 1) U) (k : F.Live p (e + 1) V)
    (hx : Median U ((t : ℝ) / n, c)) (hy : Median V ((t' : ℝ) / n, c'))
    (index : F.SplitIndex) (hn : 0 < n) : d = e ∧ U = V ∧ t = t' ∧ c = c' := by
  obtain ⟨he, hU, hp⟩ := h.split_unique k hx hy index
  obtain ⟨ht, hc⟩ := Prod.mk.inj hp
  refine ⟨he, hU, ?_, hc⟩
  exact_mod_cast (div_left_inj₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne').mp ht

theorem Active.unique (h : F.Active p c) (k : F.Active p c') (index : F.SplitIndex) : c = c' := by
  obtain ⟨_, _, _, live, _, mid, rfl⟩ := h
  obtain ⟨_, _, _, live', _, mid', rfl⟩ := k
  exact congrArg Prod.snd (live.split_unique live' mid mid' index).2.2

/-- Choose the two realizations once at an active node. They work for every
presentation of the split there, even if their construction involved choices. -/
theorem Active.common_pair {α β : Type*} {P : ℕ → Projected → ℝ × Bool → α → β → Prop}
    (h : F.Active p c) (index : F.SplitIndex)
    (realize : ∀ d U x, F.Live p (d + 1) U → U.Safe F.gap → Median U x → c = x.2 →
      ∃ a b, P d U x a b) :
    ∃ a b, ∀ d U x, F.Live p (d + 1) U → Median U x → P d U x a b := by
  obtain ⟨d, U, x, live, safe, mid, hc⟩ := h
  obtain ⟨a, b, hab⟩ := realize d U x live safe mid hc
  refine ⟨a, b, fun _ _ _ live' mid' ↦ ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := live.split_unique live' mid mid' index
  exact hab

end StatMech.Tiles.AngularFamily
