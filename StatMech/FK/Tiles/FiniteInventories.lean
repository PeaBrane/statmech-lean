module

public import StatMech.FK.Tiles.ProtectedRows

/-!
# A finite alphabet for projected inventories

At fixed mesh, a bound on the signed rows gives a finite table of seed labels.
Each level is either unused, protected or occupied by a copy of one of the two types.
The gap fixes the order of the copies, so decoding needs no permutation data.
The protected set must itself lie on the grid.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram.Inventory.Projected

variable {P : Projected} {g : ℝ} {n L : ℕ}

/-- All levels with a signed lift of magnitude at most `L` on the mesh `1 / n`. -/
def signedLevels (n L : ℕ) : Finset ℝ :=
  (Finset.Icc (-(L : ℤ)) L).image fun z : ℤ ↦ (z : ℝ) / n

theorem mem_signedLevels {s : ℝ} :
    s ∈ signedLevels n L ↔ ∃ z : ℤ, |z| ≤ (L : ℤ) ∧ s = (z : ℝ) / n := by
  simp only [signedLevels, Finset.mem_image, Finset.mem_Icc, abs_le, eq_comm]

/-- At each level `none` means protected, `some none` unused, and `some (some b)`
records a copy of type `b`. The alphabet is independent of the period and the gap. -/
abbrev GridCode (n L : ℕ) := ↥(signedLevels n L) → Option (Option Bool)

/-- Read the occupied levels in increasing order and collect the protected levels. -/
def GridCode.decode (c : GridCode n L) : Projected where
  copies := (Finset.univ.sort (· ≤ ·)).filterMap fun s ↦
    ((c s).getD none).map fun b ↦ (s.val, b)
  solid := {s | ∃ t : ↥(signedLevels n L), t.val = s ∧ c t = none}

/-- The number of labels is bounded uniformly in the mesh for a given row bound. -/
theorem GridCode.card_le (n L : ℕ) : Fintype.card (GridCode n L) ≤ 4 ^ (2 * L + 1) := by
  have rows : (signedLevels n L).card ≤ 2 * L + 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  unfold GridCode
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_option, Fintype.card_option,
    Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide) rows

private theorem Safe.row_state (h : P.Safe g) (s : ℝ) :
    ∃ v : Option (Option Bool), (v = none ↔ s ∈ P.solid) ∧
      ∀ b, v.getD none = some b ↔ (s, b) ∈ P.copies := by
  by_cases occupied : ∃ b, (s, b) ∈ P.copies
  · obtain ⟨a, ha⟩ := occupied
    have free : s ∉ P.solid := by
      intro hs
      have bad := h.clear _ ha _ hs
      simp only [sub_self, abs_zero] at bad
      linarith [h.pos]
    have distinct : (P.copies.map Prod.fst).Nodup :=
      List.pairwise_map.mpr (h.gap.imp fun hxy ↦ ((lt_add_of_pos_right _ h.pos).trans_le hxy).ne)
    refine ⟨some (some a), by simp [free], fun b ↦ ?_⟩
    change some a = some b ↔ _
    exact ⟨fun he ↦ Option.some.inj he ▸ ha,
      fun hb ↦ congrArg some (congrArg Prod.snd (List.inj_on_of_nodup_map distinct ha hb rfl))⟩
  push Not at occupied
  by_cases guard : s ∈ P.solid
  · exact ⟨none, by simp [guard], by simp [occupied]⟩
  exact ⟨some none, by simp [guard], by simp [occupied]⟩

/-- Every safe inventory supported on the bounded grid is read back exactly, including
the order and types of the copies and the entire protected set. -/
theorem Safe.exists_gridCode (h : P.Safe g)
    (copies : ∀ x ∈ P.copies, ∃ z : ℤ, |z| ≤ (L : ℤ) ∧ x.1 = (z : ℝ) / n)
    (guards : ∀ s ∈ P.solid, ∃ z : ℤ, |z| ≤ (L : ℤ) ∧ s = (z : ℝ) / n) :
    ∃ c : GridCode n L, c.decode = P := by
  choose c solid tag using fun t : ↥(signedLevels n L) ↦ h.row_state t.val
  refine ⟨c, congrArg₂ Projected.mk ?_ ?_⟩
  · let R := fun x y : ℝ × Bool ↦ x.1 < y.1
    have : Std.Antisymm R := ⟨fun _ _ h₁ h₂ ↦ (lt_asymm h₁ h₂).elim⟩
    have : Std.Irrefl R := ⟨fun _ ↦ lt_irrefl _⟩
    refine List.Pairwise.eq_of_mem_iff (r := R) ?_
      (h.gap.imp fun hxy ↦ (lt_add_of_pos_right _ h.pos).trans_le hxy) ?_
    · apply Finset.univ.sortedLT_sort.pairwise.filterMap
      intro s t hst x hx y hy
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact hst
    rintro ⟨s, b⟩
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨t, _, ht⟩
      obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp ht
      exact he ▸ (tag t a).mp ha
    intro hb
    let t : ↥(signedLevels n L) := ⟨s, mem_signedLevels.mpr (copies _ hb)⟩
    exact ⟨t, by simp, Option.map_eq_some_iff.mpr ⟨b, (tag t b).mpr hb, rfl⟩⟩
  ext s
  constructor
  · rintro ⟨t, rfl, ht⟩
    exact (solid t).mp ht
  intro hs
  let t : ↥(signedLevels n L) := ⟨s, mem_signedLevels.mpr (guards _ hs)⟩
  exact ⟨t, rfl, (solid t).mpr hs⟩

/-- Even allowing the positive gap to vary, only finitely many safe inventories
are supported on this grid. -/
theorem finite_gridInventories (n L : ℕ) :
    {P : Projected | (∃ g, P.Safe g) ∧ (∀ x ∈ P.copies, x.1 ∈ signedLevels n L) ∧
      P.solid ⊆ ↑(signedLevels n L)}.Finite := by
  refine (Set.finite_range (GridCode.decode (n := n) (L := L))).subset ?_
  rintro P ⟨⟨g, h⟩, hc, hs⟩
  exact h.exists_gridCode (fun x hx ↦ mem_signedLevels.mp (hc x hx))
    (fun _ ht ↦ mem_signedLevels.mp (hs ht))

/-- A common bound on occupied rows suffices when both copies and guards have grid lifts. -/
theorem Safe.exists_gridCode_of_onGrid (h : P.Safe g) (grid : P.OnGrid n)
    (guards : ∀ s ∈ P.solid, ∃ z : ℤ, s = (z : ℝ) / n)
    (bound : ∀ z, P.GridRow n z → |z| ≤ (L : ℤ)) :
    ∃ c : GridCode n L, c.decode = P := by
  apply h.exists_gridCode
  · rintro ⟨s, b⟩ hs
    obtain ⟨z, hz⟩ := grid _ hs
    change s = _ at hz
    exact ⟨z, bound z (.inr ⟨b, hz ▸ hs⟩), hz⟩
  intro s hs
  obtain ⟨z, rfl⟩ := guards _ hs
  exact ⟨z, bound z (.inl hs), rfl⟩

end StatMech.Tiles.Diagram.Inventory.Projected
