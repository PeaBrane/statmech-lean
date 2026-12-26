module

public import StatMech.FK.Tiles.MirrorCounts
public import StatMech.FK.Tiles.PatchGrid
public import StatMech.FK.Tiles.ProductCut
import StatMech.FK.Tiles.SchemeBound

/-!
# A bounded number of support boxes through a scheme

At an axis cut each child summand uses halves of two actual parent summands. Reflecting
their support squares preserves the radius. The same bound holds for diagonal extractions
when the walls and strings come from two such copies. A bound on the number of leaves then
fixes the number of buffered patches independently of the torus size and the mesh.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram

variable {M R J K r : ℕ} {D E : Diagram M} {N A B : Comb M} {axis : Bool} {k : ZMod M}

/-- The wall and string support fits in at most `J` squares of radius `R`. -/
def BoxSupport (D : Diagram M) (R J : ℕ) : Prop :=
  ∃ x : Fin J → Tile M, ∀ f, D.wall f ∨ D.string f ≠ 0 → ∃ j, Near R (x j) f.1

/-- Each term may have its own centers. Nonemptiness ensures that both factors of an
axis cut can be recovered from the parent. -/
structure BoxSupported (R J : ℕ) (N : Comb M) : Prop where
  ne : N ≠ []
  terms : ∀ p ∈ N, p.2.BoxSupport R J

theorem BoxSupport.mono (h : D.BoxSupport R J) (le : J ≤ K) : D.BoxSupport R K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨x, hx⟩ := h
  refine ⟨Fin.append x (fun _ : Fin d ↦ 0), fun f hf ↦ ?_⟩
  obtain ⟨i, hi⟩ := hx f hf
  exact ⟨Fin.castAdd d i, by rwa [Fin.append_left]⟩

theorem BoxSupported.mono (h : BoxSupported R J N) (le : J ≤ K) : BoxSupported R K N :=
  ⟨h.ne, fun p hp ↦ (h.terms p hp).mono le⟩

theorem BoxSupport.reflect (h : D.BoxSupport R J) (axis : Bool) (k : ZMod M) :
    (D.reflect axis k).BoxSupport R J := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i ↦ mirrorTile axis k (x i), fun f hf ↦ ?_⟩
  obtain ⟨i, hi⟩ := hx (mirror axis k f) hf
  exact ⟨i, by simpa only [mirror_eq, mirrorTile_mirrorTile] using near_mirrorTile axis k hi⟩

theorem BoxSupport.join (h : D.BoxSupport R J) (g : E.BoxSupport R J) :
    (join axis k D E).BoxSupport R (2 * J) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := g
  rw [two_mul]
  refine ⟨Fin.append x y, fun f hf ↦ ?_⟩
  by_cases hm : Half axis k f.1
  · have e := same_join_left D E f hm
    rw [e.wall, e.string] at hf
    obtain ⟨i, hi⟩ := hx f hf
    exact ⟨Fin.castAdd J i, by rwa [Fin.append_left]⟩
  have e := same_join_right D E f hm
  rw [e.wall, e.string] at hf
  obtain ⟨i, hi⟩ := hy f hf
  exact ⟨Fin.natAdd J i, by rwa [Fin.append_right]⟩

/-- A diagonal norm child can use independent parent summands for its two halves. Only
containment of the support is needed, including any strings moved during the extraction. -/
theorem BoxSupported.diagonal (h : BoxSupported R J N) (hne : A ≠ [])
    (copies : ∀ p ∈ A, ∃ a ∈ N, ∃ b ∈ N, ∃ k : ZMod M, ∀ f,
      p.2.wall f ∨ p.2.string f ≠ 0 →
        (a.2.wall f ∨ a.2.string f ≠ 0) ∨
        (b.2.wall (diagFlag k f) ∨ b.2.string (diagFlag k f) ≠ 0)) :
    BoxSupported R (2 * J) A := by
  refine ⟨hne, fun p hp ↦ ?_⟩
  obtain ⟨a, ha, b, hb, t, hc⟩ := copies p hp
  obtain ⟨x, hx⟩ := h.terms a ha
  obtain ⟨y, hy⟩ := h.terms b hb
  rw [two_mul]
  refine ⟨Fin.append x (fun i ↦ diagCorner t (y i)), fun f hf ↦ ?_⟩
  rcases hc f hf with h₁ | h₂
  · obtain ⟨i, hi⟩ := hx f h₁
    exact ⟨Fin.castAdd J i, by rwa [Fin.append_left]⟩
  obtain ⟨i, hi⟩ := hy (diagFlag t f) h₂
  refine ⟨Fin.natAdd J i, ?_⟩
  rw [Fin.append_right]
  have flip {u v : Tile M} (hn : Near R u v) : Near R (diagCorner t u) (diagCorner t v) := by
    obtain ⟨c, d, hc, hd, rfl⟩ := hn
    exact ⟨d, c, hd, hc, Prod.ext (by simp [diagCorner, move]; ring)
      (by simp [diagCorner, move]; ring)⟩
  simpa only [diagFlag, diagCorner_involutive t f.1] using flip hi

variable [NeZero M]

/-- Both reflected combinations inherit the bound from the parent alone. The parts of
the factors on the unused halves may have arbitrary support. -/
theorem Axis.boxSupported (cut : Axis r N A B) (he : Even M) (h : BoxSupported R J N) :
    BoxSupported R (2 * J) A ∧ BoxSupported R (2 * J) B := by
  obtain ⟨ax, t, X, Y, perm, hX, hY, _, rfl, rfl⟩ := cut.products h.ne
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil X hX
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil Y hY
  have parent (x) (hx : x ∈ X) (y) (hy : y ∈ Y) : (join ax t x.2 y.2).BoxSupport R J :=
    h.terms _ (perm.mem_iff.mpr (mem_join_iff.mpr ⟨x, hx, y, hy, rfl⟩))
  constructor
  · refine ⟨List.ne_nil_of_mem (ProductCut.mem_terms.mpr ⟨a, ha, a, ha, rfl⟩), ?_⟩
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := ProductCut.mem_terms.mp hp
    have hs := (parent x hx b hb).join (axis := ax) (k := t) ((parent y hy b hb).reflect ax t)
    rw [join_join_left, (join_reflect_congr he _ _ _).1] at hs
    exact hs
  refine ⟨List.ne_nil_of_mem (ProductCut.mem_terms.mpr ⟨b, hb, b, hb, rfl⟩), ?_⟩
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := ProductCut.mem_terms.mp hp
  have hs := ((parent a ha x hx).reflect ax t).join (axis := ax) (k := t) (parent a ha y hy)
  rw [join_join_right, (join_reflect_congr he _ _ _).2] at hs
  exact hs

variable {Ext : Comb M → ℝ → Comb M → Comb M → Prop} {e : ℝ} {L : List (ℝ × Comb M)}

/-- One extraction preserves the radius and at most doubles the number of support squares
per summand. For copies without additional support this follows from `BoxSupported.diagonal`. -/
def BoxGrowth (R : ℕ) (Ext : Comb M → ℝ → Comb M → Comb M → Prop) : Prop :=
  ∀ ⦃N e A B⦄, Ext N e A B → ∀ ⦃J⦄, BoxSupported R J N →
    BoxSupported R (2 * J) A ∧ BoxSupported R (2 * J) B

omit [NeZero M] in
private theorem combine_boxSupport {U V : List (ℝ × Comb M)}
    (hu : 0 < U.length) (hv : 0 < V.length)
    (left : ∀ q ∈ U, BoxSupported R (2 * J * 2 ^ (U.length - 1)) q.2)
    (right : ∀ q ∈ V, BoxSupported R (2 * J * 2 ^ (V.length - 1)) q.2) :
    ∀ q ∈ (U ++ V).map (fun p ↦ (p.1 / 2, p.2)),
      BoxSupported R (J * 2 ^ (U.length + V.length - 1)) q.2 := by
  have bound (s : ℕ) (hs : s + 1 ≤ U.length + V.length - 1) :
      2 * J * 2 ^ s ≤ J * 2 ^ (U.length + V.length - 1) := by
    rw [Nat.mul_comm 2 J, Nat.mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  rcases List.mem_append.mp hp with h | h
  · exact (left _ h).mono (bound _ (by omega))
  exact (right _ h).mono (bound _ (by omega))

/-- A branch has at most one fewer steps than the number of leaves, since each sibling
subtree contributes a leaf. Only extraction steps need a support hypothesis. -/
theorem Scheme.boxSupport (hs : Scheme r Ext N e L) (he : Even M) (root : BoxSupported R J N)
    (step : BoxGrowth R Ext) :
    ∀ q ∈ L, BoxSupported R (J * 2 ^ (L.length - 1)) q.2 := by
  induction hs generalizing J with
  | leaf N =>
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    simpa using root
  | cut ax t perm clear agree₁ agree₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨a, b⟩ := (Axis.cut ax t perm clear agree₁ agree₂).boxSupported he root
    rw [List.length_map, List.length_append]
    exact combine_boxSupport h₁.length_pos h₂.length_pos (ih₁ a) (ih₂ b)
  | extract ext h₁ h₂ ih₁ ih₂ =>
    obtain ⟨a, b⟩ := step ext root
    rw [List.length_map, List.length_append]
    exact combine_boxSupport h₁.length_pos h₂.length_pos (ih₁ a) (ih₂ b)

/-- The same capacity works for every stencil and scale with at most `H + 1` leaves.
These centers give the support field of the leaf estimates and a passage cover with
`patchGridCount B (J * 2 ^ H)` buffered patches, including both torus seams. -/
theorem Scheme.passageCover {B H : ℕ} (hs : Scheme r Ext N e L) (he : Even M)
    (root : BoxSupported (B * r) J N) (step : BoxGrowth (B * r) Ext)
    (capacity : L.length ≤ H + 1) (hr : 8 ≤ r) (hM : r ≤ M) :
    ∀ q ∈ L, ∀ p ∈ q.2, ∃ x : Fin (J * 2 ^ H) → Tile M,
      (∀ f, p.2.wall f ∨ p.2.string f ≠ 0 → ∃ j, Near (B * r) (x j) f.1) ∧
      p.2.PassageCover r (patchGrid B r x) := by
  intro q hq p hp
  have h := (hs.boxSupport he root step q hq).terms p hp
  have bound : J * 2 ^ (L.length - 1) ≤ J * 2 ^ H :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨x, hx⟩ := h.mono bound
  exact ⟨x, hx, passageCover_patchGridOfBoxes hr hM x hx⟩

end StatMech.Tiles.Diagram
