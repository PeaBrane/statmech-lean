module

public import StatMech.FK.Tiles.ChartLifts
public import StatMech.FK.Tiles.LatticeRoot

/-!
# One support square for the initial stencil

A bound on the start, the two prefix lengths and the background gives a common square for
the eight projected insertions. The two extra steps include the final mark and its opposite
flag. Retagging changes neither walls nor strings, so the width can be fixed before the mesh.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace StatMech.Tiles.PlaneTrace
open Diagram

variable {x : ℤ × ℤ} {N S : ℕ} {p : Port}

private theorem step_mem_box (hx : x ∈ box N) (h : N < S) (d : Fin 4) :
    x + dir d ∈ box (N + 1) ∧ (side x d).1 ∈ box S ∧ (across (side x d)).1 ∈ box S := by
  simp only [box, mem_product, mem_Icc] at hx
  fin_cases d <;> simp [box, dir, side, across] <;> omega

private theorem pathPorts_mem_box (l : List ℤ) (hx : x ∈ box N) (h : N + l.length ≤ S)
    (hp : p ∈ pathPorts x l) : p.1 ∈ box S := by
  induction l generalizing N x with
  | nil => simp [pathPorts] at hp
  | cons a l ih =>
    rw [List.length_cons] at h
    obtain ⟨hy, hs, ht⟩ := step_mem_box hx (show N < S by omega) (a : ZMod 4)
    simp only [pathPorts, mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact hs
    · exact ht
    · exact ih hy (by omega) hp

/-- For support, a marked side counts as a full extra step in both orientations. -/
theorem markPorts_eq_pathPorts (x : ℤ × ℤ) (l : List ℤ) (a : ℤ) :
    markPorts x l a = pathPorts x (l ++ [a]) := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    rw [List.cons_append, pathPorts, ← ih]
    ext p
    simp only [markPorts, endpoint, pathPorts, mem_insert]
    tauto

/-- Both paths, including either offset of the final mark, stay in the same square. -/
theorem Routes.ports_mem_box {q : Routes} (hx : q.x ∈ box N)
    (hl : q.l.length ≤ N) (hm : q.m.length ≤ N) (hp : p ∈ q.ports) :
    p.1 ∈ box (2 * N + 2) := by
  have bound (l : List ℤ) (h : l.length ≤ N) (a : ℤ) (i : Fin 2)
      (hi : p ∈ markPorts q.x (l ++ List.replicate i a) a) : p.1 ∈ box (2 * N + 2) := by
    rw [markPorts_eq_pathPorts] at hi
    refine pathPorts_mem_box _ hx ?_ hi
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  rcases mem_union.mp hp with h | h
  · obtain ⟨e, -, he⟩ := mem_biUnion.mp h
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp he
    exact bound q.l hl (q.a e) i hi
  obtain ⟨j, -, hj⟩ := mem_biUnion.mp h
  exact bound q.m hm q.b j hj

/-- Width in multiples of the local radius for start, prefix and background bounds `A * n`
and radius at least `α * n`. -/
def rootWidth (A : ℕ) (α : ℝ) : ℕ := ⌈(2 * (A : ℝ) + 2) / α⌉₊

theorem rootWidth_bound (A : ℕ) {α : ℝ} {n r : ℕ} (hα : 0 < α) (hn : 0 < n)
    (hr : α * n ≤ r) : 2 * (A * n) + 2 ≤ rootWidth A α * r := by
  have h : 2 * (A : ℝ) + 2 ≤ (rootWidth A α : ℝ) * α := (div_le_iff₀ hα).mp (Nat.le_ceil _)
  have h₁ := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_assoc (rootWidth A α : ℝ)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (rootWidth A α))
  have h₃ : (2 * A + 2) * n ≤ rootWidth A α * r := by exact_mod_cast h₁.trans h₂
  rw [add_mul, mul_assoc] at h₃
  omega

private theorem boxSupport_of_flags {M : ℕ} {D : Diagram M} {F : Finset Port}
    (hd : D.SupportedOn (flags M F)) (hf : ∀ p ∈ F, p.1 ∈ box S) : D.BoxSupport S 1 := by
  refine ⟨fun _ ↦ 0, fun f h ↦ ?_⟩
  have hmem : f ∈ flags M F := by
    by_contra hn
    obtain ⟨hw, -, hs⟩ := hd f hn
    simp [hw, hs] at h
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
  have hbox := hf p hp
  simp only [box, mem_product, mem_Icc] at hbox
  exact ⟨0, p.1.1, p.1.2, abs_le.mpr hbox.1, abs_le.mpr hbox.2, by simp [proj, tile, move]⟩

private theorem initial_of_inserted {t : TorusStencil} {lam : ℝ}
    (h : ∀ e i j, (t.inserted lam e i j).BoxSupport S 1)
    (G : ℝ → ℝ) (T R : Flag t.M → ℝ) : BoxSupported S 1 (t.initial lam G T R).terms := by
  change BoxSupported S 1 ((t.labeled G T R).D.stencilTerms lam t.v t.l t.m t.a t.b)
  refine ⟨List.cons_ne_nil _ _, fun p hp ↦ ?_⟩
  simp only [stencilTerms, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
  exact h e i j

/-- For each positive mesh parameter, all sufficiently large periods have one support
square per initial summand. Its width is independent of the paths, lifts, costs and tags. -/
theorem Routes.Projects.initial_boxSupported {q : Routes} {seq : ℕ → TorusStencil}
    {F : Finset Port} {A n r : ℕ} {α : ℝ} (h : q.Projects seq)
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    (hd : FixedData (fun k ↦ (seq k).D) F)
    (hf : ∀ p ∈ F, p.1 ∈ box (A * n)) (hx : q.x ∈ box (A * n))
    (hl : q.l.length ≤ A * n) (hm : q.m.length ≤ A * n)
    (hα : 0 < α) (hn : 0 < n) (hr : α * n ≤ r) (lam : ℝ) :
    ∀ᶠ k in atTop, ∀ (B : FeatureCosts) (T R : Flag (seq k).M → ℝ),
      BoxSupported (rootWidth A α * r) 1 ((seq k).initial lam (B.G lam n) T R).terms := by
  have within : ∀ p ∈ F ∪ q.ports, p.1 ∈ box (rootWidth A α * r) := by
    have hw := rootWidth_bound A hα hn hr
    intro p hp
    have bound : p.1 ∈ box (A * n) ∨ p.1 ∈ box (2 * (A * n) + 2) :=
      (mem_union.mp hp).imp (hf p) (Routes.ports_mem_box hx hl hm)
    simp only [box, mem_product, mem_Icc] at bound ⊢
    omega
  have hs : ∀ᶠ k in atTop, ∀ e i j,
      ((seq k).inserted lam e i j).SupportedOn (flags (seq k).M (F ∪ q.ports)) :=
    eventually_all.mpr fun e ↦ eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      (h.inserted hM hd lam e i j).support
  filter_upwards [hs] with k hk B T R
  exact initial_of_inserted (fun e i j ↦ boxSupport_of_flags (hk e i j) within) (B.G lam n) T R

end StatMech.Tiles.PlaneTrace
