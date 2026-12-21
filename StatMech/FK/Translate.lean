module

public import StatMech.Potts.DyadicFlood
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-!
# Translating a square band inside a finite box

The permutations need only preserve incidence on the active bonds. Extend the translation
of the inner box first, and then extend its action on the band bonds separately.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox.Increasing
open DualFlood SpinExhaustion

variable {m n r t : ℕ}

/-- Both endpoints of a band bond lie in its closed outer square. -/
theorem band_endpoints (hr : r ≤ m) {e : Edge m}
    (he : e ∈ bandEdges (dualNet m) (faceLayer m) t r) :
    ((net m).src e).val ∈ box r ∧ ((net m).dst e).val ∈ box r := by
  have hs : faceLayer m ((dualNet m).src e) ≤ r := by
    have h := (mem_filter.mp he).2.2
    have step := faceLayer_step m e
    omega
  have hc := (faceLayer_faceAt_le_iff hr ((net m).src e).val).mp hs
  have hf : Forward ((net m).src e).val ((net m).dst e).val := e.property
  simp only [cells, mem_product, mem_Ico] at hc
  unfold Forward at hf
  simp only [box, mem_product, mem_Icc]
  omega

private theorem vertex_shift (hm : r + t ≤ m) :
    ∃ f : Equiv.Perm (Vertex m), ∀ x : Vertex m, x.val ∈ box r →
      (f x).val = (x.val.1 + t, x.val.2) := by
  let V := {x : Vertex m // x.val ∈ box r}
  let shift : V → Vertex m := fun x ↦ ⟨(x.val.val.1 + t, x.val.val.2), by
    have h := x.property
    simp only [box, mem_product, mem_Icc] at h ⊢
    omega⟩
  have inj : Function.Injective shift := by
    intro x y h
    have hx := congrArg (fun z : Vertex m ↦ z.val.1) h
    have hy := congrArg (fun z : Vertex m ↦ z.val.2) h
    exact Subtype.ext (Subtype.ext (Prod.ext (add_right_cancel
      (show x.val.val.1 + (t : ℤ) = y.val.val.1 + t from hx)) hy))
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair (fun x : V ↦ x.val) shift
    Subtype.val_injective inj
  exact ⟨f, fun x hx ↦ congrArg Subtype.val (hf ⟨x, hx⟩)⟩

private theorem edge_shift (D : Finset (Edge m)) (f : Equiv.Perm (Vertex m))
    (hf : ∀ e ∈ D, Forward (f ((net m).src e)).val (f ((net m).dst e)).val) :
    ∃ g : Equiv.Perm (Edge m), (∀ e ∈ D, (net m).src (g e) = f ((net m).src e)) ∧
      (∀ e ∈ D, (net m).dst (g e) = f ((net m).dst e)) := by
  let shift : ↥D → Edge m := fun e ↦
    ⟨(f ((net m).src e.val), f ((net m).dst e.val)), hf e.val e.property⟩
  have inj : Function.Injective shift := by
    intro e e' h
    have hs : f ((net m).src e.val) = f ((net m).src e'.val) := congrArg (net m).src h
    have hd : f ((net m).dst e.val) = f ((net m).dst e'.val) := congrArg (net m).dst h
    exact Subtype.ext (Subtype.ext (Prod.ext (f.injective hs) (f.injective hd)))
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair (fun e : ↥D ↦ e.val) shift
    Subtype.val_injective inj
  exact ⟨g, fun e he ↦ congrArg (net m).src (hg ⟨e, he⟩),
    fun e he ↦ congrArg (net m).dst (hg ⟨e, he⟩)⟩

private theorem shifted_disc (hn : 0 < n) {x : Vertex m}
    (hx : |x.val.1| ≤ 3 * (n : ℤ)) (hy : |x.val.2| ≤ 2 * (n : ℤ)) :
    x ∈ disc (4 * (n : ℝ)) m := by
  have hs : |x.val.1| ^ 2 + |x.val.2| ^ 2 < (4 * (n : ℤ)) ^ 2 := by
    refine lt_of_le_of_lt (add_le_add ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hx)
      ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hy)) ?_
    nlinarith [show 0 < (n : ℤ) ^ 2 by positivity]
  simp only [sq_abs] at hs
  have h : (x.val.1 : ℝ) ^ 2 + (x.val.2 : ℝ) ^ 2 < (4 * (n : ℝ)) ^ 2 := by exact_mod_cast hs
  change ‖squarePoint 0 x.val‖ < 4 * (n : ℝ)
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  simpa [squarePoint] using h

/-- Translate the intermediate band to the right, keeping it inside the low law's disc. -/
theorem band_shift {m n : ℕ} (hn : 24 ≤ n) (hm : 4*n ≤ m) :
    let t := n + n/3
    let D := bandEdges (dualNet m) (faceLayer m) t (shellRadius t)
    ∃ (f : Equiv.Perm (Vertex m)) (g : Equiv.Perm (Edge m)),
      (∀ x : Vertex m, x.val ∈ box (shellRadius t) → (f x).val = (x.val.1 + t, x.val.2)) ∧
      (∀ e ∈ D, (net m).src (g e) = f ((net m).src e)) ∧
      (∀ e ∈ D, (net m).dst (g e) = f ((net m).dst e)) ∧
      Disjoint (D.map g.toEmbedding) (beyond (4*(n : ℝ)) m) := by
  intro t D
  have hrt : shellRadius t + t ≤ 3*n := by unfold shellRadius; omega
  have hr : shellRadius t ≤ 2*n := by unfold shellRadius; omega
  have hbox := fun {e : Edge m} (he : e ∈ D) ↦
    band_endpoints (show shellRadius t ≤ m by omega) he
  obtain ⟨f, hf⟩ := vertex_shift (show shellRadius t + t ≤ m by omega)
  obtain ⟨g, hs, hd⟩ := edge_shift D f (by
    intro e he
    rw [hf _ (hbox he).1, hf _ (hbox he).2]
    have h : Forward ((net m).src e).val ((net m).dst e).val := e.property
    simp only [Forward] at h ⊢
    omega)
  refine ⟨f, g, hf, hs, hd, Finset.disjoint_left.mpr ?_⟩
  intro a ha hb
  obtain ⟨e, he, rfl⟩ := mem_map.mp ha
  apply (mem_filter.mp hb).2.1
  change (net m).src (g e) ∈ disc (4 * (n : ℝ)) m
  rw [hs e he]
  have hx := (hbox he).1
  have hshift := hf _ hx
  simp only [box, mem_product, mem_Icc] at hx
  apply shifted_disc (by omega)
  · rw [hshift, abs_le]
    omega
  rw [hshift, abs_le]
  omega

end StatMech.ThreeState.SquareBox.Increasing
