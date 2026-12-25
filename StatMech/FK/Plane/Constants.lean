module

public import StatMech.FK.Plane.Window
public import StatMech.FK.Continuity.Torus

/-!
# Local constants in the plane

For translation invariant couplings of finite range that connect `ℤ²`, the constants in `Model` can
be chosen for all inverse temperatures in a compact interval at once (`exists_model`).
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.FKDomain
open StatMech.Network

/-- A path stays in a ball. -/
theorem exists_radius {r : Pt → Pt → Prop} {x y : Pt} (h : Relation.ReflTransGen r x y) :
    ∃ R : ℕ, Relation.ReflTransGen (fun z z' ↦ z ∈ box 0 R ∧ z' ∈ box 0 R ∧ r z z') x y := by
  have mono {R R' : ℕ} (hR : R ≤ R') {x y : Pt} (h : Relation.ReflTransGen
      (fun z z' ↦ z ∈ box 0 R ∧ z' ∈ box 0 R ∧ r z z') x y) : Relation.ReflTransGen
      (fun z z' ↦ z ∈ box 0 R' ∧ z' ∈ box 0 R' ∧ r z z') x y := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ⟨box_mono hR h.1, box_mono hR h.2.1, h.2.2⟩
  have hball (z : Pt) : ∃ R : ℕ, z ∈ box 0 R := ⟨(z 0).natAbs + (z 1).natAbs, by
    rw [mem_box, Fin.forall_fin_two, abs_le, abs_le]
    simp only [Pi.zero_apply]
    omega⟩
  induction h with
  | refl => exact ⟨0, .refl⟩
  | @tail z z' _ h ih =>
    obtain ⟨R, ih⟩ := ih
    obtain ⟨R₁, h₁⟩ := hball z
    obtain ⟨R₂, h₂⟩ := hball z'
    exact ⟨R + R₁ + R₂, (mono (by omega) ih).tail
      ⟨box_mono (by omega) h₁, box_mono (by omega) h₂, h⟩⟩

theorem exists_radius_box {r : Pt → Pt → Prop} (h : ∀ x y, Relation.ReflTransGen r x y) (m : ℕ) :
    ∃ R : ℕ, ∀ y ∈ box 0 m, Relation.ReflTransGen
      (fun z z' ↦ z ∈ box 0 R ∧ z' ∈ box 0 R ∧ r z z') 0 y := by
  choose f hf using fun y ↦ exists_radius (h 0 y)
  refine ⟨(box 0 m).sup f, fun y hy ↦ ?_⟩
  have hR : f y ≤ (box 0 m).sup f := le_sup hy
  have h₁ := hf y
  generalize f y = R at h₁ hR
  clear hy hf
  induction h₁ with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨box_mono hR h.1, box_mono hR h.2.1, h.2.2⟩

/-- **Local constants.** -/
theorem exists_model {J : Sym2 Pt → ℝ≥0} (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) {β₀ β₁ : ℝ≥0}
    (hβ₀ : 0 < β₀) : ∃ (a b : ℝ) (c L R : ℕ), 0 < a ∧
      ∀ β : ℝ≥0, β₀ ≤ β → β ≤ β₁ → Model (β • J) a b c L R := by
  have hzero (x y : Pt) : J s(x, y) = J s(0, y - x) := by
    rw [← hinv x 0 (y - x), zero_add, sub_add_cancel]
  let F : Finset Pt := (hfin 0).toFinset
  have hF {x y : Pt} (h : J s(x, y) ≠ 0) : y - x ∈ F := by
    rw [hzero x y] at h
    exact (hfin 0).mem_toFinset.mpr h
  let L : ℕ := F.sup (fun u ↦ (u 0).natAbs + (u 1).natAbs) + 1
  have hL {x y : Pt} (h : J s(x, y) ≠ 0) (i : Fin 2) : |x i - y i| ≤ L := by
    have h₁ : ((y - x) 0).natAbs + ((y - x) 1).natAbs ≤ F.sup fun u ↦
        (u 0).natAbs + (u 1).natAbs := le_sup (f := fun u : Pt ↦ (u 0).natAbs + (u 1).natAbs) (hF h)
    rw [Pi.sub_apply, Pi.sub_apply] at h₁
    rw [abs_le]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, L] <;> push_cast <;> omega
  obtain ⟨j₀, hj₀, hj⟩ : ∃ j₀ : ℝ≥0, 0 < j₀ ∧ ∀ x y, J s(x, y) ≠ 0 → j₀ ≤ J s(x, y) := by
    rcases F.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun x y hxy ↦ ?_⟩
      have := hF hxy
      rw [h] at this
      exact absurd this (notMem_empty _)
    · obtain ⟨u, hu, hmin⟩ := F.exists_min_image (fun u ↦ J s(0, u)) h
      refine ⟨J s(0, u), pos_iff_ne_zero.mpr ((hfin 0).mem_toFinset.mp hu), fun x y hxy ↦ ?_⟩
      rw [hzero x y]
      exact hmin _ (hF hxy)
  have hsum (e : Sym2 Pt) : J e ≤ ∑ u ∈ F, J s(0, u) := by
    induction e with
    | _ x y =>
      by_cases h : J s(x, y) = 0
      · rw [h]
        exact zero_le
      · rw [hzero x y]
        exact single_le_sum (f := fun u ↦ J s(0, u)) (fun _ _ ↦ zero_le) (hF h)
  obtain ⟨R, hR⟩ := exists_radius_box hconn (16 * L)
  refine ⟨Real.exp (β₀ * j₀ : ℝ≥0) - 1, Real.exp (β₁ * ∑ u ∈ F, J s(0, u) : ℝ≥0) - 1,
    #(box 0 (2 * R)) * #F, L, R, ?_, fun β h₀ h₁ ↦ ?_⟩
  · rw [sub_pos, Real.one_lt_exp_iff]
    exact_mod_cast mul_pos hβ₀ hj₀
  have hβ : 0 < β := hβ₀.trans_le h₀
  have hne {e : Sym2 Pt} (h : (β • J) e ≠ 0) : J e ≠ 0 := right_ne_zero_of_mul h
  refine ⟨fun a x y ↦ congrArg (β * ·) (hinv a x y), ?_, Nat.le_add_left _ _,
    fun x y h ↦ hL (hne h), by positivity, fun e ↦ ?_, fun x y h ↦ ?_, fun x S hS ↦ ?_,
    fun x y h ↦ ?_⟩
  · rw [sub_pos, Real.one_lt_exp_iff]
    exact_mod_cast mul_pos hβ₀ hj₀
  · refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
    exact_mod_cast mul_le_mul h₁ (hsum e) zero_le zero_le
  · refine dist_le_iff.mpr fun i ↦ (hL (hne h) i).trans ?_
    push_cast
    omega
  · have hbox : #(box x (2 * R)) = #(box 0 (2 * R)) := by
      rw [box, box, card_rect, card_rect]
      simp only [Pi.zero_apply]
      congr 1 <;> congr 1 <;> ring
    rw [← hbox, ← card_product]
    refine (card_le_card fun e he ↦ ?_).trans
      (card_image_le (f := fun p : Pt × Pt ↦ s(p.1, p.1 + p.2)))
    obtain ⟨h₂, y, hy, hyx⟩ := hS e he
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hy
    refine mem_image.mpr ⟨(y, z - y), mem_product.mpr ⟨mem_box.mpr fun i ↦ ?_, hF (hne h₂)⟩, ?_⟩
    · exact dist_le_iff.mp (hyx.trans_eq (by push_cast; ring)) i
    · change s(y, y + (z - y)) = s(y, z)
      rw [add_sub_cancel]
  · have h₂ : y - x ∈ box 0 (16 * L) := mem_box.mpr fun i ↦ by
      have h₃ := dist_le_iff.mp (h.trans_eq (by push_cast; ring :
        2 * ((8 * L : ℕ) : ℝ) = ((16 * L : ℕ) : ℝ))) i
      rw [Pi.sub_apply, Pi.zero_apply, sub_zero, abs_sub_comm]
      exact h₃
    have h₃ := hR _ h₂
    have key : ∀ w, Relation.ReflTransGen
        (fun z z' ↦ z ∈ box 0 R ∧ z' ∈ box 0 R ∧ 0 < J s(z, z')) 0 w →
        Relation.ReflTransGen (fun z z' ↦ dist z x ≤ R ∧ dist z' x ≤ R ∧
          Real.exp (β₀ * j₀ : ℝ≥0) - 1 ≤ Real.exp ((β • J) s(z, z')) - 1) x (w + x) := by
      intro w hw
      have hd {z : Pt} (hz : z ∈ box 0 R) : dist (z + x) x ≤ R := dist_le_iff.mpr fun i ↦ by
        have h₄ := mem_box.mp hz i
        rw [Pi.zero_apply, sub_zero] at h₄
        rwa [Pi.add_apply, add_sub_cancel_right]
      induction hw with
      | refl => rw [zero_add]
      | @tail z z' _ h ih =>
        refine ih.tail ⟨hd h.1, hd h.2.1, sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1⟩
        have h₅ : β₀ * j₀ ≤ β * J s(z + x, z' + x) := by
          rw [hinv]
          exact mul_le_mul h₀ (hj _ _ h.2.2.ne') zero_le zero_le
        exact_mod_cast h₅
    have h₄ := key _ h₃
    rwa [sub_add_cancel] at h₄

end StatMech.FKDomain
