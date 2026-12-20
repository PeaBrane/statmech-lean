module

public import StatMech.CFT.Reflection.WordMaps

/-!
# Upper half-plane automorphisms preserve word norms

For a real Möbius transformation the factors of the reflected marks occur in
reverse order. Together the two halves cancel the square of the word multiplier.
-/
public section
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.ThreeState.OS

variable (A : SquareBox.ArmInput) (G : GramSpace (gram A.F))

private theorem upper_bound (f : ℂ → ℂ) (j : ℂ → ℝ) (m : Mobius)
    (hd : ∀ z : ℂ, 0 < z.im → m.denom z ≠ 0 ∧ m.denom (conj z) ≠ 0)
    (hf : ∀ z : ℂ, m.apply z = f z ∧ m.apply (conj z) = conj (f z))
    (hj : ∀ z : ℂ, m.jac z = j z ∧ m.jac (conj z) = j z) :
    WordBound A G f j := by
  intro n s x y he
  let X := upperWord s x
  let Y := upperWord s y
  let p : ℝ := ∏ i, j (x.val i) ^ ((2 : ℝ) / 15)
  have hp (i) : 0 < j (x.val i) := by
    rw [← (hj _).1]
    exact m.jac_pos (hd _ (x.property.2 i)).1
  have hq : 0 ≤ p := Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hp i).le _
  let q (w : UpperSites n) := Fin.append (fun i ↦ conj (w.val (Fin.rev i))) w.val
  have hm : q y = m.apply ∘ q x := by
    funext i
    cases i using Fin.addCases with
    | left k =>
      simp only [Function.comp_apply, q, Fin.append_left, he, (hf _).2]
    | right k =>
      simp only [Function.comp_apply, q, Fin.append_right, he, (hf _).1]
  have hden (i : Fin (n+n)) : m.denom (q x i) ≠ 0 := by
    cases i using Fin.addCases with
    | left k =>
      simp only [q, Fin.append_left]
      exact (hd _ (x.property.2 _)).2
    | right k =>
      simp only [q, Fin.append_right]
      exact (hd _ (x.property.2 _)).1
  have cancel : p * (∏ i, j (x.val i) ^ ((-2 : ℝ) / 15)) = 1 := by
    unfold p
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← Real.rpow_add (hp i)]
    norm_num
  have scale : p * p * (∏ i : Fin (n+n), m.jac (q x i) ^ ((-2 : ℝ) / 15)) = 1 := by
    have rev := Equiv.prod_comp Fin.revPerm fun i ↦ j (x.val i) ^ ((-2 : ℝ) / 15)
    simp only [Fin.revPerm_apply] at rev
    rw [Fin.prod_univ_add]
    simp only [q, Fin.append_left, Fin.append_right, (hj _).2, (hj _).1, rev]
    rw [mul_mul_mul_comm, cancel, one_mul]
  have gram_eq : ⟪(p : ℂ) • G.vec Y, (p : ℂ) • G.vec Y⟫_ℂ = ⟪G.vec X, G.vec X⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, G.inner, G.inner]
    let t := Fin.append (fun i ↦ !(s (Fin.rev i))) s
    change ↑p * (↑p * A.F (n+n) t (q y)) = A.F (n+n) t (q x)
    rw [hm, A.covariant t (q x) (points_injective X X) m hden, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, scale, Complex.ofReal_one, one_mul]
  have hnorm := congrArg RCLike.re gram_eq
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_smul, Complex.norm_of_nonneg hq] at hnorm
  exact hnorm.le

theorem flipUp_bound : WordBound A G flipUp (fun z ↦ 1 / ‖z‖ ^ 2) := by
  let m : Mobius := ⟨0, -1, 1, 0, by simp⟩
  apply upper_bound A G _ _ m
  · intro z hz
    have h : z ≠ 0 := by
      rintro rfl
      simp at hz
    simp [m, Mobius.denom, h]
  · intro z
    simp [m, Mobius.apply, Mobius.denom, flipUp, div_eq_mul_inv]
  · intro z
    simp [m, Mobius.jac, Mobius.denom]

theorem realScale_bound (b : ℝ) (hb : 0 < b) : WordBound A G (fun z ↦ b * z) (fun _ ↦ b) := by
  let m : Mobius := ⟨b, 0, 0, 1, by simp [hb.ne']⟩
  apply upper_bound A G _ _ m
  · intro z _
    simp [m, Mobius.denom]
  · intro z
    simp [m, Mobius.apply, Mobius.denom]
  · intro z
    simp [m, Mobius.jac, Mobius.denom, hb.le]

end StatMech.ThreeState.OS
