module

public import StatMech.CFT.Reflection.Disk

/-!
# Totality of the disk words

The inverse Cayley map takes every upper configuration into the open disk,
preserving distinctness. Since each local scale is strictly positive, changing
chart preserves the span of the word vectors.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.OS

theorem cayley_inverse {z : ℂ} (hz : 0 < z.im) :
    ‖(z - Complex.I) / (z + Complex.I)‖ < 1 ∧
      cayley.apply ((z - Complex.I) / (z + Complex.I)) = z := by
  have hd : z + Complex.I ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at he
    linarith
  have h : ‖(z - Complex.I) / (z + Complex.I)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hd), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    linarith
  refine ⟨h, ?_⟩
  rw [Mobius.apply, div_eq_iff (cayley_denom h)]
  simp only [cayley, Mobius.denom]
  field_simp
  ring

theorem chart_surjective {n : ℕ} : Function.Surjective (chart (n := n)) := by
  intro y
  let x (i : Fin n) := (y.val i - Complex.I) / (y.val i + Complex.I)
  have hx (i : Fin n) : cayley.apply (x i) = y.val i := (cayley_inverse (y.property.2 i)).2
  have hi : Function.Injective x := by
    intro i j h
    apply y.property.1
    rw [← hx i, ← hx j, h]
  exact ⟨⟨x, hi, fun i ↦ (cayley_inverse (y.property.2 i)).1⟩, Subtype.ext (funext hx)⟩

theorem diskVec_total (A : SquareBox.ArmInput) (G : GramSpace (gram A.F)) :
    Dense (Submodule.span ℂ {v | ∃ (n : ℕ) (s : Fin n → Bool) (x : DiskSites n),
      diskVec A G s x = v} : Set G.H) := by
  refine G.total.mono (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_))
  rintro _ ⟨X, rfl⟩
  let y : UpperSites X.n := ⟨X.x, X.inj, X.upper⟩
  obtain ⟨x, hx⟩ := chart_surjective y
  have he : (↑(multiplier x) : ℂ)⁻¹ • diskVec A G X.s x = G.vec X := by
    rw [diskVec, hx, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (multiplier_pos x).ne')]
    rfl
  rw [← he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨X.n, X.s, x, rfl⟩)

end StatMech.ThreeState.OS
