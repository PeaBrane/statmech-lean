module

public import StatMech.FK.Tiles.Inputs

/-!
# Transfer of extraction bounds at fixed mesh

For a fixed tree with finitely many extractions, convergence of the normalized torus values
allows one to use plane bounds in `Inputs.extract`. The threshold for the torus size may depend
on the mesh and the tree. Each extraction costs an additional factor of two. The axis cuts keep
their exact Cauchy–Schwarz bound.

Convergence of the values and the plane extraction bounds are hypotheses here.
-/
@[expose] public section
noncomputable section
open Filter Real
open scoped Topology
namespace StatMech.Tiles
namespace Diagram

variable {α ι ν : Type*} {l : Filter α}

/-- One threshold works for all the active extraction labels. Positivity of the two limiting
child norms makes the enlarged bound strict even when the original bound is an equality. -/
theorem eventually_sq_le_of_plane [Finite ι] {x y z : ι → α → ℝ} {X Y Z e : ι → ℝ}
    (hx : ∀ i, Tendsto (x i) l (𝓝 (X i))) (hy : ∀ i, Tendsto (y i) l (𝓝 (Y i)))
    (hz : ∀ i, Tendsto (z i) l (𝓝 (Z i))) (hY : ∀ i, 0 < Y i) (hZ : ∀ i, 0 < Z i)
    (h : ∀ i, X i ^ 2 ≤ exp (2 * e i) * (Y i * Z i)) :
    ∀ᶠ m in l, ∀ i, x i m ^ 2 ≤ exp (2 * (e i + log 2)) * (y i m * z i m) := by
  refine eventually_all.mpr fun i ↦ ?_
  have hlt : X i ^ 2 < exp (2 * (e i + log 2)) * (Y i * Z i) := by
    refine (h i).trans_lt (mul_lt_mul_of_pos_right (exp_lt_exp.mpr ?_) (mul_pos (hY i) (hZ i)))
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (log_pos one_lt_two)) zero_lt_two
  exact ((hx i).pow 2 |>.eventually_lt (((hy i).mul (hz i)).const_mul _) hlt).mono
    fun _ hm ↦ hm.le

/-- A step to either child of a binary split. Use exponent zero for an axis cut and the logarithm
of the plane extraction factor for an extraction. -/
def SchemeChild (step : ν → ℝ → ν → ν → Prop) (p q : ν) : Prop :=
  ∃ d a b, step p d a b ∧ (q = a ∨ q = b)

/-- A nonzero root forces positive plane norms at every node reached by cuts or extractions. -/
theorem plane_pos_of_reachable {step : ν → ℝ → ν → ν → Prop} {V : ν → ℝ} {root q : ν}
    (hV : ∀ p, 0 ≤ V p)
    (h : ∀ p d a b, step p d a b → V p ^ 2 ≤ exp (2 * d) * (V a * V b))
    (hroot : V root ≠ 0) (hq : Relation.ReflTransGen (SchemeChild step) root q) : 0 < V q := by
  induction hq with
  | refl => exact lt_of_le_of_ne (hV root) hroot.symm
  | tail _ hs ih =>
    obtain ⟨d, a, b, he, hq⟩ := hs
    have hp : 0 < V a * V b := pos_of_mul_pos_right
      ((pow_pos ih 2).trans_le (h _ d a b he)) (exp_pos _).le
    rcases hq with rfl | rfl
    · exact pos_of_mul_pos_left hp (hV _)
    · exact pos_of_mul_pos_right hp (hV _)

private theorem div_sq_le_iff {x y z c t : ℝ} (ht : 0 < t) :
    (x / t) ^ 2 ≤ c * (y / t * (z / t)) ↔ x ^ 2 ≤ c * (y * z) := by
  rw [div_pow, div_mul_div_comm, ← mul_div_assoc, ← sq t,
    div_le_div_iff_of_pos_right (pow_pos ht 2)]

/-- The relation on a torus consisting of just the active extractions, with their enlarged
exponents. Different labels may yield the same combinations. -/
def activeExt {m : ℕ} (P L R : ι → Comb m) (e : ι → ℝ) (N : Comb m) (d : ℝ)
    (A B : Comb m) : Prop :=
  ∃ i, N = P i ∧ d = e i + log 2 ∧ A = L i ∧ B = R i

variable {M : α → ℕ} [∀ m, NeZero (M m)] {lam : ℝ} {Z : α → ℝ}

/-- The plane inequality with exponent zero for a cut realized on all sufficiently large tori.
The cut and the two halves may vary with the torus. -/
theorem plane_cut_le_of_tendsto [l.NeBot] {P L R : (m : α) → Comb (M m)} {x y z : ℝ}
    (h₀ : 0 < lam) (h₁ : lam < π / 2) (hZ : ∀ᶠ m in l, 0 < Z m)
    (hx : Tendsto (fun m ↦ ‖Comb.value lam (P m)‖ / Z m) l (𝓝 x))
    (hy : Tendsto (fun m ↦ ‖Comb.value lam (L m)‖ / Z m) l (𝓝 y))
    (hz : Tendsto (fun m ↦ ‖Comb.value lam (R m)‖ / Z m) l (𝓝 z))
    (hcut : ∀ᶠ m in l, ∃ (r : ℕ) (axis : Bool) (k : ZMod (M m)) (A B : Comb (M m)),
      Even (M m) ∧ (P m).Perm (A.join axis k B) ∧
      L m = A.join axis k (A.reflect axis k) ∧ R m = (B.reflect axis k).join axis k B ∧
      (∀ p ∈ A, p.2.Clear r axis k) ∧ (∀ p ∈ B, p.2.Clear r axis k)) : x ^ 2 ≤ y * z := by
  refine le_of_tendsto_of_tendsto (hx.pow 2) (hy.mul hz) ?_
  filter_upwards [hZ, hcut] with m hm hc
  obtain ⟨r, axis, k, A, B, hev, hP, hL, hR, hA, hB⟩ := hc
  have he : (P m).value lam = (A.join axis k B).value lam := (hP.map _).sum_eq
  rw [hL, hR, he, div_pow, div_mul_div_comm, ← sq (Z m), div_le_div_iff_of_pos_right (pow_pos hm 2)]
  exact (norm_value_join_sq_le lam r h₀ h₁ axis k hev hA hB).2.2

/-- **Transfer of the extraction inequality (I6).** At fixed mesh let `step` include both the
axis cuts and the extractions, and let `ι` label the extractions actually used. If the normalized
norms converge at every node, the root has nonzero limit and each extraction parent is reachable,
the plane bounds yield the `Inputs.extract` field simultaneously on all sufficiently large tori.
The common positive normalizer cancels. -/
theorem eventually_extract_of_reachable [Finite ι] [l.NeBot] {step : ν → ℝ → ν → ν → Prop}
    {P L R : ι → ν} {e : ι → ℝ} {root : ν} {N : (m : α) → ν → Comb (M m)} {V : ν → ℝ}
    (hZ : ∀ᶠ m in l, 0 < Z m)
    (hconv : ∀ p, Tendsto (fun m ↦ ‖Comb.value lam (N m p)‖ / Z m) l (𝓝 (V p)))
    (hroot : V root ≠ 0)
    (hplane : ∀ p d a b, step p d a b → V p ^ 2 ≤ exp (2 * d) * (V a * V b))
    (hedge : ∀ i, step (P i) (e i) (L i) (R i))
    (hreach : ∀ i, Relation.ReflTransGen (SchemeChild step) root (P i)) :
    ∀ᶠ m in l, ∀ D d A B, activeExt (N m ∘ P) (N m ∘ L) (N m ∘ R) e D d A B →
      ‖Comb.value lam D‖ ^ 2 ≤ exp (2 * d) * (‖Comb.value lam A‖ * ‖Comb.value lam B‖) := by
  have hV (p) : 0 ≤ V p :=
    ge_of_tendsto (hconv p) (hZ.mono fun m hm ↦ div_nonneg (norm_nonneg _) hm.le)
  have hpos (i) (q) (hq : q = L i ∨ q = R i) : 0 < V q :=
    plane_pos_of_reachable hV hplane hroot ((hreach i).tail ⟨_, _, _, hedge i, hq⟩)
  have hb := eventually_sq_le_of_plane (fun i ↦ hconv (P i)) (fun i ↦ hconv (L i))
    (fun i ↦ hconv (R i)) (fun i ↦ hpos i _ (.inl rfl)) (fun i ↦ hpos i _ (.inr rfl))
    (fun i ↦ hplane _ _ _ _ (hedge i))
  filter_upwards [hZ, hb] with m hm h
  rintro _ _ _ _ ⟨i, rfl, rfl, rfl, rfl⟩
  exact (div_sq_le_iff hm).mp (h i)

end Diagram
end StatMech.Tiles
