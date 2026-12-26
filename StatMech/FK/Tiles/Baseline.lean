module

public import StatMech.FK.Tiles.MixedDifference

/-!
# The common baseline of a mixed difference

Wall data and the charges at distant points agree in all eight terms. This removes the common
baseline premise for a wall contribution plus a sum over point charges.

For cuts, conservation of the point contribution requires compatible strings. The cut inequality in
`Diagram.Inputs` quantifies over arbitrary clear diagrams. A constant current on one side of a cut
shows the restriction this puts on a separated baseline.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable (F : (Flag M → Bool) → (Flag M → ℝ) → (Flag M → Bool) → ℝ) (G : ℝ → ℝ)

/-- The logarithmic baseline with wall cost `F` and point cost `G` at the original charge sign. -/
def baseline (D : Diagram M) : ℝ :=
  F D.wall D.base D.high + ∑ w with D.Point w, G |D.charge w|

/-- The eight terms have the original wall data and the same distant points and charges. -/
theorem Geometry.baseline_stencil {lam : ℝ} {J r : ℕ} {D : Diagram M} {v : Tile M} {l m : List ℤ}
    {a : Fin 2 → ℤ} {b : ℤ} {f g : Flag M} (hg : Geometry lam J r D v l m a b f g)
    (p : ℂ × Diagram M) (hp : p ∈ D.stencilTerms lam v l m a b) :
    baseline F G p.2 = baseline F G D := by
  simp only [stencilTerms, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
  have pt := (hg.left e i).term_point (lam := lam) hg.regular hg.source (hg.right j)
  refine congrArg (F D.wall D.base D.high + ·)
    (sum_congr (filter_congr fun w _ ↦ (pt w).1) fun w hw ↦ ?_)
  exact congrArg (fun x ↦ G |x|) ((pt w).2 (mem_filter.1 hw).2)

/-- The mixed-difference estimate with a wall and point baseline. The hypotheses in `Inputs`,
including the cut inequality and the normalisation, still have to be supplied. -/
theorem stencil_le_of_baseline {lam c₀ A : ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hc₀ : 0 < c₀)
    (hA : 0 ≤ A) (J : ℕ) : ∃ δ > 0, ∀ K : ℝ, ∃ C : ℝ, ∀ (M n r : ℕ) [NeZero M] (D : Diagram M)
      (v : Tile M) (l m : List ℤ) (a : Fin 2 → ℤ) (b : ℤ) (f g : Flag M)
      (Ext : Comb M → ℝ → Comb M → Comb M → Prop) (P Q : ℝ) (G : ℝ → ℝ)
      (F : (Flag M → Bool) → (Flag M → ℝ) → (Flag M → Bool) → ℝ) (B : ℝ),
      2 ≤ n → Geometry lam J r D v l m a b f g →
      Inputs lam c₀ A δ K J n r D (D.stencilTerms lam v l m a b) Ext P Q G (baseline F G) B →
      ‖D.stencil lam v l m a b‖ ≤
        C * (n : ℝ) ^ (-2 - c₀ / 4) * B * ‖(empty M).value lam‖ := by
  obtain ⟨δ, hδ, h⟩ := stencil_le_of_geometry h₀ h₁ hc₀ hA J
  refine ⟨δ, hδ, fun K ↦ ?_⟩
  obtain ⟨C, h⟩ := h K
  exact ⟨C, fun M n r _ D v l m a b f g Ext P Q G F B hn hg ↦
    h M n r D v l m a b f g Ext P Q G (baseline F G) B hn hg (hg.baseline_stencil F G)⟩

/-! ### Compatible cuts -/

/-- The point part of the baseline is conserved across a cut when the original joins are regular,
clear, and agree near the cut. In particular the strings match across each join. -/
theorem baseline_cut_of_agree {r : ℕ} {axis : Bool} {k : ZMod M} {A₁ A₂ B₁ B₂ : Diagram M}
    (h₁ : (join axis k A₁ B₁).Regular r) (h₂ : (join axis k A₂ B₂).Regular r)
    (c₁ : (join axis k A₁ B₁).Clear r axis k) (c₂ : (join axis k A₂ B₂).Clear r axis k)
    (ha : (join axis k A₁ B₁).Agree r axis k (join axis k A₂ B₂)) :
    baseline 0 G (join axis k A₁ (A₂.reflect axis k)) +
      baseline 0 G (join axis k (B₁.reflect axis k) B₂) =
    baseline 0 G (join axis k A₁ B₁) + baseline 0 G (join axis k A₂ B₂) := by
  have hb : (join axis k A₂ B₂).Agree r axis k (join axis k A₁ B₁) :=
    ⟨ha.1.symm, ha.2.1.symm, ha.2.2.1.symm, fun f g hg hn ↦ (ha.2.2.2 f g hg hn).symm⟩
  have left := (total_join_reflect (lam := 0) (g := fun _ ↦ 0) (h := fun x ↦ G |x|)
    h₁ h₂ c₁ c₂ ha).1
  have right := (total_join_reflect (lam := 0) (g := fun _ ↦ 0) (h := fun x ↦ G |x|)
    h₂ h₁ c₂ c₁ hb).2
  rw [join_join_left, (join_reflect_congr h₁.even _ _ _).1] at left
  rw [join_join_right, (join_reflect_congr h₁.even _ _ _).2] at right
  simp only [abs_neg] at left right
  have e (D : Diagram M) : baseline 0 G D = D.total 0 (fun _ ↦ 0) (fun x ↦ G |x|) := by
    simp [baseline, total]
  simp only [e, left, right]
  rw [total_eq_add axis k, total_eq_add axis k]
  ring

/-! ### A transverse current -/

/-- A horizontal string of angle `t` running all the way around every row of the torus. -/
private def current (M : ℕ) (t : ℝ) : Diagram M :=
  { empty M with string := fun f ↦ ![0, t, 0, -t] f.2 }

omit [NeZero M] in
private theorem current_clear (r : ℕ) (t : ℝ) : (current M t).Clear r false 0 where
  string f hf := by
    obtain ⟨v, d⟩ := f
    fin_cases d <;> simp [current, OnCut, Half, opp, move, dir] at hf ⊢
  flag _ _ _ _ := ⟨rfl, rfl⟩
  point v _ _ _ hv := hv.1 (by simp [current, charge, Fin.sum_univ_four, sideAt])

omit [NeZero M] in
private theorem current_reflect (t : ℝ) : (current M t).reflect false 0 = current M t := by
  simp only [reflect, current, empty, Option.map_none]
  congr 1
  funext f
  obtain ⟨v, d⟩ := f
  fin_cases d <;> rfl

omit [NeZero M] in
private theorem current_self (t : ℝ) :
    join false 0 (current M t) (current M t) = current M t := by
  simp [join]

private theorem baseline_current (t : ℝ) :
    baseline F G (current M t) = F (fun _ ↦ false) 0 (fun _ ↦ false) := by
  simp [baseline, Point, current, empty, charge, Fin.sum_univ_four, sideAt]

private theorem current_join_charge (hM : 2 ≤ M) (t : ℝ) (v : Tile M) :
    (join false 0 (current M t) (current M 0)).charge v =
      if v.1 = 0 then t else if v.1 = ↑(M / 2) then -t else 0 := by
  have h₁ : (1 : ZMod M).val = 1 := ZMod.val_one'' (by omega)
  have hh : ((M / 2 : ℕ) : ZMod M).val = M / 2 := ZMod.val_natCast_of_lt (by omega)
  simp [charge, Fin.sum_univ_four, current, join, sideAt, Half]
  by_cases hz : v.1 = 0
  · have hn : (1 : ZMod M) ≠ 0 := fun e ↦ by rw [e, ZMod.val_zero] at h₁; contradiction
    simp [hz, ZMod.neg_val, hn, h₁, show 0 < M / 2 by omega, show ¬M - 1 < M / 2 by omega]
  have hv := ZMod.val_pos.mpr hz
  simp only [ZMod.val_sub (a := v.1) (b := 1) (by omega), h₁, ite_eq_right hz, ite_self, add_zero]
  by_cases he : v.1 = ↑(M / 2)
  · simp [he, hh, show M / 2 - 1 < M / 2 by omega]
  have hne : v.1.val ≠ M / 2 := fun h ↦ he (ZMod.val_injective _ (h.trans hh.symm))
  by_cases h : v.1.val < M / 2
  · simp [h, he, show v.1.val - 1 < M / 2 by omega]
  simp [h, he, show ¬v.1.val - 1 < M / 2 by omega]

private theorem baseline_current_join (hM : 2 ≤ M) (t : ℝ) (ht : t ≠ 0) :
    baseline F G (join false 0 (current M t) (current M 0)) =
      F (fun _ ↦ false) 0 (fun _ ↦ false) + 2 * M * G |t| := by
  let E := join false 0 (current M t) (current M 0)
  have h : ((M / 2 : ℕ) : ZMod M) ≠ 0 := by
    rw [Ne, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt (by omega)]
    omega
  have hs : ∀ v : Tile M, (if E.Point v then G |E.charge v| else 0) =
      (if v.1 = 0 then G |t| else 0) + (if v.1 = ↑(M / 2) then G |t| else 0) := by
    intro v
    have hp : E.Point v ↔ E.charge v ≠ 0 := by simp [Point, E, join, current, empty]
    rw [hp, current_join_charge hM]
    by_cases hz : v.1 = 0
    · simp [hz, h.symm, ht]
    by_cases hh : v.1 = ↑(M / 2)
    · simp [hh, h, ht]
    simp [hz, hh]
  change F E.wall E.base E.high + (∑ v with E.Point v, G |E.charge v|) = _
  rw [sum_filter, sum_congr rfl (fun v _ ↦ hs v)]
  congr 1
  · simp [E, join, current, empty]; rfl
  have col (a : ZMod M) : (∑ v : Tile M, if v.1 = a then G |t| else 0) = M * G |t| := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp [ZMod.card]
  rw [sum_add_distrib, col, col]
  ring

variable {F G}

/-- The unrestricted cut inequality forces point costs to be small, independently of the wall
cost. A vertical cut joining rows with transverse current `t` to rows with zero current creates
two columns of charged points. Both inputs to this join are clear for every radius. -/
theorem baseline_cut_forces_point_bound {K : ℝ} {r : ℕ} (hM : 2 ≤ M)
    (hc : ∀ axis k, ∀ A₁ A₂ B₁ B₂ : Diagram M,
      (∀ D ∈ [A₁, A₂, B₁, B₂], D.Clear r axis k) →
      baseline F G (join axis k A₁ (A₂.reflect axis k)) +
        baseline F G (join axis k (B₁.reflect axis k) B₂) ≤
      baseline F G (join axis k A₁ B₁) + baseline F G (join axis k A₂ B₂) + K)
    (t : ℝ) (ht : t ≠ 0) : 4 * M * |(G |t|)| ≤ K := by
  have h (a b c d : ℝ) := hc false 0 (current M a) (current M b) (current M c) (current M d)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro D (rfl | rfl | rfl | rfl) <;> exact current_clear ..)
  have hu := h t 0 t 0
  have hl := h t t 0 0
  simp only [current_reflect, current_self, baseline_current, baseline_current_join F G hM t ht]
    at hu hl
  rw [← abs_of_nonneg (show (0 : ℝ) ≤ 4 * M by positivity), ← abs_mul, abs_le]
  constructor <;> linarith

end Diagram
end StatMech.Tiles
