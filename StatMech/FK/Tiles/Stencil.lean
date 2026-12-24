module

public import StatMech.FK.Tiles.LeafMean
public import StatMech.FK.Tiles.SchemeBound
public import StatMech.FK.Tiles.Paths

/-!
# The power saving for mixed differences

* `Diagram.stencil_le`: a mixed difference of two primitives is at most `n ^ (-2 - c₀ / 4)` times
  its normalisation. This is Corollary 2 of
  [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534), for tile diagrams on a torus.

The hypotheses `Inputs` are results of the preprint *Square-lattice FK interfaces and nested loops
for `1 ≤ q < 4`*. They are assumed and not proved. Nothing here proves the loop theorem of the
preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable {lam c₀ A δ K K' : ℝ} {r J n : ℕ} {D D₀ : Diagram M} {N : Comb M} {P Q B : ℝ} {G : ℝ → ℝ}
  {β : Diagram M → ℝ}

/-! ### The constant in the inputs may be increased -/

theorem LeafInputs.mono {cap : Flag M → Flag M} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hK : K ≤ K')
    (h : D.LeafInputs lam r A δ K n cap P Q G β) : D.LeafInputs lam r A δ K' n cap P Q G β where
  indep := by
    have hsin : 0 < sin lam := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
    have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    refine h.indep.trans ?_
    have p₁ : 0 ≤ ∏ f with D.Mark f, D.capMean lam cap
        (fun σ ↦ arcWeight lam (D.drop lam f) ^ D.arcsOver r σ f) :=
      prod_nonneg fun f _ ↦ capMean_nonneg h₀ h₁ cap fun σ ↦ by unfold arcWeight; positivity
    have p₂ : 0 ≤ ∏ v with D.Point v, D.capMean lam cap
        (fun σ ↦ (|cos (lam + D.charge v)| / cos lam) ^ D.loopsAround r σ v) :=
      prod_nonneg fun v _ ↦ capMean_nonneg h₀ h₁ cap fun σ ↦ by positivity
    have p₃ : 0 ≤ D.capMean lam cap (fun σ ↦ (cos lam / sin lam) ^ D.arcsAtTips r σ) :=
      capMean_nonneg h₀ h₁ cap fun σ ↦ by positivity
    gcongr
  large := h.large.trans (exp_le_exp.2 hK)
  mark f hf := (h.mark f hf).trans (exp_le_exp.2 (by linarith))
  point v hv := (h.point v hv).trans (exp_le_exp.2 (by linarith))
  square := h.square.trans (exp_le_exp.2 (by linarith))
  mark_ge f hf := by linarith [h.mark_ge f hf]
  point_ge v hv := by linarith [h.point_ge v hv]
  tips_ge := (exp_le_exp.2 (by linarith)).trans h.tips_ge
  baseline := h.baseline.trans (exp_le_exp.2 (by linarith))

theorem Inputs.nonneg {Ext : Comb M → ℝ → Comb M → Comb M → Prop}
    (h : Inputs lam c₀ A δ K J n r D₀ N Ext P Q G β B) : 0 ≤ B :=
  (pos_of_mul_pos_left ((exp_pos _).trans_le h.normalisation) (exp_pos _).le).le

theorem Inputs.mono {Ext : Comb M → ℝ → Comb M → Comb M → Prop} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hK : K ≤ K') (h : Inputs lam c₀ A δ K J n r D₀ N Ext P Q G β B) :
    Inputs lam c₀ A δ K' J n r D₀ N Ext P Q G β B where
  extract := h.extract
  extract_regular := h.extract_regular
  extract_copies N e N₁ N₂ hx p hp p₁ m₁ p₂ m₂ := by
    obtain ⟨c₁, c₂⟩ := h.extract_copies N e N₁ N₂ hx p hp p₁ m₁ p₂ m₂
    exact ⟨by linarith, c₂⟩
  scheme := by
    obtain ⟨e, L, hS, hL, hJ, he, hl⟩ := h.scheme
    refine ⟨e, L, hS, hL, hJ, by linarith, fun q hq p hp ↦ ?_⟩
    obtain ⟨cap, hc, hi⟩ := hl q hq p hp
    exact ⟨cap, hc, hi.mono h₀ h₁ hK⟩
  baseline_cut axis k A₁ A₂ B₁ B₂ hc := by linarith [h.baseline_cut axis k A₁ A₂ B₁ B₂ hc]
  normalisation := h.normalisation.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 hK) h.nonneg)
  arm := by linarith [h.arm]
  marks := by linarith [h.marks]
  points := by linarith [h.points]

/-! ### The eight terms -/

/-- The marks of a term, by the weights of their arcs. -/
theorem marks_eq (hc : cos lam ≠ 0) (h : #{f | D.Mark f} = 8) (h₁ : D.markCount lam 1 0 = 6)
    (h₂ : D.markCount lam 1 (2 * cos lam) = 2) : D.marks lam =
      Multiset.replicate 6 (1, 0) + Multiset.replicate 2 (1, 2 * cos lam) := by
  have hne : ((1, 0) : ℝ × ℝ) ≠ (1, 2 * cos lam) := fun h ↦
    hc (by simpa using (congrArg Prod.snd h).symm)
  refine (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun p ↦ ?_) ?_).symm
  · rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hp : p = (1, 0)
    · rw [hp, ite_eq_left rfl, ite_eq_right hne.symm, count_marks, h₁]
    · by_cases hp' : p = (1, 2 * cos lam)
      · rw [hp', ite_eq_right hne, ite_eq_left rfl, count_marks, h₂]
      · rw [ite_eq_right (Ne.symm hp), ite_eq_right (Ne.symm hp')]
        exact Nat.zero_le _
  · rw [card_marks, h, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]

omit [NeZero M] in
theorem length_stencilTerms (v : Tile M) (l m : List ℤ) (a : Fin 2 → ℤ) (b : ℤ) :
    (D.stencilTerms lam v l m a b).length = 8 := rfl

omit [NeZero M] in
theorem norm_coeff_stencilTerms {v : Tile M} {l m : List ℤ} {a : Fin 2 → ℤ} {b : ℤ}
    {p : ℂ × Diagram M} (hp : p ∈ D.stencilTerms lam v l m a b) : ‖p.1‖ ≤ 1 := by
  simp only [stencilTerms, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
  simp

/-- The terms of a mixed difference have the same sums over their marks and points. -/
theorem Ready.uniform (hc : cos lam ≠ 0) (hN : ∀ p ∈ N, ‖p.1‖ ≤ 1) (hr : Ready lam J r D₀ N β)
    (g₀ h : ℝ → ℝ) : Uniform lam r (fun x ↦ g₀ (arcWeight lam x)) h N
      (8 * g₀ 1 + ∑ v with D₀.Point v, h (D₀.charge v))
      (6 * g₀ 0 + 2 * g₀ (2 * cos lam) + ∑ v with D₀.Point v, h (-D₀.charge v)) := by
  intro p hp
  obtain ⟨hR, -, h₈, h₆, h₂, hx⟩ := hr.2.2 p hp
  have e₁ := marks_eq hc h₈ h₆ h₂
  have e₂ : p.2.charges = D₀.charges := Multiset.ext.2 fun x ↦ by
    rw [count_charges, count_charges, hx]
  refine ⟨⟨hR, hN p hp⟩, ?_, ?_⟩
  · rw [total_eq_marks, e₁, e₂]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
      Multiset.sum_replicate, nsmul_eq_mul, charges, Multiset.map_map]
    change _ + ∑ v with D₀.Point v, h (D₀.charge v) = _
    push_cast; ring
  · rw [total_neg_eq_marks, e₁, e₂]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
      Multiset.sum_replicate, nsmul_eq_mul, charges, Multiset.map_map]
    change _ + ∑ v with D₀.Point v, h (-D₀.charge v) = _
    push_cast; ring

/-! ### The estimate -/

/-- **The power saving for the mixed difference.** The hypothesis `Ready` on the eight terms is
where the proof uses that differences are taken. For the terms of `twoPaths` it fails as soon as a
marked step is near the mark `p`, and their number grows with the mesh. The constant `C` does not
depend on the mesh, the torus or the diagram. -/
theorem stencil_le {lam c₀ A : ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hc₀ : 0 < c₀) (hA : 0 ≤ A)
    (J : ℕ) : ∃ δ > 0, ∀ K : ℝ, ∃ C : ℝ, ∀ (M n r : ℕ) [NeZero M] (D₀ : Diagram M) (v : Tile M)
      (l m : List ℤ) (a : Fin 2 → ℤ) (b : ℤ) (Ext : Comb M → ℝ → Comb M → Comb M → Prop)
      (P Q : ℝ) (G : ℝ → ℝ) (β : Diagram M → ℝ) (B : ℝ), 2 ≤ n →
      Ready lam J r D₀ (D₀.stencilTerms lam v l m a b) β →
      Inputs lam c₀ A δ K J n r D₀ (D₀.stencilTerms lam v l m a b) Ext P Q G β B →
      ‖D₀.stencil lam v l m a b‖ ≤
        C * (n : ℝ) ^ (-2 - c₀ / 4) * B * ‖(empty M).value lam‖ := by
  have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  set W : ℝ := 1 + (8 + J) * A / 2 + A with hW
  have hW₀ : 0 < W := by positivity
  obtain ⟨δ, hδ₀, hδ₁, hδW⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * W ≤ c₀ / 4 := by
    refine ⟨min 1 (c₀ / (4 * W)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    calc min 1 (c₀ / (4 * W)) * W ≤ c₀ / (4 * W) * W :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hW₀.le
      _ = c₀ / 4 := by field_simp
  refine ⟨δ, hδ₀, fun K₀ ↦ ?_⟩
  set K : ℝ := max K₀ 0 with hK
  have hK₀ : 0 ≤ K := le_max_right _ _
  set R : ℝ := 7 * K + (8 + J) * (K + δ / 2 * K) + δ * K + K * J with hR
  refine ⟨8 ^ 2 ^ J * exp (R + K), ?_⟩
  intro M n r _ D₀ v l m a b Ext P Q G β B hn hr hi
  have hi := hi.mono h₀ h₁ (le_max_left K₀ 0)
  rw [← hK] at hi
  rw [stencil_eq]
  set N := D₀.stencilTerms lam v l m a b with hN
  set ℓ : ℝ := log n with hℓ
  have hℓ₀ : 0 ≤ ℓ := log_natCast_nonneg n
  set η : ℝ := K + δ / 2 * (A * ℓ + K) with hη
  have hη₀ : 0 ≤ η := by positivity
  set g₀ : ℝ → ℝ := fun w ↦ (if w = 0 then P else if w = 1 then 0 else Q) + η with hg₀
  set h : ℝ → ℝ := fun x ↦ G x - G |x| + η with hh
  have hU := hr.uniform hcos.ne' (fun p hp ↦ norm_coeff_stencilTerms hp) g₀ h
  obtain ⟨e, L, hS, hL, hLJ, he, hl⟩ := hi.scheme
  have hZ := norm_value_empty_pos (M := M) h₀ (by linarith [pi_pos])
  set Z := ‖(empty M).value lam‖ with hZ'
  -- The induction over the scheme, with the bound for each leaf.
  have key := hS.norm_value_le (g₀ := g₀) (h := h) (Z := Z) (c := 3 * K + δ * (A * ℓ + K)) h₀ h₁
    hK₀ hZ.le hi.extract hi.extract_regular hi.extract_copies hi.baseline_cut _ _ (β D₀) 8
    (length_stencilTerms ..).le hU (fun p hp ↦ (hr.2.2 p hp).2.1.le) (.inl hL) (by
      intro q hq p hp hreg
      obtain ⟨cap, hc, hli⟩ := hl q hq p hp
      exact hli.norm_value_le h₀ h₁ hreg hc hδ₀ hδ₁ hK₀ hA)
  refine key.trans ?_
  -- The costs.
  set s : ℝ := ∑ v with D₀.Point v, (G (-D₀.charge v) - G (D₀.charge v)) with hs
  set j : ℝ := ((#{v | D₀.Point v} : ℕ) : ℝ) with hj
  have hjJ : j ≤ J := by rw [hj]; exact_mod_cast hr.1
  have p₁ : ∑ v with D₀.Point v, h (D₀.charge v) = j * η := by
    rw [hj, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv ↦ ?_
    simp only [hh, abs_of_pos (hr.2.1 v (mem_filter.1 hv).2), sub_self, zero_add]
  have p₂ : ∑ v with D₀.Point v, h (-D₀.charge v) = s + j * η := by
    rw [hj, ← nsmul_eq_mul, ← sum_const, hs, ← sum_add_distrib]
    refine sum_congr rfl fun v hv ↦ ?_
    simp only [hh, abs_neg, abs_of_pos (hr.2.1 v (mem_filter.1 hv).2)]
  have g₁ : g₀ 1 = η := by simp [hg₀]
  have g₂ : g₀ 0 = P + η := by simp [hg₀]
  have harm := hi.arm
  have hmarks := hi.marks
  have hpoints := hi.points
  rw [← hℓ] at harm hmarks hpoints he
  rw [← hs] at hpoints
  have hcℓ : 0 ≤ c₀ * ℓ := by positivity
  have hδℓ : 0 ≤ δ * ℓ := by positivity
  have g₃ : 3 * P + (g₀ (2 * cos lam) - η) + s / 2 ≤ -c₀ * ℓ + δ * ℓ + 3 * K := by
    simp only [hg₀, add_sub_cancel_right, ite_eq_right (mul_ne_zero two_ne_zero hcos.ne')]
    split_ifs <;> linarith
  have hjη : j * η ≤ J * η := mul_le_mul_of_nonneg_right hjJ hη₀
  have hKL : K * L.length ≤ K * J := mul_le_mul_of_nonneg_left (by exact_mod_cast hLJ) hK₀
  have hexp : e + β D₀ + (8 * g₀ 1 + ∑ v with D₀.Point v, h (D₀.charge v) +
      (6 * g₀ 0 + 2 * g₀ (2 * cos lam) + ∑ v with D₀.Point v, h (-D₀.charge v))) / 2 +
        (3 * K + δ * (A * ℓ + K)) + K * L.length ≤ β D₀ + ℓ * (-2 - c₀ / 4) + R := by
    rw [p₁, p₂, g₁, g₂]
    have hWℓ : δ * W * ℓ ≤ c₀ / 4 * ℓ := mul_le_mul_of_nonneg_right hδW hℓ₀
    have hηe : (8 + J) * η = (8 + J) * (K + δ / 2 * K) + (8 + J) * A / 2 * δ * ℓ := by
      rw [hη]; ring
    have hWe : δ * W * ℓ = δ * ℓ + (8 + J) * A / 2 * δ * ℓ + δ * A * ℓ := by rw [hW]; ring
    rw [hR]
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc Z * ((8 : ℕ) : ℝ) ^ 2 ^ L.length * exp _
      ≤ Z * (8 : ℝ) ^ 2 ^ J * exp (β D₀ + ℓ * (-2 - c₀ / 4) + R) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hZ.le) (exp_le_exp.2 hexp) (exp_pos _).le
          (by positivity)
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) hLJ)
    _ = Z * (8 : ℝ) ^ 2 ^ J * exp R * (n : ℝ) ^ (-2 - c₀ / 4) * exp (β D₀) := by
        rw [exp_add, exp_add, rpow_def_of_pos hnpos]; ring
    _ ≤ Z * (8 : ℝ) ^ 2 ^ J * exp R * (n : ℝ) ^ (-2 - c₀ / 4) * (B * exp K) := by
        refine mul_le_mul_of_nonneg_left hi.normalisation (by positivity)
    _ = _ := by rw [exp_add R K]; ring

end Diagram
end StatMech.Tiles
