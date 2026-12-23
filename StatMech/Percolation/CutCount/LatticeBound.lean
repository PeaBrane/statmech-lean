module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import StatMech.Percolation.CutCount.LatticeCube
public import StatMech.Percolation.CutCount.LatticeEntropy

/-!
# The spanning tree inequality for subgraphs of `ℤ^d`

Every finite connected subgraph of `ℤ^d` with `b` independent cycles has at least `exp (κ b)`
spanning trees, where `κ = h_d / (d - 1)`. Otherwise some space of cycles has negative energy
`log (gram U) - κ dim U`. Take one of least dimension. By submodularity its images inside a cube of
side `m` span a space whose energy is at most a negative constant times its dimension, which is of
order `m^d`. The covolume bounds for spaces determined by `j` directions, and for `j = d - 1` the
number of spanning trees of the cube, contradict this for large `m`.

The facts about the cycle space of a finite connected subgraph and the growth of the number of
spanning trees of a cube enter as hypotheses.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount

variable {d : ℕ}

namespace LatticeBound
open LatticeSubmodular LatticeInvariant LatticeSymmetry LatticeRank LatticeGram LatticeCube
  LatticeEntropy

/-! ### Limits -/

/-- The fraction of a cube of side `m` that a cube of side `m - D` fills. -/
def fill (d D m : ℕ) : ℝ := ((m - D : ℕ) : ℝ) ^ d / (m : ℝ) ^ d

theorem fill_eq {D m : ℕ} (hm : 1 ≤ m) (hD : D ≤ m) : fill d D m = (1 - D / m) ^ d := by
  have : (m : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [fill, Nat.cast_sub hD, ← div_pow, sub_div, div_self this]

theorem tendsto_fill (d D : ℕ) : Tendsto (fill d D) atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ ↦ (1 - (D : ℝ) / m) ^ d) atTop (𝓝 ((1 - 0) ^ d)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (D : ℝ)).const_sub 1).pow d
  rw [sub_zero, one_pow] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop D] with m hm hD
  exact (fill_eq hm hD).symm

/-- The part of the cube near its boundary is small even against logarithms. -/
theorem tendsto_boundary (hd : 1 ≤ d) (D : ℕ) :
    Tendsto (fun m : ℕ ↦ (1 - fill d D m) * log (d * (m : ℝ) ^ d)) atTop (𝓝 0) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : Tendsto (fun m : ℕ ↦ log m / m) atTop (𝓝 0) := by
    have := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun m : ℕ ↦ d * D * (log d / m + d * (log m / m))) atTop (𝓝 0) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (log d)).add (h1.const_mul (d : ℝ))).const_mul
      ((d : ℝ) * D)
    simpa using this
  refine squeeze_zero' ?_ ?_ h2
  all_goals
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop D] with m hm hD
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hD1 : (D : ℝ) ≤ m := by exact_mod_cast hD
    have hq : (D : ℝ) / m ≤ 1 := (div_le_one (by linarith)).mpr hD1
    have hq0 : (0 : ℝ) ≤ D / m := by positivity
    have hlog : 0 ≤ log (d * (m : ℝ) ^ d) :=
      log_nonneg (one_le_mul_of_one_le_of_one_le hd1 (one_le_pow₀ hm1))
    rw [fill_eq hm hD]
  · exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))) hlog
  · have h3 := one_add_mul_le_pow (a := -((D : ℝ) / m)) (by linarith) d
    rw [← sub_eq_add_neg] at h3
    have h4 : 1 - (1 - (D : ℝ) / m) ^ d ≤ d * (D / m) := by linarith
    refine (mul_le_mul_of_nonneg_right h4 hlog).trans_eq ?_
    rw [log_mul (by linarith) (by positivity), log_pow]
    ring

/-! ### The minimal space -/

/-- The hypotheses on cycle spaces and cubes, as used below. -/
structure Input (d : ℕ) : Prop where
  gram_eq : ∀ m, 1 ≤ m → gram (cycleSpace (cubeGraph d m)) =
    treeCount ((grid d).induce (cube d m))
  span_eq : ∀ m, 1 ≤ m → Submodule.span ℚ (toRat '' {v : Edge d →₀ ℤ |
    (∀ e, v e = 0 ∨ v e = 1 ∨ v e = -1) ∧ toRat v ∈ cycleSpace (cubeGraph d m)}) =
      cycleSpace (cubeGraph d m)
  tendsto : Tendsto (fun n : ℕ ↦
    log (treeCount ((grid d).induce (cube d n))) / (n : ℝ) ^ d) atTop (𝓝 (entropy d))

theorem entropy_nonneg (h : Tendsto (fun n : ℕ ↦
    log (treeCount ((grid d).induce (cube d n))) / (n : ℝ) ^ d) atTop (𝓝 (entropy d))) :
    0 ≤ entropy d :=
  ge_of_tendsto' h fun _ ↦ div_nonneg (log_natCast_nonneg _) (by positivity)

theorem slope_mul (hd : 2 ≤ d) : slope d * (d - 1) = entropy d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [slope, div_mul_cancel₀]
  linarith

theorem slope_nonneg (hd : 2 ≤ d) (h : 0 ≤ entropy d) : 0 ≤ slope d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_nonneg h (by linarith)

/-- What a space of least dimension among those of negative energy provides: spaces `V m` in the
cube of side `m`, of energy at most `-η` per dimension, that almost fill `j` directions. -/
theorem exists_family {κ : ℝ} {U : Submodule ℚ (Edge d →₀ ℚ)} [FiniteDimensional ℚ U]
    (hU : U ≤ cycles d) (hneg : energy κ U < 0) :
    ∃ η > 0, ∃ j D : ℕ, 1 ≤ j ∧ j + 1 ≤ d ∧ ∃ V : ℕ → Submodule ℚ (Edge d →₀ ℚ), ∀ m,
      V m ≤ cycleSpace (cubeGraph d m) ∧ energy κ (V m) ≤ -η * Module.finrank ℚ (V m) ∧
      (∀ J : Finset (Fin d), #J = j → Determined (V m) J) ∧
      j * (m - D) ^ d ≤ Module.finrank ℚ (V m) := by
  classical
  let P : ℕ → Prop := fun r ↦ ∃ W ≤ cycles d, FiniteDimensional ℚ W ∧
    Module.finrank ℚ W = r ∧ energy κ W < 0
  have hex : ∃ r, P r := ⟨_, U, hU, ‹_›, rfl, hneg⟩
  obtain ⟨W, hW, hfd, hr, hWn⟩ := Nat.find_spec hex
  set r := Nat.find hex
  have hmin (V : Submodule ℚ (Edge d →₀ ℚ)) (hV : V < W) : 0 ≤ energy κ V := by
    by_contra! h
    have := Submodule.finiteDimensional_of_le hV.le
    refine Nat.find_min hex ?_ ⟨V, hV.le.trans hW, this, rfl, h⟩
    change _ < r
    rw [← hr]
    exact Submodule.finrank_lt_finrank_of_lt hV
  have hW0 : W ≠ ⊥ := by
    rintro rfl
    rw [energy_bot] at hWn
    exact lt_irrefl _ hWn
  have hr0 : (0 : ℝ) < r := by
    rw [← hr]
    exact_mod_cast Submodule.one_le_finrank_iff.mpr hW0
  obtain ⟨j, hj1, hj2, hjd, C, hC⟩ := exists_rank hW0 hW
  obtain ⟨N, hN⟩ := exists_bound W
  refine ⟨-energy κ W / r, div_pos (by linarith) hr0, j, 2 * N + 1 + C, hj1, hj2,
    fun m ↦ part W N (m - N - 1), fun m ↦ ⟨part_le_cube hW hN m, ?_, fun J hJ ↦
      (hjd J hJ).mono (part_le_hull W _ _), ?_⟩⟩
  · have h := energy_sup_le (κ := κ) (c := -energy κ W) (r := r) (fun p ↦ image (move p) W)
      (fun p ↦ by rw [finrank_image, hr]) (fun p ↦ by rw [energy_image, neg_neg]) (by linarith)
      (fun p V hV ↦ by
        have := Submodule.finiteDimensional_of_le hV.le
        rw [← energy_image κ (move p).symm V]
        refine hmin _ (lt_of_le_of_ne ?_ fun h ↦ hV.ne ?_)
        · have h1 := image_mono (move p).symm hV.le
          rwa [LatticeSubmodular.image_image, Equiv.self_trans_symm, image_refl] at h1
        · rw [← h, LatticeSubmodular.image_image, Equiv.symm_trans_self, image_refl])
      (box d N (m - N - 1) ×ˢ univ)
    rw [neg_div, neg_neg, div_mul_eq_mul_div, le_div_iff₀ hr0, mul_comm]
    rwa [neg_neg] at h
  · have h := hC N (m - N - 1)
    have e : ((m : ℤ) - N - 1 - N - C).toNat = m - (2 * N + 1 + C) := by omega
    rwa [e] at h

/-- Every finite-dimensional space of cycles has nonnegative energy. -/
theorem energy_nonneg (hd : 2 ≤ d) (hin : Input d) (U : Submodule ℚ (Edge d →₀ ℚ))
    [FiniteDimensional ℚ U] (hU : U ≤ cycles d) : 0 ≤ energy (slope d) U := by
  by_contra! hneg
  obtain ⟨η, hη, j, D, hj1, hj2, V, hV⟩ := exists_family hU hneg
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hκ := slope_nonneg hd (entropy_nonneg hin.tendsto)
  have hκle : slope d ≤ log (2 * d) / (d - 1) :=
    div_le_div_of_nonneg_right (entropy_le hd) (by linarith)
  have hfd (m : ℕ) : FiniteDimensional ℚ (cycleSpace (cubeGraph d m)) :=
    finiteDimensional_cycleSpace (finite_verts m)
  have hfdV (m : ℕ) : FiniteDimensional ℚ (V m) := Submodule.finiteDimensional_of_le (hV m).1
  have hsupp (m : ℕ) : SupportedOn (V m) (box d 0 m) :=
    fun f hf ↦ supportedOn_cube m f ((hV m).1 hf)
  have hcard (m : ℕ) : (#(box d 0 m) : ℝ) = (m : ℝ) ^ d := by
    rw [card_box]
    simp
  have hgrow (m : ℕ) : log (gram (V m)) ≤ (slope d - η) * Module.finrank ℚ (V m) := by
    have := (hV m).2.1
    rw [energy] at this
    linarith
  have hlow (m : ℕ) : j * ((m - D : ℕ) : ℝ) ^ d ≤ Module.finrank ℚ (V m) := by
    exact_mod_cast (hV m).2.2.2
  have hup (m : ℕ) : (Module.finrank ℚ (V m) : ℝ) ≤ j * (m : ℝ) ^ d := by
    obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d))) (n := j)
      (by simpa using (by omega : j ≤ d))
    have h := finrank_le (hsupp m) ((hV m).2.2.1 J hJ)
    rw [hJ] at h
    rw [← hcard]
    exact_mod_cast h
  by_cases hj : j + 1 = d
  · -- The spaces almost fill the cycle space of the cube.
    have hjd : (j : ℝ) = d - 1 := by
      have : ((j + 1 : ℕ) : ℝ) = d := by exact_mod_cast hj
      push_cast at this
      linarith
    have key : ∀ᶠ m : ℕ in atTop, log (treeCount ((grid d).induce (cube d m))) / (m : ℝ) ^ d ≤
        entropy d - η * j * fill d D m + j * ((1 - fill d D m) * log (d * (m : ℝ) ^ d)) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hM : (0 : ℝ) < (m : ℝ) ^ d := by positivity
      set Z := cycleSpace (cubeGraph d m) with hZ
      set k := Module.finrank ℚ Z - Module.finrank ℚ (V m) with hk
      have hB : (1 : ℝ) ≤ d * (m : ℝ) ^ d :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hm1)
      have h1 := gram_le_of_span (Z := Z) hB (fun w hw ↦ by
          exact_mod_cast gramDet_le hw.1 hw.2) (hin.span_eq m hm) k (V m) (hV m).1 (by omega)
      have h2 : log (gram Z) ≤ log (gram (V m)) + k * log (d * (m : ℝ) ^ d) := by
        have := log_le_log (gram_pos Z) h1
        rwa [log_mul (gram_pos _).ne' (by positivity), log_pow] at this
      have h3 : (Module.finrank ℚ Z : ℝ) ≤ j * (m : ℝ) ^ d := by
        obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d))) (n := j)
          (by simpa using (by omega : j ≤ d))
        have h := finrank_le (supportedOn_cube m)
          ((determined_cycles (hJ.trans (by omega))).mono (cycleSpace_le (cubeGraph d m)))
        rw [hJ] at h
        rw [← hcard]
        exact_mod_cast h
      have h4 : (k : ℝ) ≤ j * (m : ℝ) ^ d - j * ((m - D : ℕ) : ℝ) ^ d := by
        have h5 : (k : ℝ) = Module.finrank ℚ Z - Module.finrank ℚ (V m) := by
          rw [hk, Nat.cast_sub (Submodule.finrank_mono (hV m).1)]
        have := hlow m
        linarith
      have h5 : slope d * Module.finrank ℚ (V m) ≤ slope d * (j * (m : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left (hup m) hκ
      have h6 : slope d * (j * (m : ℝ) ^ d) = entropy d * (m : ℝ) ^ d := by
        rw [hjd, ← mul_assoc, slope_mul hd]
      have h7 := mul_le_mul_of_nonneg_left (hlow m) hη.le
      have h8 := mul_le_mul_of_nonneg_right h4 (log_nonneg hB)
      have h9 : fill d D m * (m : ℝ) ^ d = ((m - D : ℕ) : ℝ) ^ d := by
        rw [fill, div_mul_cancel₀ _ hM.ne']
      rw [← hin.gram_eq m hm, div_le_iff₀ hM]
      have h10 := hgrow m
      calc log (gram Z) ≤ entropy d * (m : ℝ) ^ d - η * (j * ((m - D : ℕ) : ℝ) ^ d) +
            (j * (m : ℝ) ^ d - j * ((m - D : ℕ) : ℝ) ^ d) * log (d * (m : ℝ) ^ d) := by linarith
        _ = _ := by rw [← h9]; ring
    have hlim : Tendsto (fun m : ℕ ↦ entropy d - η * j * fill d D m +
        j * ((1 - fill d D m) * log (d * (m : ℝ) ^ d))) atTop
        (𝓝 (entropy d - η * j * 1 + j * 0)) :=
      (((tendsto_fill d D).const_mul _).const_sub _).add
        ((tendsto_boundary (by omega) D).const_mul _)
    have h := le_of_tendsto_of_tendsto hin.tendsto hlim key
    nlinarith
  by_cases hj' : j = 1
  · -- One direction determines the elements.
    have h1 := primal (hsupp (D + 1)) hj1 (by omega) (hV (D + 1)).2.2.1
    have h2 := hgrow (D + 1)
    have h3 := hlow (D + 1)
    have h4 := hκle.trans (primal_scalar (by omega))
    rw [Nat.add_sub_cancel_left, Nat.cast_one, one_pow, mul_one] at h3
    rw [hj', Nat.cast_one, div_one] at h1
    nlinarith
  · -- Between two and `d - 2` directions are needed.
    have hjc : j + (d - j) = d := by omega
    have hs : j * slope d ≤ (d - j : ℕ) * log (d / (d - j : ℕ)) :=
      (mul_le_mul_of_nonneg_left hκle (by linarith)).trans
        (dual_scalar hj1 (by omega) hjc (by omega))
    have key : ∀ᶠ m : ℕ in atTop, η * fill d D m ≤ 1 - fill d D m := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hM : (0 : ℝ) < (m : ℝ) ^ d := by positivity
      have h1 := dual (hsupp m) (by omega) hjc (hV m).2.2.1
      rw [hcard] at h1
      have h2 := hgrow m
      have h3 := mul_le_mul_of_nonneg_left hs hM.le
      have h4 := mul_le_mul_of_nonneg_left (hup m) hκ
      have h5 := mul_le_mul_of_nonneg_left (hlow m) hη.le
      have h6 := hlow m
      have h9 : fill d D m * (m : ℝ) ^ d = ((m - D : ℕ) : ℝ) ^ d := by
        rw [fill, div_mul_cancel₀ _ hM.ne']
      have h10 : η * (j * ((m - D : ℕ) : ℝ) ^ d) ≤
          j * (m : ℝ) ^ d - j * ((m - D : ℕ) : ℝ) ^ d := by linarith
      rw [← h9] at h10
      have h11 : 0 < j * (m : ℝ) ^ d := by positivity
      refine le_of_mul_le_mul_right ?_ h11
      linarith
    have hf := tendsto_fill d D
    have h := le_of_tendsto_of_tendsto (hf.const_mul η) (hf.const_sub 1) key
    linarith

end LatticeBound

open LatticeBound LatticeCube LatticeSubmodular LatticeSymmetry in
/-- **The spanning tree inequality**, from the covolume, the dimension and short generators of the
cycle spaces of finite connected subgraphs of `ℤ^d` and the growth of the number of spanning trees
of a cube. Every finite connected subgraph with `b` independent cycles has at least `exp (κ_d b)`
spanning trees. -/
theorem treeBound_slope_of (hd : 2 ≤ d)
    (hgram : ∀ H : (grid d).Subgraph, H.verts.Finite → H.Connected →
      gram (cycleSpace H) = treeCount H.coe)
    (hrank : ∀ H : (grid d).Subgraph, H.verts.Finite → H.Connected →
      Module.finrank ℚ (cycleSpace H) + H.verts.ncard = H.edgeSet.ncard + 1)
    (hspan : ∀ H : (grid d).Subgraph, H.verts.Finite → H.Connected →
      Submodule.span ℚ {f | ∃ v : Edge d →₀ ℤ, (∀ e, v e = 0 ∨ v e = 1 ∨ v e = -1) ∧
        toRat v = f ∧ f ∈ cycleSpace H} = cycleSpace H)
    (hcube : Tendsto (fun n : ℕ ↦
      log (treeCount ((grid d).induce (cube d n))) / (n : ℝ) ^ d) atTop (𝓝 (entropy d))) :
    TreeBound d (slope d) := by
  have hin : Input d := by
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, hcube⟩
    · rw [hgram _ (finite_verts m) (connected m hm), treeCount_cube]
    · rw [← hspan _ (finite_verts m) (connected m hm)]
      congr 1
      ext f
      constructor
      · rintro ⟨v, ⟨hv, hm⟩, rfl⟩
        rw [hspan _ (finite_verts m) (connected m ‹_›)] at hm
        exact ⟨v, hv, rfl, hm⟩
      · rintro ⟨v, hv, rfl, hm⟩
        refine ⟨v, ⟨hv, ?_⟩, rfl⟩
        rwa [hspan _ (finite_verts m) (connected m ‹_›)]
  intro H hf hH
  have := finiteDimensional_cycleSpace hf
  have h1 := energy_nonneg hd hin (cycleSpace H) (cycleSpace_le H)
  have h2 : (Module.finrank ℚ (cycleSpace H) : ℝ) = H.edgeSet.ncard + 1 - H.verts.ncard := by
    have : ((Module.finrank ℚ (cycleSpace H) + H.verts.ncard : ℕ) : ℝ) =
        (H.edgeSet.ncard + 1 : ℕ) := by exact_mod_cast hrank H hf hH
    push_cast at this
    linarith
  rw [energy, hgram H hf hH, h2] at h1
  have h3 : (0 : ℝ) < treeCount H.coe := by
    rw [← hgram H hf hH]
    exact gram_pos _
  rw [← le_log_iff_exp_le h3]
  linarith

open LatticeBound LatticeCube in
/-- The constant in the spanning tree inequality is optimal, from the growth of the number of
spanning trees of a cube. -/
theorem TreeBound.le_slope_of (hd : 2 ≤ d) {κ : ℝ} (h : TreeBound d κ)
    (hcube : Tendsto (fun n : ℕ ↦
      log (treeCount ((grid d).induce (cube d n))) / (n : ℝ) ^ d) atTop (𝓝 (entropy d))) :
    κ ≤ slope d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hκ : κ ≤ 0
  · exact hκ.trans (slope_nonneg hd (entropy_nonneg hcube))
  push Not at hκ
  have key : ∀ᶠ m : ℕ in atTop, κ * (d * fill d 1 m - 1) ≤
      log (treeCount ((grid d).induce (cube d m))) / (m : ℝ) ^ d := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hM : (0 : ℝ) < (m : ℝ) ^ d := by positivity
    have h1 := h (cubeGraph d m) (finite_verts m) (connected m hm)
    rw [treeCount_cube, ncard_verts] at h1
    have h2 := (le_log_iff_exp_le ((exp_pos _).trans_le h1)).mpr h1
    have h3 : (((m - 1 : ℕ) : ℝ) ^ d * d) ≤ (cubeGraph d m).edgeSet.ncard := by
      exact_mod_cast le_ncard_edgeSet m
    have h9 : fill d 1 m * (m : ℝ) ^ d = ((m - 1 : ℕ) : ℝ) ^ d := by
      rw [fill, div_mul_cancel₀ _ hM.ne']
    rw [le_div_iff₀ hM]
    refine le_trans ?_ h2
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    push_cast
    rw [← h9] at h3
    linarith
  have h1 := le_of_tendsto_of_tendsto
    ((((tendsto_fill d 1).const_mul (d : ℝ)).sub_const 1).const_mul κ) hcube key
  rw [mul_one, ← slope_mul hd] at h1
  exact le_of_mul_le_mul_right h1 (by linarith)

end StatMech.CutCount
