module

public import StatMech.Percolation.HalfSpace.Count
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# No trifurcation sets

A random subgraph of a layered graph on `ℤ^k × Y`, `k ≥ 1`, whose law is invariant under horizontal
translations. The heights `Y` are cut infinitely often by disjoint finite sets of bounded size, for
example `ℕ` by single heights and `ℤ` by pairs of heights. If opening a horizontal cube at the
heights in the cuts is uniformly absolutely continuous, then almost surely no finite set is a
trifurcation set. No invariance in `Y` is assumed.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph MeasureTheory StatMech.CMR.BK Filter Topology
open scoped Classical ENNReal

namespace StatMech.HalfSpace

variable {k : ℕ} {Y : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The expected number of events that occur is the sum of their probabilities. -/
theorem integral_card_filter [IsProbabilityMeasure P] {ι : Type*} (S : Finset ι) {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) :
    Integrable (fun ω ↦ ((S.filter fun i ↦ ω ∈ A i).card : ℝ)) P ∧
      ∫ ω, ((S.filter fun i ↦ ω ∈ A i).card : ℝ) ∂P = ∑ i ∈ S, P.real (A i) := by
  have he : (fun ω ↦ ((S.filter fun i ↦ ω ∈ A i).card : ℝ)) =
      fun ω ↦ ∑ i ∈ S, (A i).indicator 1 ω := by
    funext ω
    simp [Set.indicator_apply]
  have hint (i) (_ : i ∈ S) : Integrable ((A i).indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hA i)
  rw [he]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  exact sum_congr rfl fun i _ ↦ integral_indicator_one (hA i)

/-- A bound for the number of events that occur gives the same bound for the sums of their
probabilities. -/
theorem sum_measureReal_le [IsProbabilityMeasure P] {ι ι' : Type*} (S : Finset ι) (S' : Finset ι')
    {A : ι → Set Ω} {B : ι' → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (c d : ℝ) (h : ∀ ω, ((S.filter fun i ↦ ω ∈ A i).card : ℝ) ≤
      c + d * (S'.filter fun i ↦ ω ∈ B i).card) :
    ∑ i ∈ S, P.real (A i) ≤ c + d * ∑ i ∈ S', P.real (B i) := by
  obtain ⟨h₁, e₁⟩ := integral_card_filter (P := P) S hA
  obtain ⟨h₂, e₂⟩ := integral_card_filter (P := P) S' hB
  rw [← e₁, ← e₂]
  calc _ ≤ ∫ ω, (c + d * ((S'.filter fun i ↦ ω ∈ B i).card : ℝ)) ∂P :=
        integral_mono h₁ ((integrable_const c).add (h₂.const_mul d)) h
    _ = _ := by
        rw [integral_add (integrable_const c) (h₂.const_mul d), integral_const_mul]
        simp

/-- Uniform absolute continuity in a linear form. -/
theorem exists_linear_bound [IsProbabilityMeasure P] {ι : Type*} {T : ι → Ω → Ω}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ i B, MeasurableSet B → P B ≤ δ → P (T i ⁻¹' B) ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i B, MeasurableSet B → δ * (P.real (T i ⁻¹' B) - ε) ≤ P.real B := by
  obtain ⟨δ, hδ, hT⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  have hne : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hpos : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' hne
  refine ⟨(min δ 1).toReal, hpos, fun i B hB ↦ ?_⟩
  by_cases hle : P B ≤ δ
  · have hs : P.real (T i ⁻¹' B) ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le (hT i B hB hle)
    exact (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hs)).trans measureReal_nonneg
  · have h₁ : (min δ 1).toReal ≤ P.real B :=
      ENNReal.toReal_mono (measure_ne_top _ _) ((min_le_left _ _).trans (not_le.mp hle).le)
    have h₂ : P.real (T i ⁻¹' B) - ε ≤ 1 := by
      linarith [measureReal_le_one (μ := P) (s := T i ⁻¹' B)]
    exact (mul_le_of_le_one_right hpos.le h₂).trans h₁

/-- The inequality between the counts is violated for large systems. Here `s` is the distance of the
copies, `n` the side of the tiles, `J` the number of cuts, and `q` the size of the system. -/
theorem false_of_counts {k : ℕ} {c s n m d δ ε J : ℝ}
    (hn : 0 < n) (hc : 2 * m * s ^ k ≤ c / 4 * n ^ k) (hε : ε * (m * s ^ k) ≤ c / 4)
    (hδ : 0 < δ) (hJ₀ : 0 ≤ J) (hJ : m * (n * s) ^ k < J * (δ * (c / 2))) (e : ℝ)
    (h : ∀ q : ℕ, 0 < q → J * (δ * ((c * (n * q) ^ k -
        ((n * (s * q + e)) ^ k - (n * (s * q + e) - 2) ^ k) * d -
          2 * ((s * q + e) ^ k * m)) / n ^ k - ε * ((s * q + e) ^ k * m))) ≤
      (n * (s * q + e)) ^ k * m + ((n * (s * q + e) + 2) ^ k - (n * (s * q + e)) ^ k) * d) :
    False := by
  have hlin (a b : ℝ) : Tendsto (fun q : ℕ ↦ (a * q + b) / q) atTop (𝓝 a) := by
    have h := (tendsto_const_nhds (x := a)).add (tendsto_const_div_atTop_nhds_zero_nat b)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have : (q : ℝ) ≠ 0 := by positivity
    field_simp
  have hpow (a b : ℝ) : Tendsto (fun q : ℕ ↦ ((a * q + b) / q) ^ k) atTop (𝓝 (a ^ k)) :=
    (hlin a b).pow k
  have hL : Tendsto (fun q : ℕ ↦ J * (δ * ((c * ((n * q + 0) / q) ^ k -
      (((n * s * q + n * e) / q) ^ k - ((n * s * q + (n * e - 2)) / q) ^ k) * d -
        2 * (((s * q + e) / q) ^ k * m)) / n ^ k - ε * (((s * q + e) / q) ^ k * m)))) atTop
      (𝓝 (J * (δ * ((c * n ^ k - ((n * s) ^ k - (n * s) ^ k) * d - 2 * (s ^ k * m)) / n ^ k -
        ε * (s ^ k * m))))) :=
    ((((((hpow n 0).const_mul c).sub (((hpow _ _).sub (hpow _ _)).mul_const d)).sub
      (((hpow s e).mul_const m).const_mul 2)).div_const _).sub
        (((hpow s e).mul_const m).const_mul ε)).const_mul δ |>.const_mul J
  have hR : Tendsto (fun q : ℕ ↦ ((n * s * q + n * e) / q) ^ k * m +
      (((n * s * q + (n * e + 2)) / q) ^ k - ((n * s * q + n * e) / q) ^ k) * d) atTop
      (𝓝 ((n * s) ^ k * m + ((n * s) ^ k - (n * s) ^ k) * d)) :=
    ((hpow _ _).mul_const m).add (((hpow _ _).sub (hpow _ _)).mul_const d)
  have hle := le_of_tendsto_of_tendsto hL hR <| by
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h := div_le_div_of_nonneg_right (h q hq) (pow_pos hq' k).le
    simp only [div_pow]
    convert h using 1
    · rw [show n * s * q + n * e = n * (s * q + e) by ring,
        show n * s * q + (n * e - 2) = n * (s * q + e) - 2 by ring, add_zero]
      field_simp
    · rw [show n * s * q + n * e = n * (s * q + e) by ring,
        show n * s * q + (n * e + 2) = n * (s * q + e) + 2 by ring]
      field_simp
  have hnk : 0 < n ^ k := pow_pos hn k
  have h₁ : c / 2 ≤ (c * n ^ k - ((n * s) ^ k - (n * s) ^ k) * d - 2 * (s ^ k * m)) / n ^ k -
      ε * (s ^ k * m) := by
    have : 3 * c / 4 ≤ (c * n ^ k - ((n * s) ^ k - (n * s) ^ k) * d - 2 * (s ^ k * m)) / n ^ k := by
      rw [le_div_iff₀ hnk]
      nlinarith
    linarith
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hδ.le) hJ₀
  have h₃ : (n * s) ^ k * m + ((n * s) ^ k - (n * s) ^ k) * d = m * (n * s) ^ k := by ring
  linarith

section Main

variable {H : SimpleGraph ((Fin k → ℤ) × Y)}
  {G : Ω → SimpleGraph ((Fin k → ℤ) × Y)} {τ : (Fin k → ℤ) → Ω → Ω}

omit [MeasurableSpace Ω] in
/-- A horizontal translation of the graph is a translation of the sample. -/
theorem comap_slide (hG : ∀ v ω x y, (G (τ v ω)).Adj x y ↔ (G ω).Adj (slide v x) (slide v y))
    (v : Fin k → ℤ) (ω : Ω) : G (τ v ω) = (G ω).comap (slide v) := by
  ext x y
  exact hG v ω x y

/-- The probability that a translate of `F` is a trifurcation set does not depend on the
translation. -/
theorem measureReal_trifurcation_slide [Countable Y]
    (hm : ∀ x y, MeasurableSet {ω | (G ω).Adj x y}) (hτ : ∀ v, MeasurePreserving (τ v) P P)
    (hG : ∀ v ω x y, (G (τ v ω)).Adj x y ↔ (G ω).Adj (slide v x) (slide v y))
    (F : Finset ((Fin k → ℤ) × Y)) (v : Fin k → ℤ) :
    P.real {ω | Trifurcation (G ω) (F.map (slide v).toEmbedding)} =
      P.real {ω | Trifurcation (G ω) F} := by
  rw [← (hτ v).measureReal_preimage (measurableSet_trifurcation hm F).nullMeasurableSet]
  congr 1
  ext ω
  exact ((comap_slide hG v ω).symm ▸ trifurcation_comap (G := G ω) (slide v)).symm

/-- If a tile meets three infinite pieces outside `W`, then it can be opened, and it becomes a
trifurcation set outside `W`. -/
theorem trifurcation_tile_ge [IsProbabilityMeasure P] [Countable Y] [H.LocallyFinite]
    (hle : ∀ ω, G ω ≤ H)
    (hm : ∀ x y, MeasurableSet {ω | (G ω).Adj x y}) (hτ : ∀ v, MeasurePreserving (τ v) P P)
    (hG : ∀ v ω x y, (G (τ v ω)).Adj x y ↔ (G ω).Adj (slide v x) (slide v y)) {n : ℕ} {h : Y}
    {T : Ω → Ω} (hmono : ∀ ω, G ω ≤ G (T ω))
    (hext : ∀ ω, exterior (G (T ω)) (layer k n h) = exterior (G ω) (layer k n h))
    (hconn : ∀ ω, ConnectedInside (G (T ω)) (layer k n h)) {δ ε : ℝ} (hδ : 0 < δ)
    (hT : ∀ B, MeasurableSet B → δ * (P.real (T ⁻¹' B) - ε) ≤ P.real B)
    {W : Finset ((Fin k → ℤ) × Y)} (hW : ∀ x ∈ W, x.2 ≠ h) (b : Fin k → ℤ) :
    δ * (P.real {ω | MeetsThree (exterior (G ω) W) (tile n b h)} - ε) ≤
      P.real {ω | Trifurcation (exterior (G ω) W) (tile n b h)} := by
  set v : Fin k → ℤ := (n : ℤ) • b with hv
  obtain ⟨W', rfl⟩ : ∃ W', W = W'.map (slide v).toEmbedding :=
    ⟨W.map (slide v).symm.toEmbedding, by ext; simp⟩
  have hmW := fun x y ↦ measurableSet_exterior_adj (G := G) (B := W') (fun x y _ _ ↦ hm x y) x y
  have he (ω) : exterior (G (τ v ω)) W' =
      (exterior (G ω) (W'.map (slide v).toEmbedding)).comap (slide v) := by
    rw [comap_slide hG, exterior_comap]
  have h₁ : P.real {ω | MeetsThree (exterior (G ω) (W'.map (slide v).toEmbedding)) (tile n b h)} =
      P.real {ω | MeetsThree (exterior (G ω) W') (layer k n h)} := by
    rw [← (hτ v).measureReal_preimage (measurableSet_meetsThree hmW _).nullMeasurableSet]
    congr 1
    ext ω
    change _ ↔ MeetsThree (exterior (G (τ v ω)) W') _
    rw [he, meetsThree_comap]
    rfl
  have h₂ : P.real {ω | Trifurcation (exterior (G ω) (W'.map (slide v).toEmbedding)) (tile n b h)} =
      P.real {ω | Trifurcation (exterior (G ω) W') (layer k n h)} := by
    rw [← (hτ v).measureReal_preimage (measurableSet_trifurcation hmW _).nullMeasurableSet]
    congr 1
    ext ω
    change _ ↔ Trifurcation (exterior (G (τ v ω)) W') _
    rw [he, trifurcation_comap]
    rfl
  rw [h₁, h₂]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right (measureReal_mono fun ω hω ↦ ?_) ε)
    hδ.le).trans (hT _ (measurableSet_trifurcation hmW _))
  have hd : Disjoint (layer k n h) W' := disjoint_left.mpr fun x hx hxW ↦
    hW _ (mem_map_of_mem _ hxW) (mem_singleton.mp (mem_product.mp hx).2)
  refine MeetsThree.trifurcation (H := H) hω ((exterior_le _ _).trans (hle ω))
    (exterior_mono_left (hmono ω) W') ?_ (connectedInside_exterior (hconn ω) hd)
  rw [exterior_comm, hext, exterior_comm]

/-- **No trifurcation sets.** See the header of this file. -/
theorem ae_twoEnds_of_cuts [IsProbabilityMeasure P] [Countable Y] [H.LocallyFinite]
    (hk : 0 < k) (hH : Layered H)
    (hle : ∀ ω, G ω ≤ H) (hm : ∀ x y, MeasurableSet {ω | (G ω).Adj x y})
    (hτ : ∀ v, MeasurePreserving (τ v) P P)
    (hG : ∀ v ω x y, (G (τ v ω)).Adj x y ↔ (G ω).Adj (slide v x) (slide v y))
    (T : Finset ((Fin k → ℤ) × Y) → Ω → Ω) (hmono : ∀ F ω, G ω ≤ G (T F ω))
    (hext : ∀ F ω, exterior (G (T F ω)) F = exterior (G ω) F)
    (hconn : ∀ n h ω, ConnectedInside (G (T (layer k n h) ω)) (layer k n h))
    {D C : ℕ → Finset Y} (hcut : ∀ j, Cut H (D j) (C j)) {m : ℕ} (hcard : ∀ j, (C j).card ≤ m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hexh : ∀ Z : Finset Y, ∀ᶠ j in atTop, Z ⊆ D j ∧ Disjoint Z (C j))
    (hunif : ∀ n : ℕ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ j, ∀ h ∈ C j, ∀ B, MeasurableSet B → P B ≤ δ → P (T (layer k n h) ⁻¹' B) ≤ ε)
    (F : Finset ((Fin k → ℤ) × Y)) : ∀ᵐ ω ∂P, ConnectedInside (G ω) F → TwoEnds (G ω) F := by
  set c := P.real {ω | Trifurcation (G ω) F} with hc
  suffices h : c = 0 by
    have h₀ := (measureReal_eq_zero_iff).mp h
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h₀
    exact not_imp.mp hω
  by_contra hne
  have hc₀ : 0 < c := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  obtain ⟨r, hr⟩ := Packing.bounded (F.image Prod.fst)
  replace hr : ∀ x ∈ F, ∀ i, |x.1 i| ≤ r := fun x hx ↦ hr x.1 (mem_image_of_mem _ hx)
  set s : ℝ := 2 * r + 1 with hs
  have hs₀ : 0 < s := by positivity
  -- the side of the tiles
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * (m * s ^ k) / c)
  have hn₀ : 0 < n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast this
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
  have hnk : 2 * m * s ^ k ≤ c / 4 * (n : ℝ) ^ k := by
    have h₁ := (div_lt_iff₀ hc₀).mp hn
    have h₂ : (n : ℝ) ≤ (n : ℝ) ^ k := le_self_pow₀ hn₁ hk.ne'
    nlinarith
  -- the uniform bound for the tiles
  have hms : 0 ≤ (m : ℝ) * s ^ k := by positivity
  obtain ⟨δ, hδ, hT⟩ := exists_linear_bound (P := P)
    (T := fun h : {h : Y // ∃ j, h ∈ C j} ↦ T (layer k n h)) (fun ε hε ↦ by
      obtain ⟨δ, hδ, h⟩ := hunif n ε hε
      exact ⟨δ, hδ, fun i ↦ h i.2.choose i.1 i.2.choose_spec⟩)
    (ε := c / (4 * (m * s ^ k + 1))) (by positivity)
  set ε := c / (4 * (m * s ^ k + 1)) with hεdef
  have hε : ε * (m * s ^ k) ≤ c / 4 := by
    rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the number of cuts
  obtain ⟨J, hJ⟩ := exists_nat_gt (m * (n * s) ^ k / (δ * (c / 2)))
  replace hJ := (div_lt_iff₀ (by positivity)).mp hJ
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hexh (F.image Prod.snd))
  let I := Ico j₀ (j₀ + J)
  have hI : I.card = J := by simp [I]
  obtain ⟨j₁, hj₁⟩ := (hexh (I.biUnion C)).exists
  let d : ℝ := ∑ j ∈ I, ((D j).card : ℝ) + (D j₁).card
  have hdI (j) (hj : j ∈ I) : ((D j).card : ℝ) ≤ d :=
    (single_le_sum (f := fun j ↦ ((D j).card : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hj).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hd₁ : ((D j₁).card : ℝ) ≤ d :=
    le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  refine false_of_counts (by positivity) hnk hε hδ (Nat.cast_nonneg J) hJ (2 * s + 2)
    (d := d) fun q hq ↦ ?_
  -- the region
  let l : ℤ := -(2 * r + 2)
  let u : ℤ := (2 * r + 1) * q + (2 * r + 2)
  set t : ℝ := s * q + (2 * s + 2) with ht
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have ht₂ : 2 ≤ n * t := by nlinarith [mul_nonneg hs₀.le hq₀]
  have hnz : (1 : ℤ) ≤ n := by exact_mod_cast hn₀
  have hul : (u : ℝ) - l = t := by simp only [u, l, ht, hs]; push_cast; ring
  have hnl : (n * u : ℝ) - n * l = n * t := by rw [← hul]; ring
  have hlu : l ≤ u := by
    have := mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg q)
    simp only [u, l]
    nlinarith [Int.natCast_nonneg q, Int.natCast_nonneg r]
  have hgap : (n : ℤ) * l + 1 ≤ n * u - 1 := by
    have : ((n * l + 1 : ℤ) : ℝ) ≤ ((n * u - 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hB : ((box k l u).card : ℝ) = t ^ k := by rw [card_box_cast hlu, hul]
  have hR : ((box k (n * l) (n * u)).card : ℝ) = (n * t) ^ k := by
    rw [card_box_cast (by linarith)]
    push_cast
    rw [hnl]
  have hin : ((box k (n * l) (n * u) \ box k (n * l + 1) (n * u - 1)).card : ℝ) =
      (n * t) ^ k - (n * t - 2) ^ k := by
    have hsub := box_subset (k := k) (a := n * l + 1) (b := n * u - 1) (a' := n * l) (b' := n * u)
      (by linarith) (by linarith)
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), hR, card_box_cast hgap]
    push_cast
    rw [← hnl]
    ring_nf
  have hout : ((box k (n * l - 1) (n * u + 1) \ box k (n * l) (n * u)).card : ℝ) =
      (n * t + 2) ^ k - (n * t) ^ k := by
    have hsub := box_subset (k := k) (a := n * l) (b := n * u) (a' := n * l - 1) (b' := n * u + 1)
      (by linarith) (by linarith)
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), hR,
      card_box_cast (by linarith)]
    push_cast
    rw [← hnl]
    ring_nf
  have hin₀ : 0 ≤ (n * t) ^ k - (n * t - 2) ^ k := hin ▸ Nat.cast_nonneg _
  have hout₀ : 0 ≤ (n * t + 2) ^ k - (n * t) ^ k := hout ▸ Nat.cast_nonneg _
  have htk : 0 ≤ t ^ k := hB ▸ Nat.cast_nonneg _
  -- the events
  set W := copies F r (n * q) with hW
  have hmW := fun x y ↦ measurableSet_exterior_adj (G := G) (B := W) (fun x y _ _ ↦ hm x y) x y
  let A (p : (Fin k → ℤ) × Y) : Set Ω :=
    {ω | MeetsThree (exterior (G ω) W) (tile n p.1 p.2)}
  let B (p : (Fin k → ℤ) × Y) : Set Ω :=
    {ω | Trifurcation (exterior (G ω) W) (tile n p.1 p.2)}
  have hF (j) (hj : j ∈ I) : ∀ x ∈ F, x.2 ∈ D j ∧ x.2 ∉ C j := fun x hx ↦
    have h := hj₀ j (mem_Ico.mp hj).1
    ⟨h.1 (mem_image_of_mem _ hx), disjoint_left.mp h.2 (mem_image_of_mem _ hx)⟩
  -- steps 1 to 3: many tiles meet three infinite pieces
  have h₁ (j) (hj : j ∈ I) : c * (n * q) ^ k ≤ (((n * t) ^ k - (n * t - 2) ^ k) * (D j).card +
      2 * (t ^ k * (C j).card)) + n ^ k * ∑ p ∈ box k l u ×ˢ C j, P.real (A p) := by
    have h := sum_measureReal_le (P := P) (box k 0 ((n * q : ℕ) : ℤ)) (box k l u ×ˢ C j)
      (A := fun a ↦ {ω | Trifurcation (G ω) (F.map (slide ((2 * r + 1 : ℤ) • a)).toEmbedding)})
      (B := A) (fun a ↦ measurableSet_trifurcation hm _) (fun p ↦ measurableSet_meetsThree hmW _)
      (((n * t) ^ k - (n * t - 2) ^ k) * (D j).card + 2 * (t ^ k * (C j).card)) (n ^ k) fun ω ↦ by
        have h := card_trifurcation_le (hle ω) hH hr (hcut j) (hF j hj) hn₀ (n * q) (l := l)
          (u := u) (by simp only [l]; nlinarith [Int.natCast_nonneg r])
          (by simp only [u]; push_cast; nlinarith [Int.natCast_nonneg r])
        rw [← hin, ← hB, add_assoc]
        exact_mod_cast h
    simp only [measureReal_trifurcation_slide hm hτ hG, sum_const, nsmul_eq_mul] at h
    rw [card_box_cast (Int.natCast_nonneg _)] at h
    push_cast at h
    rw [sub_zero, mul_comm] at h
    exact h
  -- opening the tiles
  have h₂ (j) (hj : j ∈ I) (p) (hp : p ∈ box k l u ×ˢ C j) :
      δ * (P.real (A p) - ε) ≤ P.real (B p) := by
    have hpC := (mem_product.mp hp).2
    refine trifurcation_tile_ge hle hm hτ hG (T := T (layer k n p.2)) (hmono _) (hext _)
      (hconn _ _) hδ (fun B hB ↦ hT ⟨p.2, j, hpC⟩ B hB) (fun x hx hxp ↦ ?_) p.1
    obtain ⟨a, -, y, hy, rfl⟩ := mem_copies.mp hx
    exact (hF j hj y hy).2 (by simpa [← hxp] using hpC)
  -- one cut
  have h₃ (j) (hj : j ∈ I) : δ * ((c * (n * q) ^ k - ((n * t) ^ k - (n * t - 2) ^ k) * d -
      2 * (t ^ k * m)) / n ^ k - ε * (t ^ k * m)) ≤ ∑ p ∈ box k l u ×ˢ C j, P.real (B p) := by
    have hCm : ((C j).card : ℝ) ≤ m := by exact_mod_cast hcard j
    refine le_trans ?_ (sum_le_sum (h₂ j hj))
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, hB]
    refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) hδ.le
    · rw [div_le_iff₀ (by positivity)]
      have e₁ := mul_le_mul_of_nonneg_left (hdI j hj) hin₀
      have e₂ := mul_le_mul_of_nonneg_left hCm htk
      linarith [h₁ j hj]
    · rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm htk) (by positivity)
  -- step 4: too many trifurcation tiles
  have h₄ : ∑ p ∈ box k l u ×ˢ I.biUnion C, P.real (B p) ≤ (n * t) ^ k * (C j₁).card +
      ((n * t + 2) ^ k - (n * t) ^ k) * (D j₁).card := by
    have h := sum_measureReal_le (P := P) (box k l u ×ˢ I.biUnion C) (∅ : Finset ℕ) (A := B)
      (B := fun _ ↦ ∅) (fun p ↦ measurableSet_trifurcation hmW _) (fun _ ↦ MeasurableSet.empty)
      ((n * t) ^ k * (C j₁).card + ((n * t + 2) ^ k - (n * t) ^ k) * (D j₁).card) 0 fun ω ↦ by
        have h := card_trifurcation_tiles_le ((exterior_le _ W).trans (hle ω)) hH (hcut j₁) hn₀
          (l := l) (u := u) (S := I.biUnion C)
          fun h hh ↦ ⟨hj₁.1 hh, disjoint_left.mp hj₁.2 hh⟩
        rw [zero_mul, add_zero, ← hout, ← hR]
        exact_mod_cast h
    simpa using h
  have h₅ : ∑ p ∈ box k l u ×ˢ I.biUnion C, P.real (B p) =
      ∑ j ∈ I, ∑ p ∈ box k l u ×ˢ C j, P.real (B p) := by
    simp only [sum_product_right]
    exact sum_biUnion fun i _ j _ h ↦ hdisj i j h
  have h₆ := card_nsmul_le_sum I _ _ h₃
  rw [hI, nsmul_eq_mul, ← h₅] at h₆
  have hC₁ : ((C j₁).card : ℝ) ≤ m := by exact_mod_cast hcard j₁
  have hnt : 0 ≤ (n * t) ^ k := hR ▸ Nat.cast_nonneg _
  exact h₆.trans (h₄.trans (add_le_add (mul_le_mul_of_nonneg_left hC₁ hnt)
    (mul_le_mul_of_nonneg_left hd₁ hout₀)))

end Main

end StatMech.HalfSpace
