module

public import StatMech.Percolation.CriticalDensity.LowerModel
public import StatMech.Percolation.CriticalDensity.ThresholdBlocks
public import StatMech.Percolation.PowersOfTwo.Anchors
public import StatMech.Percolation.PowersOfTwo.CubeSites

/-!
# Columns: points at the multiples of the window length

Percolation on the line with open pairs of integers. A column consists of the `2^m` points
`w + L z`, `z < 2^m`, where the windows of the points have half-width at most `L / 4`. So the points
are rich independently of each other. By the lemma on random sites on the cube, the column has an
anchor unless some of its points are defective or many of its pairs are split. If a column is
translated by a short or a long distance, then Harris' inequality and Chernoff's bound give many
rich pairs.

* `real_few_pairs_le`: the number of rich pairs.
* `real_column_not_good_le`: the anchor of a column.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open OAI.ProductCylinder (law)
open Peapods.LongRange
open StatMech.Network (openBonds)
namespace StatMech.Excess.Columns
open Anchors Lower Majority
open Renorm (Joined real_rich measurableSet_rich)
open CubeSplit (toggle toggle_toggle)

variable {K : ℕ → ℝ≥0} {N R n M L m d w : ℕ} {ω : Config 1}

/-! ### Events of disjoint sets of pairs -/

/-- Events that depend on pairwise disjoint sets of bits are independent. -/
theorem iIndepSet_of_det {I E : Type} (p : E → Set.Icc (0 : ℝ) 1) {T : I → Set E}
    (hT : Pairwise (Function.onFun Disjoint T)) {A : I → Set (E → Bool)}
    (hA : ∀ i, Det (T i) (A i)) (hm : ∀ i, MeasurableSet (A i)) : iIndepSet A (law p) := by
  let ext (i : I) (ξ : T i → Bool) : E → Bool := fun e ↦ if h : e ∈ T i then ξ ⟨e, h⟩ else false
  have hext (i : I) : Measurable (ext i) := by
    refine Measurable.of_eval fun e ↦ ?_
    by_cases h : e ∈ T i
    · simp only [ext, h, dite_true]
      fun_prop
    · simp only [ext, h, dite_false]
      exact measurable_const
  have h := ThresholdBlocks.iIndepFun_restrict p hT
  have h' : A = fun i ↦ (fun (η : E → Bool) (k : T i) ↦ η k) ⁻¹' (ext i ⁻¹' A i) := by
    funext i
    ext η
    exact (hA i η _ fun e he ↦ by simp [ext, he]).symm
  rw [iIndepSet_iff_meas_biInter hm]
  intro s
  rw [h']
  exact h.measure_inter_preimage_eq_mul s fun i _ ↦ hext i (hm i)

/-- The pairs in the window of `x`. -/
def window (R : ℕ) (x : ℤ) : Set (Pair 1) := Set.range (linePair (x - R) (2 * R + 1))

theorem det_rich (R n : ℕ) (x : ℤ) : Det (window R x) (Rich R n x) := fun ω ω' h ↦ by
  have : see (x - R) (2 * R + 1) ω' = see (x - R) (2 * R + 1) ω :=
    funext fun e ↦ h _ ⟨e, rfl⟩
  simp only [Rich, Set.mem_ofPred_eq, this]

theorem disjoint_window {x y : ℤ} (h : x + 2 * R < y ∨ y + 2 * R < x) :
    Disjoint (window R x) (window R y) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨e, rfl⟩ ⟨e', he⟩
  exact Interface.linePair_ne (by push_cast; omega) e e' he.symm

theorem rich_mono (R n : ℕ) (x : ℤ) {ω ω' : Config 1} (h : ω ≤ ω') (hω : ω ∈ Rich R n x) :
    ω' ∈ Rich R n x := by
  refine le_trans (show n ≤ _ from hω) (size_mono _ (openBonds_mono fun e ↦ h _) _)

/-- Harris' inequality for two rich points. -/
theorem sq_le_real_rich (K : ℕ → ℝ≥0) (R n : ℕ) (x y : ℤ) :
    (lineLaw K).real (Rich R n 0) ^ 2 ≤ (lineLaw K).real (Rich R n x ∩ Rich R n y) := by
  have hdet (x : ℤ) : ∃ J : Finset (Pair 1), Det (J : Set (Pair 1)) (Rich R n x)ᶜ :=
    ⟨univ.image (linePair (x - R) (2 * R + 1)), by
      rw [Finset.coe_image, coe_univ, Set.image_univ]
      exact (det_rich R n x).compl⟩
  have hanti (x : ℤ) : Antitone fun ω ↦ ω ∈ (Rich R n x)ᶜ :=
    fun ω ω' h hω' hω ↦ hω' (rich_mono R n x h hω)
  have h : (lineLaw K).real (Rich R n x)ᶜ * (lineLaw K).real (Rich R n y)ᶜ ≤
      (lineLaw K).real ((Rich R n x)ᶜ ∩ (Rich R n y)ᶜ) :=
    harris_inter (hdet x) (hdet y) (hanti x) (hanti y)
  have hx := measurableSet_rich R n x
  have hy := measurableSet_rich R n y
  rw [← Set.compl_union, probReal_compl_eq_one_sub hx, probReal_compl_eq_one_sub hy,
    probReal_compl_eq_one_sub (hx.union hy)] at h
  have h' := measureReal_union_add_inter (μ := lineLaw K) (s := Rich R n x) hy
  rw [real_rich K R n x, real_rich K R n y] at h h'
  nlinarith

/-! ### Columns -/

/-- The points `w + L z` for `z < 2^m`, where `z` is read in binary. -/
def column (w L m : ℕ) : Finset ℕ := univ.image fun z : Fin m → Bool ↦ w + L * num z

theorem mem_column {x : ℕ} : x ∈ column w L m ↔ ∃ z : Fin m → Bool, w + L * num z = x := by
  simp [column]

theorem column_injective (hL : 0 < L) :
    Function.Injective fun z : Fin m → Bool ↦ w + L * num z := fun _ _ h ↦
  num_injective (Nat.eq_of_mul_eq_mul_left hL (Nat.add_left_cancel h))

theorem sum_column (hL : 0 < L) (f : ℕ → ℝ) :
    ∑ x ∈ column w L m, f x = ∑ z : Fin m → Bool, f (w + L * num z) :=
  sum_image fun _ _ _ _ h ↦ column_injective hL h

theorem card_column_le (w L m : ℕ) : (#(column w L m) : ℝ) ≤ 2 ^ m := by
  have h : #(column w L m) ≤ 2 ^ m := card_image_le.trans (by simp)
  exact_mod_cast h

/-- The windows of two points of a column at even places, or of their translates by a short or a
long distance, are disjoint. -/
theorem apart (hR : 4 * R ≤ L) (hL : 2 ≤ L) (hd : 2 * d ≤ L ∨ 2 ^ m * L ≤ d) {j j' : ℕ}
    (hj' : 2 * j' + 2 ≤ 2 ^ m) (h : j < j') :
    w + L * (2 * j) + 2 * R < w + L * (2 * j') ∧ w + L * (2 * j) + 2 * R < w + L * (2 * j') + d ∧
      (w + L * (2 * j) + d + 2 * R < w + L * (2 * j') ∨
        w + L * (2 * j') + 2 * R < w + L * (2 * j) + d) := by
  have h₁ := Nat.mul_le_mul_left L (show 2 * j + 2 ≤ 2 * j' by omega)
  have h₂ := Nat.mul_le_mul_left L hj'
  rw [mul_add] at h₁ h₂
  rw [mul_comm (2 ^ m)] at hd
  generalize L * (2 * j) = a at *
  generalize L * (2 * j') = b at *
  generalize L * 2 ^ m = c at *
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **Rich pairs.** At least `ϑ² 2^m / 8` points `x` of a column are such that `x` and `x + d` are
rich, except with probability `exp (-ϑ² 2^m / 8)`. -/
theorem real_few_pairs_le (K : ℕ → ℝ≥0) (hR : 4 * R ≤ L) (hL : 2 ≤ L)
    (hd : 2 * d ≤ L ∨ 2 ^ m * L ≤ d) (hm : 1 ≤ m) (w n : ℕ) :
    (lineLaw K).real {ω | (#(pairs R n (column w L m) d ω) : ℝ) ≤
        (lineLaw K).real (Rich R n 0) ^ 2 / 8 * 2 ^ m} ≤
      Real.exp (-((lineLaw K).real (Rich R n 0) ^ 2 / 8 * 2 ^ m)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let x (j : Fin (2 ^ m)) : ℕ := w + L * (2 * (j : ℕ))
  have hj (j : Fin (2 ^ m)) : 2 * (j : ℕ) + 2 ≤ 2 ^ (m + 1) := by
    have := j.2
    rw [pow_succ]
    omega
  obtain ⟨A, hA⟩ : ∃ A : Fin (2 ^ m) → Set (Config 1),
      ∀ j, A j = Rich R n (x j) ∩ Rich R n ((x j : ℤ) + d) := ⟨_, fun _ ↦ rfl⟩
  have hAm (j : Fin (2 ^ m)) : MeasurableSet (A j) := by
    rw [hA]
    exact (measurableSet_rich R n _).inter (measurableSet_rich R n _)
  let T (j : Fin (2 ^ m)) : Set (Pair 1) := window R (x j) ∪ window R ((x j : ℤ) + d)
  have hdis (j j' : Fin (2 ^ m)) (h : j < j') : Disjoint (T j) (T j') := by
    obtain ⟨h₁, h₂, h₃⟩ := apart (w := w) hR hL hd (hj j') (show (j : ℕ) < j' from h)
    refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩ <;> refine disjoint_window ?_ <;>
      simp only [x] <;> omega
  have hind : iIndepSet A (lineLaw K) := by
    refine iIndepSet_of_det _ (T := T) (fun j j' hne ↦ ?_) (fun j ↦ ?_) hAm
    · rcases lt_or_gt_of_ne hne with h | h
      exacts [hdis j j' h, (hdis j' j h).symm]
    · rw [hA]
      exact ((det_rich R n _).mono Set.subset_union_left).inter
        ((det_rich R n _).mono Set.subset_union_right)
  have h := real_few_events_le hAm hind (r := (lineLaw K).real (Rich R n 0) ^ 2) fun j ↦ by
    rw [hA]
    exact sq_le_real_rich K R n _ _
  have he : (lineLaw K).real (Rich R n 0) ^ 2 / 4 * (Fintype.card (Fin (2 ^ m)) : ℕ) =
      (lineLaw K).real (Rich R n 0) ^ 2 / 8 * 2 ^ (m + 1) := by
    rw [Fintype.card_fin]
    push_cast
    ring
  rw [he] at h
  refine (measureReal_mono fun ω hω ↦ ?_).trans h
  have hω : (#(pairs R n (column w L (m + 1)) d ω) : ℝ) ≤ _ := hω
  refine le_trans (Nat.cast_le.mpr
    (card_le_card_of_injOn x (fun j hj' ↦ ?_) fun j _ j' _ h ↦ ?_)) hω
  · have h₀ := (mem_filter.mp hj').2
    rw [hA] at h₀
    obtain ⟨h₁, h₂⟩ := h₀
    obtain ⟨z, hz⟩ := exists_num (m := m + 1) (a := 2 * (j : ℕ)) (by have := hj j; omega)
    exact mem_filter.mpr ⟨mem_column.mpr ⟨z, by rw [hz]⟩, h₁, h₂⟩
  · have := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)
    exact Fin.ext (by omega)

/-! ### The anchor of a column -/

/-- The digit `i` of `z` gives a split pair. -/
def Cut (N R n M w L : ℕ) (z : Fin m → Bool) (i : Fin m) : Set (Config 1) :=
  if z i = false then Split N R n M (L * 2 ^ (i : ℕ)) (w + L * num z)
  else Split N R n M (L * 2 ^ (i : ℕ)) (w + L * num (toggle z i))

theorem sum_real_cut (K : ℕ → ℝ≥0) (i : Fin m) :
    ∑ z, (lineLaw K).real (Cut N R n M w L z i) = 2 * ∑ z : Fin m → Bool, if z i = false then
      (lineLaw K).real (Split N R n M (L * 2 ^ (i : ℕ)) (w + L * num z)) else 0 := by
  let h (z : Fin m → Bool) : ℝ := if z i = false then
    (lineLaw K).real (Split N R n M (L * 2 ^ (i : ℕ)) (w + L * num z)) else 0
  have h₁ (z : Fin m → Bool) : (lineLaw K).real (Cut N R n M w L z i) = h z + h (toggle z i) := by
    cases hz : z i <;> simp [Cut, h, hz, toggle]
  have hinv : Function.Involutive fun z : Fin m → Bool ↦ toggle z i := fun z ↦ toggle_toggle z i
  have h₂ : ∑ z, h (toggle z i) = ∑ z, h z := Equiv.sum_comp hinv.toPerm h
  rw [sum_congr rfl fun z _ ↦ h₁ z, sum_add_distrib, h₂, two_mul]

/-- If few rich points of a column are cut off when the defective points and the split pairs are
removed, then the column has an anchor. -/
theorem good_column {F B : Finset (Fin m → Bool)} {x : (Fin m → Bool) → ℕ} {b : ℝ}
    (hx : ∀ z, x z = w + L * num z) (hF : ∀ z, z ∈ F ↔ ω ∈ Rich R n (x z))
    (hB : ∀ z, z ∈ B ↔ ω ∈ Defective R n M (x z) ∨ ∃ i, ω ∈ Cut N R n M w L z i) (hw : 1 ≤ w)
    (hN : ∀ z, x z ≤ N) {z₀ : Fin m → Bool} (hz₀ : z₀ ∈ F \ B)
    (hcard : (#{z ∈ F | ¬CubeJoined (F \ B) z₀ z} : ℝ) ≤ b) :
    ω ∈ Good N R n M (column w L m) b := by
  have hx₁ (z : Fin m → Bool) : 1 ≤ x z := by
    rw [hx]
    exact hw.trans (Nat.le_add_right _ _)
  have hx₂ (z : Fin m → Bool) : x z - 1 < N := by
    have := hN z
    have := hx₁ z
    omega
  have hmem {z : Fin m → Bool} (hz : z ∈ F \ B) : ω ∈ Rich R n (x z) ∧
      ω ∉ Defective R n M (x z) ∧ ∀ i, ω ∉ Cut N R n M w L z i := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hz
    rw [hB, not_or, not_exists] at h₂
    exact ⟨(hF z).mp h₁, h₂⟩
  have hstep {z : Fin m → Bool} {i : Fin m} (hz : z ∈ F \ B)
      (hz' : toggle z i ∈ F \ B) (hi : z i = false) :
      Joined N ω (x z - 1) (x (toggle z i) - 1) := by
    obtain ⟨h₁, h₂, h₃⟩ := hmem hz
    obtain ⟨h₄, h₅, -⟩ := hmem hz'
    have hxz : x (toggle z i) = x z + L * 2 ^ (i : ℕ) := by
      rw [hx, hx, num_toggle hi]
      ring
    have h₃ := h₃ i
    rw [Cut, ite_eq_left hi, ← hx] at h₃
    by_contra hj
    rw [hxz] at h₄ h₅ hj
    rw [Nat.cast_add] at h₄ h₅
    exact h₃ ⟨⟨h₁, h₂⟩, ⟨h₄, h₅⟩, hj⟩
  have hpath {z : Fin m → Bool} (hz : CubeJoined (F \ B) z₀ z) :
      z ∈ F \ B ∧ Joined N ω (x z₀ - 1) (x z - 1) := by
    induction hz with
    | refl => exact ⟨hz₀, .refl (hx₂ z₀)⟩
    | @tail z z' _ hs ih =>
      obtain ⟨hz', i, rfl⟩ := hs
      refine ⟨hz', ih.2.trans ?_⟩
      by_cases hi : z i = false
      · exact hstep ih.1 hz' hi
      · have hi' : toggle z i i = false := by simpa [toggle] using hi
        have := hstep (i := i) hz' (by rw [toggle_toggle]; exact ih.1) hi'
        rw [toggle_toggle] at this
        exact this.symm
  obtain ⟨h₁, h₂, -⟩ := hmem hz₀
  refine ⟨x z₀ - 1, hx₂ z₀, ?_, le_trans ?_ hcard⟩
  · have hcast : (1 : ℤ) + ((x z₀ - 1 : ℕ) : ℤ) = x z₀ := by
      have := hx₁ z₀
      omega
    rw [hcast]
    exact not_lt.mp fun h ↦ h₂ ⟨h₁, h⟩
  · refine Nat.cast_le.mpr ((card_le_card fun y hy ↦ ?_).trans
      (card_image_le (s := {z ∈ F | ¬CubeJoined (F \ B) z₀ z}) (f := x)))
    obtain ⟨hyS, hyR, hyj⟩ := mem_filter.mp hy
    obtain ⟨z, rfl⟩ := mem_column.mp hyS
    rw [← hx] at hyR hyj ⊢
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨(hF z).mpr hyR, fun h ↦ hyj (hpath h).2⟩, rfl⟩

/-- **The anchor of a column.** With the constants `c` and `C` of the lemma on random sites, the
column has an anchor for `b = C 2^m / m`, up to an error that comes from the defective points and
the split pairs. -/
theorem real_column_not_good_le {p₀ : ℝ} (hp₀ : 0 < p₀) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {K : ℕ → ℝ≥0} {N R n M L m w : ℕ}, p₀ ≤ (lineLaw K).real (Rich R n 0) → 2 ≤ m → 2 ≤ L →
      4 * R ≤ L → 1 ≤ w → (∀ z : Fin m → Bool, w + L * num z ≤ N) →
      (lineLaw K).real (Good N R n M (column w L m) (C * 2 ^ m / m))ᶜ ≤ C * Real.exp (-(c * m)) +
        m ^ 4 / 2 ^ m * ∑ z : Fin m → Bool,
          ((lineLaw K).real (Defective R n M (w + L * num z : ℕ)) +
            ∑ i, (lineLaw K).real (Cut N R n M w L z i)) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_component_sites hp₀
  refine ⟨c, C, hc, hC, fun {K N R n M L m w} hp hm hL hR hw hN ↦ ?_⟩
  have hL₀ : 0 < L := by omega
  let x (z : Fin m → Bool) : ℕ := w + L * num z
  let A (z : Fin m → Bool) : Set (Config 1) := Rich R n (x z)
  have hA (z : Fin m → Bool) : MeasurableSet (A z) := measurableSet_rich R n _
  have hdis (z z' : Fin m → Bool) (hz : num z < num z') :
      Disjoint (window R (x z)) (window R (x z')) := by
    have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hz)
    rw [Nat.mul_succ] at this
    refine disjoint_window (.inl ?_)
    simp only [x]
    omega
  have hind : iIndepSet A (lineLaw K) := by
    refine iIndepSet_of_det _ (T := fun z ↦ window R (x z)) (fun z z' hne ↦ ?_)
      (fun z ↦ det_rich R n _) hA
    rcases lt_or_gt_of_ne (num_injective.ne hne) with h | h
    exacts [hdis z z' h, (hdis z' z h).symm]
  set U : Set (Config 1) := {ω | ∀ B : Finset (Fin m → Bool), (#B : ℝ) ≤ 2 ^ m / m ^ 4 →
    ∃ x ∈ sites A ω \ B, (#{y ∈ sites A ω | ¬CubeJoined (sites A ω \ B) x y} : ℝ) ≤
      C * 2 ^ m / m} with hU
  have hUm : MeasurableSet U := CubeSplit.measurableSet_sites hA
    fun F ↦ ∀ B : Finset (Fin m → Bool), (#B : ℝ) ≤ 2 ^ m / m ^ 4 →
      ∃ x ∈ F \ B, (#{y ∈ F | ¬CubeJoined (F \ B) x y} : ℝ) ≤ C * 2 ^ m / m
  have h₁ : (lineLaw K).real Uᶜ ≤ C * Real.exp (-(c * m)) := by
    have := h (lineLaw K) A hm hA hind fun z ↦ hp.trans_eq (real_rich K R n _).symm
    rw [probReal_compl_eq_one_sub hUm]
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin m → Bool) → Set (Config 1), ∀ z, Y z =
      Defective R n M (x z) ∪ ⋃ i, Cut N R n M w L z i := ⟨_, fun _ ↦ rfl⟩
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h₂ := real_many_le (lineLaw K) univ Y (a := 2 ^ m / m ^ 4) (by positivity)
  have h₃ : (∑ z, (lineLaw K).real (Y z)) / (2 ^ m / m ^ 4) ≤ m ^ 4 / 2 ^ m *
      ∑ z : Fin m → Bool, ((lineLaw K).real (Defective R n M (w + L * num z : ℕ)) +
        ∑ i, (lineLaw K).real (Cut N R n M w L z i)) := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ ?_) (by positivity)
    rw [hY]
    exact (measureReal_union_le _ _).trans (add_le_add_right (measureReal_iUnion_fintype_le _) _)
  refine le_trans (measureReal_mono fun ω hω ↦ ?_)
    ((measureReal_union_le _ _).trans (add_le_add h₁ (h₂.trans h₃)))
  by_contra hno
  rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hno
  obtain ⟨hωU, hωY⟩ := hno
  have hωY : (#{z | ω ∈ Y z} : ℝ) ≤ 2 ^ m / m ^ 4 := (not_le.mp hωY).le
  obtain ⟨z₀, hz₀, hcard⟩ := hωU _ hωY
  refine hω (good_column (F := sites A ω) (B := univ.filter fun z ↦ ω ∈ Y z) (x := x)
    (fun _ ↦ rfl) (fun z ↦ by simp [sites, A]) (fun z ↦ ?_) hw hN hz₀ hcard)
  rw [mem_filter, hY, Set.mem_union, Set.mem_iUnion]
  exact and_iff_right (mem_univ _)

end StatMech.Excess.Columns
