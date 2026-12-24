module

public import StatMech.Percolation.PowersOfTwo.Columns
public import StatMech.Percolation.SparseTail.CubeSites
public import StatMech.Percolation.SparseTail.Digits

/-!
# Fibres of a sparse cube

A fibre consists of the points `w + ∑ j, z j * E j`, `z ∈ {0, 1}^m`, where the steps `E j` grow at
least by the factor `3`. Different points of a fibre have distance at least `E 0 / 2`. So the events
that they are rich are independent if the windows are short. The points that are rich and not
defective, and form no split pair with a neighbour, lie in one cluster, up to a small proportion.

This is the step for one column in `PowersOfTwo/Columns.lean`, for points that are not equally
spaced. Here the number of defective points may be of order `2^m / m`.

* `real_few_pairs_le`: pairs of rich points at a given distance.
* `real_fibre_not_good_le`: a fibre has an anchor.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
namespace StatMech.Excess.Fibres
open Anchors Digits Lower Majority Columns
open Renorm (Joined real_rich measurableSet_rich)
open CubeSplit (toggle toggle_toggle)

variable {K : ℕ → ℝ≥0} {N R n M m d w : ℕ} {E : ℕ → ℕ} {ω : Config 1}

/-! ### Pairs of rich points -/

/-- If the points `x c` and `x c + d` have distant windows for different `c`, then for at least a
proportion `ϑ² / 4` of the `c` both are rich, with high probability. -/
theorem real_few_pairs_le {κ : Type} [Fintype κ] (K : ℕ → ℝ≥0) (n : ℕ) {x : κ → ℕ}
    (h₁ : ∀ c c', c ≠ c' → 2 * (R : ℤ) < |(x c : ℤ) - x c'|)
    (h₂ : ∀ c c', c ≠ c' → 2 * (R : ℤ) < |(x c : ℤ) + d - x c'|) :
    (lineLaw K).real {ω | (#{c | ω ∈ Rich R n (x c) ∧ ω ∈ Rich R n ((x c : ℤ) + d)} : ℝ) ≤
        (lineLaw K).real (Rich R n 0) ^ 2 / 4 * Fintype.card κ} ≤
      Real.exp (-((lineLaw K).real (Rich R n 0) ^ 2 / 4 * Fintype.card κ)) := by
  obtain ⟨A, hA⟩ : ∃ A : κ → Set (Config 1),
      ∀ c, A c = Rich R n (x c) ∩ Rich R n ((x c : ℤ) + d) := ⟨_, fun _ ↦ rfl⟩
  have hAm (c : κ) : MeasurableSet (A c) := by
    rw [hA]
    exact (measurableSet_rich R n _).inter (measurableSet_rich R n _)
  let T (c : κ) : Set (Pair 1) := window R (x c) ∪ window R ((x c : ℤ) + d)
  have key {y y' : ℤ} (h : 2 * (R : ℤ) < |y - y'|) : Disjoint (window R y) (window R y') := by
    refine disjoint_window ?_
    rcases lt_abs.mp h with h | h
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  have hind : iIndepSet A (lineLaw K) := by
    refine iIndepSet_of_det _ (T := T) (fun c c' hne ↦ ?_) (fun c ↦ ?_) hAm
    · refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨key (h₁ c c' hne), ?_⟩,
        Set.disjoint_union_right.mpr ⟨key (h₂ c c' hne), key ?_⟩⟩
      · exact (key (h₂ c' c hne.symm)).symm
      · rw [add_sub_add_right_eq_sub]
        exact h₁ c c' hne
    · rw [hA]
      exact ((det_rich R n _).mono Set.subset_union_left).inter
        ((det_rich R n _).mono Set.subset_union_right)
  refine (measureReal_mono fun ω hω ↦ ?_).trans (real_few_events_le hAm hind
    (r := (lineLaw K).real (Rich R n 0) ^ 2) fun c ↦ by
      rw [hA]
      exact sq_le_real_rich K R n _ _)
  have hω : (#{c | ω ∈ Rich R n (x c) ∧ ω ∈ Rich R n ((x c : ℤ) + d)} : ℝ) ≤ _ := hω
  refine le_trans (Nat.cast_le.mpr (card_le_card fun c hc ↦ ?_)) hω
  have h₀ := (mem_filter.mp hc).2
  rw [hA] at h₀
  exact mem_filter.mpr ⟨mem_univ _, h₀⟩

/-! ### One fibre -/

/-- The sum of the steps `E j` over the digits with `z j = 1`. -/
abbrev offset (E : ℕ → ℕ) (z : Fin m → Bool) : ℕ := lift (fun j : Fin m ↦ E j) z

/-- The points `w + ∑ j, z j * E j`. -/
def fibre (E : ℕ → ℕ) (m w : ℕ) : Finset ℕ := univ.image fun z : Fin m → Bool ↦ w + offset E z

theorem mem_fibre {x : ℕ} : x ∈ fibre E m w ↔ ∃ z : Fin m → Bool, w + offset E z = x := by
  simp [fibre]

theorem offset_injective (hE : ∀ j < m, 3 * E j ≤ E (j + 1)) (h₀ : 0 < E 0) :
    Function.Injective fun z : Fin m → Bool ↦ w + offset E z := fun z z' h ↦ by
  by_contra hne
  have h₁ := le_two_mul_abs_lift_sub hE hne
  have h₂ : lift (fun j : Fin m ↦ E j) z = lift (fun j : Fin m ↦ E j) z' := Nat.add_left_cancel h
  rw [h₂, sub_self, abs_zero] at h₁
  omega

theorem sum_fibre (hE : ∀ j < m, 3 * E j ≤ E (j + 1)) (h₀ : 0 < E 0) (f : ℕ → ℝ) :
    ∑ x ∈ fibre E m w, f x = ∑ z : Fin m → Bool, f (w + offset E z) :=
  sum_image fun _ _ _ _ h ↦ offset_injective hE h₀ h

/-- The digit `i` of `z` gives a split pair. -/
def Cut (N R n M w : ℕ) (E : ℕ → ℕ) (z : Fin m → Bool) (i : Fin m) : Set (Config 1) :=
  if z i = false then Split N R n M (E i) (w + offset E z)
  else Split N R n M (E i) (w + offset E (toggle z i))

theorem sum_real_cut_le (K : ℕ → ℝ≥0) (i : Fin m) :
    ∑ z, (lineLaw K).real (Cut N R n M w E z i) ≤
      2 * ∑ z : Fin m → Bool, (lineLaw K).real (Split N R n M (E i) (w + offset E z)) := by
  let h (z : Fin m → Bool) : ℝ := (lineLaw K).real (Split N R n M (E i) (w + offset E z))
  have h₁ (z : Fin m → Bool) : (lineLaw K).real (Cut N R n M w E z i) ≤ h z + h (toggle z i) := by
    have h₂ : 0 ≤ h z := measureReal_nonneg
    have h₃ : 0 ≤ h (toggle z i) := measureReal_nonneg
    rw [Cut]
    split_ifs
    exacts [le_add_of_nonneg_right h₃, le_add_of_nonneg_left h₂]
  have hinv : Function.Involutive fun z : Fin m → Bool ↦ toggle z i := fun z ↦ toggle_toggle z i
  have h₂ : ∑ z, h (toggle z i) = ∑ z, h z := Equiv.sum_comp hinv.toPerm h
  refine (sum_le_sum fun z _ ↦ h₁ z).trans_eq ?_
  rw [sum_add_distrib, h₂, two_mul]

/-- If few rich points of a fibre are cut off when the defective points and the split pairs are
removed, then the fibre has an anchor. -/
theorem good_fibre {F B : Finset (Fin m → Bool)} {x : (Fin m → Bool) → ℕ} {b : ℝ}
    (hx : ∀ z, x z = w + offset E z) (hF : ∀ z, z ∈ F ↔ ω ∈ Rich R n (x z))
    (hB : ∀ z, z ∈ B ↔ ω ∈ Defective R n M (x z) ∨ ∃ i, ω ∈ Cut N R n M w E z i) (hw : 1 ≤ w)
    (hN : ∀ z, x z ≤ N) {z₀ : Fin m → Bool} (hz₀ : z₀ ∈ F \ B)
    (hcard : (#{z ∈ F | ¬CubeJoined (F \ B) z₀ z} : ℝ) ≤ b) :
    ω ∈ Good N R n M (fibre E m w) b := by
  have hx₁ (z : Fin m → Bool) : 1 ≤ x z := by
    rw [hx]
    exact hw.trans (Nat.le_add_right _ _)
  have hx₂ (z : Fin m → Bool) : x z - 1 < N := by
    have := hN z
    have := hx₁ z
    omega
  have hmem {z : Fin m → Bool} (hz : z ∈ F \ B) : ω ∈ Rich R n (x z) ∧
      ω ∉ Defective R n M (x z) ∧ ∀ i, ω ∉ Cut N R n M w E z i := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hz
    rw [hB, not_or, not_exists] at h₂
    exact ⟨(hF z).mp h₁, h₂⟩
  have hstep {z : Fin m → Bool} {i : Fin m} (hz : z ∈ F \ B)
      (hz' : toggle z i ∈ F \ B) (hi : z i = false) :
      Joined N ω (x z - 1) (x (toggle z i) - 1) := by
    obtain ⟨h₁, h₂, h₃⟩ := hmem hz
    obtain ⟨h₄, h₅, -⟩ := hmem hz'
    have hxz : x (toggle z i) = x z + E i := by
      rw [hx, hx, offset, lift_toggle hi, ← add_assoc]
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
    obtain ⟨z, rfl⟩ := mem_fibre.mp hyS
    rw [← hx] at hyR hyj ⊢
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨(hF z).mpr hyR, fun h ↦ hyj (hpath h).2⟩, rfl⟩

/-- **The anchor of a fibre.** With the constant `τ` of the lemma on random sites, the fibre has an
anchor for `b = δ 2^m`, up to an error that comes from the defective points and the split pairs. -/
theorem real_fibre_not_good_le {p₀ δ : ℝ} (hp₀ : 0 < p₀) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ {K : ℕ → ℝ≥0} {N R n M m w : ℕ} {E : ℕ → ℕ}, m₀ ≤ m →
      p₀ ≤ (lineLaw K).real (Rich R n 0) → (∀ j < m, 3 * E j ≤ E (j + 1)) → 4 * R < E 0 →
      1 ≤ w → (∀ z : Fin m → Bool, w + offset E z ≤ N) →
      (lineLaw K).real (Good N R n M (fibre E m w) (δ * 2 ^ m))ᶜ ≤
        Real.exp (-(2 : ℝ) ^ ((m : ℝ) / 2)) + m / (τ * 2 ^ m) * ∑ z : Fin m → Bool,
          ((lineLaw K).real (Defective R n M (w + offset E z : ℕ)) +
            ∑ i, (lineLaw K).real (Cut N R n M w E z i)) := by
  obtain ⟨τ, hτ, m₀, h⟩ := exists_component_sites_of_card_le_div hp₀ hδ
  refine ⟨τ, hτ, max m₀ 1, le_max_right _ _, fun {K N R n M m w E} hm hp hE hR hw hN ↦ ?_⟩
  let x (z : Fin m → Bool) : ℕ := w + offset E z
  let A (z : Fin m → Bool) : Set (Config 1) := Rich R n (x z)
  have hA (z : Fin m → Bool) : MeasurableSet (A z) := measurableSet_rich R n _
  have hind : iIndepSet A (lineLaw K) := by
    refine iIndepSet_of_det _ (T := fun z ↦ window R (x z)) (fun z z' hne ↦ ?_)
      (fun z ↦ det_rich R n _) hA
    have h₁ := le_two_mul_abs_lift_sub hE hne
    have h₂ : 2 * (R : ℤ) < |(offset E z : ℤ) - offset E z'| := by
      have : (4 * R : ℤ) < E 0 := by exact_mod_cast hR
      linarith
    refine disjoint_window ?_
    simp only [x]
    push_cast
    rcases lt_abs.mp h₂ with h | h
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  set U : Set (Config 1) := {ω | ∀ B : Finset (Fin m → Bool), (#B : ℝ) ≤ τ * 2 ^ m / m →
    ∃ x ∈ sites A ω \ B, (#{y ∈ sites A ω | ¬CubeJoined (sites A ω \ B) x y} : ℝ) ≤
      δ * 2 ^ m} with hU
  have hUm : MeasurableSet U := CubeSplit.measurableSet_sites hA
    fun F ↦ ∀ B : Finset (Fin m → Bool), (#B : ℝ) ≤ τ * 2 ^ m / m →
      ∃ x ∈ F \ B, (#{y ∈ F | ¬CubeJoined (F \ B) x y} : ℝ) ≤ δ * 2 ^ m
  have h₁ : (lineLaw K).real Uᶜ ≤ Real.exp (-(2 : ℝ) ^ ((m : ℝ) / 2)) := by
    have := h (lineLaw K) A ((le_max_left _ _).trans hm) hA hind
      fun z ↦ hp.trans_eq (real_rich K R n _).symm
    rw [probReal_compl_eq_one_sub hUm]
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin m → Bool) → Set (Config 1), ∀ z, Y z =
      Defective R n M (x z) ∪ ⋃ i, Cut N R n M w E z i := ⟨_, fun _ ↦ rfl⟩
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr ((le_max_right m₀ 1).trans hm)
  have h₂ := real_many_le (lineLaw K) univ Y (a := τ * 2 ^ m / m) (by positivity)
  have h₃ : (∑ z, (lineLaw K).real (Y z)) / (τ * 2 ^ m / m) ≤ m / (τ * 2 ^ m) *
      ∑ z : Fin m → Bool, ((lineLaw K).real (Defective R n M (w + offset E z : ℕ)) +
        ∑ i, (lineLaw K).real (Cut N R n M w E z i)) := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ ?_) (by positivity)
    rw [hY]
    exact (measureReal_union_le _ _).trans (add_le_add_right (measureReal_iUnion_fintype_le _) _)
  refine le_trans (measureReal_mono fun ω hω ↦ ?_)
    ((measureReal_union_le _ _).trans (add_le_add h₁ (h₂.trans h₃)))
  by_contra hno
  rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hno
  obtain ⟨hωU, hωY⟩ := hno
  have hωY : (#{z | ω ∈ Y z} : ℝ) ≤ τ * 2 ^ m / m := (not_le.mp hωY).le
  obtain ⟨z₀, hz₀, hcard⟩ := hωU _ hωY
  refine hω (good_fibre (F := sites A ω) (B := univ.filter fun z ↦ ω ∈ Y z) (x := x)
    (fun _ ↦ rfl) (fun z ↦ by simp [sites, A]) (fun z ↦ ?_) hw hN hz₀ hcard)
  rw [mem_filter, hY, Set.mem_union, Set.mem_iUnion]
  exact and_iff_right (mem_univ _)

/-! ### Two fibres -/

/-- Take two neighbouring fibres, which differ by a step `F` that is short or one of the steps
`E j`. With high probability at least `ϑ² 2^m / 8` points `x` of the first fibre are such that `x`
and `x + F` are rich. -/
theorem real_few_fibre_pairs_le (K : ℕ → ℝ≥0) (n w : ℕ) {F : ℕ} (hm : 1 ≤ m)
    (hE : ∀ j < m, 3 * E j ≤ E (j + 1)) (hR : 8 * R < E 0)
    (hF : 4 * F ≤ E 0 ∨ ∃ j < m, F = E j) :
    (lineLaw K).real {ω | (#(pairs R n (fibre E m w) F ω) : ℝ) ≤
        (lineLaw K).real (Rich R n 0) ^ 2 / 8 * 2 ^ m} ≤
      Real.exp (-((lineLaw K).real (Rich R n 0) ^ 2 / 8 * 2 ^ m)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hR' : (8 * R : ℤ) < E 0 := by exact_mod_cast hR
  obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), 4 * F ≤ E 0 ∨ F = E j := by
    rcases hF with h | ⟨j, hj, h⟩
    exacts [⟨0, .inl h⟩, ⟨⟨j, hj⟩, .inr h⟩]
  let ins (y : Fin m → Bool) : Fin (m + 1) → Bool := j.insertNth (α := fun _ ↦ Bool) false y
  have hins (y : Fin m → Bool) : ins y j = false := Fin.insertNth_apply_same ..
  have hinj : Function.Injective ins :=
    Fin.insertNth_right_injective (α := fun _ ↦ Bool) (p := j) false
  have h₁ (y y' : Fin m → Bool) (hne : y ≠ y') :
      (E 0 : ℤ) ≤ 2 * |((w + offset E (ins y) : ℕ) : ℤ) - (w + offset E (ins y') : ℕ)| := by
    have := le_two_mul_abs_lift_sub hE (hinj.ne hne)
    push_cast
    rwa [add_sub_add_left_eq_sub]
  have h₂ (y y' : Fin m → Bool) (hne : y ≠ y') : (E 0 : ℤ) ≤
      4 * |((w + offset E (ins y) : ℕ) : ℤ) + F - (w + offset E (ins y') : ℕ)| := by
    rcases hj with h | h
    · have h₃ := h₁ y y' hne
      have h₄ : |((w + offset E (ins y) : ℕ) : ℤ) - (w + offset E (ins y') : ℕ)| ≤
          |((w + offset E (ins y) : ℕ) : ℤ) + F - (w + offset E (ins y') : ℕ)| + F := by
        generalize ((w + offset E (ins y) : ℕ) : ℤ) = u
        generalize ((w + offset E (ins y') : ℕ) : ℤ) = v
        have h₅ := abs_sub (u + F - v) F
        rwa [abs_of_nonneg (Int.natCast_nonneg F), show u + F - v - F = u - v by ring] at h₅
      have h₅ : (4 * F : ℤ) ≤ E 0 := by exact_mod_cast h
      linarith
    · have hne' : toggle (ins y) j ≠ ins y' := fun h' ↦ by
        have := congrFun h' j
        rw [hins, toggle, Function.update_self, hins] at this
        exact absurd this (by simp)
      have h₃ := le_two_mul_abs_lift_sub hE hne'
      rw [lift_toggle (hins y)] at h₃
      push_cast at h₃ ⊢
      rw [h, show (w : ℤ) + offset E (ins y) + E j - (w + offset E (ins y')) =
        offset E (ins y) + E j - offset E (ins y') by ring]
      have := abs_nonneg ((offset E (ins y) : ℤ) + E j - offset E (ins y'))
      linarith
  have h := real_few_pairs_le (R := R) (d := F) K n
    (x := fun y : Fin m → Bool ↦ w + offset E (ins y))
    (fun y y' hne ↦ by linarith [h₁ y y' hne]) fun y y' hne ↦ by linarith [h₂ y y' hne]
  have he : (lineLaw K).real (Rich R n 0) ^ 2 / 4 * (Fintype.card (Fin m → Bool) : ℕ) =
      (lineLaw K).real (Rich R n 0) ^ 2 / 8 * 2 ^ (m + 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  rw [he] at h
  refine (measureReal_mono fun ω hω ↦ ?_).trans h
  have hω : (#(pairs R n (fibre E (m + 1) w) F ω) : ℝ) ≤ _ := hω
  refine le_trans (Nat.cast_le.mpr
    (card_le_card_of_injOn (fun y ↦ w + offset E (ins y)) (fun y hy ↦ ?_) fun y _ y' _ h ↦ ?_)) hω
  · exact mem_filter.mpr ⟨mem_fibre.mpr ⟨ins y, rfl⟩, (mem_filter.mp hy).2⟩
  · exact hinj (offset_injective hE (by omega) h)

end StatMech.Excess.Fibres
