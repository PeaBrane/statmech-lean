module

public import StatMech.Percolation.CriticalDensity.InterfaceBasic
public import StatMech.Percolation.PowersOfTwo.CubeSplit

/-!
# Classes of points of the cube

Let a relation be given on a set `G` of points of the cube `{0,1}^m` that contains almost all
points. If few pairs of neighbours in `G` are not related, then by the isoperimetric inequality one
class contains almost all points. For random sets and relations this gives a bound for the
probability that there is no such class.

* `exists_majority`: the class.
* `real_many_le`: Markov's inequality for a number of events, which need not be measurable.
* `real_no_majority_le`: the probability that there is no such class.
* `num`: the number with given binary digits.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Classical
namespace StatMech.Excess.Majority
open CubeSplit (toggle toggle_toggle)

variable {m : ℕ}

/-! ### The class -/

/-- If the points outside `G` and the pairs of neighbours in `G` that are not related are few, then
the class of some point of `G` contains all but at most `2 ε` points of the cube. -/
theorem exists_majority (hm : 0 < m) {G : Finset (Fin m → Bool)}
    {r : (Fin m → Bool) → (Fin m → Bool) → Prop} (hr : ∀ x ∈ G, r x x)
    (hs : ∀ x y, r x y → r y x) (ht : ∀ x y z, r x y → r y z → r x z) {ε : ℝ} (hε : 0 < ε)
    (hε' : 4 * ε < 2 ^ m) (h₁ : √m * #Gᶜ ≤ ε / 4)
    (h₂ : √m * #{e : (Fin m → Bool) × Fin m | e.1 e.2 = false ∧ e.1 ∈ G ∧ toggle e.1 e.2 ∈ G ∧
      ¬r e.1 (toggle e.1 e.2)} ≤ ε / 4) :
    ∃ x ∈ G, (#{y | ¬(y ∈ G ∧ r x y)} : ℝ) ≤ 2 * ε := by
  set E : Finset ((Fin m → Bool) × Fin m) := {e | e.1 e.2 = false ∧ e.1 ∈ G ∧ toggle e.1 e.2 ∈ G ∧
      ¬r e.1 (toggle e.1 e.2)} with hE
  have hsq : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hm)
  have hGc : (#Gᶜ : ℝ) ≤ ε / 4 := (le_mul_of_one_le_left (Nat.cast_nonneg _) hsq).trans h₁
  have hcard : (#G : ℝ) + #Gᶜ = 2 ^ m := by
    have := card_add_card_compl G
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hU (U) (hUG : U ⊆ G) (hc : ∀ x ∈ U, ∀ y ∈ G, r x y → y ∈ U) :
      (#U : ℝ) ≤ ε ∨ (#(G \ U) : ℝ) ≤ ε := by
    by_contra! hno
    obtain ⟨hU₁, hU₂⟩ := hno
    have hsub : ({x | x ∉ U ∧ ∃ i, Function.update x i (!x i) ∈ U} : Finset _) ⊆
        Gᶜ ∪ (E.image (fun e ↦ e.1) ∪ E.image fun e ↦ toggle e.1 e.2) := by
      intro x hx
      obtain ⟨-, hxU, i, hi⟩ := mem_filter.mp hx
      by_cases hxG : x ∈ G
      swap
      · exact mem_union_left _ (mem_compl.mpr hxG)
      refine mem_union_right _ ?_
      have hnr : ¬r (toggle x i) x := fun h ↦ hxU (hc _ hi x hxG h)
      cases hxi : x i with
      | false =>
        exact mem_union_left _ (mem_image.mpr ⟨(x, i), mem_filter.mpr ⟨mem_univ _, hxi, hxG,
          hUG hi, fun h ↦ hnr (hs _ _ h)⟩, rfl⟩)
      | true =>
        refine mem_union_right _ (mem_image.mpr ⟨(toggle x i, i), mem_filter.mpr ⟨mem_univ _,
          by simp [toggle, hxi], hUG hi, ?_, ?_⟩, toggle_toggle x i⟩)
        · rw [toggle_toggle]
          exact hxG
        · rw [toggle_toggle]
          exact hnr
    have h₃ : (#{x | x ∉ U ∧ ∃ i, Function.update x i (!x i) ∈ U} : ℝ) ≤ #Gᶜ + 2 * #E := by
      have h := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
      have h' : #{x | x ∉ U ∧ ∃ i, Function.update x i (!x i) ∈ U} ≤ #Gᶜ + 2 * #E := by
        refine h.trans (le_of_eq ?_)
        ring
      exact_mod_cast h'
    have h₄ := (vertex_boundary m U).trans (mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg _))
    have hUG' : (#(G \ U) : ℝ) + #U = #G := by
      exact_mod_cast card_sdiff_add_card_eq_card hUG
    have hT : (0 : ℝ) < 2 ^ m := by positivity
    have h₅ : ε / 2 ≤ #U * (1 - #U / 2 ^ m) := by
      have h₀ : (0 : ℝ) ≤ #Gᶜ := Nat.cast_nonneg _
      rw [one_sub_div hT.ne', ← mul_div_assoc, le_div_iff₀ hT]
      rcases le_total (#U : ℝ) (2 ^ m / 2) with h | h
      · nlinarith
      · nlinarith
    have h₆ : (17 : ℝ) / 10 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have h₇ := mul_le_mul h₆ h₅ (by positivity) (Real.sqrt_nonneg 3)
    have h₈ : √(m : ℝ) * (#Gᶜ + 2 * #E) = √m * #Gᶜ + 2 * (√m * #E) := by ring
    linarith
  obtain ⟨x, hx, h⟩ := exists_class hr ht hU (by linarith)
  refine ⟨x, hx, ?_⟩
  have hsub : ({y | ¬(y ∈ G ∧ r x y)} : Finset _) ⊆ {y ∈ G | ¬r x y} ∪ Gᶜ := by
    intro y hy
    have hy := (mem_filter.mp hy).2
    by_cases hyG : y ∈ G
    · exact mem_union_left _ (mem_filter.mpr ⟨hyG, fun h ↦ hy ⟨hyG, h⟩⟩)
    · exact mem_union_right _ (mem_compl.mpr hyG)
  have h₃ : (#{y | ¬(y ∈ G ∧ r x y)} : ℝ) ≤ #{y ∈ G | ¬r x y} + #Gᶜ := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith

/-! ### Markov's inequality -/

/-- At least `a` of a number of events occur with probability at most the sum of their
probabilities, divided by `a`. The events need not be measurable. -/
theorem real_many_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Finset ι) (Y : ι → Set Ω) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ #{i ∈ I | ω ∈ Y i}} ≤ (∑ i ∈ I, μ.real (Y i)) / a := by
  let Z (i : ι) : Set Ω := toMeasurable μ (Y i)
  have hZ (i : ι) : MeasurableSet (Z i) := measurableSet_toMeasurable _ _
  have hi (i : ι) : Integrable ((Z i).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hZ i)
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω ↦ ∑ i ∈ I, (Z i).indicator (1 : Ω → ℝ) ω)
    (.of_forall fun ω ↦ sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (integrable_finsetSum _ fun i _ ↦ hi i) a
  rw [integral_finsetSum _ fun i _ ↦ hi i] at h
  rw [le_div_iff₀ ha, mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ ?_) ha.le).trans
    (h.trans_eq (sum_congr rfl fun i _ ↦ ?_))
  · have hω : a ≤ #{i ∈ I | ω ∈ Y i} := hω
    change a ≤ ∑ i ∈ I, (Z i).indicator (1 : Ω → ℝ) ω
    refine hω.trans ?_
    simp only [Set.indicator_apply, Pi.one_apply, sum_boole]
    exact Nat.cast_le.mpr (card_le_card fun i hi ↦ mem_filter.mpr
      ⟨(mem_filter.mp hi).1, subset_toMeasurable _ _ (mem_filter.mp hi).2⟩)
  · rw [integral_indicator_one (hZ i), measureReal_def, measure_toMeasurable, measureReal_def]

/-- Let the class of each good point contain it, and let `Σ₁` and `Σ₂` be the sums of the
probabilities that a point is not good, and that two neighbours are good and not related. Then with
probability at least `1 - 4 √m (Σ₁ + Σ₂) / (δ 2^m)` the class of some good point contains all but
at most `2 δ 2^m` points. -/
theorem real_no_majority_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : 0 < m) {Good : (Fin m → Bool) → Set Ω}
    {r : Ω → (Fin m → Bool) → (Fin m → Bool) → Prop} (hr : ∀ ω x, ω ∈ Good x → r ω x x)
    (hs : ∀ ω x y, r ω x y → r ω y x) (ht : ∀ ω x y z, r ω x y → r ω y z → r ω x z) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : 4 * δ < 1) :
    μ.real {ω | ¬∃ x, ω ∈ Good x ∧ (#{y | ¬(ω ∈ Good y ∧ r ω x y)} : ℝ) ≤ 2 * (δ * 2 ^ m)} ≤
      4 * √m / (δ * 2 ^ m) * (∑ x, μ.real (Good x)ᶜ + ∑ e : (Fin m → Bool) × Fin m,
        μ.real {ω | e.1 e.2 = false ∧ ω ∈ Good e.1 ∧ ω ∈ Good (toggle e.1 e.2) ∧
          ¬r ω e.1 (toggle e.1 e.2)}) := by
  have hsq : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin m → Bool) × Fin m → Set Ω, ∀ e, Y e = {ω | e.1 e.2 = false ∧
    ω ∈ Good e.1 ∧ ω ∈ Good (toggle e.1 e.2) ∧ ¬r ω e.1 (toggle e.1 e.2)} := ⟨_, fun _ ↦ rfl⟩
  set a : ℝ := δ * 2 ^ m / 4 / √m with ha
  have ha₀ : 0 < a := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z : (Fin m → Bool) → Set Ω, ∀ x, Z x = (Good x)ᶜ := ⟨_, fun _ ↦ rfl⟩
  have h₁ := real_many_le μ univ Z ha₀
  have h₂ := real_many_le μ univ Y ha₀
  have hsub : {ω | ¬∃ x, ω ∈ Good x ∧ (#{y | ¬(ω ∈ Good y ∧ r ω x y)} : ℝ) ≤ 2 * (δ * 2 ^ m)} ⊆
      {ω | a ≤ #{x ∈ (univ : Finset (Fin m → Bool)) | ω ∈ Z x}} ∪
        {ω | a ≤ #{e ∈ (univ : Finset ((Fin m → Bool) × Fin m)) | ω ∈ Y e}} := by
    intro ω hω
    by_contra hno
    rw [Set.mem_union, not_or] at hno
    have h₃ : (#{x | ω ∈ Z x} : ℝ) < a := not_le.mp hno.1
    have h₄ : (#{e | ω ∈ Y e} : ℝ) < a := not_le.mp hno.2
    have hmul (c : ℝ) (hc : c < a) : √m * c ≤ δ * 2 ^ m / 4 := by
      have := mul_le_mul_of_nonneg_left hc.le hsq.le
      rwa [ha, mul_div_cancel₀ _ hsq.ne'] at this
    obtain ⟨G, hG⟩ : ∃ G : Finset (Fin m → Bool), ∀ x, x ∈ G ↔ ω ∈ Good x :=
      ⟨univ.filter fun x ↦ ω ∈ Good x, fun x ↦ by simp⟩
    have hGc : Gᶜ = univ.filter fun x ↦ ω ∈ Z x := by
      ext x
      simp [hG, hZ]
    have hT : (0 : ℝ) < 2 ^ m := by positivity
    obtain ⟨x, hx, h⟩ := exists_majority hm (G := G) (r := r ω) (fun x hx ↦ hr ω x ((hG x).mp hx))
      (hs ω) (ht ω) (ε := δ * 2 ^ m) (by positivity) (by nlinarith) (hmul _ (by rwa [hGc]))
      (hmul _ (by
        refine lt_of_eq_of_lt (congrArg (fun S : Finset _ ↦ (#S : ℝ)) ?_) h₄
        ext e
        simp only [mem_filter, mem_univ, true_and, hG, hY, Set.mem_ofPred_eq]))
    refine hω ⟨x, (hG x).mp hx, le_of_eq_of_le (congrArg (fun S : Finset _ ↦ (#S : ℝ)) ?_) h⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, hG]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq ?_))
  simp only [hZ, hY]
  rw [← add_div, ha]
  field_simp

/-! ### Binary digits -/

/-- The points of the cube as the binary digits of the numbers below `2^m`. -/
def numEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The number with the binary digits `x`. -/
def num (x : Fin m → Bool) : ℕ := numEquiv m x

theorem num_eq (x : Fin m → Bool) : num x = ∑ i, (if x i then 1 else 0) * 2 ^ (i : ℕ) := by
  unfold num numEquiv
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  congr 1
  change ((finTwoEquiv.symm (x i) : Fin 2) : ℕ) = _
  cases x i <;> rfl

theorem num_lt (x : Fin m → Bool) : num x < 2 ^ m := (numEquiv m x).2

theorem num_injective : Function.Injective (num : (Fin m → Bool) → ℕ) :=
  Fin.val_injective.comp (numEquiv m).injective

theorem exists_num {a : ℕ} (h : a < 2 ^ m) : ∃ x : Fin m → Bool, num x = a :=
  ⟨(numEquiv m).symm ⟨a, h⟩, by simp [num]⟩

theorem num_toggle {x : Fin m → Bool} {i : Fin m} (h : x i = false) :
    num (toggle x i) = num x + 2 ^ (i : ℕ) := by
  rw [num_eq, num_eq, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase univ (fun j ↦ (if x j then 1 else 0) * 2 ^ (j : ℕ)) (mem_univ i)]
  have h' : ∑ j ∈ univ.erase i, (if toggle x i j then 1 else 0) * 2 ^ (j : ℕ) =
      ∑ j ∈ univ.erase i, (if x j then 1 else 0) * 2 ^ (j : ℕ) :=
    sum_congr rfl fun j hj ↦ by rw [toggle, Function.update_of_ne (mem_erase.mp hj).1]
  rw [h']
  simp only [toggle, Function.update_self, h, Bool.not_false, ite_true]
  simp
  ring

end StatMech.Excess.Majority
