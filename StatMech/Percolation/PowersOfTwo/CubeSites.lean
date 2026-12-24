module

public import StatMech.Percolation.CriticalDensity.InterfaceBasic
public import StatMech.Percolation.PowersOfTwo.CubeSplit
public import Mathlib.Probability.Moments.Basic

/-!
# Random sites on the cube, with a small set removed

A random subset `F` of the cube `{0,1}^m` contains the points independently, each with probability
at least `p₀`. Outside an event of exponentially small probability the following holds for every set
`B` of at most `2^m / m^4` points, which may depend on `F`. Some component of `F \ B` contains all
but `C 2^m / m` points of `F`.

For a point `y` and directions `i ≠ j`, consider the directions `l` for which the three points
reached from `y` by changes of the digits `l`, `i`, `j` lie in `F`. For different `l` these are
different points. So the number of these `l` is a sum of independent variables, and by Chernoff's
bound it is at least a positive proportion of `m`, up to a probability `exp (-q m)`. The rest of the
proof is not random.

* `real_few_events_le`: Chernoff's bound for the number of independent events that occur.
* `exists_component_sites`: the large component.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Classical
namespace StatMech.Excess

/-- The random set of the points `x` for which the event `A x` occurs. -/
def sites {m : ℕ} {Ω : Type*} (A : (Fin m → Bool) → Set Ω) (ω : Ω) : Finset (Fin m → Bool) :=
  {x | ω ∈ A x}

section Events

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Chernoff's bound.** Of `n` independent events of probability at least `r`, more than `r n / 4`
occur, except with probability `exp (-(r n / 4))`. -/
theorem real_few_events_le [Fintype κ] {E : κ → Set Ω} (hE : ∀ l, MeasurableSet (E l))
    (hi : iIndepSet E μ) {r : ℝ} (hr : ∀ l, r ≤ μ.real (E l)) :
    μ.real {ω | (#{l | ω ∈ E l} : ℝ) ≤ r / 4 * Fintype.card κ} ≤
      Real.exp (-(r / 4 * Fintype.card κ)) := by
  let X (l : κ) : Ω → ℝ := (E l).indicator fun _ ↦ 1
  have hX (l : κ) : Measurable (X l) := measurable_const.indicator (hE l)
  have hind : iIndepFun X μ := hi.iIndepFun_indicator
  have hsum (ω : Ω) : (∑ l, X l) ω = #{l | ω ∈ E l} := by
    simp [X, Finset.sum_apply, Set.indicator_apply]
  have hmeas : Measurable fun ω ↦ (∑ l, X l) ω := by
    simp only [Finset.sum_apply]
    exact Finset.measurable_sum _ fun l _ ↦ hX l
  have h₁ := measure_le_le_exp_mul_mgf (μ := μ) (X := ∑ l, X l) (t := -1)
    (r / 4 * Fintype.card κ) (by norm_num) (.of_bound (by fun_prop) 1 (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, hsum]
      have : (0 : ℝ) ≤ #{l | ω ∈ E l} := Nat.cast_nonneg _
      linarith))
  have hmgf (l : κ) : mgf (X l) μ (-1) ≤ Real.exp (-(r / 2)) := by
    have hpt (ω : Ω) : Real.exp (-1 * X l ω) ≤ 1 - 1 / 2 * X l ω := by
      by_cases h : ω ∈ E l
      · have h₂ : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
        simp only [X, Set.indicator_of_mem h, mul_one]
        linarith
      · simp [X, Set.indicator_of_notMem h]
    have hi₁ : Integrable (X l) μ := (integrable_const 1).indicator (hE l)
    have hi₂ : Integrable (fun ω ↦ Real.exp (-1 * X l ω)) μ :=
      .of_bound (by fun_prop) 1 (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have : 0 ≤ X l ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        linarith)
    refine (integral_mono hi₂ ((integrable_const 1).sub (hi₁.const_mul (1 / 2))) hpt).trans ?_
    have h₃ : ∫ ω, X l ω ∂μ = μ.real (E l) := integral_indicator_one (hE l)
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const 1) (hi₁.const_mul _), integral_const_mul, h₃]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [Real.add_one_le_exp (-(r / 2)), hr l]
  have h₂ : mgf (∑ l, X l) μ (-1) ≤ Real.exp (-(r / 2)) ^ Fintype.card κ := by
    rw [hind.mgf_sum hX]
    refine (prod_le_prod₀ (fun l _ ↦ mgf_nonneg) fun l _ ↦ hmgf l).trans_eq ?_
    rw [prod_const, card_univ]
  simp only [hsum] at h₁
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

omit [IsProbabilityMeasure μ] in
/-- Intersections over disjoint groups of independent events are independent. -/
theorem iIndepSet_biInter {A : ι → Set Ω} (hA : ∀ x, MeasurableSet (A x)) (hi : iIndepSet A μ)
    (G : κ → Finset ι) (hG : ∀ l l', l ≠ l' → Disjoint (G l) (G l')) :
    iIndepSet (fun l ↦ ⋂ x ∈ G l, A x) μ := by
  rw [iIndepSet_iff_meas_biInter fun l ↦ Finset.measurableSet_biInter _ fun x _ ↦ hA x]
  intro s
  rw [← Finset.set_biInter_biUnion, hi.meas_biInter, prod_biUnion fun a _ b _ h ↦ hG a b h]
  exact prod_congr rfl fun l _ ↦ (hi.meas_biInter _).symm

omit [IsProbabilityMeasure μ] in
theorem pow_card_le_real {A : ι → Set Ω} (hi : iIndepSet A μ) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ x, p ≤ μ.real (A x)) (G : Finset ι) : p ^ #G ≤ μ.real (⋂ x ∈ G, A x) := by
  rw [measureReal_def, hi.meas_biInter, ENNReal.toReal_prod, ← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ hp) fun x _ ↦ h x

end Events

namespace CubeSplit

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {A : (Fin m → Bool) → Set Ω} {p : ℝ}

theorem measurableSet_sites (hA : ∀ x, MeasurableSet (A x))
    (P : Finset (Fin m → Bool) → Prop) : MeasurableSet {ω | P (sites A ω)} := by
  have h : {ω | P (sites A ω)} = ⋃ F ∈ {F | P F}, ⋂ x, {ω | ω ∈ A x ↔ x ∈ F} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    constructor
    · exact fun h ↦ ⟨_, h, fun x ↦ by simp [sites]⟩
    · rintro ⟨F, hF, h⟩
      have : sites A ω = F := by
        ext x
        simp [sites, h x]
      rwa [this]
  rw [h]
  refine .biUnion (Set.to_countable _) fun F _ ↦ .iInter fun x ↦ ?_
  by_cases hx : x ∈ F
  · have h : {ω | ω ∈ A x ↔ x ∈ F} = A x := by
      ext ω
      simp [hx]
    rw [h]
    exact hA x
  · have h : {ω | ω ∈ A x ↔ x ∈ F} = (A x)ᶜ := by
      ext ω
      simp [hx]
    rw [h]
    exact (hA x).compl

/-- The three points reached from `y` by changes of the digits `l`, `i`, `j`. -/
def triple (y : Fin m → Bool) (i j l : Fin m) : Finset (Fin m → Bool) :=
  {toggle y l, toggle (toggle y l) i, toggle (toggle (toggle y l) i) j}

theorem apply_of_mem_triple {x y : Fin m → Bool} {i j k l : Fin m} (hi : k ≠ i) (hj : k ≠ j)
    (h : x ∈ triple y i j l) : x k = toggle y l k := by
  simp only [triple, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · rfl
  · exact Function.update_of_ne hi _ _
  · exact (Function.update_of_ne hj _ _).trans (Function.update_of_ne hi _ _)

theorem disjoint_triple (y : Fin m → Bool) {i j l l' : Fin m} (hi : l ≠ i) (hj : l ≠ j)
    (h : l ≠ l') : Disjoint (triple y i j l) (triple y i j l') := by
  refine Finset.disjoint_left.mpr fun x h₁ h₂ ↦ ?_
  have h₃ := (apply_of_mem_triple hi hj h₁).symm.trans (apply_of_mem_triple hi hj h₂)
  rw [toggle, toggle, Function.update_self, Function.update_of_ne h] at h₃
  simp at h₃

/-- A given triple `(y, i, j)` has few paths with probability at most `exp (-q m)`. -/
theorem real_mem_few_le (μ : Measure Ω) [IsProbabilityMeasure μ] (hA : ∀ x, MeasurableSet (A x))
    (hi : iIndepSet A μ) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp : ∀ x, p ≤ μ.real (A x)) (hm : 4 ≤ m)
    (t : (Fin m → Bool) × Fin m × Fin m) :
    μ.real {ω | t ∈ few (p ^ 3 / 8) (sites A ω)} ≤ Real.exp (-(p ^ 3 / 8 * m)) := by
  obtain ⟨y, i, j⟩ := t
  rcases eq_or_ne i j with rfl | hij
  · have : {ω | (y, i, i) ∈ few (p ^ 3 / 8) (sites A ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ (mem_filter.mp h).2.1 rfl
    rw [this, measureReal_empty]
    exact (Real.exp_pos _).le
  let κ := {l : Fin m // l ≠ i ∧ l ≠ j}
  let E (l : κ) : Set Ω := ⋂ x ∈ triple y i j l, A x
  have hE (l : κ) : MeasurableSet (E l) := Finset.measurableSet_biInter _ fun x _ ↦ hA x
  have hEi : iIndepSet E μ := iIndepSet_biInter hA hi (fun l : κ ↦ triple y i j l)
    fun l l' h ↦ disjoint_triple y l.2.1 l.2.2 fun h' ↦ h (Subtype.ext h')
  have hEp (l : κ) : p ^ 3 ≤ μ.real (E l) :=
    (pow_le_pow_of_le_one hp₀.le hp₁ card_le_three).trans (pow_card_le_real hi hp₀.le hp _)
  have hκ : m ≤ Fintype.card κ + 2 := by
    have h₁ : Fintype.card κ = #({i, j} : Finset (Fin m))ᶜ := by
      rw [Fintype.card_subtype]
      congr 1
      ext l
      simp
    have h₂ := card_add_card_compl ({i, j} : Finset (Fin m))
    rw [card_pair hij, Fintype.card_fin] at h₂
    omega
  have hκ' : p ^ 3 / 8 * m ≤ p ^ 3 / 4 * Fintype.card κ := by
    have h₁ : (m : ℝ) ≤ 2 * Fintype.card κ := by exact_mod_cast (by omega : m ≤ 2 * Fintype.card κ)
    have := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ p ^ 3 / 8)
    linarith
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((real_few_events_le hE hEi hEp).trans
    (Real.exp_le_exp.mpr (neg_le_neg hκ')))
  have h₁ := (mem_filter.mp hω).2.2
  refine le_trans (Nat.cast_le.mpr ?_) (h₁.le.trans hκ')
  refine card_le_card_of_injOn Subtype.val (fun l hl ↦ ?_) Subtype.val_injective.injOn
  have h₂ : ∀ x ∈ triple y i j l, ω ∈ A x := by simpa [E] using (mem_filter.mp hl).2
  have h₃ (x) (hx : x ∈ triple y i j l) : x ∈ sites A ω := mem_filter.mpr ⟨mem_univ _, h₂ x hx⟩
  exact mem_filter.mpr ⟨mem_univ _, l.2, h₃ _ (mem_insert_self _ _),
    h₃ _ (mem_insert_of_mem (mem_insert_self _ _)),
    h₃ _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩

theorem real_card_few_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : ∀ x, MeasurableSet (A x)) (hi : iIndepSet A μ) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hp : ∀ x, p ≤ μ.real (A x)) (hm : 4 ≤ m) :
    μ.real {ω | (2 : ℝ) ^ m / m ^ 2 ≤ #(few (p ^ 3 / 8) (sites A ω))} ≤
      m ^ 4 * Real.exp (-(p ^ 3 / 8 * m)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h := Interface.card_events_markov (μ := μ)
    (univ : Finset ((Fin m → Bool) × Fin m × Fin m))
    (Y := fun t ↦ {ω | t ∈ few (p ^ 3 / 8) (sites A ω)}) (fun t ↦
      measurableSet_sites hA fun F ↦ t ∈ few (p ^ 3 / 8) F)
    (fun t _ ↦ real_mem_few_le μ hA hi hp₀ hp₁ hp hm t) (t := 2 ^ m / m ^ 2) (by positivity)
  refine (measureReal_mono fun ω hω ↦ ?_).trans (h.trans_eq ?_)
  · have hω : (2 : ℝ) ^ m / m ^ 2 ≤ #(few (p ^ 3 / 8) (sites A ω)) := hω
    refine hω.trans_eq (congrArg Nat.cast (congrArg card ?_))
    ext t
    simp
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  push_cast
  field_simp

end CubeSplit

open CubeSplit

/-- **Random sites on the cube, with a small set removed.** Let a random subset `F` of `{0,1}^m`,
`m ≥ 2`, contain the points independently, each with probability at least `p₀ > 0`. With probability
at least `1 - C exp (-c m)`, for every `B` with at most `2^m / m^4` points some component of `F \ B`
contains all but `C 2^m / m` points of `F`. Here `c, C > 0` depend only on `p₀`, and `B` may depend
on `F`. -/
theorem exists_component_sites {p₀ : ℝ} (hp₀ : 0 < p₀) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : (Fin m → Bool) → Set Ω), 2 ≤ m → (∀ x, MeasurableSet (A x)) → iIndepSet A μ →
      (∀ x, p₀ ≤ μ.real (A x)) →
      1 - C * Real.exp (-(c * m)) ≤ μ.real {ω | ∀ B : Finset (Fin m → Bool),
        (#B : ℝ) ≤ 2 ^ m / m ^ 4 → ∃ x ∈ sites A ω \ B,
          (#{y ∈ sites A ω | ¬CubeJoined (sites A ω \ B) x y} : ℝ) ≤ C * 2 ^ m / m} := by
  set p := min p₀ 1 with hpdef
  have hp : 0 < p := lt_min hp₀ one_pos
  have hp₁ : p ≤ 1 := min_le_right _ _
  set q := p ^ 3 / 8 with hqdef
  have hq : 0 < q := by positivity
  have hq₁ : q ≤ 1 := by
    have := pow_le_one₀ (n := 3) hp.le hp₁
    linarith
  set a := (18 * (1 + 3 / q) + 2) / q
  set m₀ := ⌈a⌉₊ + 4
  set C := 24 * (2 / q) ^ 4 + Real.exp (q / 2 * m₀) + (6 * (1 + 3 / q) + 1) with hC
  have h₁ : 0 < 24 * (2 / q) ^ 4 := by positivity
  have h₂ := Real.exp_pos (q / 2 * m₀)
  have h₃ : 0 < 6 * (1 + 3 / q) + 1 := by positivity
  have hC₀ : 0 < C := by linarith
  refine ⟨q / 2, C, by positivity, hC₀, fun {m Ω} _ μ _ A hm hA hi hpA ↦ ?_⟩
  rcases lt_or_ge m m₀ with hlt | hge
  · refine le_trans ?_ measureReal_nonneg
    have h₄ : Real.exp (q / 2 * m) ≤ C := by
      have : Real.exp (q / 2 * m) ≤ Real.exp (q / 2 * m₀) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlt.le) (by positivity))
      linarith
    have h₅ := mul_le_mul_of_nonneg_right h₄ (Real.exp_pos (-(q / 2 * m))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₅
    linarith
  have ham : a < m := by
    have h₄ : a ≤ ⌈a⌉₊ := Nat.le_ceil a
    have h₅ : ((⌈a⌉₊ + 4 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hge
    push_cast at h₅
    linarith
  have hbad := real_card_few_le μ hA hi hp hp₁ (fun x ↦ (min_le_left _ _).trans (hpA x))
    (by omega : 4 ≤ m)
  rw [← hqdef] at hbad
  have hpoly : (m : ℝ) ^ 4 * Real.exp (-(q * m)) ≤ C * Real.exp (-(q / 2 * m)) := by
    have h₄ := Real.pow_div_factorial_le_exp (q / 2 * m) (by positivity) 4
    have h₅ : (m : ℝ) ^ 4 = 24 * (2 / q) ^ 4 * ((q / 2 * m) ^ 4 / (Nat.factorial 4 : ℕ)) := by
      have : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [this]
      field_simp
    have h₆ : (m : ℝ) ^ 4 ≤ C * Real.exp (q / 2 * m) := by
      rw [h₅]
      exact (mul_le_mul_of_nonneg_left h₄ h₁.le).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_right h₆ (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  set good := {ω | ∀ B : Finset (Fin m → Bool), (#B : ℝ) ≤ 2 ^ m / m ^ 4 → ∃ x ∈ sites A ω \ B,
    (#{y ∈ sites A ω | ¬CubeJoined (sites A ω \ B) x y} : ℝ) ≤ C * 2 ^ m / m}
  have hcover : (Set.univ : Set Ω) ⊆ good ∪ {ω | (2 : ℝ) ^ m / m ^ 2 ≤ #(few q (sites A ω))} := by
    intro ω _
    by_cases hω : (2 : ℝ) ^ m / m ^ 2 ≤ #(few q (sites A ω))
    · exact .inr hω
    refine .inl fun B hB ↦ ?_
    obtain ⟨x, hx, h⟩ := exists_component hq hq₁ hm ham (not_le.mp hω).le hB
    refine ⟨x, hx, h.trans ?_⟩
    gcongr
    linarith
  have h₇ := (measureReal_mono (μ := μ) hcover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h₇
  linarith

end StatMech.Excess
