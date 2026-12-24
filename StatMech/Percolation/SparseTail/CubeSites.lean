module

public import StatMech.Percolation.PowersOfTwo.CubeSites
public import StatMech.Percolation.SparseTail.CubeCut
public import StatMech.Probability.BoundedDifferences

/-!
# Random sites on the cube, with a larger set removed

A random subset `F` of the cube `{0,1}^m` contains the points independently, each with probability
at least `p₀`. Outside an event of probability `exp (-2^(m/2))` the following holds for every set
`B` of at most `τ 2^m / m` points, which may depend on `F`. Some component of `F \ B` contains all
but `δ 2^m` points of `F`.

Compared with `exists_component_sites`, the set `B` may be larger, `τ 2^m / m` in place of
`2^m / m^4`, and the exceptional probability is much smaller. By Chernoff's bound the mean number of
points with few paths in `F` is exponentially small compared with `2^m`. One site changes this
number by at most `2 m²`, so by McDiarmid's inequality it is close to its mean. The rest of the
proof, in `CubeCut.exists_component`, is not random.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology Classical
namespace StatMech.Excess
namespace CubeCut
open CubeSplit

variable {m : ℕ} {F F' : Finset (Fin m → Bool)} {q p : ℝ} {v z : Fin m → Bool}

/-! ### One site changes the number of points with few paths only little -/

/-- The points at distance `1` from `z`, and those reached by two changes of a digit. -/
def near (z : Fin m → Bool) : Finset (Fin m → Bool) :=
  univ.image (toggle z) ∪
    (univ : Finset (Fin m × Fin m)).image fun e ↦ toggle (toggle z e.1) e.2

theorem card_near_le (z : Fin m → Bool) : #(near z) ≤ 2 * m ^ 2 := by
  have h₁ := (card_image_le (s := (univ : Finset (Fin m))) (f := toggle z)).trans_eq
    ((card_univ).trans (Fintype.card_fin m))
  have h₂ := (card_image_le (s := (univ : Finset (Fin m × Fin m)))
    (f := fun e ↦ toggle (toggle z e.1) e.2)).trans_eq
      (card_univ.trans ((Fintype.card_prod _ _).trans (by rw [Fintype.card_fin])))
  have h₃ : m ≤ m * m := Nat.le_mul_self m
  refine (card_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [sq]
  omega

theorem rare_subset (h : ∀ x ≠ z, x ∈ F ↔ x ∈ F') : rare q F ⊆ rare q F' ∪ near z := by
  intro v hv
  by_cases hz : v ∈ near z
  · exact mem_union_right _ hz
  refine mem_union_left _ ?_
  obtain ⟨a, b, hab⟩ := (mem_filter.mp hv).2
  have h₁ (l : Fin m) : toggle v l ≠ z := by
    rintro rfl
    exact hz (mem_union_left _ (mem_image.mpr ⟨l, mem_univ _, toggle_toggle v l⟩))
  have h₂ (c l : Fin m) : toggle (toggle v c) l ≠ z := by
    rintro rfl
    exact hz (mem_union_right _ (mem_image.mpr ⟨(l, c), mem_univ _, by
      rw [toggle_toggle, toggle_toggle]⟩))
  have hpaths : paths F (toggle v a) a b = paths F' (toggle v a) a b := by
    ext l
    rw [mem_paths_toggle, mem_paths_toggle, h _ (h₂ a l), h _ (h₁ l), h _ (h₂ b l)]
  refine mem_filter.mpr ⟨mem_univ _, a, b, ?_⟩
  obtain ⟨h₃, h₄⟩ := (mem_filter.mp hab).2
  refine mem_filter.mpr ⟨mem_univ _, h₃, ?_⟩
  rwa [← hpaths]

theorem abs_card_rare_sub_le (h : ∀ x ≠ z, x ∈ F ↔ x ∈ F') :
    |(#(rare q F) : ℝ) - #(rare q F')| ≤ 2 * m ^ 2 := by
  have h₁ {F F' : Finset (Fin m → Bool)} (h : ∀ x ≠ z, x ∈ F ↔ x ∈ F') :
      (#(rare q F) : ℝ) ≤ #(rare q F') + 2 * m ^ 2 := by
    exact_mod_cast (card_le_card (rare_subset h)).trans
      ((card_union_le _ _).trans (add_le_add_right (card_near_le z) _))
  have h₂ := h₁ h
  have h₃ := h₁ fun x hx ↦ (h x hx).symm
  rw [abs_le]
  constructor <;> linarith

/-! ### The number of points with few paths -/

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {A : (Fin m → Bool) → Set Ω}

/-- The states of the sites. -/
def states (A : (Fin m → Bool) → Set Ω) (ω : Ω) (v : Fin m → Bool) : Bool := decide (ω ∈ A v)

theorem measurable_states (hA : ∀ x, MeasurableSet (A x)) (v : Fin m → Bool) :
    Measurable fun ω ↦ states A ω v := by
  refine measurable_to_bool ?_
  convert hA v using 1
  ext ω
  simp [states]

theorem iIndepFun_states {μ : Measure Ω} (hi : iIndepSet A μ) :
    iIndepFun (fun v ω ↦ states A ω v) μ := by
  have h := (hi.iIndepFun_indicator (β := ℝ)).comp (fun _ r ↦ decide (r = 1)) fun _ ↦
    measurable_to_bool (by
      convert measurableSet_singleton (1 : ℝ) using 1
      ext r
      simp)
  convert h using 2 with v
  funext ω
  by_cases hω : ω ∈ A v <;> simp [states, hω]

theorem real_mem_rare_le (μ : Measure Ω) [IsProbabilityMeasure μ] (hA : ∀ x, MeasurableSet (A x))
    (hi : iIndepSet A μ) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp : ∀ x, p ≤ μ.real (A x)) (hm : 4 ≤ m)
    (v : Fin m → Bool) :
    μ.real {ω | v ∈ rare (p ^ 3 / 8) (sites A ω)} ≤ m ^ 2 * Real.exp (-(p ^ 3 / 8 * m)) := by
  have hsub : {ω | v ∈ rare (p ^ 3 / 8) (sites A ω)} ⊆ ⋃ e ∈ (univ : Finset (Fin m × Fin m)),
      {ω | (toggle v e.1, e.1, e.2) ∈ few (p ^ 3 / 8) (sites A ω)} := by
    intro ω hω
    obtain ⟨a, b, h⟩ := (mem_filter.mp hω).2
    exact Set.mem_biUnion (mem_coe.mpr (mem_univ (a, b))) h
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
      ((sum_le_sum fun e _ ↦ real_mem_few_le μ hA hi hp₀ hp₁ hp hm _).trans_eq ?_))
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem integral_card_rare_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : ∀ x, MeasurableSet (A x)) (hi : iIndepSet A μ) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hp : ∀ x, p ≤ μ.real (A x)) (hm : 4 ≤ m) :
    ∫ ω, (#(rare (p ^ 3 / 8) (sites A ω)) : ℝ) ∂μ ≤
      2 ^ m * (m ^ 2 * Real.exp (-(p ^ 3 / 8 * m))) := by
  let E (v : Fin m → Bool) : Set Ω := {ω | v ∈ rare (p ^ 3 / 8) (sites A ω)}
  have hE (v) : MeasurableSet (E v) := measurableSet_sites hA fun F ↦ v ∈ rare (p ^ 3 / 8) F
  have hsum (ω : Ω) : (#(rare (p ^ 3 / 8) (sites A ω)) : ℝ) =
      ∑ v, (E v).indicator (fun _ ↦ (1 : ℝ)) ω := by
    simp [E, Set.indicator_apply]
  simp only [hsum]
  rw [integral_finsetSum _ fun v _ ↦ (integrable_const 1).indicator (hE v)]
  refine (sum_le_sum fun v _ ↦ (integral_indicator_one (hE v)).trans_le
    (real_mem_rare_le μ hA hi hp₀ hp₁ hp hm v)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- The number of points with few paths exceeds its mean by `t` only with small probability. -/
theorem real_mean_add_le_card_rare (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : ∀ x, MeasurableSet (A x)) (hi : iIndepSet A μ) (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω, (#(rare q (sites A ω)) : ℝ) ∂μ + t ≤ #(rare q (sites A ω))} ≤
      Real.exp (-(2 * t ^ 2 / (2 ^ m * (2 * m ^ 2) ^ 2))) := by
  let ν (v : Fin m → Bool) : Measure Bool := μ.map fun ω ↦ states A ω v
  have hν (v) : IsProbabilityMeasure (ν v) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_states hA v).aemeasurable).mpr inferInstance
  let f (x : (Fin m → Bool) → Bool) : ℝ := #(rare q {v | x v = true})
  have hf : Measurable f := .of_discrete
  have hT : Measurable (states A) := measurable_pi_iff.mpr (measurable_states hA)
  have hmap : μ.map (states A) = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map fun v ↦ (measurable_states hA v).aemeasurable).mp
      (iIndepFun_states hi)
  have hfT (ω : Ω) : f (states A ω) = #(rare q (sites A ω)) := by
    simp only [f, states, sites, decide_eq_true_eq]
  have h := real_mean_add_le_of_bounded_differences ν hf (c := fun _ ↦ 2 * (m : ℝ) ^ 2)
    (fun z x b ↦ abs_card_rare_sub_le (z := z) fun v hv ↦ by
      simp [Function.update, hv]) ht
  rw [← hmap, integral_map hT.aemeasurable hf.aestronglyMeasurable,
    map_measureReal_apply hT (measurableSet_le measurable_const hf)] at h
  simp only [Set.preimage_ofPred_eq, hfT] at h
  refine h.trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

end Random

/-! ### Large `m` -/

theorem eventually_pow_mul_exp_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ n * Real.exp (-(c * m)) ≤ ε := by
  have h : |Real.exp (-c)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  filter_upwards [(tendsto_pow_const_mul_const_pow_of_abs_lt_one n h).eventually_le_const hε]
    with m hm
  rwa [← Real.exp_nat_mul, show (m : ℝ) * -c = -(c * m) by ring] at hm

theorem eventually_pow_le_sqrt_two_pow {K : ℝ} (hK : 0 < K) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, K * (m : ℝ) ^ n ≤ √2 ^ m := by
  have h₂ : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h : |(√2)⁻¹| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ h₂
  filter_upwards [(tendsto_pow_const_mul_const_pow_of_abs_lt_one n h).eventually_le_const
    (inv_pos.mpr hK)] with m hm
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
    le_div_iff₀ hK] at hm
  linarith

end CubeCut
open CubeCut

/-- **Random sites on the cube, with a larger set removed.** Let the points of `{0,1}^m` be present
independently, each with probability at least `p₀`. Outside an event of probability
`exp (-2^(m/2))` the following holds for every set `B` of at most `τ 2^m / m` points, which may
depend on the random set `F`. Some component of `F \ B` contains all but `δ 2^m` points of `F`. -/
theorem exists_component_sites_of_card_le_div {p₀ δ : ℝ} (hp₀ : 0 < p₀) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ m₀ : ℕ, ∀ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (F : (Fin m → Bool) → Set Ω), m₀ ≤ m →
      (∀ x, MeasurableSet (F x)) → iIndepSet F μ → (∀ x, p₀ ≤ μ.real (F x)) →
      1 - Real.exp (-(2 : ℝ) ^ ((m : ℝ) / 2)) ≤ μ.real {ω | ∀ B : Finset (Fin m → Bool),
        (#B : ℝ) ≤ τ * 2 ^ m / m → ∃ x ∈ sites F ω \ B,
          (#{y ∈ sites F ω | ¬CubeJoined (sites F ω \ B) x y} : ℝ) ≤ δ * 2 ^ m} := by
  set p := min p₀ 1
  have hp : 0 < p := lt_min hp₀ one_pos
  have hp₁ : p ≤ 1 := min_le_right _ _
  set q := p ^ 3 / 8 with hqdef
  have hq : 0 < q := by positivity
  have hq₁ : q ≤ 1 := by
    have := pow_le_one₀ (n := 3) hp.le hp₁
    linarith
  set δ' := min δ (q / 4)
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  set κ := 1 + (1 + 12 / q) * (3 / q)
  have hκ : 0 < κ := by positivity
  set τ := δ' / (6 * κ) with hτdef
  have hτ : 0 < τ := by positivity
  have hτδ : 6 * τ * κ ≤ δ' := by
    rw [hτdef]
    exact (by field_simp : 6 * (δ' / (6 * κ)) * κ = δ').le
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 4).and
    ((eventually_pow_mul_exp_le hq (half_pos hτ) 3).and
      (eventually_pow_le_sqrt_two_pow (by positivity : 0 < 8 / τ ^ 2) 6)))
  refine ⟨τ, hτ, m₀, fun {m Ω} _ μ _ F hm hF hi hpF ↦ ?_⟩
  obtain ⟨hm4, hE, hroot⟩ := hm₀ m hm
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hmpos : (0 : ℝ) < m := by linarith
  have hT : (0 : ℝ) < 2 ^ m := by positivity
  have hmean : ∫ ω, (#(rare q (sites F ω)) : ℝ) ∂μ ≤ τ * 2 ^ m / (2 * m) := by
    refine (integral_card_rare_le μ hF hi hp hp₁ (fun x ↦ (min_le_left _ _).trans (hpF x))
      hm4).trans ?_
    rw [← hqdef, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 * 2 ^ m)
    linarith
  have hsqrt : (2 : ℝ) ^ ((m : ℝ) / 2) = √2 ^ m := by
    rw [Real.rpow_div_two_eq_sqrt _ two_pos.le, Real.rpow_natCast]
  have hsq : (2 : ℝ) ^ m = √2 ^ m * √2 ^ m := by
    rw [← mul_pow, Real.mul_self_sqrt two_pos.le]
  have htail := real_mean_add_le_card_rare μ hF hi q (t := τ * 2 ^ m / (2 * m)) (by positivity)
  have hexp : (2 : ℝ) ^ ((m : ℝ) / 2) ≤
      2 * (τ * 2 ^ m / (2 * m)) ^ 2 / (2 ^ m * (2 * m ^ 2) ^ 2) := by
    have h₁ : 2 * (τ * 2 ^ m / (2 * m)) ^ 2 / (2 ^ m * (2 * (m : ℝ) ^ 2) ^ 2) =
        τ ^ 2 * 2 ^ m / (8 * m ^ 6) := by field_simp; ring
    rw [h₁, hsqrt, le_div_iff₀ (by positivity), hsq]
    have h₂ := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ τ ^ 2 * √2 ^ m)
    have h₃ : τ ^ 2 * √2 ^ m * (8 / τ ^ 2 * (m : ℝ) ^ 6) = √2 ^ m * (8 * m ^ 6) := by field_simp
    linarith
  set good := {ω | ∀ B : Finset (Fin m → Bool), (#B : ℝ) ≤ τ * 2 ^ m / m → ∃ x ∈ sites F ω \ B,
    (#{y ∈ sites F ω | ¬CubeJoined (sites F ω \ B) x y} : ℝ) ≤ δ * 2 ^ m}
  have hcover : (Set.univ : Set Ω) ⊆ good ∪ {ω | ∫ ω, (#(rare q (sites F ω)) : ℝ) ∂μ +
      τ * 2 ^ m / (2 * m) ≤ #(rare q (sites F ω))} := by
    intro ω _
    by_cases hω : ∫ ω, (#(rare q (sites F ω)) : ℝ) ∂μ + τ * 2 ^ m / (2 * m) ≤
        #(rare q (sites F ω))
    · exact .inr hω
    refine .inl fun B hB ↦ ?_
    have h₁ : τ * 2 ^ m / (2 * m) + τ * 2 ^ m / (2 * m) = τ * 2 ^ m / m := by field_simp; ring
    obtain ⟨x, hx, h⟩ := exists_component hq hq₁ (by omega) hδ' (min_le_right _ _) hτ hτδ
      ((not_le.mp hω).le.trans ((add_le_add hmean le_rfl).trans_eq h₁)) hB
    exact ⟨x, hx, h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT.le)⟩
  have h₁ := (measureReal_mono (μ := μ) hcover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h₁
  have h₂ := htail.trans (Real.exp_le_exp.mpr (neg_le_neg hexp))
  linarith

end StatMech.Excess
