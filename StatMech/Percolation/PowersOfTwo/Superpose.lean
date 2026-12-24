module

public import StatMech.Percolation.Excess
public import StatMech.Percolation.CriticalDensity.Cut
public import StatMech.Percolation.PowersOfTwo.Overlap

/-!
# Two independent sets of open pairs

The union of the open pairs of two independent configurations with the kernels `H` and `D` is a
configuration with the kernel `H + D`. If the kernel `K` is lowered at one distance `d` by an amount
between `0` and `U`, then for some such amount the mean number of pairs `{x, x + d}` in `{1, …, N}`
that are connected on the line, but not inside `{1, …, N}`, is at most
`n + (c_K(N) - c_K(n)) / U`.

* `lineLaw_add`: the union of two independent configurations.
* `real_mono_add`: increasing events have larger probability for `H + D` than for `H`.
* `exists_lowered`: the bound for the pairs connected outside `{1, …, N}`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open Peapods.LongRange
open StatMech.Network (openBonds)
namespace StatMech.Excess.Superpose
open Renorm (Joined local_joined)

variable {K H D : ℕ → ℝ≥0} {N n d : ℕ}

/-- The pairs that are open in at least one of two configurations. -/
def merge (c : Config 1 × Config 1) : Config 1 := fun e ↦ c.1 e || c.2 e

theorem measurable_merge : Measurable merge := by
  refine Measurable.of_eval fun e ↦ ?_
  have h : Measurable fun c : Config 1 × Config 1 ↦ (c.1 e, c.2 e) := by fun_prop
  exact (Measurable.of_discrete (f := fun b : Bool × Bool ↦ b.1 || b.2)).comp h

/-- The configurations in which the pairs of `R` are closed. -/
def closed (R : Finset (Pair 1)) : Set (Config 1) := {ω | ∀ e ∈ R, ω e = false}

theorem measurableSet_closed (R : Finset (Pair 1)) : MeasurableSet (closed R) := by
  have : closed R = ⋂ e ∈ R, {ω : Config 1 | ω e = false} := by
    ext ω
    simp [closed]
  rw [this]
  exact .biInter R.countable_toSet fun e _ ↦
    measurableSet_eq_fun (measurable_pi_apply e) measurable_const

theorem generateFrom_closed :
    (inferInstance : MeasurableSpace (Config 1)) =
      MeasurableSpace.generateFrom (Set.range closed) := by
  refine le_antisymm (iSup_le fun e ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
  · rw [← measurable_iff_comap_le]
    refine @measurable_to_bool _ (MeasurableSpace.generateFrom (Set.range closed)) _ ?_
    have : (fun ω : Config 1 ↦ ω e) ⁻¹' {true} = (closed {e})ᶜ := by
      ext ω
      simp [closed]
    rw [this]
    exact @MeasurableSet.compl _ _ (MeasurableSpace.generateFrom (Set.range closed))
      (MeasurableSpace.measurableSet_generateFrom ⟨{e}, rfl⟩)
  · rintro _ ⟨R, rfl⟩
    exact measurableSet_closed R

/-- The union of two independent configurations with the kernels `H` and `D` has the kernel
`H + D`. -/
theorem lineLaw_add (H D : ℕ → ℝ≥0) :
    ((lineLaw H).prod (lineLaw D)).map merge = lineLaw (H + D) := by
  have : IsProbabilityMeasure (((lineLaw H).prod (lineLaw D)).map merge) :=
    (Measure.isProbabilityMeasure_map_iff measurable_merge.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite _ generateFrom_closed ?_ ?_ (by simp)
  · rintro _ ⟨R, rfl⟩ _ ⟨R', rfl⟩ -
    refine ⟨R ∪ R', ?_⟩
    ext ω
    simp only [closed, mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun e he ↦ h e (.inl he), fun e he ↦ h e (.inr he)⟩,
      fun h e he ↦ he.elim (h.1 e) (h.2 e)⟩
  · rintro _ ⟨R, rfl⟩
    have hpre : merge ⁻¹' closed R = closed R ×ˢ closed R := by
      ext c
      simp only [closed, merge, Set.mem_preimage, Set.mem_ofPred_eq, Bool.or_eq_false_iff,
        Set.mem_prod]
      exact ⟨fun h ↦ ⟨fun e he ↦ (h e he).1, fun e he ↦ (h e he).2⟩,
        fun h e he ↦ ⟨h.1 e he, h.2 e he⟩⟩
    have hadd : ∑ e ∈ R, (pairRate (H + D) e : ℝ) =
        ∑ e ∈ R, (pairRate H e : ℝ) + ∑ e ∈ R, (pairRate D e : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ x y => simp [pairRate_mk]
    rw [← measureReal_eq_measureReal_iff, map_measureReal_apply measurable_merge
      (measurableSet_closed R), hpre, measureReal_prod_prod]
    refine (congrArg₂ (· * ·) (Interface.lineLaw_closed H R) (Interface.lineLaw_closed D R)).trans
      (Eq.trans ?_ (Interface.lineLaw_closed (H + D) R).symm)
    rw [hadd, neg_add, Real.exp_add]

/-- An event that stays true when pairs are opened has larger probability for `H + D`. -/
theorem real_mono_add {S : Set (Config 1)} (hS : MeasurableSet S)
    (h : ∀ c : Config 1 × Config 1, c.1 ∈ S → merge c ∈ S) :
    (lineLaw H).real S ≤ (lineLaw (H + D)).real S := by
  rw [← lineLaw_add, map_measureReal_apply measurable_merge hS]
  calc (lineLaw H).real S = ((lineLaw H).prod (lineLaw D)).real (S ×ˢ Set.univ) := by
        rw [measureReal_prod_prod]
        simp
    _ ≤ _ := measureReal_mono fun c hc ↦ h c hc.1

theorem adj_merge {c : Config 1 × Config 1} {x y : Vertex 1} (h : Adj c.1 x y) :
    Adj (merge c) x y := ⟨h.1, by simp [merge, h.2]⟩

theorem connected_merge {c : Config 1 × Config 1} {x y : Vertex 1} (h : Connected c.1 x y) :
    Connected (merge c) x y := Relation.ReflTransGen.mono (fun _ _ ↦ adj_merge) _ _ h

theorem joined_merge {c : Config 1 × Config 1} {i j : ℕ} (h : Joined N c.1 i j) :
    Joined N (merge c) i j := by
  obtain ⟨hi, hj, hl⟩ := h
  exact ⟨hi, hj, (linked_see_iff _ _ _ _ _).mpr (Relation.ReflTransGen.mono
    (fun _ _ ↦ adj_merge) _ _ ((linked_see_iff _ _ _ _ _).mp hl))⟩

theorem measurableSet_joined (N i j : ℕ) : MeasurableSet {ω : Config 1 | Joined N ω i j} :=
  (local_joined N i j).measurableSet

theorem lineLinkProb_le_add : lineLinkProb H d ≤ lineLinkProb (H + D) d :=
  real_mono_add (measurableSet_connected _ _) fun _ ↦ connected_merge

/-! ### One distance -/

/-- The mean number of pairs `{x, x + d}` in `{1, …, N}` that are connected there. -/
def inside (K : ℕ → ℝ≥0) (N d : ℕ) : ℝ :=
  ∑ x ∈ Icc 1 (N - d), (lineLaw K).real {ω | Joined N ω (x - 1) (x + d - 1)}

theorem inside_le_add : inside H N d ≤ inside (H + D) N d :=
  sum_le_sum fun _ _ ↦ real_mono_add (measurableSet_joined _ _ _) fun _ ↦ joined_merge

theorem tsum_single (hd : 0 < d) (U : ℝ≥0) (f : ℕ → ℝ) :
    ∑' e, ((Pi.single d U : ℕ → ℝ≥0) (e + 1) : ℝ) * f (e + 1) = U * f d := by
  rw [tsum_eq_single (d - 1)]
  · rw [Nat.sub_add_cancel hd, Pi.single_eq_same]
  · intro e he
    rw [Pi.single_eq_of_ne (by omega), NNReal.coe_zero, zero_mul]

theorem sum_single (hd : 0 < d) (hdN : d < N) (U : ℝ≥0) (K : ℕ → ℝ≥0) :
    ∑ e : IntervalEdge N, (rate (Pi.single d U) N e : ℝ) *
      linkProb (interval N) (rate K N) e.1.1 e.1.2 = U * inside K N d := by
  rw [← sum_filter_add_sum_filter_not univ fun e : IntervalEdge N ↦ separation e = d,
    sum_eq_zero (s := univ.filter fun e : IntervalEdge N ↦ ¬separation e = d) fun e he ↦ by
      rw [rate, Pi.single_eq_of_ne (mem_filter.mp he).2, NNReal.coe_zero, zero_mul],
    add_zero, inside, mul_sum]
  symm
  have hx {x : ℕ} (hx : x ∈ Icc 1 (N - d)) : 1 ≤ x ∧ x + d ≤ N := by
    have := mem_Icc.mp hx
    omega
  refine sum_bij (fun x h ↦ ⟨(⟨x - 1, by have := hx h; omega⟩, ⟨x + d - 1, by have := hx h; omega⟩),
    Fin.mk_lt_mk.mpr (by have := hx h; omega)⟩) (fun x h ↦ ?_) (fun x h y h' he ↦ ?_)
    (fun e he ↦ ?_) fun x h ↦ ?_
  · have := hx h
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [separation]
    omega
  · have h₁ := hx h
    have h₂ := hx h'
    have h₃ := congrArg (fun e : IntervalEdge N ↦ (e.1.1 : ℕ)) he
    simp only at h₃
    omega
  · have hs := (mem_filter.mp he).2
    have hlt : (e.1.1 : ℕ) < e.1.2 := e.2
    have h₂ := e.1.2.2
    unfold separation at hs
    refine ⟨(e.1.1 : ℕ) + 1, mem_Icc.mpr ⟨by omega, by omega⟩, Subtype.ext (Prod.ext
      (Fin.ext ?_) (Fin.ext ?_))⟩ <;>
    · simp only
      omega
  · have h' := hx h
    have hs : separation (⟨(⟨x - 1, by omega⟩, ⟨x + d - 1, by omega⟩),
        Fin.mk_lt_mk.mpr (by omega)⟩ : IntervalEdge N) = d := by
      simp only [separation]
      omega
    rw [rate, hs, Pi.single_eq_same, linkProb_eq, ← lineLaw_see K 1 N fun ω ↦
      (interval N).Linked (openBonds ω) ⟨x - 1, by omega⟩ ⟨x + d - 1, by omega⟩]
    congr 2
    ext ω
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨_, _, h⟩⟩

/-- Lower the rate at the distance `d` by an amount `w ≤ U`. For some `w` the mean number of pairs
`{x, x + d}` in `{1, …, N}` that are connected, but not inside `{1, …, N}`, is at most
`n + (c_K(N) - c_K(n)) / U`. -/
theorem exists_lowered (hK : Summable K) (hd : 0 < d) (hdN : d < N) {U : ℝ≥0} (hU : 0 < U)
    (hUK : U ≤ K d) (hn : n ≤ N) : ∃ (w : ℝ≥0) (K' : ℕ → ℝ≥0), w ≤ U ∧
      K' + Pi.single d w = K ∧ (N - d : ℕ) * lineLinkProb K' d - inside K' N d ≤
        n + (deficit K N - deficit K n) / U := by
  set D : ℕ → ℝ≥0 := Pi.single d U with hDdef
  have hDK : D ≤ K := fun e ↦ by
    by_cases he : e = d
    · rw [he, hDdef, Pi.single_eq_same]
      exact hUK
    · rw [hDdef, Pi.single_eq_of_ne he]
      exact zero_le
  set H := K - D with hHdef
  have hHD : H + D = K := funext fun e ↦ tsub_add_cancel_of_le (hDK e)
  have hD : Summable D := NNReal.summable_of_le hDK hK
  have hH : Summable H := NNReal.summable_of_le (fun e ↦ tsub_le_self) hK
  have hU' : (0 : ℝ) < U := NNReal.coe_pos.mpr hU
  -- the two integral formulas
  let g (s : ℝ) : ℝ := lineLinkProb (H + s.toNNReal • D) d
  let j (s : ℝ) : ℝ := inside (H + s.toNNReal • D) N d
  have hstep {s t : ℝ} (h : s ≤ t) :
      H + t.toNNReal • D = H + s.toNNReal • D + (t.toNNReal - s.toNNReal) • D := by
    rw [add_assoc, ← add_smul, add_tsub_cancel_of_le (Real.toNNReal_le_toNNReal h)]
  have hg : Monotone g := fun s t h ↦ by
    change lineLinkProb _ d ≤ lineLinkProb _ d
    rw [hstep h]
    exact lineLinkProb_le_add
  have hj : Monotone j := fun s t h ↦ by
    change inside _ N d ≤ inside _ N d
    rw [hstep h]
    exact inside_le_add
  have hgi : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable
  have hji : IntervalIntegrable j volume 0 1 := hj.intervalIntegrable
  have h₁ : density K - density H = U * ∫ s in (0 : ℝ)..1, g s := by
    rw [← intervalIntegral.integral_const_mul]
    have := density_add_sub hH hD
    rw [hHD] at this
    rw [this]
    exact intervalIntegral.integral_congr fun s _ ↦ tsum_single hd U _
  have h₂ : intervalExcess K N - intervalExcess H N = U * ∫ s in (0 : ℝ)..1, j s := by
    rw [← intervalIntegral.integral_const_mul]
    have := intervalExcess_add_sub H D N
    rw [hHD] at this
    rw [this]
    exact intervalIntegral.integral_congr fun s _ ↦ sum_single hd hdN U _
  have hg₁ (s : ℝ) : g s ∈ Set.Icc (0 : ℝ) 1 := lineLinkProb_mem_Icc _ _
  have h₃ : ∫ s in (0 : ℝ)..1, g s ≤ 1 := by
    refine (intervalIntegral.integral_mono_on zero_le_one hgi intervalIntegrable_const
      fun s _ ↦ (hg₁ s).2).trans_eq ?_
    simp
  have h₀ : 0 ≤ ∫ s in (0 : ℝ)..1, g s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ (hg₁ s).1
  -- the deficit of the lower kernel is monotone
  have h₄ : (N : ℝ) * (∫ s in (0 : ℝ)..1, g s) - ∫ s in (0 : ℝ)..1, j s ≤
      n + (deficit K N - deficit K n) / U := by
    have hm := deficit_monotone hH hn
    have he := (intervalExcess_sub_mem_Icc hDK n).1
    rw [← hHdef] at he
    have h₅ : (n : ℝ) * (density K - density H) ≤ n * U := by
      rw [h₁]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hU'.le h₃) n.cast_nonneg
    have h₆ : U * ((N : ℝ) * (∫ s in (0 : ℝ)..1, g s) - ∫ s in (0 : ℝ)..1, j s) =
        N * (density K - density H) - (intervalExcess K N - intervalExcess H N) := by
      rw [h₁, h₂]
      ring
    rw [← sub_le_iff_le_add', le_div_iff₀ hU']
    unfold deficit at *
    linarith
  have h₅ : IntervalIntegrable (fun s ↦ ((N - d : ℕ) : ℝ) * g s - j s) volume 0 1 :=
    (hgi.const_mul _).sub hji
  obtain ⟨s, hs, hle⟩ := exists_le_setAverage (μ := volume) (s := Set.Ioc (0 : ℝ) 1)
    (f := fun s ↦ ((N - d : ℕ) : ℝ) * g s - j s) (by simp) (by simp) h₅.1
  rw [setAverage_eq, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, inv_one, one_smul,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub
      (hgi.const_mul _) hji, intervalIntegral.integral_const_mul] at hle
  have hs' : s.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr hs.2
  refine ⟨(1 - s.toNNReal) * U, H + s.toNNReal • D, mul_le_of_le_one_left zero_le tsub_le_self,
    ?_, hle.trans (le_trans ?_ h₄)⟩
  · have : (Pi.single d ((1 - s.toNNReal) * U) : ℕ → ℝ≥0) = (1 - s.toNNReal) • D := by
      rw [hDdef, ← smul_eq_mul, Pi.single_smul]
    rw [this, add_assoc, ← add_smul, add_tsub_cancel_of_le hs', one_smul, hHD]
  · exact sub_le_sub_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) h₀) _

end StatMech.Excess.Superpose
