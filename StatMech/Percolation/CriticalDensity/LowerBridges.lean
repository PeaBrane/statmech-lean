module

public import StatMech.Percolation.CriticalDensity.LowerPaths
public import StatMech.Percolation.CriticalDensity.LowerSums

/-!
# The probability of a bridge

The two endpoints of a long pair escape almost independently, each with probability close to the
density `θ`. So the pair is a bridge with probability at most about `θ²` times its rate. By Harris's
inequality a block is unbridged with probability at least `exp (-20 b) C ^ (-κ)` when the pairs up
to length `C n` are taken into account.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
namespace StatMech.Excess.Lower

variable {K : ℕ → ℝ≥0} {A B : ℤ → ℤ → Prop} {ω ω' : Conf} {x y z c : ℤ} {n m L R : ℕ}

/-! ### Finitely many pairs -/

/-- Only finitely many pairs of bounded length have an endpoint in a given ball. -/
theorem exists_finset_near (x : ℤ) (r L : ℕ) :
    ∃ J : Finset (Sym2 ℤ), {e | gap e ≤ L ∧ ∃ u ∈ e, (u - x).natAbs ≤ r} ⊆ (J : Set (Sym2 ℤ)) := by
  refine ⟨(Finset.Icc (x - r - L) (x + r + L)).sym2, fun e ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Set.mem_ofPred_eq, gap_mk, Sym2.mem_iff, SetLike.mem_coe, Finset.mk_mem_sym2_iff,
      Finset.mem_Icc]
    rintro ⟨h, w, rfl | rfl, hw⟩ <;> omega

theorem finite_crossed (n : ℕ) (c : ℤ) :
    ∃ J : Finset (Sym2 ℤ), Det (J : Set (Sym2 ℤ)) (Crossed n c) := by
  obtain ⟨J, hJ⟩ := exists_finset_near c (3 * n) n
  refine ⟨J, (det_crossed n c).mono ?_⟩
  rintro e ⟨he, u, hu, h⟩
  exact hJ ⟨he, u, hu, by unfold Block at h; omega⟩

theorem finite_esc (L R : ℕ) (e : Sym2 ℤ) (x : ℤ) :
    ∃ J : Finset (Sym2 ℤ), Det (J : Set (Sym2 ℤ)) (Esc R (cut L e) x) := by
  obtain ⟨J, hJ⟩ := exists_finset_near x R L
  refine ⟨J, (det_esc _ _ _).mono ?_⟩
  rintro f ⟨hf, h⟩
  exact hJ ⟨not_lt.mp fun h ↦ hf (.inr h), h⟩

theorem finite_bridge (L R : ℕ) (u v : ℤ) :
    ∃ J : Finset (Sym2 ℤ), Det (J : Set (Sym2 ℤ)) (Bridge L R u v) := by
  obtain ⟨J₁, h₁⟩ := finite_esc L R s(u, v) u
  obtain ⟨J₂, h₂⟩ := finite_esc L R s(u, v) v
  refine ⟨{s(u, v)} ∪ (J₁ ∪ J₂), Det.inter ?_ (.inter (h₁.mono ?_) (h₂.mono ?_))⟩
  · intro ω ω' h
    simp only [Set.mem_ofPred_eq, h s(u, v) (by simp)]
  · intro e he
    simp [SetLike.mem_coe.mp he]
  · intro e he
    simp [SetLike.mem_coe.mp he]

theorem finite_noBridge (n L R : ℕ) (c : ℤ) :
    ∃ J : Finset (Sym2 ℤ), Det (J : Set (Sym2 ℤ)) (NoBridge n L R c) := by
  choose J hJ using fun i : Fin L × Fin L ↦
    finite_bridge L R (c - 3 * n - 1 - (i.1 : ℕ)) (c + 3 * n + (i.2 : ℕ))
  exact ⟨univ.biUnion J, .iInter fun i ↦ ((hJ i).mono (Finset.coe_subset.mpr
    (subset_biUnion_of_mem J (mem_univ i)))).compl⟩

theorem finite_quiet (n L r : ℕ) (c : ℤ) :
    ∃ J : Finset (Sym2 ℤ), Det (J : Set (Sym2 ℤ)) (Quiet n L r c) :=
  ⟨univ.image fun i : (Fin (2 * r) × Fin L) × Bool ↦ s(c - r + (i.1.1 : ℕ), c - r + (i.1.1 : ℕ) +
    (if i.2 then (n + 1 + (i.1.2 : ℕ) : ℤ) else -(n + 1 + (i.1.2 : ℕ)))),
    .iInter fun i ↦ (det_bit _ _).mono (Set.singleton_subset_iff.mpr
      (Finset.mem_coe.mpr (mem_image_of_mem _ (mem_univ i))))⟩

theorem finite_unbridged (n L R : ℕ) (c : ℤ) :
    ∃ J : Finset (Sym2 ℤ), Det (J : Set (Sym2 ℤ)) (Unbridged n L R c) := by
  obtain ⟨J₁, h₁⟩ := finite_noBridge n L R c
  obtain ⟨J₂, h₂⟩ := finite_quiet n L (5 * n) c
  exact ⟨J₁ ∪ J₂, .inter (h₁.mono (by simp)) (h₂.mono (by simp))⟩

theorem measurableSet_of_finite {A : Set Conf} (h : ∃ J : Finset (Sym2 ℤ), Det (J : Set _) A) :
    MeasurableSet A := h.elim fun _ ↦ Det.measurableSet

theorem measurableSet_esc (R : ℕ) (F : Set (Sym2 ℤ)) (x : ℤ) : MeasurableSet (Esc R F x) := by
  have h : Esc R F x = ⋃ z, {ω | R < (z - x).natAbs ∧
      Conn (fun u v ↦ (u - x).natAbs ≤ R ∧ s(u, v) ∉ F) ω x z} := by
    ext ω; simp [Esc]
  rw [h]
  exact .iUnion fun z ↦ (MeasurableSet.const _).inter (measurableSet_conn _ _ _)

/-! ### Monotonicity -/

theorem crossed_mono (n : ℕ) (c : ℤ) : Monotone fun ω ↦ ω ∈ Crossed n c :=
  fun _ _ h ⟨x, hx, y, hy, hc⟩ ↦ ⟨x, hx, y, hy, hc.mono h⟩

theorem bridge_mono (L R : ℕ) (u v : ℤ) : Monotone fun ω ↦ ω ∈ Bridge L R u v :=
  fun _ _ h hω ↦ ⟨⟨hω.1.1, Bool.eq_true_of_true_le (hω.1.2 ▸ h s(u, v))⟩,
    esc_mono _ _ _ h hω.2.1, esc_mono _ _ _ h hω.2.2⟩

theorem noBridge_anti (n L R : ℕ) (c : ℤ) : Antitone fun ω ↦ ω ∈ NoBridge n L R c :=
  fun _ _ h hω ↦ Set.mem_iInter.mpr fun i hi ↦ Set.mem_iInter.mp hω i (bridge_mono _ _ _ _ h hi)

theorem closed_anti (e : Sym2 ℤ) : Antitone fun ω : Conf ↦ ω ∈ {ω : Conf | ω e = false} :=
  fun _ _ h hω ↦ Bool.eq_false_of_le_false (hω ▸ h e)

theorem quiet_anti (n L r : ℕ) (c : ℤ) : Antitone fun ω ↦ ω ∈ Quiet n L r c :=
  fun _ _ h hω ↦ Set.mem_iInter.mpr fun i ↦ closed_anti _ h (Set.mem_iInter.mp hω i)

/-! ### Escape probabilities -/

theorem real_esc (K : ℕ → ℝ≥0) (R : ℕ) (x : ℤ) :
    (lawZ K).real (Esc R ∅ x) = (lawZ K).real (Esc R ∅ 0) := by
  rw [← real_shift K x (measurableSet_esc R ∅ 0)]
  congr 1
  ext ω
  simp only [Esc, Set.mem_preimage, Set.mem_ofPred_eq, sub_zero, Set.mem_empty_iff_false,
    not_false_eq_true, and_true]
  have h (z : ℤ) := conn_shift (ω := ω) (x := 0) (y := z)
    (A := fun u _ ↦ (u - x).natAbs ≤ R) (B := fun u _ ↦ u.natAbs ≤ R) x fun u v ↦ by simp
  simp only [h, zero_add]
  exact ⟨fun ⟨z, hz, hc⟩ ↦ ⟨z - x, hz, by simpa using hc⟩,
    fun ⟨z, hz, hc⟩ ↦ ⟨z + x, by simpa using hz, hc⟩⟩

theorem real_crossed (K : ℕ → ℝ≥0) (n : ℕ) (c : ℤ) :
    (lawZ K).real (Crossed n c) = (lawZ K).real (Crossed n 0) := by
  rw [← real_shift K c (measurableSet_of_finite (finite_crossed n 0))]
  congr 1
  ext ω
  simp only [Crossed, Set.mem_preimage, Set.mem_ofPred_eq]
  have h (x y : ℤ) := conn_shift (ω := ω) (x := x) (y := y)
    (A := fun u v ↦ (u - v).natAbs ≤ n ∧ (Block n c u ∨ Block n c v))
    (B := fun u v ↦ (u - v).natAbs ≤ n ∧ (Block n 0 u ∨ Block n 0 v)) c fun u v ↦ by
      unfold Block; omega
  simp only [h]
  constructor
  · rintro ⟨x, hx, y, hy, hc⟩
    exact ⟨x - c, by omega, y - c, by omega, by simpa using hc⟩
  · rintro ⟨x, hx, y, hy, hc⟩
    exact ⟨x + c, by omega, y + c, by omega, hc⟩

/-- For large `R` a point escapes to distance `R` with probability close to `θ`. -/
theorem exists_esc_lt {ρ : ℝ} (h : theta K < ρ) :
    ∃ R : ℕ, ∀ x, (lawZ K).real (Esc R ∅ x) ≤ ρ := by
  let D : ℕ → Set Conf := fun R ↦ {ω | ∃ z : ℤ, R < z.natAbs ∧ Conn (fun _ _ ↦ True) ω 0 z}
  have hD (R : ℕ) : MeasurableSet (D R) := by
    have h : D R = ⋃ z : ℤ, {ω | R < z.natAbs ∧ Conn (fun _ _ ↦ True) ω 0 z} := by
      ext ω; simp [D]
    rw [h]
    exact .iUnion fun z ↦ (MeasurableSet.const _).inter (measurableSet_conn _ _ _)
  have hanti : Antitone D := fun R R' h ω ⟨z, hz, hc⟩ ↦ ⟨z, h.trans_lt hz, hc⟩
  have hinter : ⋂ R, D R = InfAt 0 := by
    ext ω
    simp only [D, Set.mem_iInter, Set.mem_ofPred_eq, InfAt]
    constructor
    · intro h hf
      obtain ⟨M, hM⟩ := (hf.image Int.natAbs).bddAbove
      obtain ⟨z, hz, hc⟩ := h M
      exact absurd (hM ⟨z, hc, rfl⟩) (not_le.mpr hz)
    · intro h R
      by_contra hR
      push Not at hR
      refine h ((Set.finite_Icc (-R : ℤ) R).subset fun z hz ↦ ?_)
      have := mt (hR z) (not_not.mpr hz)
      rw [Set.mem_Icc]
      omega
  have ht := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (μ := lawZ K) (fun R ↦ (hD R).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩)
  rw [hinter] at ht
  have hθ : (lawZ K (InfAt 0)).toReal = theta K := lawZ_inf K
  rw [hθ] at ht
  obtain ⟨R, hR⟩ := (ht.eventually_lt_const h).exists
  refine ⟨R, fun x ↦ (real_esc K R x).trans_le (le_trans ?_ hR.le)⟩
  refine measureReal_mono fun ω ⟨z, hz, hc⟩ ↦ ⟨z, by simpa using hz, ?_⟩
  exact hc.imp fun _ _ _ ho ↦ ⟨trivial, ho⟩

/-! ### Bridges -/

/-- The pair `{u, v}` is a bridge with probability at most `K |u - v|` times
`ρ² + (2 R + 1)² η`, if points escape with probability at most `ρ` and rates at long distances are
at most `η`. -/
theorem bridge_le {ρ η : ℝ} {D : ℕ} {u v : ℤ} (hρ : ∀ x, (lawZ K).real (Esc R ∅ x) ≤ ρ)
    (hη : ∀ d ≥ D, (K d : ℝ) ≤ η) (hD : 0 < D) (huv : 2 * R + D ≤ (u - v).natAbs) :
    (lawZ K).real (Bridge L R u v) ≤ K (u - v).natAbs * (ρ ^ 2 + (2 * R + 1) ^ 2 * η) := by
  let N : ℤ → Set (Sym2 ℤ) := fun x ↦ {e | ∃ w ∈ e, (w - x).natAbs ≤ R}
  let F := N u ∩ N v
  let I := Finset.Icc (-R : ℤ) R ×ˢ Finset.Icc (-R : ℤ) R
  let O : Set Conf := ⋃ i ∈ I, {ω | ω s(u + i.1, v + i.2) = true}
  have hopen (e : Sym2 ℤ) : MeasurableSet {ω : Conf | ω e = true} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  -- Both escape without the pairs between the two balls, or one of these pairs is open.
  have h₁ : Esc R (cut L s(u, v)) u ∩ Esc R (cut L s(u, v)) v ⊆ O ∪ Esc R F u ∩ Esc R F v := by
    rintro ω ⟨hu, hv⟩
    by_cases hO : ω ∈ O
    · exact .inl hO
    have hF (e : Sym2 ℤ) (he : ω e = true) : e ∉ F := by
      rintro ⟨⟨w, hw, hwu⟩, ⟨w', hw', hwv⟩⟩
      have hne : w ≠ w' := by rintro rfl; omega
      obtain rfl := (Sym2.mem_and_mem_iff hne).mp ⟨hw, hw'⟩
      refine hO (Set.mem_iUnion₂.mpr ⟨(w - u, w' - v), ?_, by simpa using he⟩)
      simp only [I, mem_product, Finset.mem_Icc]
      omega
    exact .inr ⟨esc_of_agree (fun e _ ho ↦ ⟨hF e ho, ho⟩) hu,
      esc_of_agree (fun e _ ho ↦ ⟨hF e ho, ho⟩) hv⟩
  have h₂ : (lawZ K).real O ≤ (2 * R + 1) ^ 2 * η := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ I, η := sum_le_sum fun i hi ↦ by
          refine (lawZ_open_le K _).trans (hη _ ?_)
          simp only [I, mem_product, Finset.mem_Icc] at hi
          rw [gap_mk]
          omega
      _ = _ := by
          have : (Finset.Icc (-R : ℤ) R).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
          rw [sum_const, card_product, this, nsmul_eq_mul]
          push_cast
          ring
  have h₃ : (lawZ K).real (Esc R F u ∩ Esc R F v) ≤ ρ ^ 2 := by
    have hd : Disjoint (ballPairs R F u) (ballPairs R F v) :=
      Set.disjoint_left.mpr fun e hu hv ↦ hu.1 ⟨hu.2, hv.2⟩
    have hle (x : ℤ) : (lawZ K).real (Esc R F x) ≤ ρ := by
      refine le_trans (measureReal_mono fun ω hω ↦ ?_) (hρ x)
      exact esc_of_agree (fun e _ ho ↦ ⟨Set.notMem_empty e, ho⟩) hω
    rw [lawZ, law_inter (det_esc _ _ _) (det_esc _ _ _) hd (measurableSet_esc _ _ _)
      (measurableSet_esc _ _ _), sq]
    exact mul_le_mul (hle u) (hle v) measureReal_nonneg (measureReal_nonneg.trans (hρ 0))
  have h₄ : (lawZ K).real (Esc R (cut L s(u, v)) u ∩ Esc R (cut L s(u, v)) v) ≤
      ρ ^ 2 + (2 * R + 1) ^ 2 * η := by
    refine (measureReal_mono h₁).trans ((measureReal_union_le _ _).trans ?_)
    linarith
  calc _ ≤ (lawZ K).real ({ω | ω s(u, v) = true} ∩
        (Esc R (cut L s(u, v)) u ∩ Esc R (cut L s(u, v)) v)) :=
        measureReal_mono fun ω (hω : ω ∈ Bridge L R u v) ↦ ⟨hω.1.2, hω.2⟩
    _ = (lawZ K).real {ω | ω s(u, v) = true} *
        (lawZ K).real (Esc R (cut L s(u, v)) u ∩ Esc R (cut L s(u, v)) v) := by
        refine law_inter (T := {s(u, v)}ᶜ) (det_bit _ _) (.inter ((det_esc _ _ _).mono ?_)
          ((det_esc _ _ _).mono ?_)) disjoint_compl_right (hopen _)
          ((measurableSet_esc _ _ _).inter (measurableSet_esc _ _ _)) <;>
        exact fun e he h ↦ he.1 (.inl h)
    _ ≤ _ := mul_le_mul (lawZ_open_le K _) h₄ measureReal_nonneg (NNReal.coe_nonneg _)

/-! ### Unbridged blocks -/

/-- The pairs of length `n + 1, …, n + L` near a point are closed with probability bounded below,
for rates below `b / d²`. -/
theorem quiet_ge {b : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n) (hK : ∀ d > n, (K d : ℝ) ≤ b / (d : ℝ) ^ 2)
    (L k : ℕ) (c : ℤ) :
    Real.exp (-(4 * k * b)) ≤ (lawZ K).real (Quiet n L (k * n) c) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine le_trans ?_ (harris_forall (fun i ↦ ⟨{_}, by
    rw [Finset.coe_singleton]; exact det_bit _ false⟩) fun i ↦ closed_anti _)
  change _ ≤ ∏ i : (Fin (2 * (k * n)) × Fin L) × Bool, (lawZ K).real {ω | ω _ = false}
  simp only [lawZ_closed]
  rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, neg_le_neg_iff]
  have hgap (i : (Fin (2 * (k * n)) × Fin L) × Bool) :
      (K (gap s(c - (k * n : ℕ) + (i.1.1 : ℕ), c - (k * n : ℕ) + (i.1.1 : ℕ) +
        (if i.2 then (n + 1 + (i.1.2 : ℕ) : ℤ) else -(n + 1 + (i.1.2 : ℕ))))) : ℝ) ≤
        b * (1 / (n + 1 + (i.1.2 : ℕ)) ^ 2) := by
    have h : gap s(c - (k * n : ℕ) + (i.1.1 : ℕ), c - (k * n : ℕ) + (i.1.1 : ℕ) +
        (if i.2 then (n + 1 + (i.1.2 : ℕ) : ℤ) else -(n + 1 + (i.1.2 : ℕ)))) =
        n + 1 + (i.1.2 : ℕ) := by
      rw [gap_mk]
      split_ifs <;> omega
    rw [h]
    refine (hK _ (by omega)).trans_eq ?_
    push_cast
    ring
  refine (sum_le_sum fun i _ ↦ hgap i).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, ← mul_sum, Fin.sum_univ_eq_sum_range fun l ↦ 1 / ((n : ℝ) + 1 + l) ^ 2]
  have h := sum_inv_sq_le hn' L
  calc _ ≤ ((2 * (k * n) : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * (b * (1 / n))) := by gcongr
    _ = _ := by push_cast; field_simp; ring

/-- A block is unbridged with probability at least `exp (-(κ log C + 20 b))`, when pairs up to
length `C n` are taken into account. -/
theorem unbridged_ge {b κ q : ℝ} {C : ℕ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hn : 1 ≤ n) (hC : 2 ≤ C)
    (hK : ∀ d > n, (K d : ℝ) ≤ b / (d : ℝ) ^ 2)
    (hB : ∀ u v : ℤ, 6 * n < (u - v).natAbs →
      (lawZ K).real (Bridge (C * n) R u v) ≤ K (u - v).natAbs * q)
    (hq : ∀ d > n, Real.exp (-(κ / (d : ℝ) ^ 2)) ≤ 1 - K d * q) (c : ℤ) :
    Real.exp (-(κ * Real.log C + 20 * b)) ≤ (lawZ K).real (Unbridged n (C * n) R c) := by
  refine le_trans ?_ (harris_inter (finite_noBridge _ _ _ _) (finite_quiet _ _ _ _)
    (noBridge_anti _ _ _ _) (quiet_anti _ _ _ _))
  rw [neg_add, Real.exp_add]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le measureReal_nonneg
  · refine le_trans ?_ (harris_forall (fun i ↦ (finite_bridge _ _ _ _).imp fun _ h ↦ h.compl)
      fun i ω ω' h ↦ mt (bridge_mono _ _ _ _ h))
    have h (i : Fin (C * n) × Fin (C * n)) :
        Real.exp (-(κ * (1 / (6 * n + 1 + (i.1 : ℕ) + (i.2 : ℕ) : ℝ) ^ 2))) ≤ (lawZ K).real
          (Bridge (C * n) R (c - 3 * n - 1 - (i.1 : ℕ)) (c + 3 * n + (i.2 : ℕ)))ᶜ := by
      have hg : ((c - 3 * n - 1 - (i.1 : ℕ)) - (c + 3 * n + (i.2 : ℕ))).natAbs =
          6 * n + 1 + i.1 + i.2 := by omega
      rw [probReal_compl_eq_one_sub (measurableSet_of_finite (finite_bridge _ _ _ _))]
      have h₁ := hB (c - 3 * n - 1 - (i.1 : ℕ)) (c + 3 * n + (i.2 : ℕ)) (by omega)
      have h₂ := hq (6 * n + 1 + i.1 + i.2) (by omega)
      rw [hg] at h₁
      push_cast at h₂
      rw [mul_one_div]
      linarith
    refine le_trans ?_ (prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ h i)
    rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, neg_le_neg_iff, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    refine le_trans (le_of_eq ?_) (sum_jump_le hn hC)
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ ↦ (Fin.sum_univ_eq_sum_range
      (fun l ↦ 1 / (6 * n + 1 + (j : ℕ) + l : ℝ) ^ 2) _)
  · refine le_trans (le_of_eq ?_) (quiet_ge hb hn hK (C * n) 5 c)
    norm_num

end StatMech.Excess.Lower
