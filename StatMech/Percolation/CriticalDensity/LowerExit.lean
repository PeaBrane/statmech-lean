module

public import StatMech.Percolation.CriticalDensity.LowerStep

/-!
# Leaving an interval, and the existence of an infinite cluster

If two blocks next to an interval are not crossed and no long open pair has an endpoint near them,
then no path leads from the interval to the outside. If the density is positive, an infinite cluster
exists almost surely, so a long interval meets it with probability close to `1`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
namespace StatMech.Excess.Lower

variable {K : ℕ → ℝ≥0} {ω ω' : Conf} {c : ℤ} {n m L R M : ℕ}

/-- A block is not crossed with positive probability. -/
theorem not_crossed_pos (K : ℕ → ℝ≥0) (n : ℕ) (c : ℤ) :
    0 < 1 - (lawZ K).real (Crossed n c) := by
  obtain ⟨J, hJ⟩ := finite_crossed n c
  have h := harris_forall (p := fun e ↦ openProb (K (gap e)))
    (A := fun e : J ↦ {ω : Conf | ω e = false})
    (fun e ↦ ⟨{e.1}, by rw [Finset.coe_singleton]; exact det_bit _ false⟩) fun e ↦ closed_anti _
  have hpos : 0 < ∏ e : J, (lawZ K).real {ω : Conf | ω e = false} :=
    prod_pos fun e _ ↦ by rw [lawZ_closed]; exact Real.exp_pos _
  rw [← probReal_compl_eq_one_sub hJ.measurableSet]
  refine (hpos.trans_le h).trans_le (measureReal_mono fun ω hω hc ↦ ?_)
  have h₀ : (fun _ ↦ false : Conf) ∈ Crossed n c :=
    (hJ ω (fun _ ↦ false) fun e he ↦ (Set.mem_iInter.mp hω ⟨e, he⟩).symm).mpr hc
  obtain ⟨x, hx, y, hy, hxy⟩ := h₀
  have : x = y := by
    refine hxy.head_induction_on rfl fun h _ _ ↦ ?_
    exact absurd h.2 (by simp)
  omega

/-! ### Leaving an interval -/

/-- A path with steps of length at most `M` leads from `[-3 n, 3 n)` out of `[-9 n, 9 n)`. -/
def Out (n M : ℕ) : Set Conf := {ω | ∃ x : ℤ, (-3 * n ≤ x ∧ x < 3 * n) ∧
  ∃ z : ℤ, ¬(-9 * n ≤ z ∧ z < 9 * n) ∧
    Conn (fun u v ↦ (-9 * n ≤ u ∧ u < 9 * n) ∧ (u - v).natAbs ≤ M) ω x z}

theorem not_out (hq : ω ∈ Quiet n M (9 * n) 0) (h₁ : ω ∉ Crossed n (6 * n))
    (h₂ : ω ∉ Crossed n (-6 * n)) : ω ∉ Out n M := by
  rintro ⟨x, hx, z, hz, hc⟩
  have hc : Conn (fun u v ↦ (u - v).natAbs ≤ n) ω x z := hc.imp fun u v h ho ↦ ⟨by
    by_contra hlong
    have := quiet_apply hq (u := u) (v := v) (by push_cast; omega) (by push_cast; omega) (by omega)
      (by omega)
    simp [this] at ho, ho⟩
  by_cases hz' : 9 * n ≤ z
  · exact h₁ (crossed_of_conn hc (by omega) (by omega) (fun _ _ h _ _ ↦ h)
      fun u v h _ hu hv ↦ by omega)
  · exact h₂ (crossed_of_conn (hc.symm fun u v h ↦ by omega) (by omega) (by omega)
      (fun _ _ h _ _ ↦ h) fun u v h _ hu hv ↦ by omega)

/-- The probability of leaving stays away from `1` if blocks are not crossed with positive
probability. -/
theorem real_out_le {b t : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hK : ∀ d > n, (K d : ℝ) ≤ b / (d : ℝ) ^ 2) (ht : 0 ≤ t)
    (htn : t ≤ 1 - (lawZ K).real (Crossed n 0)) (M : ℕ) :
    (lawZ K).real (Out n M) ≤ 1 - Real.exp (-(36 * b)) * (t * t) := by
  have hf (c : ℤ) : ∃ J : Finset (Sym2 ℤ), Det (J : Set (Sym2 ℤ)) (Crossed n c)ᶜ :=
    (finite_crossed n c).imp fun _ h ↦ h.compl
  have ha (c : ℤ) : Antitone fun ω ↦ ω ∈ (Crossed n c)ᶜ := fun _ _ h ↦ mt (crossed_mono n c h)
  have hp (c : ℤ) : t ≤ (lawZ K).real (Crossed n c)ᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_of_finite (finite_crossed n c)), real_crossed]
    exact htn
  have h₁ : t * t ≤ (lawZ K).real ((Crossed n (6 * n))ᶜ ∩ (Crossed n (-6 * n))ᶜ) :=
    (mul_le_mul (hp _) (hp _) ht measureReal_nonneg).trans
      (harris_inter (hf _) (hf _) (ha _) (ha _))
  have hf₂ : ∃ J : Finset (Sym2 ℤ), Det (J : Set (Sym2 ℤ))
      ((Crossed n (6 * n))ᶜ ∩ (Crossed n (-6 * n))ᶜ) := by
    obtain ⟨J₁, h₁⟩ := hf (6 * n)
    obtain ⟨J₂, h₂⟩ := hf (-6 * n)
    exact ⟨J₁ ∪ J₂, .inter (h₁.mono (by simp)) (h₂.mono (by simp))⟩
  have h₂ := harris_inter (p := fun e ↦ openProb (K (gap e))) (finite_quiet n M (9 * n) 0) hf₂
    (quiet_anti _ _ _ _) fun _ _ h hω ↦ ⟨ha _ h hω.1, ha _ h hω.2⟩
  have h₃ : Real.exp (-(36 * b)) ≤ (lawZ K).real (Quiet n M (9 * n) 0) := by
    refine le_trans (le_of_eq ?_) (quiet_ge hb hn hK M 9 0)
    norm_num
  have h₄ := (mul_le_mul h₃ h₁ (mul_nonneg ht ht) measureReal_nonneg).trans h₂
  have hm := (measurableSet_of_finite (finite_quiet n M (9 * n) 0)).inter
    (measurableSet_of_finite hf₂)
  have h₅ : (lawZ K).real (Out n M) ≤ (lawZ K).real (Quiet n M (9 * n) 0 ∩
      ((Crossed n (6 * n))ᶜ ∩ (Crossed n (-6 * n))ᶜ))ᶜ :=
    measureReal_mono fun ω hω h ↦ not_out h.1 h.2.1 h.2.2 hω
  rw [probReal_compl_eq_one_sub hm] at h₅
  exact h₅.trans (sub_le_sub_left h₄ _)

/-- Some point of `[-3 n, 3 n)` lies in an infinite cluster. -/
def Meets (n : ℕ) : Set Conf := {ω | ∃ x : ℤ, (-3 * n ≤ x ∧ x < 3 * n) ∧ ω ∈ InfAt x}

theorem meets_subset (n : ℕ) : Meets n ⊆ ⋃ M, Out n M := by
  rintro ω ⟨x, hx, hinf⟩
  obtain ⟨z, hz, hzI⟩ := hinf.exists_notMem_finset (Finset.Ico (-9 * n : ℤ) (9 * n))
  have hz' : ¬(-9 * n ≤ z ∧ z < 9 * n) := by simpa using hzI
  obtain ⟨w, hw, hc⟩ := Conn.first_exit hz (P := fun u : ℤ ↦ -9 * n ≤ u ∧ u < 9 * n)
    (by omega) hz'
  obtain ⟨M, hM⟩ := hc.bounded
  exact Set.mem_iUnion.mpr ⟨M, x, hx, w, hw, hM.imp fun u v h ho ↦ ⟨⟨h.1.1, h.2⟩, ho⟩⟩

theorem real_meets_le {q : ℝ} (h : ∀ M, (lawZ K).real (Out n M) ≤ q) :
    (lawZ K).real (Meets n) ≤ q := by
  have hmono : Monotone (Out n) := fun M M' hM ω ⟨x, hx, z, hz, hc⟩ ↦
    ⟨x, hx, z, hz, hc.imp fun u v huv ho ↦ ⟨⟨huv.1, huv.2.trans hM⟩, ho⟩⟩
  refine (measureReal_mono (meets_subset n)).trans ?_
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ := lawZ K) hmono)) h

/-! ### An infinite cluster exists -/

/-- Changing finitely many pairs does not change whether an infinite cluster exists. -/
theorem exists_inf_of_agree (J : Finset (Sym2 ℤ)) (h : ∀ e ∉ J, ω' e = ω e)
    (hω : ∃ x, ω ∈ InfAt x) : ∃ x, ω' ∈ InfAt x := by
  let F : Set ℤ := {v | ∃ e ∈ J, v ∈ e}
  have hF : F.Finite := by
    have : F = ⋃ e ∈ J, {v | v ∈ e} := by ext v; simp [F]
    rw [this]
    refine J.finite_toSet.biUnion fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => exact (Set.toFinite {u, v}).subset fun w hw ↦ by simpa using hw
  refine OAI.CriticalZ3.infinite_component_of_perturbation hF (fun u v huv ↦ ?_) hω
  by_cases he : s(u, v) ∈ J
  · exact .inr ⟨_, he, Sym2.mem_mk_right u v⟩
  · exact .inl ⟨trivial, (h _ he).trans huv.2⟩

theorem real_exists_inf (hθ : 0 < theta K) : (lawZ K).real {ω | ∃ x, ω ∈ InfAt x} = 1 := by
  have hm : MeasurableSet {ω : Conf | ∃ x, ω ∈ InfAt x} := by
    rw [Set.ofPred_exists]
    exact .iUnion measurableSet_inf
  have h := OAI.CriticalZ3.zero_one_of_finite_alteration (lawZ K) (iIndepFun_law _) _ hm
    fun J ω ω' h ↦ ⟨exists_inf_of_agree J fun e he ↦ (h e he).symm, exists_inf_of_agree J h⟩
  rcases h with h | h
  · have h₁ : (lawZ K).real (InfAt 0) ≤ (lawZ K).real {ω | ∃ x, ω ∈ InfAt x} :=
      measureReal_mono fun ω hω ↦ ⟨0, hω⟩
    rw [lawZ_inf, Measure.real_def, h] at h₁
    exact absurd h₁ (not_le.mpr hθ)
  · rw [Measure.real_def, h, ENNReal.toReal_one]

theorem meets_mono : Monotone Meets := fun n n' h ω ⟨x, hx, hω⟩ ↦ ⟨x, by omega, hω⟩

/-- When the density is positive, long intervals meet an infinite cluster with probability close
to `1`. -/
theorem tendsto_meets (hθ : 0 < theta K) :
    Tendsto (fun n ↦ (lawZ K).real (Meets n)) atTop (𝓝 1) := by
  have h : ⋃ n, Meets n = {ω | ∃ x, ω ∈ InfAt x} := by
    ext ω
    simp only [Meets, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x.natAbs + 1, x, by omega, hx⟩⟩
  have ht := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ := lawZ K) meets_mono)
  rwa [h, ← Measure.real_def, real_exists_inf hθ] at ht

end StatMech.Excess.Lower
