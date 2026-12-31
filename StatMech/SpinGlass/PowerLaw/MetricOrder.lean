module

public import StatMech.SpinGlass.PowerLaw.MetricCounting
public import StatMech.SpinGlass.PowerLaw.MetricCover
public import StatMech.SpinGlass.PowerLaw.MetricDescent
public import StatMech.SpinGlass.PowerLaw.MetricFar
public import StatMech.SpinGlass.PowerLaw.MetricLoss
public import StatMech.SpinGlass.PowerLaw.MetricStop

/-!
# Metric multiscale estimate

Assemble the covering and averaging argument of Pei, Theorem 1. In contrast
with an induction on dense individual children, the count of light children
and close pairs is charged once over the full partition. This uses the scales
of ChatGPT and Chan, *Low-temperature order in one-dimensional spin glasses
with power-law interactions*, QRS revision df3c65a, §8.3.

The exponent g is α/(2d). For the terminal and crossing estimates used as
hypotheses here, see the structure Estimates in MetricData.lean.
-/
@[expose] public section
noncomputable section

open Finset Real
namespace StatMech.SpinGlass.PowerLaw.Metric

variable {V : Type*} [Fintype V] [DecidableEq V] [MetricSpace V]
variable {d H g y t b K : ℝ} {P C : Blocks V}

private theorem block_card (geo : Geometry V d H) (hd : 0 < d)
    {x J : ℝ} (hx : 0 ≤ x) (hJ : 1 ≤ J) (i : V) :
    mass (ball i (J * exp (x / d))) ≤ H * J ^ d * exp x := by
  have h := geo.volume i _ (one_le_mul_of_one_le_of_one_le hJ
    (Real.one_le_exp (div_nonneg hx hd.le)))
  rw [mul_rpow (by linarith : 0 ≤ J) (exp_pos _).le, ← exp_mul, div_mul_cancel₀ _ hd.ne',
    ← mul_assoc] at h
  exact h

private theorem block_upper (geo : Geometry V d H) (hd : 0 < d) (hH : 1 ≤ H)
    {x : ℝ} (hx : 0 ≤ x) (hc : Frame C d H x) {A : Finset V} (hA : A ∈ C) :
    mass A ≤ (H * (H + 4) ^ d) * exp x := by
  obtain ⟨i, hi⟩ := hc.inhabited A hA
  refine le_trans ?_ (block_card geo hd hx (by linarith : 1 ≤ H + 4) i)
  unfold mass
  gcongr
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, hc.width A hA i hi j hj⟩

private theorem inv_exp_bound {a : ℝ} (ha : 0 < a) (ht : 1 ≤ t) :
    (exp (a*t))⁻¹ ≤ a⁻¹ * (√t)⁻¹ := by
  have ht' : 0 < t := by linarith
  rw [← mul_inv]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have h : √t ≤ t := sqrt_le_iff.mpr ⟨ht'.le, by nlinarith⟩
  linarith [mul_le_mul_of_nonneg_left h ha.le, add_one_le_exp (a*t)]

private theorem combine_error {x a L D n c p : ℝ}
    (hH : 1 ≤ H) (ht : 1 ≤ t) (ha : 0 < a) (hL : 0 < L) (hn : 0 ≤ n)
    (hc : c ≤ H * n / exp x) (hp : p ≤ H * n / exp t) :
    n * (D * (√t)⁻¹) + 2 * c * exp (x - a*t/2) + p * (L * exp ((1-a)*t)) ≤
      n * ((D + 2 * H * (a/2)⁻¹ + H * L * a⁻¹) * (√t)⁻¹) := by
  have hH' : 0 ≤ H := by linarith
  calc
    _ ≤ n * (D * (√t)⁻¹) + 2 * (H*n / exp x) * exp (x - a*t/2) +
          (H*n / exp t) * (L * exp ((1-a)*t)) := by gcongr
    _ = n * (D * (√t)⁻¹) + (n * (2 * H)) * (exp (a/2*t))⁻¹ +
          (n * (H * L)) * (exp (a*t))⁻¹ := by
      rw [show a*t/2 = a/2*t by ring, show (1-a)*t = t-a*t by ring, exp_sub, exp_sub]
      field_simp
    _ ≤ n * (D * (√t)⁻¹) + (n * (2 * H)) * ((a/2)⁻¹ * (√t)⁻¹) +
          (n * (H * L)) * (a⁻¹ * (√t)⁻¹) := by
      have hb := inv_exp_bound (half_pos ha) ht
      have hc' := inv_exp_bound ha ht
      gcongr
    _ = _ := by ring

omit [MetricSpace V] in
private theorem step_aux (μ : Law V) (ref : Refines C P) {D : ℝ} (ht : 0 < t)
    (hl : load μ C P ≤ pop V * (D * (√t)⁻¹)) :
    deficit μ P ≤ deficit μ C + pop V * ((1 + D) * rate t) := by
  have hu : 0 < rate t := by unfold rate; positivity
  have hs : (√t)⁻¹ = rate t * rate t := by
    unfold rate
    rw [← mul_inv, mul_self_sqrt (sqrt_nonneg _)]
  refine (one_loss μ ref hu).trans ?_
  rw [hs] at hl
  calc
    _ ≤ deficit μ C + pop V * rate t + pop V * (D * (rate t * rate t)) / rate t := by gcongr
    _ = _ := by field_simp; ring

theorem scale_step (hd : 0 < d) (hH : 1 ≤ H) (hg : 1/2 < g) (hg' : g < 1)
    (b : ℝ) (hK : 0 < K) :
    ∃ T D : ℝ, 1 ≤ T ∧ 0 < D ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] [MetricSpace W]
        (μ : Law W) (C P : Blocks W) (t y : ℝ),
        Geometry W d H → Estimates μ d H g y b K → T ≤ t → 0 ≤ y → y < 2*g*t/3 →
        Frame C d H (child g y t) → Frame P d H t → Refines C P →
        deficit μ P ≤ deficit μ C + pop W * (D * rate t) := by
  have hH' : 0 < H := by linarith
  have ha : 0 < slack g := by unfold slack; linarith
  let M := H * (H + 4) ^ d
  let L := H * (1 + 2 * (H + 4)) ^ d
  have hM : 0 < M := by unfold M; positivity
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨T,D,hT,hD,hfar⟩ := far_scale hg hg' b M hM
  refine ⟨T, 1 + (K * D + 2 * H * (slack g / 2)⁻¹ + H * L * (slack g)⁻¹), hT,
    by positivity, ?_⟩
  intro W _ _ _ μ C P t y geo hw ht hy hsplit hc hp ref
  have ht1 := hT.trans ht
  have ht0 : 0 < t := by linarith
  have ht' : 0 ≤ (1 - slack g) * t := mul_nonneg (by unfold slack; linarith) ht0.le
  have hx : 0 ≤ child g y t := by
    unfold child
    nlinarith
  let r := exp ((1-slack g)*t / d)
  let w := (H+4) * exp (child g y t / d)
  have hr : exp (child g y t / d) ≤ r := by
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hd.le
    unfold child
    have hh : g + slack g ≤ 1 - slack g := by unfold slack; linarith
    linarith [mul_le_mul_of_nonneg_right hh ht0.le]
  have hv (i : W) : mass (ball i (r + 2*w)) ≤ L * exp ((1 - slack g)*t) := by
    refine le_trans ?_ (block_card geo hd ht' (by linarith : 1 ≤ 1 + 2 * (H + 4)) i)
    unfold mass
    gcongr
    intro j hj
    have hh : r + 2*w ≤ (1 + 2 * (H + 4)) * r := by
      unfold w
      linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ H+4 by linarith)]
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans hh⟩
  have hf (I : Finset W) (hi : I ∈ P) (A : Finset W) (hA : A ∈ below C I)
      (B : Finset W) (hB : B ∈ below C I)
      (hm : exp (child g y t - slack g*t/2) ≤ mass A)
      (hn : exp (child g y t - slack g*t/2) ≤ mass B) (hf : Far A B r) :
      neg μ A B ≤ K*D * (√t)⁻¹ := by
    obtain ⟨ha', haI⟩ := mem_filter.mp hA
    obtain ⟨hb', hbI⟩ := mem_filter.mp hB
    have hsub := union_subset haI hbI
    have width : Narrow (A ∪ B) ((H + 4) * exp (t / d)) :=
      fun i hi' j hj' ↦ hp.width I hi i (hsub hi') j (hsub hj')
    have h := hfar t y _ _ ht hy hsplit hm hn (block_upper geo hd hH hx hc ha')
      (block_upper geo hd hH hx hc hb')
    rw [mul_assoc]
    exact (hw.crossing t ht0.le A B (hc.inhabited _ ha') (hc.inhabited _ hb')
      width hf _ rfl h.1).trans (mul_le_mul_of_nonneg_left h.2 hK.le)
  apply step_aux μ ref ht0
  refine (count_load μ ref (exp_pos _).le (mul_pos hL (exp_pos _)).le
    (by positivity : 0 ≤ K*D * (√t)⁻¹) hc.width hv hf).trans ?_
  exact combine_error hH ht1 ha hL (by unfold pop; positivity) hc.count hp.count

end StatMech.SpinGlass.PowerLaw.Metric

open Finset Real
namespace StatMech.SpinGlass.PowerLaw.Metric

variable {d H g K : ℝ}

private theorem radius_shrinks {t y : ℝ} (hd : 0 < d) (hg : g < 1)
    (hy : 0 ≤ y) (ht : 4*d / slack g ≤ t) :
    4 * exp (child g y t / d) ≤ exp (t / d) := by
  have ha : 0 < slack g := by unfold slack; linarith
  have ht' : 4*d ≤ t * slack g := (div_le_iff₀ ha).mp ht
  have h : 4 ≤ exp (t / d - child g y t / d) := by
    rw [← sub_div]
    refine le_trans ?_ (add_one_le_exp _)
    suffices 4 ≤ (t - child g y t) / d by linarith
    apply (le_div_iff₀ hd).mpr
    unfold child
    unfold slack at *
    linarith
  rw [exp_sub] at h
  exact (le_div_iff₀ (exp_pos _)).mp h

/-- The metric multiscale theorem. Constants precede the volume, the pair law
and the temperature. The hypotheses on that law are precisely Estimates. -/
theorem metric_order (hd : 0 < d) (hH : 1 ≤ H) (hg : 1/2 < g) (hg' : g < 1)
    (b : ℝ) (hK : 0 < K) :
    ∃ Y A : ℝ, 1 ≤ Y ∧ 0 < A ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [MetricSpace W]
        (μ : Law W) (y : ℝ), Y ≤ y → Geometry W d H → Estimates μ d H g y b K →
        1 - μ.expect (fun s ↦ overlap univ s ^ 2) ≤ A * (rate y + (√(pop W))⁻¹) := by
  obtain ⟨T,D,hT,hD,hstep⟩ := scale_step hd hH hg hg' b hK
  obtain ⟨E,hE,hstop⟩ := stop_scale hg hg' hH hK
  obtain ⟨A,hA,hdesc⟩ := descent hg hg' (add_pos hD hE)
  refine ⟨max T (4*d / slack g), 2*A, hT.trans (le_max_left _ _), by positivity, ?_⟩
  intro W _ _ _ _ μ y hy geo est
  obtain ⟨hyT,hyd⟩ := max_le_iff.mp hy
  have hy1 := hT.trans hyT
  have hy0 : 0 ≤ y := by linarith
  have hw : 1 ≤ pop W := by unfold pop; exact_mod_cast Fintype.card_pos (α := W)
  have hn : 0 < pop W := by linarith
  let F : ℝ → ℝ → Prop := fun t z ↦
    ∃ P : Blocks W, Frame P d H t ∧ (t = log (pop W) → P = {univ}) ∧
      deficit μ P ≤ pop W * z
  have hbase : ∀ t, 0 ≤ t → t ≤ log (pop W) → (y/6 ≤ t ∨ t = log (pop W)) →
      2*g*t/3 ≤ y → F t ((D+E) * (rate y + (√(pop W))⁻¹)) := by
    intro t ht htn hterm hlow
    obtain ⟨P,hp,hroot⟩ := last_frame geo hH ht htn
    refine ⟨P,hp,hroot,(hstop μ P d t y b hp est hy1 ht hlow hterm).trans ?_⟩
    have hrate : 0 ≤ rate y := by unfold rate; positivity
    gcongr
    linarith
  have hrec : ∀ t, 0 ≤ t → t ≤ log (pop W) → y < 2*g*t/3 →
      ∀ z, F (child g y t) z → F t (z + (D+E) * rate t) := by
    intro t ht htn hsplit z hz
    have hyt : y ≤ t := by nlinarith
    obtain ⟨C,hc,_,hdef⟩ := hz
    obtain ⟨P,hp,hroot,hr⟩ := lift_frame geo hH ht htn hc
      (radius_shrinks hd hg' hy0 (hyd.trans hyt))
    refine ⟨P,hp,hroot,(hstep μ C P t y geo est (hyT.trans hyt) hy0 hsplit hc hp hr).trans ?_⟩
    rw [mul_add (pop W) z]
    have hrate : 0 ≤ rate t := by unfold rate; positivity
    gcongr
    linarith
  have hmono : ∀ t v w, F t v → v ≤ w → F t w := by
    rintro t v w ⟨P,hp,hroot,hdef⟩ hv
    exact ⟨P,hp,hroot,hdef.trans (mul_le_mul_of_nonneg_left hv hn.le)⟩
  obtain ⟨P,_,hroot,hdef⟩ := hdesc y (log (pop W)) (√(pop W))⁻¹ F
    hy1 (log_nonneg hw) (by positivity) hbase hrec hmono
  rw [hroot rfl] at hdef
  apply le_of_mul_le_mul_left _ hn
  refine (root_gap μ).trans ?_
  linarith [hdef]

end StatMech.SpinGlass.PowerLaw.Metric
