module

public import StatMech.FK.Tiles.PointMoments
public import StatMech.FK.Tiles.SiteMoments
public import StatMech.FK.Tiles.SlitComparison
public import StatMech.FK.Tiles.TipMoments

/-!
# Joint polynomial bounds for the local weight and the tips

One exterior-conditional tail rate for raw passages suffices for the square of the
local weight and the lower bound on the tip expectation. Both estimates use the same
FK reference. The rate and the polynomial bounds do not depend on the mesh or torus.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M} {σ : Tile M → Bool}
    {lam t C : ℝ} {r : ℕ}

/-- Raw passage tails on the shells at marks, tips and distant points. The shell at
a tip is taken on the opposite bank, in the direction pointing into the slit. -/
structure LeafShellTails (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (r : ℕ) (t C : ℝ) : Prop where
  bank : ∀ f, D.Mark f ∨ opp f ∈ D.tipEnds → BankShell.Tails D lam cap σ r f t C
  point : ∀ v, D.Point v → PointShell.Tails D lam cap σ r v t C

/-- Exponential Markov inequality on every exterior trace, including zero-mass fibers. -/
theorem TraceBound.tail_of_exp {R : Finset (Tile M)} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (ht : 0 ≤ t) (Z : (Tile M → Bool) → ℕ)
    (hm : D.TraceBound lam cap σ R (fun τ ↦ exp (t * Z τ)) C) (k : ℕ) :
    D.TraceBound lam cap σ R (fun τ ↦ if k ≤ Z τ then 1 else 0) (C * exp (-(t * k))) := by
  intro η S
  rw [exp_neg, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ (hm η)
  simp only [fkSum, sum_mul, mul_assoc]
  refine sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
  · split
    · next h =>
        rw [one_mul]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) ht)
    · rw [zero_mul]
      exact (exp_pos _).le
  · simpa [fkSum] using (D.fkSum_one_pos cap σ h₀ h₁ {W} (singleton_nonempty W)).le

/-- A uniform conditional exponential moment of the raw counts supplies the tail
hypotheses with the same constants. -/
theorem LeafShellTails.of_moments (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (ht : 0 ≤ t)
    (hb : ∀ f, D.Mark f ∨ opp f ∈ D.tipEnds → ∀ j < Nat.log 2 r - 1,
      D.TraceBound lam cap σ (BankShell.exterior f j)
        (fun τ ↦ exp (t * BankShell.rawCount D f j τ)) C)
    (hp : ∀ v, D.Point v → ∀ j < Nat.log 2 r - 1, ∀ b,
      D.TraceBound lam cap σ (PointShell.exterior r v j b)
        (fun τ ↦ exp (t * PointShell.rawCount D r v j b τ)) C) :
    D.LeafShellTails lam cap σ r t C where
  bank f hf j hj k := by
    simpa only [BankShell.le_rawCount] using
      TraceBound.tail_of_exp h₀ h₁ ht (BankShell.rawCount D f j) (hb f hf j hj) k
  point v hv j hj b k := by
    simpa only [PointShell.le_rawCount] using
      TraceBound.tail_of_exp h₀ h₁ ht (PointShell.rawCount D r v j b) (hp v hv j hj b) k

/-- Decrease the rate and enlarge the prefactor without changing the FK law. -/
theorem LeafShellTails.weaken {s B : ℝ} (z : D.LeafShellTails lam cap σ r t C)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 0 ≤ C) (hs : s ≤ t) (hB : C ≤ B) :
    D.LeafShellTails lam cap σ r s B := by
  have step {R : Finset (Tile M)} {X : (Tile M → Bool) → ℝ} {k : ℕ}
      (h : D.TraceBound lam cap σ R X (C * exp (-(t * k)))) :
      D.TraceBound lam cap σ R X (B * exp (-(s * k))) := by
    rw [traceBound_iff h₀ h₁] at h ⊢
    intro η S hS
    exact (h η hS).trans (mul_le_mul hB
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k))))
      (exp_pos _).le (hC.trans hB))
  exact ⟨fun f hf j hj k ↦ step (z.bank f hf j hj k),
    fun v hv j hj b k ↦ step (z.point v hv j hj b k)⟩

/-- A single rate for the four bank classes, eight point classes and all tips together. -/
def leafShellRate (lam : ℝ) (J : ℕ) : ℝ :=
  let u := ((2 * J : ℕ) : ℝ) * log (2 / sin lam)
  max (max (u * 4 + log 2) (u * 8 + log 2)) (tipRate lam J)

theorem leafShellRate_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (J : ℕ) :
    0 < leafShellRate lam J := by
  have hs := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have h : 0 ≤ log (2 / sin lam) := log_nonneg (by
    rw [le_div_iff₀ hs]
    linarith [sin_le_one lam])
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (by positivity) (log_pos (by norm_num)))
    ((le_max_left _ _).trans (le_max_left _ _))

/-- Constant part of the largest single-factor log moment, including the inverse
tip weight. The coefficient of `log n` is the same for all these factors. -/
def leafShellLoss (lam : ℝ) (J : ℕ) : ℝ :=
  let u := ((2 * J : ℕ) : ℝ) * log (2 / sin lam)
  max (max (u * 3 + log 4) (u * 4 + log 8)) (tipLoss lam J)

private theorem log_loop_weight_nonneg (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    0 ≤ log (2 * cos lam) := by
  have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
  rw [cos_pi_div_three] at hc
  exact log_nonneg (by linarith)

/-- Both `LeafData.square` and `LeafData.tips` follow from the same conditional raw
passage tails. The thresholds on `A` and `K` allow enlargement to a joint budget. -/
theorem bondMean_leaf_moments_of_tails {A K : ℝ} {n J h H : ℕ}
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 1 ≤ C)
    (hA : (log 2)⁻¹ * log (2 * C) ≤ A)
    (hK : log (1 + J * exp (leafShellLoss lam J)) + H * log (2 * cos lam) ≤ K)
    (hD : D.Regular r) (hr : r ≤ n) (hh : h ≤ H) (hJ : D.sites.card + 1 ≤ J)
    (hT : D.tipEnds.card ≤ J) (z : D.LeafShellTails lam cap σ r (leafShellRate lam J) C) :
    (2 * cos lam) ^ h * D.bondMean lam cap σ (fun τ ↦ D.localFactor lam r τ ^ 2) ≤
      exp (A * log n + K) ∧
    (2 * cos lam) ^ h * exp (-(A * log n + K)) ≤
      D.bondMean lam cap σ (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) := by
  let u := ((2 * J : ℕ) : ℝ) * log (2 / sin lam)
  have tails {s} (hs : s ≤ leafShellRate lam J) := z.weaken h₀ h₁ (zero_le_one.trans hC) hs le_rfl
  have hb := tails (s := u * 4 + log 2) ((le_max_left _ _).trans (le_max_left _ _))
  have hp := tails (s := u * 8 + log 2) ((le_max_right _ _).trans (le_max_left _ _))
  have ht := tails (s := tipRate lam J) (le_max_right _ _)
  obtain ⟨htip, hinv⟩ := bondMean_tips_le_of_tails hD hr h₀ h₁ (by omega) hT hC
    (fun f hf ↦ ht.bank (opp f) (.inr (by rwa [opp_opp])))
  have widen {L} (hL : L ≤ leafShellLoss lam J) :
      exp ((log 2)⁻¹ * log (2 * C) * log n + L) ≤ exp (A * log n + leafShellLoss lam J) :=
    exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right hA (log_natCast_nonneg n)) hL)
  have ht' := widen (L := tipLoss lam J) (le_max_right _ _)
  have ha := (mul_nonneg (inv_nonneg.mpr (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
    (log_nonneg (by linarith : 1 ≤ 2 * C))).trans hA
  refine bondMean_leaf_moments h₀ h₁ ha hJ ?_ (htip.trans ht') (hinv.trans ht') ?_
  · rintro (f | v) hi
    · have hf : D.Mark f := by simpa [sites] using hi
      exact (bondMean_mark_le_of_tails (q := 2 * J) hD hr h₀ h₁ hC
        (fun g hg ↦ hb.bank g (.inl hg)) hf).trans
        (widen ((le_max_left _ _).trans (le_max_left _ _)))
    · have hv : D.Point v := by simpa [sites] using hi
      exact (bondMean_point_pow_le_of_tails (q := 2 * J) hD hr h₀ h₁ hC hp.point hv).trans
        (widen ((le_max_right _ _).trans (le_max_left _ _)))
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh)
      (log_loop_weight_nonneg h₀ h₁))).trans hK

/-- Choose both budgets before the mesh, torus, diagram and cap. On a finite family
of slits the checkerboard reference has the required deficit bound from the counts of
marks and tips alone. Use the smallest exponent supplied by the slit comparison. -/
theorem uniform_leaf_moments_of_tails (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 1 ≤ C) (J : ℕ) :
    ∃ A₀ K₀ : ℝ, 0 ≤ A₀ ∧ 0 ≤ K₀ ∧ ∀ {A K : ℝ}, A₀ ≤ A → K₀ ≤ K →
      ∀ {M : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M} {n r : ℕ}
        (hD : D.Regular r), r ≤ n → D.Caps cap → D.FiniteSlits →
        D.sites.card + 1 ≤ J → D.tipEnds.card ≤ J →
        D.LeafShellTails lam cap (checker hD.even 0) r (leafShellRate lam J) C →
        let h := 2 + D.tipEnds.card + #{f | D.Mark f} / 2
        let σ := checker hD.even 0
        D.Reference cap σ h ∧
        (2 * cos lam) ^ h * D.bondMean lam cap σ (fun τ ↦ D.localFactor lam r τ ^ 2) ≤
          exp (A * log n + K) ∧
        (2 * cos lam) ^ h * exp (-(A * log n + K)) ≤
          D.bondMean lam cap σ (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) := by
  let H := 2 + J + J / 2
  refine ⟨(log 2)⁻¹ * log (2 * C),
    log (1 + J * exp (leafShellLoss lam J)) + H * log (2 * cos lam), ?_, ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr (log_nonneg (by norm_num))) (log_nonneg (by linarith))
  · exact add_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))
      (mul_nonneg (Nat.cast_nonneg _) (log_loop_weight_nonneg h₀ h₁))
  intro A K hA hK M _ D cap n r hD hr hc hs hJ hT z h σ
  have hh : h ≤ H := by
    rw [sites, card_disjSum] at hJ
    have hm : (univ.filter D.Mark).card ≤ J := by omega
    exact Nat.add_le_add (Nat.add_le_add_left hT 2) (Nat.div_le_div_right hm)
  exact ⟨slit_reference hD hc hs le_rfl,
    bondMean_leaf_moments_of_tails h₀ h₁ hC hA hK hD hr hh hJ hT z⟩

end StatMech.Tiles.Diagram
