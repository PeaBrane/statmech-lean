module

public import StatMech.FK.Tiles.PlaneDomination

/-!
# Using the plane lower bound before taking the torus limit

The normalizer in the finite reflection inequality is a free positive number once
the tagged root cost is controlled. Use the *same* plane normalizer at every volume.
The winding correction then goes in the favorable direction. This avoids taking
a limit of the capped partition functions, or comparing the latter to the physical
plane law. The plane lower bound (5.2) and a single mixed numerator limit are inputs.

The finite family of slab plans is fixed before choosing the loss. The mesh, the
probe locations and the volume thresholds can vary within the family.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset Classical
namespace StatMech.Tiles.TorusStencil
open Diagram FeatureLog Fold

variable {lam c₀ A A₀ δ K b : ℝ} {J n : ℕ} {B : FeatureCosts} {u v : ChargeList lam}

/-- Data chosen before rounding or fixing a lattice scale. -/
structure Pattern (lam c₀ : ℝ) where
  f : ℕ → Bool
  g : ℕ → Bool
  word : List ℕ
  η : ℝ
  cells : Bool → SlabCell
  plan : SlabPlan f g word (lam / π) c₀ η cells

/-- The combinatorial size can be chosen simultaneously for finitely many charts. -/
def capacity {ι : Type*} [Fintype ι] (p : ι → Pattern lam c₀) (u v : ChargeList lam) : ℕ :=
  max (u.entries.card + v.entries.card) (univ.sup fun i ↦ (p i).plan.fixed.size)

/-- A placement with the common plane reference. The lower bound uses only the
plane costs of the original features. No torus cap or law for the root is needed. -/
structure Drawing (t : TorusStencil) (p : Pattern lam c₀) (A δ K : ℝ) (n : ℕ)
    (B : FeatureCosts) (u v : ChargeList lam) (T F : Flag t.M → ℝ) (b : ℝ) where
  r : ℕ
  j : ℕ
  P : PolygonRoutes t.M (Fin j)
  a : Fin 4 → Fin 4
  polygon : t.D.Polygon lam r P a u v
  start : t.v = P.vertex 0
  left : ∀ e i : Fin 2,
    t.D.Leaves r t.v (t.l ++ List.replicate i (t.a e)) (t.a e) (polygonBank P.vertex a 0 false)
  right : ∀ i : Fin 2,
    t.D.Leaves r t.v (t.m ++ List.replicate i t.b) t.b (polygonBank P.vertex a 0 true)
  apart : ∀ e i k : Fin 2, Apart r t.v (t.l ++ List.replicate i (t.a e)) (t.a e)
    (t.m ++ List.replicate k t.b) t.b
  lower : exp ((∑ x with t.D.Point x, B.G lam n |t.D.charge x|) +
      (∑ y ∈ t.D.tipEnds, T y) + ∑ y ∈ t.D.fragmentEnds, F y) ≤ b * exp K
  ext : Comb t.M → ℝ → Comb t.M → Comb t.M → Prop
  data : p.plan.ProjectedData lam A δ K n r (B.P n) (B.Q lam n) (B.G lam n)
    ((t.labeled (B.G lam n) T F).D.stencilTerms lam t.v t.l t.m t.a t.b) ext
  angular : Design.Angular lam ext

variable {ι : Type*} [Fintype ι] {p : ι → Pattern lam c₀}

/-- A plane lower bound suffices already on the finite lattice. -/
theorem Drawing.supported {i : ι} {t : TorusStencil} {T F : Flag t.M → ℝ}
    (z : t.Drawing (p i) A δ K n B u v T F b)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hδ : 0 < δ)
    (hf : ∀ (M : ℕ) [NeZero M] (D : Diagram M), D.ChargePartition u v →
      D.FeatureBounds lam c₀ A δ K n (B.P n) (B.Q lam n) (B.G lam n)) :
    ({ t.labeled (B.G lam n) T F with B := b } : TorusStencil).Supported
      lam c₀ A δ K (capacity p u v) n := by
  have hg : Geometry lam (capacity p u v) z.r t.D t.v t.l t.m t.a t.b
      (polygonBank z.P.vertex z.a 0 false) (polygonBank z.P.vertex z.a 0 true) := by
    rw [z.start]
    exact z.polygon.geometry h₀ h₁ (by rw [← z.start]; exact z.left)
      (by rw [← z.start]; exact z.right) (by rw [← z.start]; exact z.apart) (le_max_left ..)
  let E : TorusStencil := { t.labeled (B.G lam n) T F with B := b }
  have part : E.D.ChargePartition u v := { z.polygon.partition h₀ with }
  have hi : |lam / π| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ pi_pos]
    linarith [pi_pos]
  have size : (p i).plan.fixed.size ≤ capacity p u v :=
    le_trans (Finset.le_sup (f := fun j ↦ (p j).plan.fixed.size) (mem_univ i)) (le_max_right ..)
  refine Design.Local.supported (t := E) z.data.rules h₀ h₁ hδ hi size
    (hg.retag _) z.angular (hf _ _ part) ?_
  change exp (tagCost _ (t.D.retag _)) ≤ b * exp K
  rw [tagCost_featureLogs, add_assoc (vacuumLog _ _), add_assoc (vacuumLog _ _), exp_add]
  exact le_trans (mul_le_of_le_one_left (exp_pos _).le
    (exp_vacuumLog_lt_one z.polygon.even h₀ h₁).le) z.lower

/-- One mixed numerator in empty arrow units and a single choice of chart for the
given mesh and probes. Only nonzero terms need the finite reflection construction. -/
def Direct (p : ι → Pattern lam c₀) (A δ K : ℝ) (n : ℕ) (B : FeatureCosts)
    (u v : ChargeList lam) (w : ℂ) : Prop :=
  ∃ (i : ι) (b : ℝ) (z : ℂ) (seq : ℕ → TorusStencil)
      (tips fragments : ∀ k, Flag (seq k).M → ℝ),
    0 < b ∧ w = z / (b : ℂ) ∧
    Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop ∧
    Tendsto (fun k ↦ ‖(seq k).root lam / (empty (seq k).M).value lam‖) atTop (𝓝 ‖z‖) ∧
    (w ≠ 0 → ∀ᶠ k in atTop, (seq k).root lam ≠ 0 →
      Nonempty ((seq k).Drawing (p i) A δ K n B u v (tips k) (fragments k) b))

omit [Fintype ι] in
theorem Direct.reindex {κ : Type*} {w : ℂ} {q : κ → Pattern lam c₀}
    (h : Direct p A δ K n B u v w) (e : ι → κ) (he : ∀ i, p i = q (e i)) :
    Direct q A δ K n B u v w := by
  obtain ⟨i, b, Ξ, seq, tips, fragments, hb, hw, hM, hΞ, h⟩ := h
  rw [he i] at h
  exact ⟨e i, b, Ξ, seq, tips, fragments, hb, hw, hM, hΞ, h⟩

omit [Fintype ι] in
/-- The six undifferenced probes suffice when their individual limits are available. -/
theorem Direct.of_probes (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hb : 0 < b)
    {i : ι} {seq : ℕ → TorusStencil} {tips fragments : ∀ k, Flag (seq k).M → ℝ}
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    {Ξ : Option (Fin 2) → Bool → ℂ}
    (hΞ : ∀ e a, Tendsto (fun k ↦ (seq k).probe lam e a) atTop (𝓝 (Ξ e a)))
    (hp : mixed Ξ ≠ 0 → ∀ᶠ k in atTop, (seq k).root lam ≠ 0 →
      Nonempty ((seq k).Drawing (p i) A δ K n B u v (tips k) (fragments k) b)) :
    Direct p A δ K n B u v (mixed fun e a ↦ Ξ e a / (b : ℂ)) := by
  rw [mixed_div]
  refine ⟨i, b, mixed Ξ, seq, tips, fragments, hb, rfl, hM, ?_,
    fun hw ↦ hp fun he ↦ hw (by simp [he])⟩
  have h := IsLimit.of_probes (T := fun k ↦ { seq k with B := 1 }) h₀ h₁ hM
    (B := 1) one_pos tendsto_const_nhds hΞ
  simpa only [denominator, root, mul_one, Complex.ofReal_one, div_one, norm_div] using h.converges

theorem Direct.approximated {w : ℂ} (z : Direct p A δ K n B u v w)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hδ : 0 < δ)
    (hf : ∀ (M : ℕ) [NeZero M] (D : Diagram M), D.ChargePartition u v →
      D.FeatureBounds lam c₀ A δ K n (B.P n) (B.Q lam n) (B.G lam n)) :
    Approximated lam c₀ A δ K (capacity p u v) n w := by
  obtain ⟨i, b, z, seq, tips, fragments, hb, rfl, hM, hz, h⟩ := z
  let L := fun k ↦ (seq k).labeled (B.G lam n) (tips k) (fragments k)
  let S := fun k ↦ { L k with B := b }
  have hr (k) : (S k).root lam = (seq k).root lam := root_labeled ..
  refine ⟨S, ⟨hM, ?_, ?_⟩, fun hw ↦ ?_⟩
  · filter_upwards with k
    exact mul_pos (norm_value_empty_pos h₀ (by linarith [pi_pos])) hb
  · rw [norm_div, Complex.norm_of_nonneg hb.le]
    simp only [hr, denominator]
    simpa only [norm_div, div_div, S, L, labeled] using hz.div_const b
  filter_upwards [h hw] with k hk hn
  rw [hr] at hn
  obtain ⟨d⟩ := hk hn
  exact d.supported h₀ h₁ hδ hf

/-- **Power saving for a finite atlas of fixed plans.** The same constants work
across all the charts. The denominator does not have to be approximated by tori. -/
theorem uniform_direct (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hc₀ : 0 < c₀)
    (hA : 0 ≤ A) (hA₀ : A₀ < A) (h : FeatureBudget lam c₀ A₀ B) (p : ι → Pattern lam c₀)
    (u v : ChargeList lam) :
    ∃ δ > 0, ∃ K₀ ≥ 0, ∀ K ≥ K₀, ∃ C > 0,
      (∀ᶠ n in atTop, ∀ w : ℂ, Direct p A δ K n B u v w →
        ‖w‖ ≤ C * (n : ℝ) ^ (-2 - c₀ / 4)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ w : ℂ, Direct p A δ K n B u v w →
        (n : ℝ) ^ 2 * ‖w‖ < ε := by
  obtain ⟨δ, hδ, q⟩ := plane_power_saving h₀ h₁ hc₀ hA (capacity p u v)
  obtain ⟨K₀, hK₀, b⟩ := h.eventually_bounds h₀ h₁ hA₀ hδ u v
  refine ⟨δ, hδ, K₀, hK₀, fun K hK ↦ ?_⟩
  obtain ⟨C, hC, bound, small⟩ := q K
  have ev : ∀ᶠ n in atTop, ∀ w, Direct p A δ K n B u v w →
      Approximated lam c₀ A δ K (capacity p u v) n w := by
    filter_upwards [b] with n hn w hw
    exact hw.approximated h₀ h₁ hδ fun M _ D p ↦
      hn K hK M D p (B.G lam n) fun _ _ ↦ ⟨rfl, rfl⟩
  refine ⟨C, hC, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [ev, eventually_ge_atTop 2] with n e hn w hw
    exact bound n hn w (e w hw)
  filter_upwards [ev, small ε hε] with n e hs w hw
  exact hs w (e w hw)

end StatMech.Tiles.TorusStencil
