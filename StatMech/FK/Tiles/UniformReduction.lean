module

public import StatMech.FK.Tiles.PlacedSchedule
public import StatMech.FK.Tiles.Polygon

/-!
# A uniform reduction for the gapped polygon

The two lists of charges, the polynomial exponent and the size bound are fixed before
the Hölder loss. A single comparison constant is then allowed. Only after these choices
do we vary the mesh, the probes and the tori. The threshold on the torus can depend on
the mesh and probes.

No hypothesis below is a mixed difference estimate. The remaining inputs include the
local realization of the schedules, the FK and angular estimates, and the convergence
of the specified observables.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Classical
namespace StatMech.Tiles.TorusStencil

open Diagram FeatureLog

variable (t : TorusStencil)

/-- Store the actual point, tip and fragment costs at unused flags. -/
def labeled (G : ℝ → ℝ) (T F : Flag t.M → ℝ) : TorusStencil :=
  { t with D := t.D.retag (tags (t.D.featureLogs G T F)) }

theorem root_labeled (G : ℝ → ℝ) (T F : Flag t.M → ℝ) (lam : ℝ) :
    (t.labeled G T F).root lam = t.root lam := stencil_retag _ _ _ _ _ _ _ _

variable {lam c₀ A A₀ δ K : ℝ} {J n : ℕ} {B : FeatureCosts} {u v : ChargeList lam}

/-- Placement on one actual torus. The discrete data, design and active extraction
relation may vary. The two lists of polygon charges and the reference costs are fixed. -/
structure Placement (c₀ A δ K : ℝ) (J n : ℕ) (B : FeatureCosts) (u v : ChargeList lam)
    (T F : Flag t.M → ℝ) where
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
  count : u.entries.card + v.entries.card ≤ J
  cap : Flag t.M → Flag t.M
  caps : t.D.Caps cap
  norm : t.B = t.D.rootNormalisation cap lam r
  lower : exp ((∑ x with t.D.Point x, B.G lam n |t.D.charge x|) +
      (∑ y ∈ t.D.tipEnds, T y) + ∑ y ∈ t.D.fragmentEnds, F y) ≤
    t.D.loopRatio lam cap (t.D.rootTilt lam r) * exp K
  η : ℝ
  cells : Bool → SlabCell
  f : ℕ → Bool
  g : ℕ → Bool
  word : List ℕ
  plan : SlabPlan f g word (lam / π) c₀ η cells
  size : plan.fixed.size ≤ J
  ext : Comb t.M → ℝ → Comb t.M → Comb t.M → Prop
  data : plan.ProjectedData lam A δ K n r (B.P n) (B.Q lam n) (B.G lam n)
    ((t.labeled (B.G lam n) T F).D.stencilTerms lam t.v t.l t.m t.a t.b) ext
  angular : Design.Angular lam ext

variable {t} {T F : Flag t.M → ℝ}

theorem Placement.positive (z : t.Placement c₀ A δ K J n B u v T F)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) : 0 < t.B := by
  rw [z.norm]
  apply rootNormalisation_pos _ _ h₀ h₁
  intro x hx
  obtain ⟨a, ha, hp, _, hl⟩ := (z.polygon.partition h₀).entry x hx
  rw [ha]
  exact ⟨mul_pos h₀ hp, by linarith⟩

/-- The same placement supplies the geometry and both charge lists after labeling. -/
theorem Placement.supported (z : t.Placement c₀ A δ K J n B u v T F)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hδ : 0 < δ)
    (hf : ∀ (M : ℕ) [NeZero M] (D : Diagram M), D.ChargePartition u v →
      D.FeatureBounds lam c₀ A δ K n (B.P n) (B.Q lam n) (B.G lam n)) :
    (t.labeled (B.G lam n) T F).Supported lam c₀ A δ K J n := by
  have hg : Geometry lam J z.r t.D t.v t.l t.m t.a t.b
      (polygonBank z.P.vertex z.a 0 false) (polygonBank z.P.vertex z.a 0 true) := by
    rw [z.start]
    exact z.polygon.geometry h₀ h₁ (by rw [← z.start]; exact z.left)
      (by rw [← z.start]; exact z.right) (by rw [← z.start]; exact z.apart) z.count
  let E := t.labeled (B.G lam n) T F
  have part : E.D.ChargePartition u v := { z.polygon.partition h₀ with }
  have hi : |lam / π| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ pi_pos]
    linarith [pi_pos]
  refine Design.Local.supported (t := E) z.data.rules h₀ h₁ hδ hi z.size
    (hg.retag _) z.angular (hf _ _ part) ?_
  change exp (tagCost _ (t.D.retag _)) ≤ t.B * exp K
  rw [tagCost_featureLogs, z.norm, add_assoc (vacuumLog _ _), add_assoc (vacuumLog _ _)]
  exact (t.D.rootNormalisation_iff z.cap h₀ h₁ z.r _ K).mpr z.lower

/-- Approximation at fixed mesh. Each torus has its own placement and its own labels.
No lower bound on the size of a nonzero stencil is needed. -/
def Realized (c₀ A δ K : ℝ) (J n : ℕ) (B : FeatureCosts) (u v : ChargeList lam) (w : ℂ) :
    Prop :=
  ∃ (seq : ℕ → TorusStencil) (tips fragments : ∀ k, Flag (seq k).M → ℝ),
    IsLimit seq lam w ∧ (w ≠ 0 → ∀ᶠ k in atTop, (seq k).root lam ≠ 0 →
      Nonempty ((seq k).Placement c₀ A δ K J n B u v (tips k) (fragments k)))

theorem Realized.approximated {w : ℂ} (z : Realized c₀ A δ K J n B u v w)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hδ : 0 < δ)
    (hf : ∀ (M : ℕ) [NeZero M] (D : Diagram M), D.ChargePartition u v →
      D.FeatureBounds lam c₀ A δ K n (B.P n) (B.Q lam n) (B.G lam n)) :
    Approximated lam c₀ A δ K J n w := by
  obtain ⟨seq, tips, fragments, h, hz⟩ := z
  let seq' := fun k ↦ (seq k).labeled (B.G lam n) (tips k) (fragments k)
  refine ⟨seq', ⟨h.grows, h.positive, ?_⟩, fun hw ↦ ?_⟩
  · simp only [seq', root_labeled]
    exact h.converges
  filter_upwards [hz hw] with k hk hn
  rw [show (seq' k).root lam = (seq k).root lam from root_labeled ..] at hn
  obtain ⟨p⟩ := hk hn
  exact p.supported h₀ h₁ hδ hf

/-- **Uniform reduction for two prescribed lists.** The FK scalar estimates in (3.4),
(3.6) and (3.8) are used with the same reference costs as the placements. The power
saving and the decay after multiplication by n² are uniform over the realized limits. -/
theorem uniform_reduction (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hc₀ : 0 < c₀)
    (hA : 0 ≤ A) (hA₀ : A₀ < A) (h : FeatureBudget lam c₀ A₀ B) (J : ℕ)
    (u v : ChargeList lam) :
    ∃ δ > 0, ∃ K₀ ≥ 0, ∀ K ≥ K₀, ∃ C > 0,
      (∀ᶠ n in atTop, ∀ w : ℂ, Realized c₀ A δ K J n B u v w →
        ‖w‖ ≤ C * (n : ℝ) ^ (-2 - c₀ / 4)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ w : ℂ, Realized c₀ A δ K J n B u v w →
        (n : ℝ) ^ 2 * ‖w‖ < ε := by
  obtain ⟨δ, hδ, q⟩ := plane_power_saving h₀ h₁ hc₀ hA J
  obtain ⟨K₀, hK₀, b⟩ := h.eventually_bounds h₀ h₁ hA₀ hδ u v
  refine ⟨δ, hδ, K₀, hK₀, fun K hK ↦ ?_⟩
  obtain ⟨C, hC, bound, small⟩ := q K
  have ev : ∀ᶠ n in atTop, ∀ w, Realized c₀ A δ K J n B u v w →
      Approximated lam c₀ A δ K J n w := by
    filter_upwards [b] with n hn w hw
    exact hw.approximated h₀ h₁ hδ fun M _ D p ↦
      hn K hK M D p (B.G lam n) fun _ _ ↦ ⟨rfl, rfl⟩
  refine ⟨C, hC, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [ev, eventually_ge_atTop 2] with n e hn w hw
    exact bound n hn w (e w hw)
  filter_upwards [ev, small ε hε] with n e hs w hw
  exact hs w (e w hw)

end StatMech.Tiles.TorusStencil
