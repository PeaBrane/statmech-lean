module

public import StatMech.FK.Tiles.NetworkSandwich
public import StatMech.FK.Tiles.LatticeLimit

/-!
# A common mesh threshold for the eight plane terms

Choose the reference FK law, the two lists of distant charges, the finite menu
of cuts, and the bounds on strings and rounding errors first. Neither the mesh
threshold nor the final constant depends on the particular sample. The period
can tend to infinity separately for each sample.

The theorem uses agreement of the free and wired limits, seam passage tails,
finiteness of the loops, and the plane angular inequalities. Realizing the
lattice data, including the lower and leaf estimates, is a separate problem.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
namespace StatMech.Tiles.TorusStencil
open Diagram PlaneTrace LocalLaw

variable {lam c₀ A A₀ δ K C ε : ℝ} {n k : ℕ} {B : FeatureCosts} {u v : ChargeList lam}
  {ι : Type*} {p : ι → Pattern lam c₀} {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem fugacity (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) : 1 ≤ 2 * cos lam := by
  have h := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
  rw [cos_pi_div_three] at h
  linarith

/-- Hypotheses on one plane law and the unmarked FK models, independent of
the choice of diagrams and the sequence of even periods. -/
structure SquareLaw (lam : ℝ) (μ : Measure Plane) where
  pos : 0 < lam
  upper : lam ≤ π / 3
  agree : ∀ s, Tendsto (CheckerBox.free (fugacity pos upper) s)
      atTop (𝓝 (∫ ω, allOpen s ω ∂μ)) ∧
    Tendsto (CheckerBox.wired (fugacity pos upper) s)
      atTop (𝓝 (∫ ω, allOpen s ω ∂μ))
  constant : ℝ
  nonneg : 0 ≤ constant
  tails : ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (he : Even m), SeamTails lam constant he
  finite : ∀ᵐ ω ∂μ, ∀ p, (component ω p).Finite

/-- Apply the checkerboard comparison at every fixed support. -/
def SquareLaw.reference (Q : SquareLaw lam μ) {L : ℕ → ℕ} [∀ k, NeZero (L k)]
    (grows : Tendsto L atTop atTop) (even : ∀ j, Even (L j)) : ReferenceLaw lam L μ :=
  ⟨grows, even, Q.pos, Q.upper, CheckerBox.freeWiredLimit even grows _ Q.agree, Q.constant,
   Q.nonneg, (grows.eventually Q.tails).mono fun j hj ↦ hj (even j), Q.finite⟩

/-- A fixed mesh and probe pair. The graph of diagrams may vary with the
pair and the mesh. All nodes use the same sequence of tori and the same law. -/
structure LatticeSample (Q : SquareLaw lam μ) (p : ι → Pattern lam c₀)
    (A δ K C ε : ℝ) (n k : ℕ) (B : FeatureCosts) (u v : ChargeList lam) where
  i : ι
  b : ℝ
  positive : 0 < b
  seq : ℕ → TorusStencil
  tips : ∀ j, Flag (seq j).M → ℝ
  fragments : ∀ j, Flag (seq j).M → ℝ
  grows : Tendsto (fun j ↦ ((seq j).M : ℕ)) atTop atTop
  even : ∀ j, Even ((seq j).M : ℕ)
  routes : Routes
  ports : Finset Port
  projects : routes.Projects seq
  background : FixedData (fun j ↦ (seq j).D) ports
  nodes : Type
  finite : Finite nodes
  F : AngularFamily nodes
  D : ∀ j, nodes → Comb (seq j).M
  s : ∀ a, FixedSum (fun j ↦ D j a)
  cuts : F.Cuts D atTop
  angles : ∀ a c, F.Active a c →
    let H := Q.reference grows even
    ‖H.total (s a)‖ ≤ exp C * (n : ℝ) ^ (-insertion (lam / π) c) *
      (√‖H.total (s (F.child a true))‖ * √‖H.total (s (F.child a false))‖)
  data : ∀ᶠ j in atTop, Nonempty
    (LatticeData (p i) (seq j) (tips j) (fragments j) A δ K b ε n k B u v F (D j))

variable {Q : SquareLaw lam μ}

/-- Eight integrals of the planar readings, divided by the common baseline. -/
def LatticeSample.value (z : LatticeSample Q p A δ K C ε n k B u v) : ℂ :=
  eight (fun e x y ↦ ∫ ω, (Q.reference z.grows z.even).read
    (z.projects.inserted z.grows z.background lam e x y) ω ∂μ) / (z.b : ℂ)

theorem LatticeSample.direct (z : LatticeSample Q p A δ K C ε n k B u v)
    (hn : 0 < n) (mesh : ((p z.i).lines u v k : ℝ) + 1 ≤ ε * n)
    (hC : 0 ≤ C) (hK : (p z.i).plan.inventoryBound * (C + log 2) ≤ K) :
    Direct p A δ K n B u v z.value := by
  let _ := z.finite
  unfold value
  rw [← lattice_root_eq_eight z.F (Q.reference z.grows z.even) z.D z.s z.data
    z.projects z.background]
  exact Direct.of_lattice z.F (Q.reference z.grows z.even) z.D z.s hn mesh
    z.positive hC hK z.cuts z.angles z.data

/-- The mesh bound is simultaneous in the charts, probes, and torus sequences.
We first choose the loss, then the common expense, then the mesh threshold. -/
theorem uniform_lattice [Fintype ι] (Q : SquareLaw lam μ) (hc₀ : 0 < c₀)
    (hA : 0 ≤ A) (hA₀ : A₀ < A) (h : FeatureBudget lam c₀ A₀ B) (p : ι → Pattern lam c₀)
    (u v : ChargeList lam) (k : ℕ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > 0, ∃ K₀ ≥ 0, ∀ K ≥ K₀, ∃ c > 0,
      (∀ᶠ n in atTop, ∀ z : LatticeSample Q p A δ K C ε n k B u v,
        ‖z.value‖ ≤ c * (n : ℝ) ^ (-2 - c₀ / 4)) ∧
      ∀ ξ > 0, ∀ᶠ n in atTop, ∀ z : LatticeSample Q p A δ K C ε n k B u v,
        (n : ℝ) ^ 2 * ‖z.value‖ < ξ := by
  obtain ⟨δ, hδ, K₁, hK₁, b⟩ := uniform_direct Q.pos Q.upper hc₀ hA hA₀ h p u v
  have ev : ∀ᶠ K in atTop, ∀ i, (p i).plan.inventoryBound * (C + log 2) ≤ K :=
    eventually_all.mpr fun _ ↦ eventually_ge_atTop _
  obtain ⟨K₀, h₀, h₁⟩ := ((eventually_ge_atTop K₁).and ev).exists
  refine ⟨δ, hδ, K₀, hK₁.trans h₀, fun K hK ↦ ?_⟩
  obtain ⟨c, hc, bound, small⟩ := b K (h₀.trans hK)
  have ok : ∀ᶠ n in atTop, ∀ z : LatticeSample Q p A δ K C ε n k B u v,
      Direct p A δ K n B u v z.value := by
    filter_upwards [eventually_room p u v k hε] with n hn z
    exact z.direct hn.1 (hn.2 z.i) hC ((h₁ z.i).trans hK)
  refine ⟨c, hc, ?_, fun ξ hξ ↦ ?_⟩
  · filter_upwards [ok, bound] with n hn hb z
    exact hb _ (hn z)
  filter_upwards [ok, small ξ hξ] with n hn hs z
  exact hs _ (hn z)

end StatMech.Tiles.TorusStencil
