module

public import StatMech.FK.Tiles.ScheduledData

/-!
# A common denominator for scheduled lattice data

The lower test is one-sided. Each period can have its own cutoff mean provided
its product with the surface factor is bounded by the chosen denominator. A
comparison with a multiplicative loss also works when the root budget covers it.
Neither change affects the stencil, the labels or the tests on the leaves.
-/

@[expose] public section
noncomputable section
open Real Filter MeasureTheory Classical
namespace StatMech.Tiles.TorusStencil
open AngularFamily AngularFamily.Schedule Diagram Diagram.BoxFrame PlaneTrace LocalLaw

variable {lam c₀ A δ K C ε σ b b₀ : ℝ} {n k h d r : ℕ} {B : FeatureCosts}
  {u v : ChargeList lam}

namespace LatticeData

variable {ν : Type*} {P : Pattern lam c₀} {t : TorusStencil} {F : AngularFamily ν}
  {D : ν → Comb t.M} {T R : Flag t.M → ℝ}

/-- The lower test itself forces strict positivity of the denominator. -/
theorem baseline_pos (z : LatticeData P t T R A δ K b ε n k B u v F D) : 0 < b :=
  pos_of_mul_pos_left ((exp_pos _).trans_le z.lower) (exp_pos K).le

/-- Replace only the lower test, using the original feature prices and the same expense. -/
def withLower (z : LatticeData P t T R A δ K b₀ ε n k B u v F D)
    (bound : exp ((∑ x with t.D.Point x, B.G lam n |t.D.charge x|) +
      (∑ y ∈ t.D.tipEnds, T y) + ∑ y ∈ t.D.fragmentEnds, R y) ≤ b * exp K) :
    LatticeData P t T R A δ K b ε n k B u v F D :=
  { z with lower := bound }

/-- In particular the cutoff product in `TestBudget.scheduledData` need only be at most `b`. -/
def of_le (z : LatticeData P t T R A δ K b₀ ε n k B u v F D) (base : b₀ ≤ b) :
    LatticeData P t T R A δ K b ε n k B u v F D :=
  z.withLower (z.lower.trans (mul_le_mul_of_nonneg_right base (exp_pos K).le))

/-- Charge a factor `exp L` in the comparison with `b` to the surface allowance.
Only the root test needs room for this loss. The single-site tests, the joint
reading, the terminal expense and the angular allowance stay fixed. -/
def of_cutoff_loss {j : ℕ} {W : Finset (WallInterval t.M)} {g : t.RootRoutes lam u v r j k W}
    {X : TestRange} {Y : TestCosts} {Z L : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {χ : Ω → Tile t.M → Bool}
    {q s : Tile t.M ⊕ Flag t.M → ℕ}
    (z : LatticeData P t T R A δ K (Z * ∫ ω, t.D.cutoffTilt lam q (χ ω) ∂μ) ε n k B u v F D)
    (y : TestBudget P u v X Y C A K) (root : RootEvents g B T R n X Y Z μ χ q s)
    (reserve : ∀ m ≤ X.sites,
      Y.surface + L + ((u.entries.card + v.entries.card + m : ℕ) : ℝ) * Y.collar ≤ K)
    (base : Z * (∫ ω, t.D.cutoffTilt lam q (χ ω) ∂μ) ≤ b * exp L) :
    LatticeData P t T R A δ K b ε n k B u v F D := by
  have y' : TestBudget P u v X { Y with surface := Y.surface + L } C A K :=
    { y with root := reserve }
  have surface : (∏ w ∈ W, exp (R (w.tip (w.initialBank t.D)))) ≤
      Z / exp L * exp (Y.surface + L) := by
    rw [exp_add, mul_comm (exp Y.surface), ← mul_assoc, div_mul_cancel₀ _ (exp_pos L).ne']
    exact root.surface
  have cmp : Z / exp L * (∫ ω, t.D.cutoffTilt lam q (χ ω) ∂μ) ≤ b := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ (exp_pos L)]
  apply z.withLower
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cmp (exp_pos K).le)
  exact y'.lower_cutoff_density g.polygon root.measurable root.apart g.separated g.wall
    root.size root.cost root.density root.point root.tip surface

end LatticeData

variable {ι : Type*} {p : ι → Pattern lam c₀} {i : ι} {J α : Type} [Finite J] [Finite α]
  {μ : Measure Plane} [IsProbabilityMeasure μ] {seq : ℕ → TorusStencil}
  {routes : Routes} {ports : Finset Port} {T V : ∀ j, Flag (seq j).M → ℝ}

/-- At fixed mesh the denominator of each lattice witness may depend on the
period. An eventual common upper bound suffices, without convergence of the
denominators. The plane angular tests still concern the selected fixed sums. -/
theorem sample_of_schedule_le (Q : SquareLaw lam μ) (hn : 0 < n)
    (hg : Tendsto (fun j ↦ ((seq j).M : ℕ)) atTop atTop)
    (he : ∀ j, Even ((seq j).M : ℕ)) (proj : routes.Projects seq)
    (hd : FixedData (fun j ↦ (seq j).D) ports)
    (S : Schedule J α h d) (inv : ∀ j, AxisInventory (seq j).M)
    (z : ℕ → J → ℤ) (x : J → ℝ) (hσ : 0 ≤ σ)
    (close : ∀ l, ∀ᶠ j in atTop, |(z j l : ℝ) / n - x l| ≤ σ)
    (clear : ∀ xs l, xs.length < h → S.enabled xs l →
      ∀ᶠ j in atTop, (trunk ((seq j).initial lam (B.G lam n) (T j) (V j)) (z j) xs).Clear r
        (seam (seq j).M (z j) l))
    (data : ∀ᶠ j in atTop, ∃ b' ≤ b, Nonempty
      (LatticeData (p i) (seq j) (T j) (V j) A δ K b' ε n k B u v S.family
        fun a ↦ (S.frame ((seq j).initial lam (B.G lam n) (T j) (V j)) (z j) (inv j) n a).terms)) :
    ∃ (f : ℕ → ℕ) (hf : StrictMono f),
    (∃ c : J → ℤ, (∀ j l, z (f j) l = c l) ∧ ∀ l, |(c l : ℝ) / n - x l| ≤ σ) ∧
    ∃ s : ∀ a, FixedSum (L := fun j ↦ ((seq (f j)).M : ℕ)) (fun j ↦
        (S.frame ((seq (f j)).initial lam (B.G lam n) (T (f j)) (V (f j)))
          (z (f j)) (inv (f j)) n a).terms),
      let H := Q.reference (L := fun j ↦ ((seq (f j)).M : ℕ)) (hg.comp hf.tendsto_atTop)
        (fun j ↦ he (f j))
      (∀ a c, S.family.Active a c →
        ‖H.total (s a)‖ ≤ exp C * (n : ℝ) ^ (-insertion (lam / π) c) *
          (√‖H.total (s (S.family.child a true))‖ * √‖H.total (s (S.family.child a false))‖)) →
      ∃ w : LatticeSample Q p A δ K C ε n k B u v,
        w.value = eight (fun e l m ↦ ∫ ω, (Q.reference hg he).read
          (proj.inserted hg hd lam e l m) ω ∂μ) / (b : ℂ) := by
  obtain ⟨_, _, le, ⟨w⟩⟩ := data.exists
  refine sample_of_schedule (i := i) (T := T) (V := V) Q hn (w.baseline_pos.trans_le le)
    hg he proj hd S inv z x hσ close clear ?_
  filter_upwards [data] with j hj
  obtain ⟨_, cmp, ⟨a⟩⟩ := hj
  exact ⟨a.of_le cmp⟩

end StatMech.Tiles.TorusStencil
