module

public import StatMech.CMR.Torus
public import StatMech.Finite.Probability
public import StatMech.Gibbs.Events
public import StatMech.Gibbs.Lattice
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

/-!
# The Edwards–Anderson model with one spin sample

Independent real couplings sit on the bonds of a lattice with finitely many bond directions. Given
the couplings, one spin configuration is drawn from an infinite-volume Gibbs measure, which may
depend on all of the couplings. The objects here describe the joint law of the couplings and this
single configuration: the Gibbs specification with real couplings, translations of both fields, and
the local observables that are Lipschitz in the couplings.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
namespace StatMech.SpinGlass

section Definitions

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] {D : Finset ι}

/-- A coupling for every bond, together with one spin at every site. The bond `(x, a)` joins the
site `x` to the site `x + a`, where the displacement `a` runs through the finite set `D`. -/
abbrev Config (D : Finset ι) := (ι × ↥D → ℝ) × (ι → Bool)

/-- The Ising interaction with couplings `J` and no external field. The bond `(x, a)` has score
`J (x, a)` when its two spins agree and `-J (x, a)` when they differ. -/
def model (J : ι × ↥D → ℝ) : Gibbs.Interaction ι Bool (ι × ↥D) :=
  Gibbs.ising D fun x a ↦ J (x, a)

/-- The law of independent couplings with the common law `γ`. -/
def disorder (D : Finset ι) (γ : Measure ℝ) [IsProbabilityMeasure γ] : Measure (ι × ↥D → ℝ) :=
  Measure.infinitePi fun _ ↦ γ

/-- Translation of the couplings and the spins together. -/
def shift (t : ι) (ω : Config D) : Config D :=
  (fun e ↦ ω.1 (e.1 + t, e.2), fun x ↦ ω.2 (x + t))

/-- What is known before sampling inside `Λ`: all of the couplings and all spins outside `Λ`. -/
abbrev exterior (D Λ : Finset ι) : MeasurableSpace (Config D) :=
  MeasurableSpace.prod MeasurableSpace.pi (Gibbs.exterior Bool Λ)

/-- A joint law of couplings and one spin configuration that satisfies the Gibbs specification. The
couplings are independent with law `γ`. Given all couplings and all spins outside a finite set `Λ`,
the spin pattern `a` in `Λ` has conditional probability proportional to `exp (β H)`, where `H` sums
`J (x, y) σ_x σ_y` over the bonds that meet `Λ`. -/
structure IsGibbs (γ : Measure ℝ) [IsProbabilityMeasure γ] (β : ℝ) (ν : Measure (Config D)) :
    Prop where
  marginal : ν.map Prod.fst = disorder D γ
  conditional : ∀ (Λ : Finset ι) (a : ↥Λ → Bool),
    ν[{ω : Config D | Λ.restrict ω.2 = a}.indicator 1 | exterior D Λ] =ᵐ[ν]
      fun ω ↦ ((model ω.1).weights β Λ ω.2).prob a

/-- Invariance under simultaneous translations of the couplings and the spins. -/
def IsStationary (ν : Measure (Config D)) : Prop := ∀ t, ν.map (shift t) = ν

/-- A bounded function of finitely many couplings and finitely many spins that is Lipschitz in
the couplings at fixed spins, for the Euclidean distance on those finitely many couplings. -/
def LocalLipschitz (f : Config D → ℝ) : Prop :=
  ∃ (B : Finset (ι × ↥D)) (S : Finset ι) (M K : ℝ), (∀ ω, |f ω| ≤ M) ∧
    (∀ J σ σ', (∀ x ∈ S, σ x = σ' x) → f (J, σ) = f (J, σ')) ∧
    ∀ J J' σ, |f (J, σ) - f (J', σ)| ≤ K * √(∑ e ∈ B, (J e - J' e) ^ 2)

/-- The average of the translates of `f` that observe the configuration from the sites in `I`. -/
def average (f : Config D → ℝ) (I : Finset ι) (ω : Config D) : ℝ :=
  (#I : ℝ)⁻¹ * ∑ x ∈ I, f (shift x ω)

/-- The mean of `g` when the couplings `J` are fixed and the spins in `Λ` are drawn from the Gibbs
law with all spins outside `Λ` pinned to `τ`. -/
def pinned (β : ℝ) (Λ : Finset ι) (g : Config D → ℝ) (J : ι × ↥D → ℝ) (τ : ι → Bool) : ℝ :=
  (model J).resample β Λ (fun σ ↦ g (J, σ)) τ

end Definitions

/-- The unit vectors of `ℤ^d`. With these displacements every nearest-neighbor bond of the lattice
occurs exactly once. -/
def nearest (d : ℕ) : Finset (Fin d → ℤ) := univ.image fun i ↦ Pi.single i 1

/-- The cube `{0, …, L - 1}^d`. -/
def cube (d L : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Ico 0 (L : ℤ)

/-- The bonds of the model on `ℤ^d` are the edges of the usual nearest-neighbor graph. -/
theorem grid_adj_iff {d : ℕ} (x y : Fin d → ℤ) :
    (CMR.Torus.grid d).Adj x y ↔ ∃ a ∈ nearest d, y = x + a ∨ x = y + a := by
  have h (i : Fin d) : CMR.Torus.unit i = Pi.single i (1 : ℤ) := by
    funext j
    simp [CMR.Torus.unit, Pi.single_apply, eq_comm]
  simp only [CMR.Torus.grid, h, nearest, mem_image, mem_univ, true_and, exists_exists_eq_and]

/-- Every nearest-neighbor bond has exactly one label: the displacements in `nearest d` never
contain a vector together with its negative. -/
theorem neg_notMem_nearest {d : ℕ} {a : Fin d → ℤ} (ha : a ∈ nearest d) : -a ∉ nearest d := by
  simp only [nearest, mem_image, mem_univ, true_and] at ha ⊢
  obtain ⟨i, rfl⟩ := ha
  rintro ⟨j, hj⟩
  have h := congrFun hj j
  simp only [Pi.single_eq_same, Pi.neg_apply, Pi.single_apply] at h
  split at h <;> omega

variable {ι : Type*} [AddCommGroup ι] {D : Finset ι}

@[simp] theorem shift_zero (ω : Config D) : shift 0 ω = ω := by simp [shift]

theorem shift_shift (s t : ι) (ω : Config D) : shift s (shift t ω) = shift (s + t) ω := by
  simp [shift, add_assoc]

@[fun_prop]
theorem continuous_shift (t : ι) : Continuous (shift (D := D) t) := by
  unfold shift
  fun_prop

@[fun_prop]
theorem measurable_shift (t : ι) : Measurable (shift (D := D) t) := by
  unfold shift
  fun_prop

/-- The product of the two spins on a bond, as a real number. -/
def link (σ : ι → Bool) (e : ι × ↥D) : ℝ := if σ e.1 = σ (e.1 + e.2) then 1 else -1

variable [DecidableEq ι]

/-- The bonds with at least one end in `Λ`. -/
def touching (D Λ : Finset ι) : Finset (ι × ↥D) := Λ.biUnion (model 0).incident

theorem mem_touching {Λ : Finset ι} {e : ι × ↥D} :
    e ∈ touching D Λ ↔ e.1 ∈ Λ ∨ e.1 + e.2 ∈ Λ := by
  have h (i : ι) : e ∈ (model (D := D) 0).incident i ↔ i = e.1 ∨ i = e.1 + e.2 := by
    rw [(model (D := D) 0).mem_incident]
    exact mem_insert.trans (or_congr Iff.rfl mem_singleton)
  simp only [touching, mem_biUnion, h]
  constructor
  · rintro ⟨i, hi, rfl | rfl⟩
    exacts [.inl hi, .inr hi]
  · rintro (h | h)
    exacts [⟨_, h, .inl rfl⟩, ⟨_, h, .inr rfl⟩]

/-- The score inside `Λ` is the usual sum of `J σ_x σ_y` over the bonds that meet `Λ`. -/
theorem localScore_eq (J : ι × ↥D → ℝ) (Λ : Finset ι) (σ : ι → Bool) :
    (model J).localScore Λ σ = ∑ e ∈ touching D Λ, J e * link σ e := by
  refine sum_congr rfl fun e _ ↦ ?_
  change (if σ e.1 = σ (e.1 + e.2) then J e else -J e) = _
  unfold link
  split <;> simp

theorem weights_mass (J : ι × ↥D → ℝ) (β : ℝ) (Λ : Finset ι) (τ : ι → Bool) (a : ↥Λ → Bool) :
    ((model J).weights β Λ τ).mass a =
      Real.exp (β * ∑ e ∈ touching D Λ, J e * link (updateFinset τ Λ a) e) := by
  rw [← localScore_eq]
  rfl

theorem pinned_eq (β : ℝ) (Λ : Finset ι) (g : Config D → ℝ) (J : ι × ↥D → ℝ) (τ : ι → Bool) :
    pinned β Λ g J τ =
      ∑ a, ((model J).weights β Λ τ).prob a * g (J, updateFinset τ Λ a) :=
  Weight.expect_prob _ _

end StatMech.SpinGlass
