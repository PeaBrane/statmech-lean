module

public import StatMech.FK.Tiles.TreeSums
public import StatMech.FK.Tiles.UniformLattice

/-!
# From torus histories to the uniform estimate

Construct the common fixed sums before asking for the angular estimates.
A subsequence suffices because the root observable already has a limit on
the full sequence. The finite graph, the realization of its nodes, the
leaf estimates and the physical angular inequality remain hypotheses.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
namespace StatMech.Tiles.TorusStencil
open Diagram PlaneTrace LocalLaw

variable {lam c₀ A δ K C ε σ b : ℝ} {n k : ℕ} {B : FeatureCosts} {u v : ChargeList lam}
  {ι J : Type*} {ν : Type} [Finite J] [Finite ν] {p : ι → Pattern lam c₀} {i : ι}
  {μ : Measure Plane} [IsProbabilityMeasure μ] {seq : ℕ → TorusStencil}
  {routes : Routes} {ports : Finset Port} {coord : ℕ → J → ℤ}
  {T V : ∀ j, Flag (seq j).M → ℝ} {F : AngularFamily ν} {D : ∀ j, ν → Comb (seq j).M}

/-- Obtain all fixed sums on one sequence, with a single set of seam coordinates.
The angular inequalities are required only for these sums. The resulting sample
has exactly the value of the original eight plane readings divided by `b`. -/
theorem sample_of_tree (Q : SquareLaw lam μ) (hn : 0 < n) (hb : 0 < b)
    (hg : Tendsto (fun j ↦ ((seq j).M : ℕ)) atTop atTop)
    (he : ∀ j, Even ((seq j).M : ℕ)) (proj : routes.Projects seq)
    (hd : FixedData (fun j ↦ (seq j).D) ports)
    (x : J → ℝ) (round : ∃ᶠ j in atTop, ∀ l, |(coord j l : ℝ) / n - x l| ≤ σ)
    (tree : ∀ a, Presented coord
      (fun j ↦ (seq j).initial lam (B.G lam n) (T j) (V j)) (fun j ↦ D j a))
    (cuts : F.Cuts D atTop)
    (data : ∀ᶠ j in atTop, Nonempty
      (LatticeData (p i) (seq j) (T j) (V j) A δ K b ε n k B u v F (D j))) :
    ∃ (f : ℕ → ℕ) (hf : StrictMono f),
    (∃ c : J → ℤ, (∀ j l, coord (f j) l = c l) ∧ ∀ l, |(c l : ℝ) / n - x l| ≤ σ) ∧
    ∃ s : ∀ a, FixedSum (L := fun j ↦ ((seq (f j)).M : ℕ)) (fun j ↦ D (f j) a),
      let H := Q.reference (L := fun j ↦ ((seq (f j)).M : ℕ)) (hg.comp hf.tendsto_atTop)
        (fun j ↦ he (f j))
      (∀ a c, F.Active a c →
        ‖H.total (s a)‖ ≤ exp C * (n : ℝ) ^ (-insertion (lam / π) c) *
          (√‖H.total (s (F.child a true))‖ * √‖H.total (s (F.child a false))‖)) →
      ∃ z : LatticeSample Q p A δ K C ε n k B u v,
        z.value = eight (fun e l m ↦ ∫ ω, (Q.reference hg he).read
          (proj.inserted hg hd lam e l m) ω ∂μ) / (b : ℂ) := by
  obtain ⟨f, hf, same, h⟩ := proj.tree_sums (B := B) (T := T) (V := V) (D := D)
    hn hg he hd x round tree
  let s := fun a ↦ (h a).some
  refine ⟨f, hf, same, s, ?_⟩
  intro H angles
  have projects : routes.Projects (fun j ↦ seq (f j)) := hf.tendsto_atTop.eventually proj
  have bg := hd.subseq hf
  let z : LatticeSample Q p A δ K C ε n k B u v := {
    i := i, b := b, positive := hb, seq := fun j ↦ seq (f j),
    tips := fun j ↦ T (f j), fragments := fun j ↦ V (f j),
    grows := H.grows, even := H.even, routes := routes, ports := ports,
    projects := projects, background := bg, nodes := ν, finite := inferInstance,
    F := F, D := fun j ↦ D (f j), s := s,
    cuts := fun a l r e ↦ hf.tendsto_atTop.eventually (cuts a l r e),
    angles := angles, data := hf.tendsto_atTop.eventually data }
  have eq := tendsto_nhds_unique (projects.root_limit H bg)
    ((proj.root_limit (Q.reference hg he) hd).comp hf.tendsto_atTop)
  exact ⟨z, congrArg (fun w : ℂ ↦ w / (b : ℂ)) eq⟩

end StatMech.Tiles.TorusStencil
