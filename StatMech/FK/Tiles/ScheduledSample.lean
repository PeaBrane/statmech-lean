module

public import StatMech.FK.Tiles.PhysicalTree
public import StatMech.FK.Tiles.TreeSample

/-!
# A lattice sample from a schedule of physical products

At fixed mesh the axis seams may vary with the torus period. The diagonal rows
are determined by the schedule. One subsequence fixes the seams and every list
of terms before the plane angular inequalities are imposed.
-/

@[expose] public section
noncomputable section
open Real Filter MeasureTheory
namespace StatMech.Tiles.TorusStencil
open AngularFamily AngularFamily.Schedule Diagram Diagram.BoxFrame PlaneTrace LocalLaw

variable {lam c₀ A δ K C ε σ b : ℝ} {n k h d r : ℕ} {B : FeatureCosts} {u v : ChargeList lam}
  {ι : Type*} {p : ι → Pattern lam c₀} {i : ι} {J α : Type} [Finite J] [Finite α]
  {μ : Measure Plane} [IsProbabilityMeasure μ] {seq : ℕ → TorusStencil}
  {routes : Routes} {ports : Finset Port} {T V : ∀ j, Flag (seq j).M → ℝ}

/-- Local clearance at each enabled prefix and an eventual rounding bound for each
axis suffice to present the scheduled products. Given lattice data for those products,
the angular bounds on the selected fixed sums give a sample with the original eight
plane readings and the same positive denominator. -/
theorem sample_of_schedule (Q : SquareLaw lam μ) (hn : 0 < n) (hb : 0 < b)
    (hg : Tendsto (fun j ↦ ((seq j).M : ℕ)) atTop atTop)
    (he : ∀ j, Even ((seq j).M : ℕ)) (proj : routes.Projects seq)
    (hd : FixedData (fun j ↦ (seq j).D) ports)
    (S : Schedule J α h d) (inv : ∀ j, AxisInventory (seq j).M)
    (z : ℕ → J → ℤ) (x : J → ℝ) (hσ : 0 ≤ σ)
    (close : ∀ l, ∀ᶠ j in atTop, |(z j l : ℝ) / n - x l| ≤ σ)
    (clear : ∀ xs l, xs.length < h → S.enabled xs l →
      ∀ᶠ j in atTop, (trunk ((seq j).initial lam (B.G lam n) (T j) (V j)) (z j) xs).Clear r
        (seam (seq j).M (z j) l))
    (data : ∀ᶠ j in atTop, Nonempty
      (LatticeData (p i) (seq j) (T j) (V j) A δ K b ε n k B u v S.family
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
  let : Finite (Address J α h d) := Schedule.finite
  let root := fun j ↦ (seq j).initial lam (B.G lam n) (T j) (V j)
  let logs := fun j ↦ S.part (z j) (inv j) n
  let D := fun j a ↦ (S.frame (root j) (z j) (inv j) n a).terms
  obtain ⟨f, hf, ⟨c, hc, near⟩, sums⟩ :=
    sample_of_tree (D := D) (C := C) (p := p) (i := i) (B := B) (T := T) (V := V)
      Q hn hb hg he proj hd (epochTarget n x (S.levels n))
      (epoch_round (S.levels n) hσ close).frequently
      (rowSums_presented (S.levels n) root z logs)
      (S.rowSums_cuts (S.levels n) root z logs (Eventually.of_forall he) clear) data
  exact ⟨f, hf, ⟨c ∘ Sum.inl, fun j l ↦ hc j (.inl l), fun l ↦ near (.inl l)⟩, sums⟩

end StatMech.Tiles.TorusStencil
