module

public import StatMech.FK.Tiles.PhysicalTree
public import StatMech.FK.Tiles.UniformLattice

/-!
# Plane transfer for a chosen tree

At fixed mesh, the plane angular estimates on one finite graph provide the last
input to a drawing on a common tail of periods. The schedule may depend on the
probes. Its actual products stabilize along a subsequence, while the eight root
readings converge along the original sequence with the same denominator.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
namespace StatMech.Tiles.TorusStencil
open Diagram PlaneTrace LocalLaw

variable {lam c₀ A δ K C b σ : ℝ} {n h d r : ℕ} {B : FeatureCosts} {u v : ChargeList lam}
  {ι ν : Type*} {p : ι → Pattern lam c₀} {i : ι}
  {μ : Measure Plane} [IsProbabilityMeasure μ] {seq : ℕ → TorusStencil}
  {routes : Routes} {ports : Finset Port} {T V : ∀ j, Flag (seq j).M → ℝ}

/-- Transfer the active inequalities for one chosen graph. Its root must agree
with the labeled stencil, and the same angular relation must suffice to construct
the drawing. The conclusion uses the original eight plane readings. -/
theorem Direct.of_chosen [Finite ν] (F : AngularFamily ν)
    (H : ReferenceLaw lam (fun j ↦ ((seq j).M : ℕ)) μ)
    (D : ∀ j, ν → Comb (seq j).M) (s : ∀ a, FixedSum (fun j ↦ D j a))
    (hn : 0 < n) (hb : 0 < b) (proj : routes.Projects seq)
    (hd : FixedData (fun j ↦ (seq j).D) ports)
    (hroot : ∀ᶠ j in atTop, D j F.root = ((seq j).initial lam (B.G lam n) (T j) (V j)).terms)
    (cuts : F.Cuts D atTop)
    (draw : ∀ᶠ j in atTop, Design.Angular lam (F.ext (D j) C (lam / π) n) →
      Nonempty ((seq j).Drawing (p i) A δ K n B u v (T j) (V j) b))
    (angles : ∀ a c, F.Active a c →
      ‖H.total (s a)‖ ≤ exp C * (n : ℝ) ^ (-insertion (lam / π) c) *
        (√‖H.total (s (F.child a true))‖ * √‖H.total (s (F.child a false))‖)) :
    Direct p A δ K n B u v
      (eight (fun e l m ↦ ∫ ω, H.read (proj.inserted H.grows hd lam e l m) ω ∂μ) / (b : ℂ)) := by
  have limit := proj.root_limit H hd
  refine ⟨i, b, _, seq, T, V, hb, rfl, H.grows, limit.norm, fun hw ↦ ?_⟩
  have eq := tendsto_nhds_unique_of_eventuallyEq (H.tendsto_total (s F.root)) limit (by
    filter_upwards [hroot] with j hj
    rw [hj, initial_value])
  have hne : ‖H.total (s F.root)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun hz ↦ hw (by rw [← eq, hz, zero_div])
  have conv (a : ν) : Tendsto
      (fun j ↦ ‖Comb.value lam (D j a)‖ / ‖(empty (seq j).M).value lam‖)
      atTop (𝓝 ‖H.total (s a)‖) := by
    simpa only [norm_div] using (H.tendsto_total (s a)).norm
  have plane := F.plane_of_norms (W := fun a ↦ H.total (s a)) hn angles
  have angular := F.eventually_angular H.pos (by linarith [H.upper, pi_pos]) conv hne cuts plane
  filter_upwards [draw, angular] with j hj ha _ using hj ha

open AngularFamily AngularFamily.Schedule Diagram.BoxFrame

variable {J α : Type} [Finite J] [Finite α]

/-- Choose one subsequence for all seam coordinates and all scheduled products.
Only the active angular inequalities for these fixed sums are needed to obtain
`Direct` at the full-sequence root value. An axis child needs no seed unless it
starts a diagonal extraction. -/
theorem direct_of_schedule (Q : SquareLaw lam μ) (hn : 0 < n) (hb : 0 < b)
    (hg : Tendsto (fun j ↦ ((seq j).M : ℕ)) atTop atTop)
    (he : ∀ j, Even ((seq j).M : ℕ)) (proj : routes.Projects seq)
    (hd : FixedData (fun j ↦ (seq j).D) ports)
    (S : Schedule J α h d) (inv : ∀ j, AxisInventory (seq j).M)
    (z : ℕ → J → ℤ) (x : J → ℝ) (hσ : 0 ≤ σ)
    (close : ∀ l, ∀ᶠ j in atTop, |(z j l : ℝ) / n - x l| ≤ σ)
    (clear : ∀ xs l, xs.length < h → S.enabled xs l →
      ∀ᶠ j in atTop, (trunk ((seq j).initial lam (B.G lam n) (T j) (V j)) (z j) xs).Clear r
        (seam (seq j).M (z j) l))
    (draw : ∀ᶠ j in atTop,
      let root := (seq j).initial lam (B.G lam n) (T j) (V j)
      let D := fun a ↦ (S.frame root (z j) (inv j) n a).terms
      Design.Angular lam (S.family.ext D C (lam / π) n) →
        Nonempty ((seq j).Drawing (p i) A δ K n B u v (T j) (V j) b)) :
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
      Direct p A δ K n B u v (eight (fun e l m ↦ ∫ ω, (Q.reference hg he).read
        (proj.inserted hg hd lam e l m) ω ∂μ) / (b : ℂ)) := by
  let : Finite (Address J α h d) := Schedule.finite
  let root := fun j ↦ (seq j).initial lam (B.G lam n) (T j) (V j)
  let logs := fun j ↦ S.part (z j) (inv j) n
  let D := fun j a ↦ (S.frame (root j) (z j) (inv j) n a).terms
  obtain ⟨f, hf, same, sums⟩ := row_tree_sums (lam := lam) (cost := B) (T := T) (V := V)
    (S.levels n) z proj hn hg he hd x hσ close logs
  let s := fun a ↦ (sums a).some
  refine ⟨f, hf, same, s, ?_⟩
  intro H angles
  have projects : routes.Projects (fun j ↦ seq (f j)) := hf.tendsto_atTop.eventually proj
  have bg := hd.subseq hf
  have eq := tendsto_nhds_unique (projects.root_limit H bg)
    ((proj.root_limit (Q.reference hg he) hd).comp hf.tendsto_atTop)
  rw [← eq]
  have cuts := S.rowSums_cuts (S.levels n) root z logs (Eventually.of_forall he) clear
  exact Direct.of_chosen (i := i) (T := fun j ↦ T (f j)) (V := fun j ↦ V (f j))
    S.family H (fun j ↦ D (f j)) s hn hb projects bg (Eventually.of_forall fun _ ↦ rfl)
    (fun a l m e ↦ hf.tendsto_atTop.eventually (cuts a l m e))
    (hf.tendsto_atTop.eventually draw) angles

end StatMech.Tiles.TorusStencil
