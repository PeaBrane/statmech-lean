module

public import StatMech.FK.Tiles.AngleBound
public import StatMech.FK.Tiles.LatticeBand
public import StatMech.FK.Tiles.UniformLattice

/-!
# From clear rows and a transfer estimate to the plane angular inequalities

Use the shorter of the two clear intervals after rounding and bounded row losses.
A single logarithmic cost works for both insertion types, all active nodes and all
sufficiently fine meshes. The operator decay and the identification of the three plane
readings in the physical reflection metric are separate inputs.
-/

@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open scoped InnerProductSpace
namespace StatMech.Tiles

namespace Diagram.Angle

/-- The exterior states at two cuts, with their lists of coefficients. The operator `T`
includes the whole stencil, with its relative phases. Only the common scalar `phase`
is left outside. The two row counts record physical steps available for decay. -/
structure Slab where
  E : Type
  F : Type
  [normedE : NormedAddCommGroup E]
  [normedF : NormedAddCommGroup F]
  [innerE : InnerProductSpace ℂ E]
  [innerF : InnerProductSpace ℂ F]
  I : Type
  J : Type
  xs : List I
  ys : List J
  a : I → ℂ
  b : J → ℂ
  u : I → E
  v : J → F
  T : E →L[ℂ] F
  phase : ℂ
  before : ℕ
  after : ℕ

attribute [instance] Slab.normedE Slab.normedF Slab.innerE Slab.innerF

/-- Identification of the parent and both reflected children. An arbitrary common
factor `Z` is harmless, even if it vanishes. -/
def Slab.Realizes (S : Slab) (N L R : ℂ) : Prop :=
  ∃ Z : ℂ,
    N = Z * pairing S.xs S.ys S.a S.b (fun i j ↦ ⟪S.v j, (S.phase • S.T) (S.u i)⟫_ℂ) ∧
    L = Z * pairing S.xs S.xs S.a S.a (fun i j ↦ ⟪S.u j, S.u i⟫_ℂ) ∧
    R = Z * pairing S.ys S.ys S.b S.b (fun i j ↦ ⟪S.v j, S.v i⟫_ℂ)

/-- A lower bound on both available row counts allowing bounded losses at either cut. -/
def Slab.Rows (S : Slab) (α : ℝ) (loss n : ℕ) : Prop :=
  ⌊n * α⌋₊ ≤ min S.before S.after + loss

/-- Physical operator input at positive row counts, without an exterior vector bound. -/
def Slab.Decay (S : Slab) (K d : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ S.before → m ≤ S.after → ‖S.T‖ ≤ K * (m : ℝ) ^ (-d)

variable {α ρ P K C d : ℝ} {n loss : ℕ} {S : Slab} {N L R : ℂ}

/-- It suffices to count the rows up to the two integer diagonals, less at most `loss`
at either end. The pivot margins of the projected band supply the common floor. -/
theorem Slab.rows_of_band {U : Inventory.Projected} {t lo hi : ℤ}
    (band : U.LatticeBand n ⌊n * α⌋₊ t lo hi)
    (left : t - lo ≤ (S.before : ℤ) + loss) (right : hi - t ≤ (S.after : ℤ) + loss) :
    S.Rows α loss n := by
  obtain ⟨hl, hr⟩ := band.pivot
  unfold Rows
  omega

/-- A single mesh threshold to absorb both the floor and the lost rows. -/
theorem eventually_rows (hα : 0 < α) (loss : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2 * ((loss : ℝ) + 1) ≤ n * α := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * ((loss : ℝ) + 1) / α))] with n hn h
  exact ⟨hn, (div_le_iff₀ hα).mp h⟩

/-- Common nonnegative expense for a multiplicative prefactor `M` and both rates. -/
def logCost (α ρ M : ℝ) : ℝ :=
  log (max 1 (max (M * (α / 2) ^ (-insertion ρ false))
    (M * (α / 2) ^ (-insertion ρ true))))

theorem logCost_nonneg (α ρ M : ℝ) : 0 ≤ logCost α ρ M :=
  log_nonneg (le_max_left _ _)

private theorem cost_le (α ρ M : ℝ) (c : Bool) :
    M * (α / 2) ^ (-insertion ρ c) ≤ exp (logCost α ρ M) := by
  rw [logCost, exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  refine le_trans ?_ (le_max_right _ _)
  cases c
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Compare the physical row estimate to the mesh rate before taking matrix elements. -/
theorem Slab.transfer_le {c : Bool} (hα : 0 < α) (hK : 0 ≤ K) (hd : 0 ≤ insertion ρ c)
    (hn : 0 < n) (hf : 2 * ((loss : ℝ) + 1) ≤ n * α) (rows : S.Rows α loss n)
    (phase : ‖S.phase‖ ≤ P) (decay : S.Decay K (insertion ρ c)) :
    ‖S.phase • S.T‖ ≤ exp (logCost α ρ (P * K)) * (n : ℝ) ^ (-insertion ρ c) := by
  let m := min S.before S.after
  have hrows : (⌊n * α⌋₊ : ℝ) ≤ (m : ℝ) + loss := by
    exact_mod_cast (show ⌊n * α⌋₊ ≤ m + loss from rows)
  have hbase : 0 < α / 2 * n := by positivity
  have hmin : α / 2 * n ≤ (m : ℝ) := by linarith [Nat.lt_floor_add_one (n * α)]
  have hm : 0 < m := Nat.cast_pos.mp (hbase.trans_le hmin)
  have hp := rpow_le_rpow_of_nonpos hbase hmin (neg_nonpos.mpr hd)
  rw [mul_rpow (by positivity) (by positivity)] at hp
  have hT := (decay m hm (min_le_left _ _) (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left hp hK)
  refine (norm_smul_le _ _).trans ((mul_le_mul phase hT (norm_nonneg _)
    ((norm_nonneg _).trans phase)).trans ?_)
  rw [← mul_assoc P, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cost_le α ρ (P * K) c) (by positivity)

/-- The same common normalization occurs twice on both sides of the squared estimate.
No division by child values or by the common factor is needed. -/
theorem Slab.Realizes.estimate (h : S.Realizes N L R) (hn : 0 < n)
    (hT : ‖S.phase • S.T‖ ≤ exp C * (n : ℝ) ^ (-d)) :
    ‖N‖ ≤ exp C * (n : ℝ) ^ (-d) * (√‖L‖ * √‖R‖) := by
  obtain ⟨Z, rfl, rfl, rfl⟩ := h
  have hsq := bound (a := S.a) (b := S.b) (xs := S.xs) (ys := S.ys) (u := S.u) (v := S.v)
    (P := fun i j ↦ ⟪S.v j, (S.phase • S.T) (S.u i)⟫_ℂ)
    (L := fun i j ↦ ⟪S.u j, S.u i⟫_ℂ) (R := fun i j ↦ ⟪S.v j, S.v i⟫_ℂ)
    hn hT (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_mul, mul_pow, mul_pow, mul_pow (√_), sq_sqrt (norm_nonneg _),
    sq_sqrt (norm_nonneg _), norm_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖Z‖)).trans_eq ?_
  rw [rpow_def_of_pos (Nat.cast_pos.mpr hn), ← exp_add, mul_neg, mul_comm (log n),
    ← sub_eq_add_neg, two_mul, exp_add]
  ring

open Inventory Inventory.Projected

/-- Grid seeds and the rounded common width give an integer median band at every
active node, including those reached by repeated norm reflections. -/
theorem active_band {ν : Type*} {F : AngularFamily ν} {a : ν} {c : Bool} {r : ℕ}
    (ha : F.Active a c) (hn : 0 < n) (hf : 8 * (8 * (r : ℝ) + 16) ≤ n * F.gap)
    (hw : F.width = bandWidth n F.gap)
    (seed : ∀ p d U, F.AxisReach p → F.seed p = some (d, U) → U.OnGrid n) :
    ∃ d U, ∃ t : ℤ, F.Live a (d + 1) U ∧ U.Safe F.gap ∧
      AngularFamily.Median U ((t : ℝ) / n, c) ∧
      U.LatticeBand n r t (t - bandRows n F.gap) (t + bandRows n F.gap) := by
  have grid {p d U} (live : F.Live p d U) : U.OnGrid n := by
    induction live with
    | start reach hs => exact seed _ _ _ reach hs
    | step _ safe mid side ih =>
      obtain ⟨xs, ys, split, _⟩ := mid
      obtain ⟨_, _, _, _, _, _, _, hl, hr⟩ := safe.lattice_children ih split hn hf
      rw [hw]
      cases side
      · exact hr
      · exact hl
  obtain ⟨d, U, x, live, safe, mid, rfl⟩ := ha
  obtain ⟨xs, ys, split, len⟩ := mid
  obtain ⟨t, ht, _, _, band, _⟩ := safe.lattice_children (grid live) split hn hf
  refine ⟨d, U, t, live, safe, ?_, band⟩
  rw [← ht, Prod.mk.eta]
  exact ⟨xs, ys, split, len⟩

end Diagram.Angle

namespace PlaneTrace
open Diagram Diagram.Angle LocalLaw

variable {lam α P K : ℝ} {n loss : ℕ} {M : ℕ → ℕ} [∀ j, NeZero (M j)]
  {μ : Measure Plane} {ν : Type*}

/-- Supply the angular field of `TorusStencil.LatticeSample` from the physical realization
and the operator estimate at each active node. The cost and the threshold in `eventually_rows`
are fixed before the graph, the volumes and the exterior states are chosen. -/
theorem ReferenceLaw.angles_of_slabs (H : ReferenceLaw lam M μ) (F : AngularFamily ν)
    {D : ∀ j, ν → Comb (M j)} (s : ∀ a, FixedSum (fun j ↦ D j a))
    (hα : 0 < α) (hK : 0 ≤ K) (hn : 0 < n) (hf : 2 * ((loss : ℝ) + 1) ≤ n * α)
    (S : ∀ a c, F.Active a c → Slab)
    (realize : ∀ a c ha, (S a c ha).Realizes (H.total (s a))
      (H.total (s (F.child a true))) (H.total (s (F.child a false))))
    (rows : ∀ a c ha, (S a c ha).Rows α loss n)
    (phase : ∀ a c ha, ‖(S a c ha).phase‖ ≤ P)
    (decay : ∀ a c ha, (S a c ha).Decay K (insertion (lam / π) c)) :
    ∀ a c, F.Active a c →
      ‖H.total (s a)‖ ≤ exp (logCost α (lam / π) (P * K)) * (n : ℝ) ^ (-insertion (lam / π) c) *
        (√‖H.total (s (F.child a true))‖ * √‖H.total (s (F.child a false))‖) := by
  intro a c ha
  have hd : 0 ≤ insertion (lam / π) c := by
    have hu : lam / π ≤ 1 := (div_le_one pi_pos).mpr (by linarith [H.upper, pi_pos])
    have hl := div_pos H.pos pi_pos
    unfold insertion
    split <;> linarith
  exact (realize a c ha).estimate hn
    (Slab.transfer_le hα hK hd hn hf (rows a c ha) (phase a c ha) (decay a c ha))

end PlaneTrace

namespace TorusStencil
open Diagram Diagram.Angle Diagram.Inventory Diagram.Inventory.Projected PlaneTrace LocalLaw

/-- Choose one cost before the mesh, the probe pair and the graph. At a median band the
remaining physical inputs are the three reflection identities, the scalar bound, the
operator decay, and a bounded loss when counting usable rows from the integer diagonals. -/
theorem SquareLaw.uniform_angles_of_bands {lam α g K : ℝ} {μ : Measure Plane}
    (Q : SquareLaw lam μ) (hα : 0 < α) (hg : 64 * α < g) (hK : 0 ≤ K)
    (P : ℝ) (loss : ℕ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      ∀ (seq : ℕ → TorusStencil) (grows : Tendsto (fun j ↦ ((seq j).M : ℕ)) atTop atTop)
        (even : ∀ j, Even ((seq j).M : ℕ)) (ν : Type) (F : AngularFamily ν)
        (D : ∀ j, ν → Comb (seq j).M) (s : ∀ a, FixedSum (fun j ↦ D j a)),
      let H := Q.reference grows even
      g ≤ F.gap → F.width = bandWidth n F.gap →
      (∀ p d U, F.AxisReach p → F.seed p = some (d, U) → U.OnGrid n) →
      (∀ a c d U (t : ℤ), F.Live a (d + 1) U → U.Safe F.gap →
        AngularFamily.Median U ((t : ℝ) / n, c) →
        U.LatticeBand n ⌊n * α⌋₊ t (t - bandRows n F.gap) (t + bandRows n F.gap) →
        ∃ S : Slab, S.Realizes (H.total (s a)) (H.total (s (F.child a true)))
          (H.total (s (F.child a false))) ∧ ‖S.phase‖ ≤ P ∧
          S.Decay K (insertion (lam / π) c) ∧ bandRows n F.gap ≤ (S.before : ℤ) + loss ∧
          bandRows n F.gap ≤ (S.after : ℤ) + loss) →
      ∀ a c, F.Active a c →
        ‖H.total (s a)‖ ≤ exp C * (n : ℝ) ^ (-insertion (lam / π) c) *
          (√‖H.total (s (F.child a true))‖ * √‖H.total (s (F.child a false))‖) := by
  refine ⟨logCost α (lam / π) (P * K), logCost_nonneg _ _ _, ?_⟩
  filter_upwards [eventually_rows hα loss, eventually_fine hα hg] with n hn hf
  intro seq grows even ν F D s H gap hw seed physical
  have fine := hf.2.2.1.trans (mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg n))
  have models (a : ν) (c : Bool) (ha : F.Active a c) :
      ∃ S : Slab, S.Realizes (H.total (s a)) (H.total (s (F.child a true)))
        (H.total (s (F.child a false))) ∧ S.Rows α loss n ∧ ‖S.phase‖ ≤ P ∧
        S.Decay K (insertion (lam / π) c) := by
    obtain ⟨d, U, t, live, safe, mid, band⟩ := active_band ha hn.1 fine hw seed
    obtain ⟨S, hS, hp, hd, hl, hr⟩ := physical a c d U t live safe mid band
    exact ⟨S, hS, Slab.rows_of_band band (by omega) (by omega), hp, hd⟩
  choose S realize rows phase decay using models
  exact H.angles_of_slabs F s hα hK hn.1 hn.2 S realize rows phase decay

end TorusStencil
end StatMech.Tiles
