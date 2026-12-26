module

public import StatMech.FK.Tiles.PointShells
public import StatMech.FK.Tiles.ShellMoments
public import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Interval

/-!
# Moments of the local weight at a distant point

The two east-ray patches at each dyadic level need separate groups, since their buffers
can overlap. Within each side we group levels modulo four. The exterior of a patch's
outer collar then determines all earlier raw counts in its group. Thus conditional
passage tails give a polynomial upper moment without an independence assumption.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M r n i j k : ℕ} {D : Diagram M} {v : Tile M} {b : Bool} {σ τ : Tile M → Bool}
    {lam t C p : ℝ} {cap : Flag M → Flag M}

namespace PointShell

/-- At a fixed mesh scale each raw passage uses its own flag in the core, even when the
square wraps around the torus. -/
theorem rawPassages_le {s : ℕ} {x : Tile M} (h : D.rawPassages (.square x s) σ k) :
    k ≤ 4 * (2 * s + 1) ^ 2 := by
  obtain ⟨A, hk, hd, hc⟩ := h
  let I := Icc (-(s : ℤ)) (s : ℤ)
  let core := (I ×ˢ I).image fun z ↦ move x z.1 z.2
  have hI : #I = 2 * s + 1 := by rw [Int.card_Icc]; omega
  have hrep : ∀ S ∈ A, ∃ g ∈ S, g.1 ∈ core := by
    intro S hS
    obtain ⟨g, hg, _, _, ⟨a, c, ha, hc, he⟩, -⟩ := hc S hS
    exact ⟨g, hg, mem_image.mpr ⟨(a, c), mem_product.mpr
      ⟨mem_Icc.mpr (abs_le.mp ha), mem_Icc.mpr (abs_le.mp hc)⟩, he.symm⟩⟩
  choose! rep hmem hcore using hrep
  calc
    k ≤ #A := hk
    _ ≤ #(core ×ˢ (univ : Finset (Fin 4))) := by
      refine card_le_card_of_injOn rep (fun S hs ↦
        mem_product.mpr ⟨hcore S hs, mem_univ _⟩) ?_
      intro S hs T ht e
      by_contra hne
      exact disjoint_left.mp (hd hs ht hne) (hmem S hs) (e.symm ▸ hmem T ht)
    _ ≤ 4 * (2 * s + 1) ^ 2 := by
      rw [card_product, card_univ, Fintype.card_fin, mul_comm, sq, ← hI, ← card_product]
      exact Nat.mul_le_mul_left _ card_image_le

/-- Maximum number of flag-disjoint passages in the point patch at level `j` on side `b`. -/
def rawCount (D : Diagram M) (r : ℕ) (v : Tile M) (j : ℕ) (b : Bool) (σ : Tile M → Bool) : ℕ :=
  Nat.findGreatest (D.rawPassages (pointShellPatch r v (2 ^ j) b) σ) (4 * (2 * 2 ^ j + 1) ^ 2)

/-- The tail events of the local count are precisely the raw passage events. -/
theorem le_rawCount : k ≤ rawCount D r v j b σ ↔
    D.rawPassages (pointShellPatch r v (2 ^ j) b) σ k := by
  constructor
  · intro hk
    have h₀ : D.rawPassages (pointShellPatch r v (2 ^ j) b) σ 0 := ⟨∅, by simp⟩
    obtain ⟨A, ha, hA⟩ := Nat.findGreatest_spec (rawPassages_le h₀) h₀
    exact ⟨A, hk.trans ha, hA⟩
  intro h
  exact Nat.le_findGreatest (rawPassages_le h) h

theorem rawCount_congr (he : ∀ t ∈ (pointShellPatch r v (2 ^ j) b).buffer, σ t = τ t) :
    rawCount D r v j b σ = rawCount D r v j b τ := by
  apply Nat.le_antisymm
  · exact le_rawCount.mpr ((rawPassages_congr he _).mp (le_rawCount.mp le_rfl))
  exact le_rawCount.mpr ((rawPassages_congr he _).mpr (le_rawCount.mp le_rfl))

variable [NeZero M]

theorem patchCount_le_rawCount (hw : ∀ f, D.wall (opp f) = D.wall f) :
    D.patchCount (pointShellPatch r v (2 ^ j) b) σ ≤ rawCount D r v j b σ :=
  le_rawCount.mpr (rawPassages_of_patchCount hw le_rfl)

/-- The raw count is measurable on the switches of the radius-`2s` buffer. -/
theorem rawCount_local (D : Diagram M) (r : ℕ) (v : Tile M) (j : ℕ) (b : Bool) :
    SwitchLocal (univ.filter fun t ↦ t ∈ (pointShellPatch r v (2 ^ j) b).buffer)
      (fun τ ↦ (rawCount D r v j b τ : ℝ)) := by
  intro σ τ he
  exact congrArg Nat.cast (rawCount_congr fun t ht ↦ he t (mem_filter.mpr ⟨mem_univ _, ht⟩))

/-- Expose only switches outside the radius-`3s` square, leaving a full extra collar. -/
def exterior (r : ℕ) (v : Tile M) (j : ℕ) (b : Bool) : Finset (Tile M) :=
  univ.filter fun t ↦ ¬Near (3 * 2 ^ j) (pointShellCenter r v (2 ^ j) b) t

/-- Every other level in the same residue class is determined by this exterior. -/
theorem rawCount_exterior (hM : 16 * r ≤ M) (hi : i < Nat.log 2 r - 1)
    (hj : j < Nat.log 2 r - 1) (hne : i ≠ j) (hc : i % 4 = j % 4)
    (D : Diagram M) (v : Tile M) (b c : Bool) :
    SwitchLocal (exterior r v j c) (fun τ ↦ (rawCount D r v i b τ : ℝ)) := by
  have hd := pointShell_disjoint hM hi hj hne hc v b c
  intro σ τ he
  apply rawCount_local
  intro t ht
  obtain ⟨x, y, hx, hy, e⟩ := (mem_filter.mp ht).2
  exact he t (mem_filter.mpr ⟨mem_univ _, Set.disjoint_left.mp hd
    ⟨x, y, by omega, by omega, e⟩⟩)

/-- The levels `4i+c` below the cutoff, on one side of the east-ray cover. -/
def group (D : Diagram M) (v : Tile M) (hM : 16 * r ≤ M) (c : Fin 4) (b : Bool) :
    ShellGroup M where
  length := (Nat.log 2 r - 1 + 3 - c.val) / 4
  exposed i := exterior r v (4 * i + c.val) b
  count i := rawCount D r v (4 * i + c.val) b
  past j hj i hi := rawCount_exterior hM (by omega) (by omega) (by omega) (by omega) D v b b

/-- Number the eight groups by the residue class of the level and the patch side. -/
def colors : Fin 8 ≃ Fin 4 × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin 4)) finTwoEquiv)

/-- All eight groups for a point, with separate groups even if clipping merges two centers. -/
def groups (D : Diagram M) (v : Tile M) (hM : 16 * r ≤ M) (a : Fin 8) : ShellGroup M :=
  group D v hM (colors a).1 (colors a).2

private theorem sum_by_color (N : ℕ) (F : ℕ → ℕ) :
    (∑ c : Fin 4, ∑ i ∈ range ((N + 3 - c.val) / 4), F (4 * i + c.val)) =
      ∑ j ∈ range N, F j := by
  let col := fun j : ℕ ↦ (⟨j % 4, by omega⟩ : Fin 4)
  rw [← sum_fiberwise (range N) col]
  refine sum_congr rfl fun c _ ↦ ?_
  refine sum_nbij' (fun i ↦ 4 * i + c.val) (· / 4) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  all_goals
    intro i hi
    simp only [mem_filter, mem_range, Fin.ext_iff, col] at hi ⊢
    omega

/-- Grouping counts each patch once, including the final partially filled block. -/
theorem sum_total (D : Diagram M) (v : Tile M) (hM : 16 * r ≤ M) (τ : Tile M → Bool) :
    (∑ a, (groups D v hM a).total τ) =
      ∑ j ∈ range (Nat.log 2 r - 1), ∑ b : Bool, rawCount D r v j b τ := by
  unfold groups
  rw [colors.sum_comp (fun cb ↦ (group D v hM cb.1 cb.2).total τ), Fintype.sum_prod_type_right,
    sum_comm (s := range (Nat.log 2 r - 1))]
  exact sum_congr rfl fun b _ ↦ sum_by_color _ (fun j ↦ rawCount D r v j b τ)

/-- A mesh correction of four suffices for loops meeting the very first flags. -/
theorem loopsAround_le_total (hD : D.Regular r) (hv : D.Point v) (τ : Tile M → Bool) :
    D.loopsAround r τ v ≤ 4 + ∑ a, (groups D v hD.size a).total τ := by
  rw [sum_total]
  exact (loopsAround_le_pointShells hD hv τ).trans (Nat.add_le_add_left
    (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ patchCount_le_rawCount hD.wall_opp) _)

theorem length_le (D : Diagram M) (v : Tile M) (hM : 16 * r ≤ M) (hr : r ≤ n) (a : Fin 8) :
    ((groups D v hM a).length : ℝ) ≤ (log 2)⁻¹ * log n := by
  have hl : (groups D v hM a).length ≤ Nat.log 2 r := by
    simp only [groups, group]
    omega
  refine (Nat.cast_le.mpr (hl.trans (Nat.log_mono_right hr))).trans ?_
  simpa only [logb, Nat.cast_ofNat, div_eq_mul_inv, mul_comm] using natLog_le_logb n 2

/-- One tail rate and prefactor on both patches at every level, conditional on the switches
outside the enlarged square. The event concerns raw passages before any cap identification. -/
def Tails (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (r : ℕ) (v : Tile M) (t C : ℝ) : Prop :=
  ∀ j < Nat.log 2 r - 1, ∀ b k, D.TraceBound lam cap σ (exterior r v j b)
    (fun τ ↦ if D.rawPassages (pointShellPatch r v (2 ^ j) b) τ k then 1 else 0)
    (C * exp (-(t * k)))

/-- A bound for bulk squares applies at every distant point. Regularity supplies the
embedding and the absence of walls and marked steps throughout the outer collar. -/
theorem Tails.of_bulk (hD : D.Regular r) (hv : D.Point v)
    (ht : ∀ (x : Tile M) (s : ℕ), 0 < s → 6 * s < M →
      (∀ f : Flag M, Near (3 * s) x f.1 → D.wall f = false ∧ D.source f = none) →
      ∀ k : ℕ, D.TraceBound lam cap σ (univ.filter fun u ↦ ¬Near (3 * s) x u)
        (fun τ ↦ if D.rawPassages (.square x s) τ k then 1 else 0) (C * exp (-(t * k)))) :
    Tails D lam cap σ r v t C := by
  intro j hj b k
  have hp : 0 < 2 ^ j := by positivity
  have hs := pointShell_scale hj
  exact ht _ _ hp (pointShell_geometry hD.size hs hp v b).1
    (fun _ ↦ pointShell_free hD hv hs hp) k

/-- A spare `log 2` in the passage tail gives a conditional exponential moment on each
of the eight groups. -/
theorem Tails.moment (ht : Tails D lam cap σ r v (t + log 2) C)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 0 ≤ C) (hM : 16 * r ≤ M) (a : Fin 8) :
    (groups D v hM a).Moment D lam cap σ t (2 * C) := by
  intro i hi
  have hj : 4 * i + (colors a).1.val < Nat.log 2 r - 1 := by
    simp only [groups, group] at hi
    omega
  refine TraceBound.exp_of_tail h₀ h₁ hC
    (rawCount D r v (4 * i + (colors a).1.val) (colors a).2) fun k ↦ ?_
  simpa only [groups, group, le_rawCount] using ht _ hj (colors a).2 k

end PointShell

variable [NeZero M]

/-- **Polynomial upper moment at a distant point.** For a fixed order `p`, only one
conditional tail rate is needed. If its prefactor is uniform, the constants are independent
of the diagram, the point, the torus, the exterior completion and the cutoff `r ≤ n`. -/
theorem bondMean_point_le_of_tails (hD : D.Regular r) (hv : D.Point v) (hr : r ≤ n)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hp : 0 ≤ p) (hC : 1 ≤ C)
    (ht : PointShell.Tails D lam cap σ r v (p * log (2 / sin lam) * 8 + log 2) C) :
    D.bondMean lam cap σ (fun τ ↦ D.siteFactor lam r (.inr v) τ ^ p) ≤
      exp ((log 2)⁻¹ * log (2 * C) * log n + (p * log (2 / sin lam) * 4 + log 8)) := by
  have hm := PointShell.Tails.moment ht h₀ h₁ (zero_le_one.trans hC) hD.size
  have hz (τ : Tile M → Bool) : D.loopsAround r τ v ≤
      4 + 1 * ∑ a, (PointShell.groups D v hD.size a).total τ := by
    rw [one_mul]
    exact PointShell.loopsAround_le_total hD hv τ
  have hb := bondMean_siteFactor_le_of_shells (b := 4) (d := 1) (B := 0) (r := r)
    (L := 2 * C) h₀ h₁ hp (by linarith) (by decide) (PointShell.groups D v hD.size)
    (fun a ↦ by simpa using PointShell.length_le D v hD.size hr a)
    (by simpa using hm) (.inr v) hz
  simpa using hb

/-- Natural powers at all distant points, including the order `2 * J` used for the second
moment of the product of local factors. -/
theorem bondMean_point_pow_le_of_tails {q : ℕ} (hD : D.Regular r) (hr : r ≤ n)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 1 ≤ C)
    (ht : ∀ w, D.Point w →
      PointShell.Tails D lam cap σ r w (q * log (2 / sin lam) * 8 + log 2) C)
    (hv : D.Point v) :
    D.bondMean lam cap σ (fun τ ↦ D.siteFactor lam r (.inr v) τ ^ q) ≤
      exp ((log 2)⁻¹ * log (2 * C) * log n + (q * log (2 / sin lam) * 4 + log 8)) := by
  simpa only [rpow_natCast] using
    bondMean_point_le_of_tails hD hv hr h₀ h₁ (Nat.cast_nonneg q) hC (ht v hv)

end StatMech.Tiles.Diagram
