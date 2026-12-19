module

public import StatMech.RandomCurrent.Paths
public import StatMech.RandomCurrent.Edge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
Single-edge comparison for a ghost extension, as in Aizenman, Duminil-Copin and
Sidoravicius (3.10). On the disconnected event the distinguished edge is closed.
Opening it and adding one unit of parity to the second current is injective and costs
exactly the factor `cosh t * sinh t` in the compressed weights.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*} (G : Network V E) (δ : V)

/-- If every added edge touches the ghost, a new connection goes through the ghost. -/
theorem linked_ghost_of_extension {A B : Finset E} {x y : V}
    (hδ : ∀ f ∈ B, f ∉ A → G.src f = δ ∨ G.dst f = δ)
    (hxy : G.Linked B x y) (hsep : ¬ G.Linked A x y) :
    G.Linked B x δ ∧ G.Linked B y δ := by
  suffices G.Linked B x δ from ⟨this, Eq.trans (Eq.symm hxy) this⟩
  by_contra hx
  let σ := fun v ↦ if G.block B x = G.block B v then G.block A v else G.block A x
  have hσ : G.Compatible B σ := by
    intro f hf
    have h : G.block B (G.src f) = G.block B (G.dst f) := G.edge_linked B hf
    simp only [σ, h]
    split
    · next hd =>
      refine G.edge_linked A ?_
      by_contra hA
      rcases hδ f hf hA with hδf | hδf
      · exact hx (hδf ▸ Eq.trans hd h.symm : G.Linked B x δ)
      · exact hx (hδf ▸ hd : G.Linked B x δ)
    · rfl
  have h := G.eq_of_compatible B hσ hxy
  apply hsep
  unfold Network.Linked
  simpa only [σ, show G.block B x = G.block B y from hxy, eq_self, ite_true] using h

variable [DecidableEq E] {e : E} {b : E → Bool}

private def toggle (e : E) (b : E → Bool) : E → Bool := Function.update b e (!b e)

private theorem toggle_involutive (e : E) : Function.Involutive (toggle e) := by
  intro b
  simp [toggle]

private theorem bonds_subset_toggle [Fintype E] (hb : b e = false) :
    bonds univ b ⊆ bonds univ (toggle e b) := by
  intro f hf
  have h : b f = true := (mem_filter.mp hf).2
  have hne : f ≠ e := by rintro rfl; simp [hb] at h
  refine mem_filter.mpr ⟨mem_univ f, ?_⟩
  simp [toggle, hne, h]

private theorem tanh_half_le {t : ℝ} (ht : 0 ≤ t) :
    Real.tanh (t / 2) ≤ Real.cosh t * Real.sinh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  calc
    _ ≤ Real.sinh (t / 2) :=
      div_le_self (Real.sinh_nonneg_iff.mpr (div_nonneg ht zero_le_two)) (Real.one_le_cosh _)
    _ ≤ Real.sinh t := Real.sinh_le_sinh.mpr (half_le_self ht)
    _ ≤ _ := le_mul_of_one_le_left (Real.sinh_nonneg_iff.mpr ht) (Real.one_le_cosh _)

variable [Fintype E] {I : Finset E} {J : E → ℝ}

/-- Sources of the second current force a connection in the full support. -/
theorem linked_of_sector_right {a : (V → Bit) → Bit} {x y : V}
    (h : sector G J I a (pair x y) b ≠ 0) : G.Linked (bonds univ b) x y := by
  by_contra hxy
  apply h
  unfold sector
  refine sum_eq_zero fun p _ ↦ sum_eq_zero fun r _ ↦ ?_
  split
  · next hr =>
    by_contra hm
    apply hxy
    refine linked_of_flux G _ hr.2 ?_
    intro f hf
    have hj := jointMass_ne hm f
    have hf' : b f = false := by simpa only [bonds, mem_filter, mem_univ, true_and,
      Bool.not_eq_true] using hf
    rw [hf'] at hj
    exact (joint_closed hj).2
  · rfl

/-- Both sources of a separated pair must connect to the ghost. -/
theorem linked_ghost_of_sector {a : (V → Bit) → Bit} {x y : V}
    (hδ : ∀ f, f ∉ I → G.src f = δ ∨ G.dst f = δ)
    (h : sector G J I a (pair x y) b ≠ 0) (hsep : ¬ G.Linked (bonds I b) x y) :
    G.Linked (bonds univ b) x δ ∧ G.Linked (bonds univ b) y δ := by
  refine linked_ghost_of_extension G δ ?_ (linked_of_sector_right G h) hsep
  intro f hf hn
  exact hδ f fun hi ↦ hn (mem_filter.mpr ⟨hi, (mem_filter.mp hf).2⟩)

private theorem jointMass_toggle {p r : E → Bit} (he : e ∈ I) (hb : b e = false)
    (hm : jointMass J I p r b ≠ 0) :
    jointMass J I p (r + Pi.single e 1) (toggle e b) =
      Real.cosh (J e) * Real.sinh (J e) * jointMass J I p r b := by
  have hj := jointMass_ne hm e
  rw [hb] at hj
  obtain ⟨hp, hr⟩ := joint_closed hj
  unfold jointMass
  rw [← mul_prod_erase univ _ (mem_univ e),
    ← mul_prod_erase univ (fun f ↦ joint (J f) (decide (f ∈ I)) (p f) (r f) (b f)) (mem_univ e),
    ← mul_assoc]
  congr 1
  · simp [joint, toggle, hp, hr, hb, he, single]
  · refine prod_congr rfl fun f hf ↦ ?_
    simp [toggle, (mem_erase.mp hf).1]

/-- Opening the edge and toggling the second parity cancels the pair of sources.
The change of variables is bijective on parity vectors. -/
private theorem sector_open_le (hJ : ∀ f, 0 ≤ J f) (he : e ∈ I) (hb : b e = false) :
    Real.cosh (J e) * Real.sinh (J e) * sector G J I 0 (pair (G.src e) (G.dst e)) b ≤
      sector G J I 0 0 (toggle e b) := by
  unfold sector
  rw [mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  let w := fun r ↦ if flux G p = 0 ∧ flux G r = 0 then jointMass J I p r (toggle e b) else 0
  have hsum : ∑ r, w (r + Pi.single e 1) = ∑ r, w r :=
    Equiv.sum_comp (Equiv.addRight (Pi.single e 1)) w
  rw [mul_sum, ← hsum]
  refine sum_le_sum fun r _ ↦ ?_
  have hw : 0 ≤ w (r + Pi.single e 1) := by
    unfold w
    split
    · exact jointMass_nonneg hJ _ _ _ _
    · exact le_rfl
  split
  · next h =>
    by_cases hm : jointMass J I p r b = 0
    · rw [hm, mul_zero]
      exact hw
    unfold w
    simp only [flux_add, flux_single, h.1, h.2, pair_add_self, and_self, ite_true]
    exact (jointMass_toggle he hb hm).symm.le
  · rwa [mul_zero]

/-- Single-edge comparison for unnormalized weights. The bound retains the full
weight of the compressed odd-even sector on the opened edge. -/
theorem cosh_sinh_mul_disconnected_le (hJ : ∀ f, 0 ≤ J f) (he : e ∈ I)
    (hδ : ∀ f, f ∉ I → G.src f = δ ∨ G.dst f = δ) :
    Real.cosh (J e) * Real.sinh (J e) *
      (∑ b, if G.Linked (bonds I b) (G.src e) (G.dst e) then 0
        else sector G J I 0 (pair (G.src e) (G.dst e)) b) ≤
      ∑ b, if G.Linked (bonds univ b) (G.src e) δ then sector G J I 0 0 b else 0 := by
  let w := fun b ↦ if G.Linked (bonds univ b) (G.src e) δ then sector G J I 0 0 b else 0
  have hsum : ∑ b, w (toggle e b) = ∑ b, w b :=
    Equiv.sum_comp (toggle_involutive e).toPerm w
  rw [mul_sum, ← hsum]
  refine sum_le_sum fun b _ ↦ ?_
  have hw : 0 ≤ w (toggle e b) := by
    unfold w
    split
    · exact sector_nonneg G hJ _ _ _ _
    · exact le_rfl
  split
  · rwa [mul_zero]
  · next hsep =>
    by_cases h : sector G J I 0 (pair (G.src e) (G.dst e)) b = 0
    · rw [h, mul_zero]
      exact hw
    have hb : b e = false := by
      apply Bool.eq_false_iff.mpr
      exact fun ho ↦ hsep (G.edge_linked _ (mem_filter.mpr ⟨he, ho⟩))
    have hx := (linked_ghost_of_sector G δ hδ h hsep).1
    have hx' := G.linked_mono _ (bonds_subset_toggle hb) hx
    simpa only [w, hx', ite_true] using sector_open_le G hJ he hb

/-- The one-edge constant of Aizenman, Duminil-Copin and Sidoravicius (3.10). -/
theorem tanh_mul_disconnected_le (hJ : ∀ f, 0 ≤ J f) (he : e ∈ I)
    (hδ : ∀ f, f ∉ I → G.src f = δ ∨ G.dst f = δ) :
    Real.tanh (J e / 2) *
      (∑ b, if G.Linked (bonds I b) (G.src e) (G.dst e) then 0
        else sector G J I 0 (pair (G.src e) (G.dst e)) b) ≤
      ∑ b, if G.Linked (bonds univ b) (G.src e) δ then sector G J I 0 0 b else 0 := by
  refine le_trans ?_ (cosh_sinh_mul_disconnected_le G δ hJ he hδ)
  refine mul_le_mul_of_nonneg_right (tanh_half_le (hJ e)) (sum_nonneg fun b _ ↦ ?_)
  split
  · exact le_rfl
  · exact sector_nonneg G hJ _ _ _ _

end StatMech.RandomCurrent
