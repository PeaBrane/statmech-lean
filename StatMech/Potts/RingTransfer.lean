module

public import StatMech.Potts.ShortJoin
public import StatMech.Potts.AnnularReduction
import StatMech.FK.Translate
import StatMech.FK.RimAxis
import StatMech.FK.Relabel

/-! One translated copy of the same free annulus supplies the radial link.
Its near side meets the inner disc. Its far side leaves the outer square.
The whole translated domain fits inside the low law's thinned box. -/

public section
noncomputable section
open Classical Finset Filter Topology
namespace StatMech.ThreeState.SquareBox
namespace Increasing
open DualFlood Reveal SpinExhaustion

variable {m n N : ℕ} {δ u : ℝ}

private theorem shift_link {D A : Finset (Edge m)} (f : Equiv.Perm (Vertex m))
    (g : Equiv.Perm (Edge m)) (hs : ∀ e ∈ D, (net m).src (g e) = f ((net m).src e))
    (ht : ∀ e ∈ D, (net m).dst (g e) = f ((net m).dst e))
    (hA : A ⊆ D) {x y : Vertex m} (h : (net m).Linked A x y) :
    (net m).Linked (A.map g.toEmbedding) (f x) (f y) := by
  refine (net m).eq_of_compatible A (σ := (net m).block (A.map g.toEmbedding) ∘ f) ?_ h
  intro e he
  simp only [Function.comp_apply, ← hs e (hA he), ← ht e (hA he)]
  exact (net m).edge_linked _ (mem_map_of_mem g.toEmbedding he)

theorem FreeRings.short (h : FreeRings δ N m) (B : Band m (n : ℝ)) (hn : 24 ≤ n)
    (hN : N ≤ n) (hm : 4*n ≤ m) : δ ≤ event B.low (shortArm n m) := by
  let t := n + n/3
  let D := bandEdges (dualNet m) (faceLayer m) t (shellRadius t)
  have ht : 1 ≤ t := by unfold t; omega
  have htm : 2*t ≤ m := by unfold t; omega
  obtain ⟨f, g, hfg, hs, hd, hb⟩ := band_shift hn hm
  refine (h t (by unfold t; omega) htm).trans (le_trans ?_
    ((B.shutLaw_holley_low hb).event_le (shortArm_mono n m)))
  refine shutLaw_permute D f g hs hd _ _ ?_
  intro A hA ha
  obtain ⟨x, y, hx, hy, hxl, hxr, hyl, hyr, hxy⟩ := ring_axis ht htm ha
  have hxf := hfg x (by simp only [box, mem_product, mem_Icc]; unfold t at *; omega)
  have hyf := hfg y (by simp only [box, mem_product, mem_Icc]; unfold t at *; omega)
  refine ⟨f x, f y, ?_, ?_, shift_link f g hs hd hA hxy⟩
  · change ‖squarePoint 0 (f x).val‖ < _
    rw [hxf]
    have hlt : |x.val.1 + (t : ℤ)| < (↑(n/2 : ℕ) : ℤ) := by
      rw [abs_lt]
      unfold shellRadius at hxl
      unfold t at *
      omega
    rw [hx]
    have hr : ((|(x.val.1 + (t : ℤ))| : ℤ) : ℝ) < ((n/2 : ℕ) : ℝ) :=
      by rw [← Int.cast_natCast (R := ℝ) (n/2)]; exact Int.cast_lt.mpr hlt
    rw [Int.cast_abs] at hr
    simpa only [squarePoint, Nat.cast_zero, zero_add, div_one, Int.cast_zero, Complex.ofReal_zero,
      zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs, t] using hr
  rw [hyf]
  unfold shellRadius
  unfold t at *
  omega

theorem FreeRings.gluing_of_shift (h : FreeRings δ N m) (B : Band m (n : ℝ))
    (hd : 0 < δ) (hu : 0 < u) (hp : u ≤ ((n/2 : ℕ) : ℝ))
    (hn : 24 ≤ n) (hN : N ≤ n/2) (hm : 4*n ≤ m) :
    ∃ L : LocalGluing m u (n : ℝ) (δ⁻¹ / δ^3), L.JoinsBands := by
  have hv := B.pos
  have hp' : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
  have hl := h.low B hN (by omega) (by linarith)
  have hc := h.low (n := n) B (by omega) (by omega) (by linarith)
  have hh := h.low (n := 2*n) B (by omega) (by omega) (by push_cast; linarith)
  have hg := B.joinedBands_of_shortArm hu hp hd hl hh (h.short B hn (by omega) hm)
  let L := LocalGluing.of_stopped B hu (by linarith) _
    (squareFlood_middle B (shellRadius_sq n)) hd hc (joinedBands u n m)
    (joinedBands_mono _ _ _) (joinedBands_support _ _ _) (pow_pos hd 3) hg
  exact ⟨L, fun _ h ↦ h⟩

end Increasing

open Increasing

/-- A single uniform lower bound on free square rings suffices for the
two-length comparison. The arm link uses the very same shape in translation. -/
theorem annularCuts_of_freeRings {δ : ℝ} {N : ℕ} (hd : 0 < δ) (hle : δ ≤ 1)
    (hr : ∀ᶠ m in atTop, FreeRings δ N m) : AnnularCuts := by
  refine annularCuts_of_local (N := max N 24) hd hle ?_ ?_
  · exact hr.mono fun m h n hn hm ↦ h n ((le_max_left _ _).trans hn) hm
  intro u n hu hp hn
  have hv : 0 < (n : ℝ) :=
    (hu.trans_le hp).trans_le (by exact_mod_cast (show n / 2 ≤ n by omega))
  filter_upwards [hr, eventually_ge_atTop (4*n)] with m h hm
  exact h.gluing_of_shift (Band.of_pos m hv) hd hu hp (by omega) (by omega) hm

end StatMech.ThreeState.SquareBox
