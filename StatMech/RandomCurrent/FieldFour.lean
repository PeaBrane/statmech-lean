module

public import StatMech.RandomCurrent.FieldBound
public import StatMech.RandomCurrent.Spin
import Mathlib.Tactic.Ring

/-! # Four-spin truncated correlation

We prove the zero-field sign consequence of Lebowitz (1974), equations (2.3), (2.5a),
by an exact double-current identity. When the pair currents intersect, all three
pairings contribute and two excess copies remain. Repeated sites are permitted.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*} [Fintype E] [DecidableEq E] (G : Network V E)

/-- The second source vanishes on every coloring constant on occupied clusters. -/
theorem sector_right_cut {J : E → ℝ} {I : Finset E} {a c : (V → Bit) → Bit} {b : E → Bool}
    (hs : sector G J I a c b ≠ 0) {σ : V → Bit} (hσ : G.Compatible (bonds univ b) σ) :
    c σ = 0 := by
  by_contra hn
  apply hs
  unfold sector
  refine sum_eq_zero fun p _ ↦ sum_eq_zero fun r _ ↦ ?_
  split
  · rename_i h
    by_contra hm
    apply hn
    rw [← h.2]
    refine flux_apply_eq_zero G _ ?_ hσ
    intro e he
    by_contra hr
    exact he (FieldBound.oddBonds_subset hm (mem_filter.mpr ⟨mem_univ e, hr⟩))
  · rfl

variable (J : E → ℝ)

/-- At fixed support the cluster of the first insertion includes one or three
of the remaining insertions, counted with multiplicity. -/
theorem sector_four_identity (x y z t : V) (b : E → Bool) :
    sector G J univ 0 (pair x y + pair z t) b -
      (sector G J univ (pair x y) (pair z t) b + sector G J univ (pair x z) (pair y t) b +
        sector G J univ (pair x t) (pair y z) b) =
    -2 * (if G.Linked (bonds univ b) x z then sector G J univ (pair x y) (pair z t) b
          else 0) := by
  have h₁ : pair z t + pair x y = pair x y + pair z t := add_comm _ _
  have h₂ : pair y t + pair x z = pair x y + pair z t := by
    funext σ
    simp only [Pi.add_apply, pair]
    ac_rfl
  have h₃ : pair y z + pair x t = pair x y + pair z t := by
    funext σ
    simp only [Pi.add_apply, pair]
    ac_rfl
  rw [sector_pair_eq_ite, sector_pair_eq_ite, sector_pair_eq_ite, h₁, h₂, h₃]
  by_cases hs : sector G J univ 0 (pair x y + pair z t) b = 0
  · simp [hs]
  let B := bonds univ b
  let σ : V → Bit := fun v ↦ if G.Linked B x v then 1 else 0
  have hσ : G.Compatible B σ := by
    intro e he
    have h : G.block B (G.src e) = G.block B (G.dst e) := G.edge_linked B he
    have hl : G.Linked B x (G.src e) ↔ G.Linked B x (G.dst e) := by
      unfold Network.Linked
      rw [h]
    simp only [σ, hl]
  have hp := sector_right_cut G hs hσ
  have hx : G.Linked B x x := rfl
  change _ - _ = -2 * (if G.Linked B x z then _ else _)
  by_cases hy : G.Linked B x y <;> by_cases hz : G.Linked B x z <;>
    by_cases ht : G.Linked B x t <;>
    simp [Pi.add_apply, pair, σ, hx, hy, hz, ht, bit_add_self] at hp <;>
    simp [B] at hy hz ht <;> simp [hy, hz, ht, B]
  ring

/-- Fourth Ursell function for the zero-field model. -/
def ursellFour (x y z t : V) : ℝ :=
  corr G J (pair x y + pair z t) -
    (corr G J (pair x y) * corr G J (pair z t) +
      corr G J (pair x z) * corr G J (pair y t) +
      corr G J (pair x t) * corr G J (pair y z))

/-- The truncated correlation is minus twice the intersection mass. Only the
sourceless normalizer occurs in the denominator, so disconnected graphs are allowed. -/
theorem ursellFour_eq (x y z t : V) :
    ursellFour G J x y z t =
      -2 * (∑ b, if G.Linked (bonds univ b) x z then
        sector G J univ (pair x y) (pair z t) b else 0) / (Z G J 0 * Z G J 0) := by
  have hu : mask univ J = J := by funext e; simp [mask]
  have he := sum_congr (s₁ := univ) rfl fun b _ ↦ sector_four_identity G J x y z t b
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at he
  simp only [sum_sector, hu] at he
  by_cases h : Z G J 0 = 0
  · simp [ursellFour, corr, h]
  unfold ursellFour corr
  rw [← mul_div_mul_left (Z G J (pair x y + pair z t)) _ h,
    div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div, ← sub_div, he]

/-- Lebowitz's four-point inequality for zero external field. -/
theorem ursellFour_nonpos (hJ : ∀ e, 0 ≤ J e) (x y z t : V) :
    ursellFour G J x y z t ≤ 0 := by
  rw [ursellFour_eq]
  refine div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) ?_) (mul_self_nonneg _)
  refine sum_nonneg fun b _ ↦ ?_
  split
  · exact sector_nonneg G hJ _ _ _ _
  · exact le_rfl

variable [Fintype V] [DecidableEq V]

/-- Expectation with respect to the zero-field spin law. -/
def spinMean (f : (V → Bit) → ℝ) : ℝ :=
  (∑ σ, f σ * spinWeight G J σ) / ∑ σ, spinWeight G J σ

theorem corr_four_eq_spin (x y z t : V) :
    corr G J (pair x y + pair z t) =
      spinMean G J (fun σ ↦ spin (σ x) * spin (σ y) * spin (σ z) * spin (σ t)) := by
  have ha : ∀ σ τ, (pair x y + pair z t) (σ + τ) =
      (pair x y + pair z t) σ + (pair x y + pair z t) τ := by
    intro σ τ
    simp only [Pi.add_apply, pair]
    ac_rfl
  rw [corr_eq_spin G J _ ha]
  simp only [spinMean, Pi.add_apply, pair, spin_add, mul_assoc]

omit [DecidableEq E] in
/-- Lebowitz's inequality written solely in spin observables. -/
theorem lebowitz_four (hJ : ∀ e, 0 ≤ J e) (x y z t : V) :
    spinMean G J (fun σ ↦ spin (σ x) * spin (σ y) * spin (σ z) * spin (σ t)) ≤
      spinMean G J (fun σ ↦ spin (σ x) * spin (σ y)) *
        spinMean G J (fun σ ↦ spin (σ z) * spin (σ t)) +
      spinMean G J (fun σ ↦ spin (σ x) * spin (σ z)) *
        spinMean G J (fun σ ↦ spin (σ y) * spin (σ t)) +
      spinMean G J (fun σ ↦ spin (σ x) * spin (σ t)) *
        spinMean G J (fun σ ↦ spin (σ y) * spin (σ z)) := by
  have hu := ursellFour_nonpos G J hJ x y z t
  rw [ursellFour, sub_nonpos, corr_four_eq_spin] at hu
  simpa only [corr_pair_eq_spin, spinMean] using hu

end StatMech.RandomCurrent
