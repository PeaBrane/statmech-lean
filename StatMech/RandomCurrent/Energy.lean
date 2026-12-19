module

public import StatMech.RandomCurrent.Bulk
public import StatMech.RandomCurrent.GhostPath

/-! ADCS (3.10) and its extension to paths, with normalized probabilities.
The event on the right is evaluated under the sourceless double current. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*} [Fintype E] [DecidableEq E]
variable (G : Network V E) (δ : V) {J : E → ℝ} {I : Finset E}

theorem mul_corr_gap_le {x y : V} {t : ℝ} (hJ : ∀ e, 0 ≤ J e)
    (h : t * (∑ b, if G.Linked (bonds I b) x y then 0 else sector G J I 0 (pair x y) b) ≤
      ∑ b, if G.Linked (bonds univ b) x δ then sector G J I 0 0 b else 0) :
    t * (corr G J (pair x y) - corr G (mask I J) (pair x y)) ≤ ghostProb G J I δ x := by
  rw [corr_gap G hJ, ← mul_div_assoc]
  refine (div_le_div_of_nonneg_right h (norm_pos G hJ I).le).trans_eq ?_
  unfold ghostProb law
  simp only [div_eq_mul_inv, sum_mul, ite_mul, zero_mul]

theorem edge_energy_le (hJ : ∀ e, 0 ≤ J e) {e : E} (he : e ∈ I)
    (hδ : ∀ f, f ∉ I → G.src f = δ ∨ G.dst f = δ) :
    Real.tanh (J e / 2) *
      (corr G J (pair (G.src e) (G.dst e)) - corr G (mask I J) (pair (G.src e) (G.dst e))) ≤
      ghostProb G J I δ (G.src e) :=
  mul_corr_gap_le G δ hJ (tanh_mul_disconnected_le G δ hJ he hδ)

theorem path_mul_corr_gap_le (hJ : ∀ e, 0 ≤ J e)
    (hδ : ∀ f, f ∉ I → G.src f = δ ∨ G.dst f = δ)
    {x y : V} {S : Finset E} (hs : S ⊆ I)
    (hp : ∑ f ∈ S, pair (G.src f) (G.dst f) = pair x y) :
    (∏ f ∈ S, Real.tanh (J f)) *
      (corr G J (pair x y) - corr G (mask I J) (pair x y)) ≤ ghostProb G J I δ x :=
  mul_corr_gap_le G δ hJ (path_mul_disconnected_le G δ hJ hδ hs hp)

end StatMech.RandomCurrent
