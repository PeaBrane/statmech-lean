module

public import StatMech.Ising.Tilt
public import StatMech.Ising.Integer
public import StatMech.Ising.Noise
public import StatMech.Ising.Cycle

/-! Comparison of the two unnormalized likelihood sums, with strictness detected by
a changed edge belonging to a cycle. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tilt

variable {V E : Type*} (G : Network V E) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {t v : E → ℝ}

private theorem flip_witness (ht : ∀ e, 0 < t e) (htv : t ≤ v) (h : changesCycle G t v) :
    ∃ e, t e < v e ∧
      likelihood G (fun i ↦ √(t i / v i) * v i) (fun _ ↦ false) ≠
      likelihood G (fun i ↦ √(t i / v i) * v i) (fun i ↦ decide (i = e)) := by
  obtain ⟨e, he, hcycle⟩ := h
  have hmid (i : E) : 0 < √(t i / v i) * v i := by
    have hi := (ht i).trans_le (htv i)
    exact mul_pos (sqrt_pos.mpr (div_pos (ht i) hi)) hi
  exact ⟨e, he, (likelihood_flip_lt G hmid hcycle).ne'⟩

private theorem sum_eq_of_not_changesCycle (ht : ∀ e, 0 < t e) (ht1 : ∀ e, t e < 1)
    (htv : t ≤ v) (n : ℝ) (h : ¬ changesCycle G t v) :
    ∑ J, likelihood G v J * likelihood G t J ^ (n - 1) = ∑ J, likelihood G t J ^ n := by
  rw [likelihood_eq_of_not_changesCycle G htv h]
  refine sum_congr rfl fun J _ ↦ ?_
  have hp := likelihood_pos G (fun e ↦ (ht e).le) ht1 J
  rw [rpow_sub_one hp.ne', mul_div_cancel₀ _ hp.ne']

theorem sum_order (ht : ∀ e, 0 < t e) (ht1 : ∀ e, t e < 1) (htv : t ≤ v)
    (hv : ∀ e, v e ≤ 1) (n : ℝ) :
    Comparison n (changesCycle G t v)
      (∑ J, likelihood G v J * likelihood G t J ^ (n - 1)) (∑ J, likelihood G t J ^ n) := by
  have ht0 (e : E) := (ht e).le
  have heq := sum_eq_of_not_changesCycle G ht ht1 htv n
  refine ⟨real_lower G ht ht1 htv hv, ?_, ?_, ?_, ?_⟩
  · rintro (hn | ⟨k, rfl⟩)
    · exact real_upper G ht ht1 htv hv hn
    simp only [add_sub_cancel_right]
    simpa only [← Nat.cast_succ, rpow_natCast] using integer_le G ht0 htv k
  · rintro rfl
    exact real_one G t v
  · intro hn
    refine ⟨fun h ↦ by_contra fun hc ↦ h.ne (heq hc), ?_⟩
    exact fun hc ↦ real_lower_strict G ht ht1 htv hv hn (flip_witness G ht htv hc)
  · intro hn
    refine ⟨fun h ↦ by_contra fun hc ↦ h.ne' (heq hc), ?_⟩
    intro hc
    have hs := flip_witness G ht htv hc
    rcases hn with hn | ⟨k, hk, rfl⟩
    · exact real_upper_strict G ht ht1 htv hv hn hs
    have h2 : ∑ J, likelihood G t J ^ 2 < ∑ J, likelihood G v J * likelihood G t J := by
      simpa only [rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one] using
        real_upper_strict G ht ht1 htv hv (n := 2) ⟨one_lt_two, le_rfl⟩ hs
    simp only [add_sub_cancel_right]
    simpa only [← Nat.cast_succ, rpow_natCast] using integer_lt G ht0 htv k hk h2

end StatMech.Tilt
