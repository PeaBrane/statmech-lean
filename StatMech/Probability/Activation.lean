module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The change of variables between an exponential rate and the probability of at least
one arrival. Long-range bonds use rate βJ and the XY comparison uses rate 2K. -/
@[expose] public section
noncomputable section
open Real
namespace StatMech.Bond

def activation (t : ℝ) : ℝ := 1 - exp (-t)

/-- Inverse on probabilities strictly below one. -/
def rate (p : ℝ) : ℝ := -log (1 - p)

theorem activation_mono : Monotone activation :=
  fun _ _ h ↦ sub_le_sub_left (exp_le_exp.mpr (neg_le_neg h)) _

theorem activation_lt_one (t : ℝ) : activation t < 1 :=
  sub_lt_self _ (exp_pos _)

theorem activation_mem {t : ℝ} (ht : 0 ≤ t) : activation t ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht)), activation_lt_one _⟩

theorem activation_le (t : ℝ) : activation t ≤ t :=
  sub_le_comm.mp (by simpa [sub_eq_neg_add] using add_one_le_exp (-t))

theorem rate_activation (t : ℝ) : rate (activation t) = t := by
  simp [rate, activation]

theorem exp_neg_rate {p : ℝ} (hp : p < 1) : exp (-rate p) = 1 - p := by
  rw [rate, neg_neg, exp_log (sub_pos.mpr hp)]

theorem rate_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ rate p :=
  neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1))

theorem rate_le {p a : ℝ} (h : p ≤ activation a) : rate p ≤ a := by
  have he : exp (-a) ≤ 1 - p := le_sub_comm.mp h
  simpa [rate, neg_le] using log_le_log (exp_pos _) he

end StatMech.Bond
