module

public import StatMech.RandomCurrent.Spin
public import StatMech.RandomCurrent.Correlation

/-! Conditioning spins to agree with a ghost. The second Griffiths inequality passes
to conditioning on an arbitrary set of pins by expanding each equality indicator
as half the sum of the trivial character and a pair character. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V]
  (G : Network V E) (J : E → ℝ) (δ : V) (P : Finset V)

/-- Every pinned site carries the ghost spin. Either value of the ghost is allowed. -/
def Pinned (δ : V) (P : Finset V) (σ : V → Bit) : Prop := ∀ v ∈ P, σ v = σ δ

theorem pinned_partition_pos : 0 < ∑ σ, if Pinned δ P σ then spinWeight G J σ else 0 := by
  refine sum_pos' (fun σ _ ↦ ?_) ⟨0, mem_univ _, ?_⟩
  · split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · rw [ite_eq_left (show Pinned δ P 0 from fun _ _ ↦ rfl)]
    exact Real.exp_pos _

/-- Unnormalized sum for a source character with a set of pinning constraints. -/
def pinSum (a : (V → Bit) → Bit) : ℝ :=
  ∑ σ, if Pinned δ P σ then spin (a σ) * spinWeight G J σ else 0

private theorem twice_pinSum_insert (v : V) (a : (V → Bit) → Bit) :
    2 * pinSum G J δ (insert v P) a =
      pinSum G J δ P a + pinSum G J δ P (a + pair v δ) := by
  unfold pinSum
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ ↦ ?_
  have h : Pinned δ (insert v P) σ ↔ σ v = σ δ ∧ Pinned δ P σ := by
    simp [Pinned]
  rw [if_congr h rfl rfl]
  by_cases hp : Pinned δ P σ
  · by_cases hv : σ v = σ δ
    · simp [hv, hp, pair, bit_add_self, two_mul]
    have hn : σ v + σ δ ≠ 0 := by
      intro he
      exact hv (add_right_cancel (he.trans (bit_add_self (σ δ)).symm))
    have hspin : spin (pair v δ σ) = -1 := ite_eq_right hn
    rw [Pi.add_apply, spin_add, hspin]
    simp [hv, hp]
  · simp [hp]

variable [DecidableEq E] {J : E → ℝ}

private theorem pinSum_empty (a : (V → Bit) → Bit) (ha : ∀ σ τ, a (σ + τ) = a σ + a τ) :
    pinSum G J δ ∅ a = corr G J a * ∑ σ, spinWeight G J σ := by
  rw [corr_eq_spin G J a ha, div_mul_cancel₀ _ (spinPartition_pos G J).ne']
  simp [pinSum, Pinned]

/-- The pinned sum may include a further source character. This permits induction
on the pins while using Griffiths only for the original, unconditioned measure. -/
theorem corr_mul_pinSum_le (hJ : ∀ e, 0 ≤ J e) (δ : V) (P : Finset V) (a c : (V → Bit) → Bit)
    (ha : ∀ σ τ, a (σ + τ) = a σ + a τ) (hc : ∀ σ τ, c (σ + τ) = c σ + c τ) :
    corr G J a * pinSum G J δ P c ≤ pinSum G J δ P (c + a) := by
  have hadd (b d : (V → Bit) → Bit) (hb : ∀ σ τ, b (σ + τ) = b σ + b τ)
      (hd : ∀ σ τ, d (σ + τ) = d σ + d τ) (σ τ : V → Bit) :
      (b + d) (σ + τ) = (b + d) σ + (b + d) τ := by
    simp only [Pi.add_apply, hb, hd, add_add_add_comm (b σ) (b τ) (d σ) (d τ)]
  induction P using Finset.induction_on generalizing c with
  | empty =>
    have h := corr_mul_le G hJ univ a c
    rw [mask_univ] at h
    rw [pinSum_empty G δ c hc, pinSum_empty G δ _ (hadd c a hc ha), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (spinPartition_pos G J).le
  | @insert v P _ ih =>
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 from two_pos)
    rw [mul_left_comm, twice_pinSum_insert, twice_pinSum_insert, mul_add,
      add_right_comm c a (pair v δ)]
    exact add_le_add (ih c hc) (ih _ (hadd c (pair v δ) hc
      (fun σ τ ↦ add_add_add_comm (σ v) (τ v) (σ δ) (τ δ))))

/-- Conditioning on an arbitrary set of pins increases the expectation of every
additive source character in a ferromagnetic network. -/
theorem corr_le_pinned (hJ : ∀ e, 0 ≤ J e) (δ : V) (P : Finset V) (a : (V → Bit) → Bit)
    (ha : ∀ σ τ, a (σ + τ) = a σ + a τ) :
    corr G J a ≤ pinSum G J δ P a / ∑ σ, if Pinned δ P σ then spinWeight G J σ else 0 := by
  rw [le_div_iff₀ (pinned_partition_pos G J δ P)]
  simpa [pinSum] using corr_mul_pinSum_le G hJ δ P a 0 ha (by simp)

/-- Magnetization relative to the ghost is bounded by its conditional expectation
when the spins in `P` are pinned to the ghost. -/
theorem corr_pair_le_pinned (hJ : ∀ e, 0 ≤ J e) (δ : V) (P : Finset V) (x : V) :
    corr G J (pair x δ) ≤
      (∑ σ, if Pinned δ P σ then spin (σ x) * spin (σ δ) * spinWeight G J σ else 0) /
      ∑ σ, if Pinned δ P σ then spinWeight G J σ else 0 := by
  simpa only [pinSum, pair, spin_add] using corr_le_pinned G hJ δ P (pair x δ)
    (fun σ τ ↦ add_add_add_comm (σ x) (τ x) (σ δ) (τ δ))

end StatMech.RandomCurrent
