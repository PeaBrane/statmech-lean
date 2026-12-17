module

public import StatMech.Analysis.Coefficients
public import StatMech.CFT.Descendants

/-!
# From real-slice spin-channel data to uniqueness

The unitary atlas, local dilation identity, allowed pair sectors and convergent
Ward expansions are inputs. Cancellation, passage from the physical slice to the
left column, the exponent bounds and the induction are consequences.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace StatMech.ThreeState

variable {n d : ℕ} {F G : Correlations} {g : ℂ}
  {s : Fin (n + 1) → Bool} {p : Fin (n + 1) × Fin (n + 1)}
  {y : Fin (n + 1) → ℂ} {u : (Fin (n + 1) → ℂ) → ℝ}

abbrev Column (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Coordinates on the pair cover. The spectators and first insertion are
unchanged, and the difference in these coordinates is the root ξ. -/
def lifted (p : Fin (n + 1) × Fin (n + 1)) (w : (Fin (n + 1) → ℂ) × ℂ) :=
  Function.update w.1 p.2 (w.1 p.1 - w.2)

theorem lifted_tendsto (hy : y p.1 = y p.2) :
    Tendsto (lifted p) (𝓝 (y, (0 : ℂ))) (𝓝 y) := by
  have hc : Continuous (lifted p) :=
    continuous_fst.update p.2 (((continuous_apply p.1).comp continuous_fst).sub continuous_snd)
  have he : lifted p (y, 0) = y := by simp [lifted, hy]
  simpa only [he] using hc.tendsto (y, 0)

/-- The contraction of the spin residue with the analytic right germs, after
clearing the two leading powers. Only physical, conjugate arguments are used.
The right germs are taken in independent coordinates of this local frame. -/
def SpinProjection (F G : Correlations) (g : ℂ) (s : Fin (n + 1) → Bool)
    (p : Fin (n + 1) × Fin (n + 1)) (y : Fin (n + 1) → ℂ)
    (L : (Fin (n + 1) → ℂ) → Column d) : Prop :=
  ∃ (W : WardData p) (B : Fin d → (Fin (n + 1) → ℂ) → ℂ),
    (∀ i, AnalyticAt ℂ (fun z ↦ L z i) y) ∧
    (∀ i, AnalyticAt ℂ (B i) (star y)) ∧ IndependentAt B (star y) ∧
    ∀ᶠ z in 𝓝 y, HasSum (fun k ↦ level W g F s z k - level W g G s z k)
      (∑ i, L z i * B i (star z))

/-- Cancellation includes the whole left germ, not just its primary value. -/
theorem SpinProjection.cancel {L : (Fin (n + 1) → ℂ) → Column d}
    (h : SpinProjection F G g s p y L) (ha : Agree F G n) :
    ∀ᶠ z in 𝓝 y, L z = 0 := by
  obtain ⟨W, B, hl, hb, hi, hs⟩ := h
  have hz := hs.mono fun z hz ↦ spin_series_zero ha W g s z hz
  filter_upwards [extract_real (L := fun z i ↦ L z i) hl hb hi hz] with z hzero
  exact PiLp.ext fun i ↦ hzero i

/-- Equal charges allow the spin and weight-2/3 sectors. Opposite charges
only require a continuous residual after removal of the order-two pole. -/
def PairExpansion (F G : Correlations) (g : ℂ) (s : Fin (n + 1) → Bool)
    (u : (Fin (n + 1) → ℂ) → ℝ) (p : Fin (n + 1) × Fin (n + 1))
    (y : Fin (n + 1) → ℂ) : Prop :=
  ∃ (d : ℕ) (L : (Fin (n + 1) → ℂ) → Column d)
      (R : ((Fin (n + 1) → ℂ) × ℂ) → Column d),
    (if s p.1 = s p.2 then SpinProjection F G g s p y L else L = 0) ∧
    ContinuousAt R (y, 0) ∧ ∀ᶠ w in 𝓝 (y, (0 : ℂ)), Function.Injective w.1 →
      w.2 ^ 15 = w.1 p.1 - w.1 p.2 →
      u w.1 = ‖w.2 ^ (-1 : ℤ) • L (lifted p w) + w.2 ^ (-order s p) • R w‖

theorem PairExpansion.ramified (h : PairExpansion F G g s u p y)
    (ha : Agree F G n) (hy : y p.1 = y p.2) : RamifiedAt s u p y := by
  obtain ⟨d, L, R, hp, hc, he⟩ := h
  have hz : ∀ᶠ z in 𝓝 y, L z = 0 := by
    split at hp
    · exact hp.cancel ha
    · exact Eventually.of_forall fun z ↦ by simp [hp]
  refine ⟨d, 0, R, analyticAt_const, Eventually.of_forall fun _ _ ↦ rfl, hc, ?_⟩
  filter_upwards [he, (lifted_tendsto hy).eventually hz] with w hw hzero
  intro hinj hpow
  rw [hw hinj hpow, hzero]
  rfl

/-- A fixed family of comparison charts suffices. Its hypotheses no longer
ask for any vanishing or growth estimate conditional on lower-order agreement. -/
theorem correlations_unique_of_fusion (F G : Correlations) (g : ℂ)
    (base : ∀ k ≤ 2, Agree F G k)
    (charts : ∀ n : ℕ, 2 < n + 1 → ∀ s : Fin (n + 1) → Bool,
      ∃ A : ChiralAtlas (fun z ↦ F (n + 1) s z - G (n + 1) s z),
        A.Dilation (-((n + 1 : ℕ) : ℝ) / 15) ∧
        ∀ p ∈ pairs (n + 1), ∀ y, y p.1 = y p.2 →
          (∀ q ∈ pairs (n + 1), y q.1 = y q.2 → q = p) →
          PairExpansion F G g s A.length p y) :
    ∀ k, Agree F G k := by
  apply correlations_unique_of_ramification F G base
  rintro (_ | n) hn ih s
  · omega
  obtain ⟨A, hd, hp⟩ := charts n hn s
  exact ⟨A, hd, fun p h y hy hu ↦ (hp p h y hy hu).ramified (ih n (Nat.lt_succ_self _)) hy⟩

end StatMech.ThreeState
