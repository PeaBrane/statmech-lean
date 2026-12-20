module

public import StatMech.CFT.Reflection.SpinWord
public import StatMech.CFT.Reflection.Thermal
import Mathlib.Tactic.FinCases

/-!
# Restriction of the full radial action to the centered pair sector

The empty word has scale one. For a two-site word the rescaling of its vacuum
coefficient exactly cancels the two primary factors. Density then identifies
the restriction with the dilation constructed using the pair estimate.
-/
public section
namespace StatMech.ThreeState.OS
open ThermalPair

variable (A : SquareBox.ArmInput) (G : GramSpace (gram A.F)) (S : RadialGap.Spectrum G.H)
  (h : OnWords A G S)

include h in
theorem word_vacuum (r : ℝ) (hr : 0 < r) (hr' : r < 1) : S.D r (Ω A G) = Ω A G := by
  have he : dilSites noSites r hr hr' = noSites := by
    apply Subtype.ext
    funext i
    exact Fin.elim0 i
  rw [Ω, h _ _ r hr hr', radVec_eq A G _ _ hr hr', he, pow_zero, Complex.ofReal_one, one_smul]

private theorem dil_good {x y : ℂ} (hxy : Good x y) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Good (r * x) (r * y) :=
  hxy.mul (Complex.ofReal_ne_zero.mpr hr.ne') (by simpa [abs_of_pos hr] using hr'.le)

include h in
theorem word_pair {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    S.D r (word A G x y) = (↑(r ^ (4 / 15 : ℝ)) : ℂ) • word A G (r * x) (r * y) := by
  obtain ⟨hx', hy', hn⟩ := dil_good ⟨hx, hy, hxy⟩ hr hr'
  have he : dilSites (sites ⟨(x,y), hx, hy, hxy⟩) r hr hr' =
      sites ⟨(r*x,r*y), hx', hy', hn⟩ := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  rw [word_eq A G hx hy hxy, word_eq A G hx' hy' hn, h _ _ r hr hr',
    radVec_eq A G _ _ hr hr', he, sq, ← Real.rpow_add hr]
  norm_num

/-- Intertwining with the canonical inclusion, for every centered pair state. -/
theorem word_restrict (I : SquareBox.ArmInput) (S : RadialGap.Spectrum I.reflectedSpace.H)
    (h : OnWords I I.reflectedSpace S) (hu : I.MixingData) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (w : I.PairHilbert) :
    S.D r (I.reflectedPairs.ι w) = I.reflectedPairs.ι ((I.pairSpectrum hu).D r w) := by
  have e : (S.D r).comp I.reflectedPairs.ι.toContinuousLinearMap =
      I.reflectedPairs.ι.toContinuousLinearMap.comp ((I.pairSpectrum hu).D r) := by
    apply ContinuousLinearMap.ext_on I.reflectedPairs.total
    rintro _ ⟨x, y, hx, hy, hxy, rfl⟩
    obtain ⟨hx', hy', hn⟩ := dil_good ⟨hx, hy, hxy⟩ hr hr'
    change S.D r (I.reflectedPairs.ι (I.centeredPair x y)) =
      I.reflectedPairs.ι (I.reflectedPairs.dilation I (I.upper_of_mixing hu) r (I.centeredPair x y))
    rw [I.reflectedPairs.dilation_pair I (I.upper_of_mixing hu) x y hx hy hxy r hr hr',
      map_smul, I.reflectedPairs.centered x y hx hy hxy,
      I.reflectedPairs.centered _ _ hx' hy' hn, map_sub, map_smul, smul_sub,
      smul_smul, ← Complex.ofReal_mul, vacuum_scaled x y hr]
    exact congrArg₂ (· - ·) (word_pair I I.reflectedSpace S h hx hy hxy r hr hr')
      (congrArg ((↑(vacuum x y) : ℂ) • ·) (word_vacuum I I.reflectedSpace S h r hr hr'))
  exact DFunLike.congr_fun e w

end StatMech.ThreeState.OS
