module

public import StatMech.CFT.Reflection.WordMaps
public import StatMech.CFT.Reflection.Pairs
public import StatMech.CFT.RadialCalculus

/-! # Charged spin states at the disk origin -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech.ThreeState.OS

variable (A : SquareBox.ArmInput) (G : GramSpace (gram A.F))

def originSite : DiskSites 1 := ⟨fun _ ↦ 0, Function.injective_of_subsingleton _, by simp⟩

def originSpin (a : Bool) : G.H := diskVec A G (fun _ ↦ a) originSite

/-- The geometric action is required at every word, including the empty word. -/
def OnWords (S : RadialGap.Spectrum G.H) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : DiskSites n) (r : ℝ),
    0 < r → r < 1 → S.D r (diskVec A G s x) = radVec A G s x r

/-- The reflected diagonal instance of the relative error in the charged cross estimate. -/
def ChargedCross (a : Bool) (η : ℝ) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : DiskSites n), (∑ i, clock (s i)) = clock a →
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (⟪diskVec A G s x, radVec A G s x r⟫_ℂ).re ≤ (1 + C * r ^ η) * r ^ (2 / 15 : ℝ) *
        ‖⟪originSpin A G a, diskVec A G s x⟫_ℂ‖ ^ 2

end StatMech.ThreeState.OS
