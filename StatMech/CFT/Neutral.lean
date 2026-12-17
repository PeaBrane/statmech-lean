module

public import StatMech.CFT.GaussJet
public import StatMech.CFT.Gram

/-!
# Resolving the neutral doublets

In the (0,z,1,∞) chart, interchanging the first two insertions replaces z by
z/(z-1). After removing the leading power, the external weights and the
change of separation contribute (1-z)^{-h} for intermediate weight h.
The sum and difference have different leading orders even though the
full-turn phases agree. The local calculation uses normalized functions
and does not identify them with a lattice limit.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech.ThreeState.FourSpin
open Channel

def flip (z : ℂ) := z / (z - 1)

theorem flip_zero : flip 0 = 0 := by simp [flip]

theorem flip_analytic : AnalyticAt ℂ flip 0 := by
  unfold flip
  fun_prop (disch := norm_num)

variable {f g : ℂ → ℂ} {p q r s t u : ℂ}

theorem Jet.flip (h : Jet f 1 p q r) :
    Jet (fun z ↦ f (FourSpin.flip z)) 1 (-p) (q - p) (2 * q - p - r) := by
  obtain ⟨R, hR, he⟩ := h
  have ha := hR.comp_of_eq flip_analytic flip_zero
  refine ⟨fun z ↦ -p / (1 - z) + q * (3 - 2 * z) / (1 - z)^2 +
    r * (-3 + 3*z - z^2) / (1 - z)^3 + (R ∘ FourSpin.flip) z / (1 - z)^4,
    ?_, ?_⟩
  · refine AnalyticAt.add (f := fun z : ℂ ↦ -p / (1 - z) + q * (3 - 2*z) / (1-z)^2 +
      r * (-3 + 3*z - z^2) / (1-z)^3) (g := (R ∘ FourSpin.flip) / fun z ↦ (1-z)^4)
      (by fun_prop (disch := norm_num)) (ha.div (by fun_prop) (by norm_num))
  have ht : Tendsto FourSpin.flip (𝓝 0) (𝓝 0) := by
    simpa only [flip_zero] using flip_analytic.continuousAt.tendsto
  filter_upwards [ht.eventually he, eventually_ne_nhds (zero_ne_one : (0 : ℂ) ≠ 1)] with z hz hn
  have hm : 1 - z ≠ 0 := sub_ne_zero.mpr hn.symm
  rw [hz, Function.comp_apply, FourSpin.flip, ← neg_sub 1 z]
  field_simp
  ring

def crossed (h : ℂ) (f : ℂ → ℂ) (z : ℂ) := (1 - z)^(-h) * f (flip z)

theorem Jet.crossed (hf : Jet f 1 p q r) (h : ℂ) :
    Jet (FourSpin.crossed h f) 1 (h - p) (q - p - h*p + h*(h+1)/2)
      (2*q - p - r + h*(q-p) - h*(h+1)*p/2 + h*(h+1)*(h+2)/6) := by
  unfold FourSpin.crossed
  convert (cpow_jet (-h)).mul hf.flip using 1 <;> ring

theorem Jet.split (hf : Jet f 1 p q r) (hg : Jet g 1 s t u) (ε : ℂ) :
    Jet (fun z ↦ (g z + ε * f z) / 2) ((1 + ε)/2) ((s + ε*p)/2)
      ((t + ε*q)/2) ((u + ε*r)/2) := by
  obtain ⟨R, hR, h⟩ := hf
  obtain ⟨S, hS, h'⟩ := hg
  refine ⟨fun z ↦ (S z + ε * R z)/2, by fun_prop, ?_⟩
  filter_upwards [h, h'] with z hz hz'
  rw [hz, hz']
  ring

def neutral (q : Channel) (h ε z : ℂ) :=
  (crossed h (residual q) z + ε * residual q z) / 2

theorem vacuum_even : Jet (neutral vacuum 0 1) 1 0 (1/90) (1/90) := by
  have h := residual_jet vacuum
  unfold neutral
  convert h.split (h.crossed 0) 1 using 1 <;>
    norm_num [neutral, r1, r2, r3, g1, g2, g3, a, b, c, exponent]

/-- Weight 3 first enters three levels above the identity. -/
theorem vacuum_odd : Jet (neutral vacuum 0 (-1)) 0 0 0 (1/2106) := by
  have h := residual_jet vacuum
  unfold neutral
  convert h.split (h.crossed 0) (-1) using 1 <;>
    norm_num [neutral, r1, r2, r3, g1, g2, g3, a, b, c, exponent]

theorem energy_even : Jet (neutral energy (2/5) 1) 1 (1/5) (49/450) (28/375) := by
  have h := residual_jet energy
  unfold neutral
  convert h.split (h.crossed (2/5)) 1 using 1 <;>
    norm_num [neutral, r1, r2, r3, g1, g2, g3, a, b, c, exponent]

/-- Weight 7/5 first enters one level above the energy field. -/
theorem energy_odd : Jet (neutral energy (2/5) (-1)) 0 (1/21) (1/30) (6172/240975) := by
  have h := residual_jet energy
  unfold neutral
  convert h.split (h.crossed (2/5)) (-1) using 1 <;>
    norm_num [neutral, r1, r2, r3, g1, g2, g3, a, b, c, exponent]

end StatMech.ThreeState.FourSpin
