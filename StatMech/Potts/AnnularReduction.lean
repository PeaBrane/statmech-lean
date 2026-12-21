module

public import StatMech.Potts.AnnularScales
public import StatMech.Potts.DyadicFlood
public import StatMech.Potts.LocalBand
public import StatMech.Potts.LocalJoin

/-! From two fixed-shape free FK estimates to all annular comparisons.
The three short annuli yield the two local laws and their gluing cost.
The two strings of long annuli lie respectively below and above this scale. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
namespace StatMech.ThreeState.SquareBox
open Increasing Reveal

/-- A free square annulus and a disc arm. No coupling, stopping rule,
conditional arm ratios or prescribed circuits are assumed. -/
structure AnnularBounds (N : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  le_one : δ ≤ 1
  rings : ∀ᶠ m in atTop, FreeRings δ N m
  arm : ∀ n : ℕ, N ≤ n → ∀ᶠ m in atTop,
    δ ≤ event (shutLaw (beyond (4*(n : ℝ)) m)) ((cross ((n / 2 : ℕ) : ℝ) (4*n)).atBox m)

variable {δ u : ℝ} {N m n : ℕ}

namespace Increasing

theorem FreeRings.low {v : ℝ} (hf : FreeRings δ N m) (B : Band m v)
    (hn : N ≤ n) (hm : 2*n ≤ m) (hv : 2*(n : ℝ) ≤ 4*v) :
    δ ≤ event B.low (squareFlood (n : ℝ) (shellRadius n) m).success := by
  refine (hf n hn hm).trans (B.localFlood_le (Nat.le_add_right _ _)
    ((shellRadius_le _).trans hm) ?_)
  exact (shellRadius_sq n).trans ((sq_le_sq₀ (by positivity) (by linarith [B.pos])).mpr hv)

theorem FreeRings.localGluing (hf : FreeRings δ N m) (B : Band m (n : ℝ))
    (hd : 0 < δ) (hu : 0 < u) (hp : u ≤ ((n / 2 : ℕ) : ℝ))
    (hn : N ≤ n/2) (hm : 4*n ≤ m)
    (ha : δ ≤ event B.low ((cross ((n / 2 : ℕ) : ℝ) (4*n)).atBox m)) :
    ∃ L : LocalGluing m u (n : ℝ) (δ⁻¹ / δ^3), L.JoinsBands := by
  have hv := B.pos
  have hp' : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
  have hl := hf.low B hn (by omega) (by linarith)
  have hc := hf.low (n := n) B (by omega) (by omega) (by linarith)
  have hh := hf.low (n := 2*n) B (by omega) (by omega) (by push_cast; linarith)
  have hi : 2 * (shellRadius (n / 2) : ℝ)^2 ≤ (n : ℝ)^2 :=
    (shellRadius_sq _).trans ((sq_le_sq₀ (by positivity) hv.le).mpr hp')
  have ho : 2 * (shellRadius (2*n) : ℝ)^2 ≤ (4*(n : ℝ))^2 := by
    apply (shellRadius_sq _).trans
    push_cast
    exact le_of_eq (by ring)
  have hg := B.joinedBands_of_floods hu hp (by linarith) (by push_cast; linarith)
    hi ho hd hl hh ha
  let L := LocalGluing.of_stopped B hu (by linarith) _
    (squareFlood_middle B (shellRadius_sq n)) hd hc (joinedBands u n m)
    (joinedBands_mono _ _ _) (joinedBands_support _ _ _) (pow_pos hd 3) hg
  exact ⟨L, fun _ h ↦ h⟩

end Increasing

/-- Produce the comparison required by the plane arm argument, with no
numerical rate assumed for the outer target or the finite exhaustion. -/
theorem annularCuts_of_local (hd : 0 < δ) (hle : δ ≤ 1)
    (rings : ∀ᶠ m in atTop, FreeRings δ N m)
    (localCost : ∀ (u : ℝ) (n : ℕ), 0 < u → u ≤ ((n/2 : ℕ) : ℝ) → N ≤ n/2 →
      ∀ᶠ m in atTop, ∃ L : LocalGluing m u (n : ℝ) (δ⁻¹ / δ^3), L.JoinsBands) :
    AnnularCuts := by
  let C := 1 + (δ⁻¹ / δ^3)^2
  refine annularCuts_of_dyadic (N := N) hd hle (C := C) (by unfold C; positivity) ?_
  intro k hk u R S a n hu hu' ha hn hr hs
  have hpow : a ≤ 2^k*a := Nat.le_mul_of_pos_left _ (by positivity)
  have hhalf : a ≤ n/2 := by omega
  have hR : 2*((2^k*(4*n) : ℕ) : ℝ) ≤ R := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hr
  have hnr : (n : ℝ) ≤ R := by
    refine le_trans ?_ hr
    exact_mod_cast (show n ≤ 2 * (2^k*(4*n)) by
      have ht : 4*n ≤ 2^k*(4*n) := Nat.le_mul_of_pos_left _ (by positivity)
      omega)
  have hkn : 2*((2^k*a : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  have hp : u ≤ ((n/2 : ℕ) : ℝ) := hu'.trans (by exact_mod_cast hhalf)
  filter_upwards [rings, localCost u n hu hp (by omega), eventually_ge_atTop (2^k*(4*n)),
    eventually_ge_atTop (2^k*a)] with m hf hL hm hma
  obtain ⟨L, hj⟩ := hL
  have hcost : (1-δ)^k ≤ (1-δ)^k * C :=
    le_mul_of_one_le_right (pow_nonneg (sub_nonneg.mpr hle) _) (le_add_of_nonneg_right (sq_nonneg _))
  exact ⟨hf.bridge hu hu' ha hma hkn hnr hcost, hf.bridge hu hu' ha hma hkn (hnr.trans hs) hcost,
    hf.glued hd hle hk L hj (by push_cast; exact le_rfl) (by omega) hm hR hs
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (pow_nonneg (sub_nonneg.mpr hle) _))⟩

theorem AnnularBounds.cuts (h : AnnularBounds N δ) : AnnularCuts := by
  apply annularCuts_of_local h.pos h.le_one h.rings
  intro u n hu hp hn
  have hv : 0 < (n : ℝ) :=
    (hu.trans_le hp).trans_le (by exact_mod_cast (show n / 2 ≤ n by omega))
  filter_upwards [h.rings, h.arm n (by omega), eventually_ge_atTop (4*n)] with m hf hA hm
  exact hf.localGluing (Band.of_pos m hv) h.pos hu hp hn hm hA

end StatMech.ThreeState.SquareBox
