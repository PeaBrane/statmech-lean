module

public import StatMech.FK.Tiles.ScreenFibre
public import StatMech.FK.Tiles.ScreenCluster
public import StatMech.FK.Tiles.ScreenMass
public import StatMech.FK.Tiles.CollarCorners
import StatMech.Potts.Association

/-!
# From a screening probability to the collar estimate

We test screening only when every bond of both prescribed blocks is open.
The graph used to test connectivity may differ from the graph carrying
the FK mass. This matters at a wired bank common to the two blocks.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles
namespace Occupation

variable {E V : Type} [Fintype E] [DecidableEq E] {w : Finset E → ℝ}
  {I O : Finset E} {key : Finset E → Finset E} {good : Finset E → Prop} {C : ℝ}

/-- In unnormalized form the good event has conditional probability at
least 1/C, given that both prescribed blocks are open. -/
def ScreenBound (w : Finset E → ℝ) (I O : Finset E) (good : Finset E → Prop)
    (C : ℝ) : Prop :=
  table w I O univ univ ≤ C * ∑ A ∈ (cell I O univ univ).filter good, w A

theorem corners_of_screen (pos : ∀ A, 0 < w A)
    (lat : ∀ A B, w A * w B ≤ w (A ∩ B) * w (A ∪ B))
    (sp : Split w I O key good) (hc : 0 ≤ C) (h : ScreenBound w I O good C) :
    Corners (table w I O) C := by
  have bound := sum_le_sum (s := univ) fun P _ ↦ screen_fiber pos lat sp P
  rw [← sum_mul, ← sum_mul, sum_fiberwise, sum_fiberwise] at bound
  have nonneg : 0 ≤ table w I O ∅ ∅ := sum_nonneg fun A _ ↦ (pos A).le
  unfold Corners
  rw [mul_comm, mul_comm (table w I O ∅ univ)]
  refine (mul_le_mul_of_nonneg_right h nonneg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left bound hc

/-- The simplest case, when the mass and screening use exactly the same
network. If the tested blocks share a wired vertex this test cannot succeed. -/
theorem corners_of_fk_screen [Fintype V] (G : Network V E) (v : E → ℝ) (q : ℝ)
    (pos : ∀ A, 0 < G.fkMass v q A) (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q)
    (hc : 0 ≤ C) (h : ScreenBound (G.fkMass v q) I O (screened G I O) C) :
    Corners (table (G.fkMass v q) I O) C :=
  corners_of_screen pos (G.fkMass_fkg hv hq)
    (split_of_cut G I O fun _ _ cut ↦ cut_factor v q cut) hc h

end Occupation

namespace Diagram
open Occupation

variable {M : ℕ} [NeZero M] {D : Diagram M} {lam L : ℝ}
  {cap : Flag M → Flag M} {r : ℕ}

/-- A site can choose its own screening test and retained cluster. The
weight throughout is that of the original checkerboard reference. -/
theorem Regular.collar_of_screen (reg : D.Regular r) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (test : ∀ i ∈ D.sites,
      let w := (D.network cap (checker reg.even 0)).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2)
      ∃ key good, Split w (D.siteSupport r i) (siteBox r i)ᶜ key good ∧
        ScreenBound w (D.siteSupport r i) (siteBox r i)ᶜ good (exp L)) :
    ∀ i ∈ D.sites, D.TraceBound lam cap (checker reg.even 0) (siteBox r i)ᶜ
      (D.siteFactor lam r i) (exp L * D.bondMean lam cap (checker reg.even 0)
        (D.siteFactor lam r i)) := by
  apply reg.collar_of_corners h₀ h₁
  intro i hi
  obtain ⟨key, good, sp, h⟩ := test i hi
  have hd : 1 ≤ 2 * cos lam := by
    have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
    rw [cos_pi_div_three] at hc
    linarith
  refine corners_of_screen ?_ ?_ sp (exp_pos _).le h
  · intro A
    simpa [fkSum] using D.fkSum_one_pos cap (checker reg.even 0) h₀ h₁ {A} (singleton_nonempty A)
  exact (D.network cap _).fkMass_fkg (fun _ ↦ zero_le_one.trans hd) (one_le_pow₀ hd)

end Diagram
end StatMech.Tiles
