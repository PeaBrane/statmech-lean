module

public import StatMech.FK.Tiles.BankChart
import Mathlib.Tactic.FinCases

/-!
# Positive-height corners in the bank chart

At a primal corner above the wall, the four checker turns and their opposites stay
inside the panel. A cap cannot enter this orbit, even one lattice step above the wall.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.BankChart
open Diagram DiamondCover

variable {M r : ℕ} {b : ZMod 2} {p : ℤ × ℤ}

/-- Index each touching tile by the side where the checker turn starts. -/
def arcTile (p : ℤ × ℤ) : Fin 4 → ℤ × ℤ :=
  ![(p.1 - 1, p.2 - 1), (p.1, p.2 - 1), p, (p.1 - 1, p.2)]

/-- Incoming flag of the corresponding checker turn. -/
def arcIn (f : Flag M) (p : ℤ × ℤ) (i : Fin 4) : Flag M :=
  lift f (arcTile p i) i

theorem pass_arcIn (he : Even M) (f : Flag M) (p : ℤ × ℤ) (i : Fin 4) :
    pass (checker he (colour he (arcIn f p i))) (arcIn f p i) =
      opp (arcIn f p (i + 3)) := by
  have step : arcTile p (i + 3) + dir (i + 3) = arcTile p i := by
    fin_cases i <;> apply Prod.ext <;> simp [arcTile, dir] <;> omega
  rw [pass_checker, arcIn, arcIn, opp_lift, step]
  have shift : ∀ i c : Fin 4, i + c + 1 + 1 = i + 3 + 2 + c + 1 := by decide
  exact Prod.ext rfl (shift i f.2)

private theorem arc_strip (hp : Core r b p) (hy : 0 < p.2) (i : Fin 4) :
    Strip r (arcTile p i) := by
  simp only [Core, radius, max_lt_iff, abs_lt] at hp
  fin_cases i <;> simp [Strip, arcTile] <;> omega

theorem arc_side (hp : Primal b p) (i : Fin 4) :
    west b (arcTile p i) = p ∨ east b (arcTile p i) = p := by
  fin_cases i
  · right
    have h : Primal b (p.1 - 1, p.2 - 1) := by
      simp only [Primal] at hp ⊢
      omega
    simp [east, arcTile, h]
  · left
    have h : ¬Primal b (p.1, p.2 - 1) := by
      simp only [Primal] at hp ⊢
      omega
    simp [west, arcTile, h]
  · exact .inl (ite_eq_left hp)
  · right
    have h : ¬Primal b (p.1 - 1, p.2) := by
      simp only [Primal] at hp ⊢
      omega
    simp [east, arcTile, h]

theorem west_zero {f : Flag M} {he : Even M} (col : Colours he f)
    (hp : Primal (parity he f) p) : colour he (lift f p 2) = 0 := by
  have shift : ∀ i : Fin 4, ((2 + i + 1).val : ZMod 2) = ((0 + i + 1).val : ZMod 2) := by
    decide
  simpa only [colour, lift, shift] using (col p).mp hp

theorem arc_zero {f : Flag M} {he : Even M} (col : Colours he f)
    (hp : Primal (parity he f) p) (i : Fin 4) : colour he (arcIn f p i) = 0 := by
  have step (j : Fin 4) : colour he (arcIn f p j) = colour he (arcIn f p (j + 3)) := by
    have e := congrArg (colour he) (pass_arcIn he f p j)
    rwa [colour_pass, colour_opp, add_left_inj] at e
  have h₂ : colour he (arcIn f p 2) = 0 := west_zero col hp
  fin_cases i
  · exact (step 0).trans ((step 3).trans h₂)
  · exact (step 2).symm.trans h₂
  · exact h₂
  · exact (step 3).trans h₂

variable [NeZero M] {D : Diagram M} {cap : Flag M → Flag M} {f : Flag M}

/-- With the four incident turns free of walls, the checker component cannot
leave these four tiles, regardless of the remaining wiring. -/
theorem arc_orbit_free (hD : D.Regular r) (hc : D.Caps cap) (col : Colours hD.even f)
    (hp : Primal (parity hD.even f) p) (free : ∀ i, ¬D.wall (arcIn f p i))
    {g : Flag M} (hg : D.port cap (checker hD.even 0) g = vertex D cap hD.even f p) :
    ∃ i, g = arcIn f p i ∨ g = pass (checker hD.even 0) (arcIn f p i) := by
  let σ := checker hD.even 0
  have turn (i : Fin 4) : pass σ (arcIn f p i) = opp (arcIn f p (i + 3)) := by
    simpa only [σ, arc_zero col hp i] using pass_arcIn hD.even f p i
  have hm := mem_loopOf.mp ((port_eq_iff hD.wall_opp hc).mp hg.symm)
  clear hg
  induction hm with
  | refl => exact ⟨2, .inl rfl⟩
  | @tail g g' _ link ih =>
    rcases link with (e | ⟨-, rfl⟩) | ⟨hw, -⟩
    · change g' = pass σ g at e
      subst g'
      obtain ⟨i, rfl | rfl⟩ := ih
      · exact ⟨i, .inr rfl⟩
      · exact ⟨i, .inl (pass_pass σ _)⟩
    · obtain ⟨i, rfl | rfl⟩ := ih
      · have back : ∀ i : Fin 4, i + 1 + 3 = i := by decide
        exact ⟨i + 1, .inr (by rw [turn, back])⟩
      · exact ⟨i + 3, .inl (by rw [turn, opp_opp])⟩
    · obtain ⟨i, rfl | rfl⟩ := ih
      · exact (free i hw).elim
      · rw [turn, hD.wall_opp] at hw
        exact (free _ hw).elim

private theorem arc_orbit (hD : D.Regular r) (hc : D.Caps cap) (pan : Panel D f r)
    (col : Colours hD.even f) (hp : Core r (parity hD.even f) p) (hy : 0 < p.2)
    {g : Flag M} (hg : D.port cap (checker hD.even 0) g = vertex D cap hD.even f p) :
    ∃ i, g = arcIn f p i ∨ g = pass (checker hD.even 0) (arcIn f p i) := by
  have free (i : Fin 4) : ¬D.wall (arcIn f p i) := by
    obtain ⟨hl, hu, hn, ht⟩ := arc_strip hp hy i
    intro hw
    obtain ⟨h, rfl⟩ := (pan _ (abs_le.mpr ⟨hl, hu.le⟩) hn ht.le i).mp hw
    exact hy.ne' h
  exact arc_orbit_free hD hc col hp.1 free hg

-- Keep the scale and mark in the chart interface. Their role here is to supply the panel.
set_option linter.unusedVariables false in
/-- A positive-height core vertex sees only its four incident tiles and represents
no other core vertex, including on the floor. -/
theorem mark_interior (hr : 8 ≤ r) (hD : D.Regular r) (hf : D.Mark f) (hc : D.Caps cap)
    (pan : Panel D f r) (col : Colours hD.even f) (p : ℤ × ℤ)
    (hp : Core r (parity hD.even f) p) (hy : 0 < p.2) :
    Incident (D.network cap (checker hD.even 0)) f (parity hD.even f) r
      (vertex D cap hD.even f) p ∧
    ∀ q, Core r (parity hD.even f) q →
      vertex D cap hD.even f p = vertex D cap hD.even f q → p = q := by
  constructor
  · intro e he
    obtain ⟨a, ha⟩ : ∃ a, D.port cap (checker hD.even 0) (e, a) = vertex D cap hD.even f p :=
      he.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨2, h⟩)
    obtain ⟨i, hi⟩ := arc_orbit hD hc pan col hp hy ha
    refine ⟨arcTile p i, arc_strip hp hy i, ?_, arc_side hp.1 i⟩
    rcases hi with h | h <;> exact congrArg Prod.fst h
  intro q hq eq
  obtain ⟨i, hi | hi⟩ := arc_orbit hD hc pan col hp hy eq.symm
  · have side : (2 : Fin 4) = i := by simpa [arcIn, lift] using congrArg Prod.snd hi
    subst i
    have size := hD.size
    simp only [Core, radius, max_lt_iff, abs_lt] at hp hq
    exact place_inj (congrArg Prod.fst hi.symm) (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
  · have clash := congrArg (colour hD.even) hi
    rw [west_zero col hq.1, colour_pass, arc_zero col hp.1, zero_add] at clash
    exact (zero_ne_one clash).elim

end StatMech.Tiles.BankChart
