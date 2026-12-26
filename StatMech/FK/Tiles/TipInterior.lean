module

public import StatMech.FK.Tiles.TipChart
import StatMech.FK.Tiles.BankEndpoints
import StatMech.FK.Tiles.BankInterior
import Mathlib.Tactic.FinCases

/-!
# Interior corners at a slit tip

Away from the split, all four checker arcs at a primal corner are free of walls.
Each bank representative also has an incoming flag, so equality with an interior
loop would force equality of the two primal corners in the lifted square.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.TipChart
open Diagram DiamondCover
open BankChart (arcTile arcIn)

variable {M r : ℕ} {b : ZMod 2} {p q : Corner}

private theorem arc_strip (hp : Core r b p) (i : Fin 4) : Strip r (arcTile p.1 i) := by
  have h := hp.2.2
  simp only [radius, max_lt_iff, abs_lt] at h
  fin_cases i <;> simp [Strip, arcTile, abs_lt] <;> omega

private theorem unsplit (hp : Core r b p) (hy : ¬ Split p.1) : p.2 = false :=
  Bool.eq_false_iff.mpr (mt hp.2.1 hy)

private theorem arc_side (hp : Core r b p) (hy : ¬ Split p.1) (i : Fin 4) :
    west b (arcTile p.1 i) = p ∨ east b (arcTile p.1 i) = p := by
  have hs (t : ℤ × ℤ) : side t p.1 = p := Prod.ext rfl (by simp [side, hy, unsplit hp hy])
  rcases BankChart.arc_side hp.1 i with h | h
  · left
    rw [west, h, hs]
  · right
    rw [east, h, hs]

variable {D : Diagram M} {cap : Flag M → Flag M} {f : Flag M}

private theorem arc_free (pan : Panel D f r) (hp : Core r b p) (hy : ¬ Split p.1)
    (i : Fin 4) : ¬ D.wall (arcIn f p.1 i) := by
  obtain ⟨hx, hv⟩ := arc_strip hp i
  intro hw
  obtain ⟨hl, ⟨he, rfl⟩ | ⟨he, rfl⟩⟩ := (pan _ hx.le hv.le i).mp hw <;>
    apply hy <;> simp [arcTile, Split] at hl he ⊢ <;> omega

private theorem arc_inj (hD : D.Regular r) (hp : Core r b p) (hq : Core r b q)
    {i j : Fin 4} (h : arcIn f p.1 i = arcIn f q.1 j) : p.1 = q.1 := by
  have hs := hD.size
  have h₁ := arc_strip hp i
  have h₂ := arc_strip hq j
  simp only [Strip, abs_lt] at h₁ h₂
  unfold arcIn at h
  obtain ⟨ht, hij⟩ := lift_inj h (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
  subst j
  fin_cases i <;> simpa [arcTile, Prod.ext_iff] using ht

variable [NeZero M]

-- The lower bank uses the incoming north flag directly. The upper bank uses
-- the outgoing south flag on the same turn as the incoming west flag.
private theorem vertex_arc (hD : D.Regular r) (hc : D.Caps cap)
    (col : BankChart.Colours hD.even f) (hq : Core r (BankChart.parity hD.even f) q) :
    ∃ j, vertex D cap hD.even f q = D.port cap (checker hD.even 0) (arcIn f q.1 j) := by
  by_cases hs : Split q.1
  · rcases q with ⟨⟨x, y⟩, a⟩
    have hy : y = 0 := hs.1
    subst y
    rw [vertex, ite_eq_left hs]
    cases a
    · refine ⟨2, ?_⟩
      change D.port cap _ (along f x) = D.port cap _ (lift f (x, 0) 2)
      rw [along_eq_lift, BankChart.west_turn hD hc col, ite_eq_left hq.1]
    · refine ⟨1, ?_⟩
      change D.port cap _ (opp (along f x)) = D.port cap _ (lift f (x, -1) 1)
      rw [opp_along_eq_lift]
  rw [vertex, ite_eq_right hs]
  exact ⟨2, rfl⟩

-- The scale and tip hypotheses are used in obtaining the panel.
set_option linter.unusedVariables false in
/-- A nonsplit core corner sees only its four touching tiles and shares its
checker loop with no other core corner, including either bank of the slit. -/
theorem tip_interior (hr : 8 ≤ r) (hD : D.Regular r) (ht : f ∈ D.tipEnds) (hc : D.Caps cap)
    (pan : Panel D f r) (col : BankChart.Colours hD.even f) (p : Corner)
    (hp : Core r (BankChart.parity hD.even f) p) (hy : ¬ Split p.1) :
    Incident (D.network cap (checker hD.even 0)) f (BankChart.parity hD.even f) r
      (vertex D cap hD.even f) p ∧
    ∀ q, Core r (BankChart.parity hD.even f) q →
      vertex D cap hD.even f p = vertex D cap hD.even f q → p = q := by
  have orbit {g : Flag M} (hg : D.port cap (checker hD.even 0) g = vertex D cap hD.even f p) :
      ∃ i, g = arcIn f p.1 i ∨ g = pass (checker hD.even 0) (arcIn f p.1 i) := by
    rw [vertex, ite_eq_right hy] at hg
    exact BankChart.arc_orbit_free hD hc col hp.1 (arc_free pan hp hy) hg
  constructor
  · intro e he
    obtain ⟨a, ha⟩ : ∃ a, D.port cap (checker hD.even 0) (e, a) = vertex D cap hD.even f p :=
      he.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨2, h⟩)
    obtain ⟨i, hi⟩ := orbit ha
    refine ⟨arcTile p.1 i, arc_strip hp i, ?_, arc_side hp hy i⟩
    rcases hi with h | h <;> exact congrArg Prod.fst h
  intro q hq eq
  obtain ⟨j, hj⟩ := vertex_arc hD hc col hq
  obtain ⟨i, hi | hi⟩ := orbit (eq.trans hj).symm
  · have e := arc_inj hD hp hq hi.symm
    have hq' : ¬ Split q.1 := by rwa [← e]
    exact Prod.ext e ((unsplit hp hy).trans (unsplit hq hq').symm)
  have clash := congrArg (colour hD.even) hi
  rw [BankChart.arc_zero col hq.1, colour_pass, BankChart.arc_zero col hp.1, zero_add] at clash
  exact (zero_ne_one clash).elim

end StatMech.Tiles.TipChart
