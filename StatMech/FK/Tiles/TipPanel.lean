module

public import StatMech.FK.Tiles.TipChart
import StatMech.FK.Tiles.ArcStrings

/-!
# The wall and checker turns at a slit tip

The two signed rows of the wall stop at column zero. At a primal corner the
checker crosses the vertical tile side on each bank. At column one the open
gap joins those two turns, whichever bank carries the unpaired flag.
-/

@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tiles.TipChart
open Diagram DiamondCover

variable {M r : ℕ} [NeZero M] {D : Diagram M} {f : Flag M} {cap : Flag M → Flag M}

private theorem wall_axis (hr : 8 ≤ r) (hD : D.Regular r) (ht : f ∈ D.tipEnds)
    {x : ℤ} (hx : |x| ≤ 2 * r) : D.wall (along f x) ↔ x ≤ 0 := by
  obtain ⟨hw, he⟩ := (mem_filter.mp ht).2
  rw [abs_le] at hx
  constructor
  · intro h
    by_contra! hpos
    have gap := hD.gap f hw 1 (by simp) he x.toNat (by omega) (by omega)
    rw [one_mul, Int.toNat_of_nonneg hpos.le, h] at gap
    contradiction
  intro h
  have back := (hD.long f hw).resolve_left fun forward ↦ by
    have := forward 1 (by omega)
    simp [he] at this
  have := back (-x).toNat (by omega)
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ -x), neg_neg] at this

/-- The only wall in the closed square of radius `2 * r` is the slit ending at `f`.
Its two flags are on the bottom of row zero and the top of row minus one. -/
theorem tip_panel (hr : 8 ≤ r) (hD : D.Regular r) (ht : f ∈ D.tipEnds) : Panel D f r := by
  rintro ⟨x, y⟩ hx hy a
  have axis := wall_axis hr hD ht hx
  simp only [abs_le] at hx hy ⊢
  constructor
  · intro hw
    have hn : Near (4 * r) f.1 (place f (x, y)) := by
      rw [← show place f (0, 0) = f.1 from congrArg Prod.fst (lift_zero f)]
      exact near_place (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    have hM := hD.size
    obtain ⟨k, hk, h⟩ := hD.straight f (lift f (x, y) a) (mem_filter.mp ht).2.1 hw hn
    rw [abs_le] at hk
    rcases h with h | h
    · rw [along_eq_lift] at h
      obtain ⟨e, ha⟩ := lift_inj h (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
      have ek : k = x := (congrArg Prod.fst e).symm
      rw [h, ← along_eq_lift, ek] at hw
      exact ⟨axis.mp hw, .inl ⟨congrArg Prod.snd e, ha⟩⟩
    rw [opp_along_eq_lift] at h
    obtain ⟨e, ha⟩ := lift_inj h (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
    have ek : k = x := (congrArg Prod.fst e).symm
    rw [h, ← opp_along_eq_lift, hD.wall_opp, ek] at hw
    exact ⟨axis.mp hw, .inr ⟨congrArg Prod.snd e, ha⟩⟩
  rintro ⟨hx', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [← along_eq_lift]
    exact axis.mpr hx'
  rw [← opp_along_eq_lift, hD.wall_opp]
  exact axis.mpr hx'

private theorem checker_turn (hD : D.Regular r) (hc : D.Caps cap) {g : Flag M}
    (hg : colour hD.even g = 0) (hfree : D.wall (pass (checker hD.even 0) g) = false) :
    D.port cap (checker hD.even 0) g = D.port cap (checker hD.even 0) (along g 1) := by
  let σ := checker hD.even 0
  have step : opp (pass σ g) = stem g := by
    have turn : ∀ d : Fin 4, d + 1 + 2 = d + 3 := by decide
    simp [σ, ← hg, pass_checker, opp, stem, along, turn]
  have col : colour hD.even (stem g) = 0 := by
    rw [← step, colour_opp, colour_pass, hg]
    decide
  have next : pass σ (stem g) = along g 1 := by
    have h := pass_checker hD.even (stem g)
    rw [col] at h
    exact h.trans (Prod.ext rfl ((show ∀ d : Fin 4, d + 3 + 1 = d by decide) g.2))
  refine (port_pass hD.wall_opp hc σ g).trans ?_
  refine (port_eq hD.wall_opp hc (.inl (.inr ⟨hfree, step.symm⟩))).trans ?_
  rw [← next]
  exact port_pass hD.wall_opp hc σ _

/-- On each bank the two flags beside a primal corner have the same port.
The turn on the lower bank runs in the opposite direction. -/
theorem Panel.bank_ports (pan : Panel D f r) (hD : D.Regular r) (hc : D.Caps cap)
    {j : ℤ} (hj : |j| < 2 * r) (hp : Primal (BankChart.parity hD.even f) (j, 0)) :
    D.port cap (checker hD.even 0) (along f (j - 1)) =
      D.port cap (checker hD.even 0) (along f j) ∧
    D.port cap (checker hD.even 0) (opp (along f j)) =
      D.port cap (checker hD.even 0) (opp (along f (j - 1))) := by
  have hu := (BankChart.floor_colour hD.even f j).mp hp
  have hl : colour hD.even (opp (along f j)) = 0 := by
    rw [colour_opp, colour_along]
    rw [colour_along, Int.cast_sub, Int.cast_one, sub_eq_add_neg,
      show -(1 : ZMod 2) = 1 by decide, ← add_assoc] at hu
    exact hu
  rw [abs_lt] at hj
  constructor
  · have next : along (along f (j - 1)) 1 = along f j := by rw [along_add, sub_add_cancel]
    rw [← next]
    apply checker_turn hD hc hu
    have turn : pass (checker hD.even 0) (along f (j - 1)) = lift f (j - 1, 0) 0 := by
      rw [← hu, pass_checker, along_eq_lift]
      exact Prod.ext rfl ((show ∀ d : Fin 4, 3 + d + 1 + 1 = 0 + d + 1 by decide) f.2)
    rw [turn, ← Bool.not_eq_true, pan _ (by rw [abs_le]; omega) (by simp)]
    simp
  have next : along (opp (along f j)) 1 = opp (along f (j - 1)) := by
    rw [opp_along_eq_lift, along_lift_one, opp_along_eq_lift]
  rw [← next]
  apply checker_turn hD hc hl
  have turn : pass (checker hD.even 0) (opp (along f j)) = lift f (j, -1) 2 := by
    rw [← hl, pass_checker, opp_along_eq_lift]
    exact Prod.ext rfl ((show ∀ d : Fin 4, 1 + d + 1 + 1 = 2 + d + 1 by decide) f.2)
  rw [turn, ← Bool.not_eq_true, pan _ (by rw [abs_le]; omega) (by rw [abs_le]; omega)]
  simp

/-- The first free column joins the two sectors at the common wire. -/
theorem Panel.first_hub (pan : Panel D f r) (hD : D.Regular r) (hc : D.Caps cap)
    (hp : Primal (BankChart.parity hD.even f) (1, 0)) (lower : Bool) :
    vertex D cap hD.even f ((1, 0), lower) = hub D cap hD.even f := by
  have hr := hD.pos
  obtain ⟨hu, hl⟩ := pan.bank_ports hD hc (by rw [abs_lt]; omega) hp
  rw [sub_self, along_zero] at hu hl
  have free : D.wall (along f 1) = false := by
    rw [along_eq_lift, ← Bool.not_eq_true, pan _ (by rw [abs_le]; omega) (by simp)]
    simp
  have gap : D.port cap (checker hD.even 0) (along f 1) =
      D.port cap (checker hD.even 0) (opp (along f 1)) :=
    port_eq hD.wall_opp hc (.inl (.inr ⟨free, rfl⟩))
  cases lower <;> cases hh : D.high f <;> simp [vertex, Split, hub, hh, hu, gap, hl]

end StatMech.Tiles.TipChart
