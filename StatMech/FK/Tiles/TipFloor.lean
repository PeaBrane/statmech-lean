module

public import StatMech.FK.Tiles.TipPanel
import StatMech.FK.Tiles.ArcTips

/-!
# Local incidence on the banks of a slit tip

At a primal split corner each bank has a checker turn. Along the slit it either closes
against a prescribed cap or continues towards the tip in steps of two columns. Beyond
the last wall, the two turns meet across the gap.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.TipChart
open Diagram DiamondCover

variable {M r : ℕ} {D : Diagram M} {cap : Flag M → Flag M} {f : Flag M}

private def bank (f : Flag M) (s : Bool) (i : ℤ) : Flag M :=
  if s then opp (along f i) else along f i

private def row (s : Bool) : ℤ := if s then -1 else 0

private theorem bank_tile (f : Flag M) (s : Bool) (i : ℤ) :
    (bank f s i).1 = place f (i, row s) := by
  cases s <;> simp only [bank, row, Bool.false_eq_true, ite_false, ite_true]
  · rw [along_eq_lift]; rfl
  · rw [opp_along_eq_lift]; rfl

-- A checker turn crosses the free vertical side between the two tiles in the same row.
private def Turn (D : Diagram M) (σ : Tile M → Bool) (u v : Flag M) : Prop :=
  D.wall (pass σ u) = false ∧ opp (pass σ u) = pass σ v

private theorem bank_turn (hr : 8 ≤ r) (pan : Panel D f r) {he : Even M}
    (col : BankChart.Colours he f) (s : Bool) {j : ℤ} (hj : |j| < 2 * r)
    (hp : Primal (BankChart.parity he f) (j, 0)) :
    Turn D (checker he 0) (bank f s (j - 1)) (bank f s j) := by
  have step {t : ℤ × ℤ} {a b : Fin 4} (h : colour he (lift f t a) = 0) (e : a + 1 = b) :
      pass (checker he 0) (lift f t a) = lift f t b := by
    rw [← h, pass_checker]
    exact Prod.ext rfl ((show ∀ a b d : Fin 4, a + 1 = b → a + d + 1 + 1 = b + d + 1 by
      decide) a b f.2 e)
  have upper := (BankChart.floor_colour he f j).mp hp
  have lower : colour he (opp (along f j)) = 0 := by
    rw [colour_opp, colour_along]
    rwa [colour_along, Int.cast_sub, Int.cast_one, sub_eq_add_neg,
      show -(1 : ZMod 2) = 1 by decide, ← add_assoc] at upper
  have left : pass (checker he 0) (bank f s (j - 1)) = lift f (j - 1, row s) 0 := by
    cases s
    · change pass (checker he 0) (along f (j - 1)) = _
      rw [along_eq_lift] at upper ⊢
      exact step upper rfl
    have h : Primal (BankChart.parity he f) (j - 1, -1) := by
      simp only [Primal] at hp ⊢
      omega
    change pass (checker he 0) (opp (along f (j - 1))) = _
    rw [opp_along_eq_lift, ← step (b := 1) ((col _).mp h) rfl, pass_pass]
    rfl
  have across : opp (lift f (j - 1, row s) 0) = lift f (j, row s) 2 := by
    rw [opp_lift]
    exact congrArg₂ (lift f) (Prod.ext (by simp [dir]) (by simp [dir])) rfl
  unfold Turn
  rw [left, across]
  constructor
  · have bound : |j - 1| ≤ 2 * (r : ℤ) := by rw [abs_lt] at hj; rw [abs_le]; omega
    have hy : |row s| ≤ 2 * (r : ℤ) := by cases s <;> simp [row]; omega
    rw [← Bool.not_eq_true, pan (j - 1, row s) bound hy]
    simp
  cases s
  · have h : colour he (lift f (j, 0) 2) = 0 := by
      have shift : ∀ i : Fin 4, ((2 + i + 1).val : ZMod 2) = ((0 + i + 1).val : ZMod 2) := by
        decide
      simpa only [colour, lift, shift] using (col _).mp hp
    change lift f (j, 0) 2 = pass (checker he 0) (along f j)
    rw [along_eq_lift, ← step (b := 3) h rfl, pass_pass]
  change lift f (j, -1) 2 = pass (checker he 0) (opp (along f j))
  rw [opp_along_eq_lift] at lower ⊢
  exact (step lower rfl).symm

variable [NeZero M]

private theorem Turn.short {u v g : Flag M} {σ : Tile M → Bool} (h : Turn D σ u v)
    (hD : D.Regular r) (hc : D.Caps cap) (wu : D.wall u) (wv : D.wall v)
    (join : cap u = v) (hg : D.port cap σ g = D.port cap σ v) :
    g.1 = u.1 ∨ g.1 = v.1 := by
  obtain ⟨free, across⟩ := h
  have across' : opp (pass σ v) = pass σ u := by rw [← across, opp_opp]
  have free' : D.wall (pass σ v) = false := by rw [← across, hD.wall_opp, free]
  have back : cap v = u := by rw [← join, (hc.wall _ wu).2.1]
  have path := mem_loopOf.mp ((port_eq_iff hD.wall_opp hc).mp hg.symm)
  have orbit : g = u ∨ g = pass σ u ∨ g = pass σ v ∨ g = v := by
    clear hg
    induction path with
    | refl => exact .inr (.inr (.inr rfl))
    | @tail x y _ hxy ih =>
      change (y = pass σ x ∨ D.wall x = false ∧ y = opp x) ∨ D.wall x ∧ y = cap x at hxy
      rcases ih with rfl | rfl | rfl | rfl <;>
        simp only [wu, wv, free, free', pass_pass, across, across', join, back,
          Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, or_false] at hxy <;>
        rcases hxy with rfl | rfl <;> simp
  rcases orbit with rfl | rfl | rfl | rfl <;> simp [pass]

private theorem alternating (hD : D.Regular r) (ht : f ∈ D.tipEnds) (pan : Panel D f r)
    (s : Bool) (i : ℤ) (lo : -(2 * (r : ℤ)) ≤ i) (hi : i < 0) :
    D.wall (bank f s i) ∧ D.wall (bank f s (i + 1)) ∧
    D.high (bank f s i) ≠ D.high (bank f s (i + 1)) := by
  have he := (mem_filter.mp ht).2.2
  have wall (k : ℤ) (hk : i ≤ k) (hk' : k ≤ 0) : D.wall (along f k) := by
    rw [along_eq_lift]
    exact (pan (k, 0) (by simp only [abs_le]; omega) (by simp) 3).mpr ⟨hk', .inl ⟨rfl, rfl⟩⟩
  have wl := wall i le_rfl hi.le
  have wr := wall (i + 1) (by omega) (by omega)
  cases s <;> simp only [bank, Bool.false_eq_true, ite_false, ite_true, hD.wall_opp, wl, wr,
    true_and]
  · intro eq
    have hm : D.Mark (along f i) := ⟨wl, by rw [along_add]; exact wr,
      by rw [along_add]; exact eq.symm⟩
    have e := hD.mark_tip _ hm (1 - i) (by omega) (by omega)
    rw [along_add, show i + (1 - i) = 1 by omega, he] at e
    contradiction
  intro eq
  have hm : D.Mark (opp (along f (i + 1))) := by
    refine ⟨by rw [hD.wall_opp]; exact wr, ?_, ?_⟩
    · rw [along_opp_along, add_sub_cancel_right, hD.wall_opp]
      exact wl
    · rw [along_opp_along, add_sub_cancel_right]
      exact eq
  have e := hD.mark_tip _ hm i (by omega) (by omega)
  rw [along_opp_along, show i + 1 - i = 1 by omega, hD.wall_opp, he] at e
  contradiction

-- Increasing the column follows the upper bank and runs backwards on the lower bank.
omit [NeZero M] in
private theorem pair_cap (hc : D.Caps cap) (s : Bool) (i : ℤ)
    (wl : D.wall (bank f s i)) (wr : D.wall (bank f s (i + 1)))
    (hl : D.high (bank f s i) ≠ s) (hr : D.high (bank f s (i + 1)) = s) :
    cap (bank f s i) = bank f s (i + 1) := by
  cases s <;> simp only [bank, Bool.false_eq_true, ite_false, ite_true] at *
  · have e := hc.next _ wl (by simpa using hl)
    rw [along_add] at e
    exact e wr hr
  have e := hc.next _ wr hr
  rw [along_opp_along, add_sub_cancel_right] at e
  rw [← e wl (by simpa using hl), (hc.wall _ wr).2.1]

-- On the long sector the cap and the next checker turn advance two columns.
private theorem wire (hr : 8 ≤ r) (hD : D.Regular r) (ht : f ∈ D.tipEnds)
    (hc : D.Caps cap) (pan : Panel D f r)
    (s : Bool) (j : ℤ) (lo : -(2 * (r : ℤ)) < j) (hi : j ≤ 0)
    (hp : Primal (BankChart.parity hD.even f) (j, 0)) (hh : D.high (bank f s j) ≠ s) :
    D.port cap (checker hD.even 0) (bank f s j) = hub D cap hD.even f := by
  have aux (n : ℕ) (i : ℤ) (hn : i.natAbs < n) (hl : -(2 * (r : ℤ)) < i)
      (hu : i ≤ 0) (h : Primal (BankChart.parity hD.even f) (i, 0))
      (k : D.high (bank f s i) ≠ s) :
      D.port cap (checker hD.even 0) (bank f s i) = hub D cap hD.even f := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      by_cases h₀ : i = 0
      · subst i
        obtain ⟨hw, he⟩ := (mem_filter.mp ht).2
        have same := (hD.tip f hw (.inl he)).2
        cases s <;> simp [bank, along_zero, same] at k <;> simp [bank, along_zero, hub, k]
      obtain ⟨wl, wr, ne⟩ := alternating hD ht pan s i hl.le (by omega)
      have eq : D.high (bank f s (i + 1)) = s :=
        (show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide) _ _ _ ne k
      have join := pair_cap hc s i wl wr k eq
      have h' : Primal (BankChart.parity hD.even f) (i + 2, 0) := by
        simp only [Primal] at h ⊢
        omega
      have turn : D.port cap (checker hD.even 0) (bank f s (i + 2 - 1)) =
          D.port cap (checker hD.even 0) (bank f s (i + 2)) := by
        obtain ⟨up, down⟩ := pan.bank_ports hD hc (by rw [abs_lt]; omega) h'
        cases s
        · exact up
        · exact down.symm
      rw [show i + 2 - 1 = i + 1 by omega] at turn
      refine (port_eq hD.wall_opp hc (.inr ⟨wl, join.symm⟩)).trans (turn.trans ?_)
      by_cases h₁ : i = -1
      · rw [show i + 2 = 1 by omega] at h' ⊢
        simpa [vertex, Split, bank] using pan.first_hub hD hc h' s
      have ne' := (alternating hD ht pan s (i + 1) (by omega) (by omega)).2.2
      rw [show i + 1 + 1 = i + 2 by omega, eq] at ne'
      exact ih _ (by omega) (by omega) (by omega) h' ne'.symm
  exact aux _ j (Nat.lt_succ_self _) lo hi hp hh

/-- Every split corner away from the common tip wire has only the two local incident
tiles of its own bank. Both sectors in the first free column belong to the wire. -/
theorem tip_floor (hr : 8 ≤ r) (hD : D.Regular r) (ht : f ∈ D.tipEnds) (hc : D.Caps cap)
    (pan : Panel D f r) (col : BankChart.Colours hD.even f) (p : Corner)
    (hp : Core r (BankChart.parity hD.even f) p) (hs : Split p.1)
    (hz : vertex D cap hD.even f p ≠ hub D cap hD.even f) :
    Incident (D.network cap (checker hD.even 0)) f (BankChart.parity hD.even f) r
      (vertex D cap hD.even f) p := by
  obtain ⟨⟨j, y⟩, s⟩ := p
  change y = 0 ∧ j ≤ 1 at hs
  obtain ⟨rfl, hi⟩ := hs
  have hj := (max_lt_iff.mp hp.2.2).1
  change |j| < 2 * (r : ℤ) - 1 at hj
  have lo := abs_lt.mp hj
  have primal : Primal (BankChart.parity hD.even f) (j, 0) := hp.1
  have vtx : vertex D cap hD.even f ((j, 0), s) =
      D.port cap (checker hD.even 0) (bank f s j) := by simp [vertex, Split, hi, bank]
  have hj₀ : j ≤ 0 := by
    by_contra! h
    obtain rfl : j = 1 := by omega
    exact hz (pan.first_hub hD hc primal s)
  rw [vtx] at hz
  have high : D.high (bank f s j) = s := by
    by_contra h
    exact hz (wire hr hD ht hc pan s j (by omega) hj₀ primal h)
  have adj := alternating hD ht pan s (j - 1) (by omega) (by omega)
  rw [sub_add_cancel] at adj
  obtain ⟨wl, wr, ne⟩ := adj
  have join := pair_cap hc s (j - 1) wl (by rw [sub_add_cancel]; exact wr)
    (ne.trans_eq high) (by rw [sub_add_cancel]; exact high)
  rw [sub_add_cancel] at join
  have turn := bank_turn hr pan col s (by omega) primal
  intro e he
  obtain ⟨a, ha⟩ : ∃ a, D.port cap (checker hD.even 0) (e, a) =
      vertex D cap hD.even f ((j, 0), s) :=
    he.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨2, h⟩)
  rw [vtx] at ha
  have loc := turn.short hD hc wl wr join ha
  rw [bank_tile, bank_tile] at loc
  have hy : |row s| < 2 * (r : ℤ) := by cases s <;> simp [row] <;> omega
  rcases loc with h | h
  · refine ⟨(j - 1, row s), ⟨by rw [abs_lt]; omega, hy⟩, h, .inr ?_⟩
    have a₀ : ¬Primal (BankChart.parity hD.even f) (j - 1, 0) := by
      simp only [Primal] at primal ⊢
      omega
    have a₁ : Primal (BankChart.parity hD.even f) (j - 1, -1) := by
      simp only [Primal] at primal ⊢
      omega
    cases s <;> simp [east, BankChart.east, row, a₀, a₁, side, Split, hi]
  refine ⟨(j, row s), ⟨by rw [abs_lt]; omega, hy⟩, h, .inl ?_⟩
  have a₁ : ¬Primal (BankChart.parity hD.even f) (j, -1) := by
    simp only [Primal] at primal ⊢
    omega
  cases s <;> simp [west, BankChart.west, row, primal, a₁, side, Split, hi]

end StatMech.Tiles.TipChart
