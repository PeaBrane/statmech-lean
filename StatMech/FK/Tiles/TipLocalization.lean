module

public import StatMech.FK.Tiles.BankShells
public import StatMech.FK.Tiles.TagTransport
import StatMech.FK.Tiles.CollarBox

/-!
# Small strands around a slit tip

A strand ending on two different banks must cross an actual gap in the wall line.
The first missing wall edge fixes a unique tip. A dyadic square behind that tip
captures either endpoint at the appropriate scale. Counting on just one bank
leaves at most four exceptions per tip at the mesh scale.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {r : ℕ} {D : Diagram M} {σ : Tile M → Bool}
  {S : Finset (Flag M)} {f t : Flag M}

/-- A small arc around a tip crosses the line of the wall through an actual gap.
Its crossing lies within `r` longitudinal steps of both ends. -/
theorem SmallArc.visits_gap {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool} {n : ℕ} {k : ℤ}
    (h : D.SmallArc r σ f A d b n k) (he : A (n - 1) = (k, -1)) :
    ∃ x : ℤ, |x| < r ∧ |x - k| < r ∧ D.wall (along f x) = false ∧ along f x ∈ D.strand σ f := by
  have hn := h.runs.pos
  have hex : ∃ j, (A j).2 < 0 := ⟨n - 1, by simp [he]⟩
  have hb := Nat.find_min' hex (m := n - 1) (by simp [he])
  have hneg := Nat.find_spec hex
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    cases e : Nat.find hex with
    | zero => simp [e, h.start] at hneg
    | succ j => exact ⟨j, rfl⟩
  have hpos : 0 ≤ (A j).2 := le_of_not_gt (Nat.find_min hex (by omega))
  rw [hj] at hneg
  have hstep := (Prod.ext_iff.mp (h.lift.walk j).1).2
  simp only [Prod.snd_add] at hstep
  have hd : ex (b j) (d j) = 3 ∧ (A j).2 = 0 := by
    rcases dir_cases (ex (b j) (d j)) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨q, e⟩ <;>
      rw [e] at hstep <;> simp only at hstep <;> omega
  have hdist := (h.lift.window h.reg.size h.small (n := n)
    (fun l hl ↦ h.runs.mem_iff.2 ⟨l, hl, .inl rfl⟩) (i := n - 1) (j := j)
    (by omega) (by omega)).1
  rw [he] at hdist
  have ep : pass σ (run σ f j) = along f (A j).1 := by
    rw [h.lift.pass_eq, hd.1, along_eq_lift]
    exact congrArg (fun z ↦ Tiles.lift f z 3) (Prod.ext rfl hd.2)
  refine ⟨_, (h.window (j := j) (by omega)).1, hdist, ?_, ?_⟩
  · rw [← ep]
    exact h.runs.inner j (by omega)
  · exact h.runs.mem_iff.2 ⟨j, by omega, .inr ep.symm⟩

/-- The two wall flags on a small strand, in coordinates based at a single tip.
The arc traverses the gap edge at positive offset `c` and both endpoints belong
to the unbroken wall behind the tip. -/
structure TipCrossing (D : Diagram M) (r : ℕ) (S : Finset (Flag M)) (t : Flag M)
    (a b c : ℕ) : Prop where
  tip : t ∈ D.tipEnds
  solid : ∀ i : ℕ, i ≤ max a b → D.wall (along t (-i)) = true
  ends : ∀ g, g ∈ S ∧ D.wall g ↔ g = along t (-a) ∨ g = opp (along t (-b))
  pos : 0 < c
  size : max a b + c < r
  gap : D.wall (along t c) = false
  crosses : along t c ∈ S ∧ opp (along t c) ∈ S

private theorem solid_behind (hD : D.Regular r) (ht : t ∈ D.tipEnds) :
    ∀ i : ℕ, i ≤ 4 * r → D.wall (along t (-i)) = true := by
  obtain ⟨hw, he⟩ := (mem_filter.mp ht).2
  refine (hD.long t hw).resolve_left fun h ↦ ?_
  have hr := hD.pos
  have := h 1 (by omega)
  simp [he] at this

private theorem localize_forward (hD : D.Regular r) (hS : S ∈ D.strands σ) {x k : ℤ}
    (hf : f ∈ S) (hw : D.wall f) (hg : opp (along f k) ∈ S) (hk : D.wall (along f k))
    (he : ∀ g ∈ S, D.wall g → g = f ∨ g = opp (along f k))
    (hx : 0 < x) (hxr : x < r) (hkx : k < x) (hkr : x - k < r)
    (hwx : D.wall (along f x) = false) (hsx : along f x ∈ S) :
    ∃ t a b c, D.TipCrossing r S t a b c := by
  have hex : ∃ i : ℕ, D.wall (along f i) = false :=
    ⟨x.toNat, by rwa [Int.toNat_of_nonneg hx.le]⟩
  have hb := Nat.find_min' hex (m := x.toNat) (by rwa [Int.toNat_of_nonneg hx.le])
  have hg₀ := Nat.find_spec hex
  obtain ⟨a, ha⟩ : ∃ a, Nat.find hex = a + 1 := by
    cases e : Nat.find hex with
    | zero => simp [e, along_zero, hw] at hg₀
    | succ j => exact ⟨j, rfl⟩
  let t := along f a
  have ht : D.wall t := by simpa [t] using Nat.find_min hex (m := a) (by omega)
  have hfront : D.wall (along t 1) = false := by simpa [t, along_add, ha] using hg₀
  have hka : k ≤ a := by
    by_contra! h
    have h' := hD.gap t ht 1 (by simp) hfront (k - a).toNat (by omega) (by omega)
    rw [one_mul, Int.toNat_of_nonneg (by omega), show t = along f a from rfl, along_add,
      show (a : ℤ) + (k - a) = k by omega, hk] at h'
    contradiction
  let b := ((a : ℤ) - k).toNat
  let c := (x - a).toNat
  have eb : (b : ℤ) = a - k := Int.toNat_of_nonneg (by omega)
  have ec : (c : ℤ) = x - a := Int.toNat_of_nonneg (by omega)
  have e₁ : along t (-a) = f := by rw [show t = along f a from rfl, along_add,
    add_neg_cancel, along_zero]
  have e₂ : along t (-b) = along f k := by
    rw [show t = along f a from rfl, along_add, show (a : ℤ) + -b = k by omega]
  have e₃ : along t c = along f x := by
    rw [show t = along f a from rfl, along_add, show (a : ℤ) + c = x by omega]
  have htip : t ∈ D.tipEnds := mem_filter.mpr ⟨mem_univ _, ht, hfront⟩
  refine ⟨t, a, b, c, htip, fun i hi ↦ solid_behind hD htip i (by omega), ?_, by omega, by omega,
    by rwa [e₃], by rw [e₃]; exact ⟨hsx, opp_mem hS hsx hwx⟩⟩
  intro g
  rw [e₁, e₂]
  refine ⟨fun h ↦ he g h.1 h.2, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨hf, hw⟩
  · exact ⟨hg, by rw [hD.wall_opp, hk]⟩

/-- Every strand counted by `arcsAtTips` has two endpoints behind the same free tip
and crosses the wall line beyond it. This holds for every choice of switches. -/
theorem AtTip.localize (h : D.AtTip r S) (hD : D.Regular r) (hS : S ∈ D.strands σ) :
    ∃ t a b c, D.TipCrossing r S t a b c := by
  obtain ⟨hs, f, hf, g, hg, hw, hwg, hne⟩ := h
  obtain rfl := ((strand_eq_iff hD.wall_opp hS).mpr hf).symm
  have free : ∀ q ∈ D.strand σ f, D.source q = none := by
    intro q hq
    by_contra hh
    obtain ⟨i, j, hi, hj, e⟩ := hs q hq f hf
    have := (hD.source_far q f hh ⟨i, j, by omega, by omega, e⟩).1
    simp [hw] at this
  obtain ⟨A, d, b, n, k, p⟩ := exists_smallArc hD hw free hs
  have eg : g = pass σ (run σ f (n - 1)) :=
    ((p.runs.wall_iff hD.wall_opp hw hg).mp hwg).resolve_left fun e ↦
      hne (congrArg Prod.snd e.symm)
  obtain ⟨he, hd⟩ := p.last.resolve_left fun h' ↦ hne (by
    rw [eg, p.lift.pass_eq, h'.1, h'.2, ← along_eq_lift]; rfl)
  have ep : g = opp (along f k) := by
    rw [eg, p.lift.pass_eq, he, hd, opp_along_eq_lift]
  rw [ep] at hg
  have ends (q) (hq : q ∈ D.strand σ f) (hwq : D.wall q) : q = f ∨ q = opp (along f k) := by
    rw [← ep, eg]
    exact (p.runs.wall_iff hD.wall_opp hw hq).mp hwq
  obtain ⟨x, hx, hxk, hgap, hxS⟩ := p.visits_gap he
  rw [abs_lt] at hx hxk
  have outside : ¬((0 ≤ x ∧ x ≤ k) ∨ (k ≤ x ∧ x ≤ 0)) := fun h ↦ by
    rw [p.between h] at hgap
    contradiction
  by_cases hpos : 0 < x
  · exact localize_forward hD hS hf hw hg p.wall_last ends hpos hx.2 (by omega) hxk.2 hgap hxS
  have flip : opp (along (opp (along f k)) k) = f := by
    rw [along_opp_along, sub_self, along_zero, opp_opp]
  have swap : along (opp (along f k)) (k - x) = opp (along f x) := by
    rw [along_opp_along, sub_sub_cancel]
  refine localize_forward hD hS hg (by rw [hD.wall_opp, p.wall_last]) (k := k)
    (by rw [flip]; exact hf) (by rw [← hD.wall_opp, flip, hw]) ?_ (x := k - x)
    (by omega) (by omega) (by omega) (by omega) (by rw [swap, hD.wall_opp, hgap])
    (by rw [swap]; exact opp_mem hS hxS hgap)
  intro q hq hqw
  rw [flip]
  exact (ends q hq hqw).symm

variable {a b c : ℕ}

/-- In the tip frame every tile of the strand lies strictly within radius `r`.
The wall endpoint and the gap edge bound the longitudinal coordinate from opposite sides. -/
theorem TipCrossing.window (h : D.TipCrossing r S t a b c) (hD : D.Regular r)
    (hS : S ∈ D.strands σ) (hs : Small r S) {g : Flag M} (hg : g ∈ S) :
    ∃ x y : ℤ, |x| < r ∧ |y| < r ∧ g.1 = place t (x, y) := by
  obtain ⟨hl, hw⟩ := (h.ends _).mpr (.inl rfl)
  have eS := (strand_eq_iff hD.wall_opp hS).mpr hl
  obtain ⟨n, hn⟩ := exists_runs (σ := σ) hD.wall_opp (.inl hw)
  obtain ⟨A, d, e, L, hA, -⟩ := exists_lifted σ (along_eq_lift t (-a)).symm
  have mem (j) (hj : j < n) : run σ (along t (-a)) j ∈ S := by
    rw [← eS]
    exact hn.mem_iff.mpr ⟨j, hj, .inl rfl⟩
  rw [← eS] at hg
  obtain ⟨j, hj, hjg⟩ := hn.mem_iff.mp hg
  have left := L.window hD.size hs mem hn.pos hj
  rw [hA, abs_lt, abs_lt] at left
  obtain ⟨u, v, hu, hv, eq⟩ := hs _ h.crosses.1 _ (mem j hj)
  rw [L.fst_eq, along_eq_lift] at eq
  have hM := hD.size
  have hr := h.size
  have right := place_near (f := t) (A := (c, 0)) (A' := A j) eq hu hv
    (by rw [← le_sub_iff_add_le, abs_le]; omega)
    (by rw [← le_sub_iff_add_le, abs_le]; omega)
  simp only [abs_lt] at right
  refine ⟨(A j).1, (A j).2, by rw [abs_lt]; omega, by rw [abs_lt]; omega, ?_⟩
  rcases hjg with rfl | rfl <;> exact L.fst_eq j

private theorem tip_order {u : Flag M} {a' : ℕ} (hD : D.Regular r) (ht : t ∈ D.tipEnds)
    (hu : u ∈ D.tipEnds) (ha : a' < r) (he : along t (-a) = along u (-a')) : a' ≤ a := by
  by_contra! h
  have hx := solid_behind hD hu (a' - (a + 1)) (by omega)
  have hg := (mem_filter.mp ht).2.2
  rw [← show along (along t (-a)) ((a : ℤ) + 1) = along t 1 by
    rw [along_add, neg_add_cancel_left], he, along_add,
    show -(a' : ℤ) + (a + 1) = -((a' - (a + 1) : ℕ) : ℤ) by omega, hx] at hg
  contradiction

/-- The crossed gap need not be unique, but the tip is. -/
theorem TipCrossing.unique (h : D.TipCrossing r S t a b c) (hD : D.Regular r)
    {u : Flag M} {a' b' c' : ℕ} (h' : D.TipCrossing r S u a' b' c') : t = u := by
  have ha := h.size
  have ha' := h'.size
  rcases (h'.ends _).mp ((h.ends _).mpr (.inl rfl)) with he | he
  · have eq := Nat.le_antisymm (tip_order hD h'.tip h.tip (by omega) he.symm)
      (tip_order hD h.tip h'.tip (by omega) he)
    subst a'
    simpa [along_add, along_zero] using congrArg (fun f ↦ along f a) he
  have hx := solid_behind hD h'.tip (b' + a + 1) (by omega)
  have hg := (mem_filter.mp h.tip).2.2
  rw [← show along (along t (-a)) ((a : ℤ) + 1) = along t 1 by
    rw [along_add, neg_add_cancel_left], he, along_opp_along, hD.wall_opp,
    show -(b' : ℤ) - (a + 1) = -((b' + a + 1 : ℕ) : ℤ) by omega, hx] at hg
  contradiction

/-- All small strands assigned to one free tip, counted without multiplicity. -/
def tipStrands (D : Diagram M) (r : ℕ) (σ : Tile M → Bool) (t : Flag M) :
    Finset (Finset (Flag M)) :=
  (D.strands σ).filter fun S ↦ Small r S ∧ ∃ a b c, D.TipCrossing r S t a b c

/-- The aggregate exponent of the tip factor is exactly the sum of the individual counts. -/
theorem arcsAtTips_eq_sum (hD : D.Regular r) (σ : Tile M → Bool) :
    D.arcsAtTips r σ = ∑ t ∈ D.tipEnds, #(D.tipStrands r σ t) := by
  have e : (D.strands σ).filter (D.AtTip r) = D.tipEnds.biUnion (D.tipStrands r σ) := by
    ext S
    constructor
    · intro h
      obtain ⟨hS, ht⟩ := mem_filter.mp h
      obtain ⟨t, a, b, c, hc⟩ := ht.localize hD hS
      exact mem_biUnion.mpr ⟨t, hc.tip, mem_filter.mpr ⟨hS, ht.1, a, b, c, hc⟩⟩
    intro h
    obtain ⟨t, -, ht⟩ := mem_biUnion.mp h
    obtain ⟨hS, hs, a, b, c, hc⟩ := mem_filter.mp ht
    obtain ⟨hf, hwf⟩ := (hc.ends _).mpr (.inl rfl)
    obtain ⟨hg, hwg⟩ := (hc.ends _).mpr (.inr rfl)
    exact mem_filter.mpr ⟨hS, hs, _, hf, _, hg, hwf, hwg,
      (by decide : ∀ q : Fin 4, q ≠ q + 2) t.2⟩
  have count : D.arcsAtTips r σ = #{S ∈ D.strands σ | D.AtTip r S} :=
    congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
  rw [count, e]
  apply card_biUnion
  intro t _ u _ hne
  refine disjoint_left.mpr fun S ht hu ↦ ?_
  obtain ⟨-, -, _, _, _, hc⟩ := mem_filter.mp ht
  obtain ⟨-, -, _, _, _, hc'⟩ := mem_filter.mp hu
  exact hne (hc.unique hD hc')

/-! ### The part of the wall seen by a square behind a tip -/

omit [NeZero M] in
private theorem reverse_along (t : Flag M) (i : ℤ) : along (opp t) i = opp (along t (-i)) := by
  simpa [along_zero] using along_opp_along t 0 i

namespace BankShell

variable {j : ℕ} {g : Flag M}

/-- The enlarged square behind a tip sees just one solid wall. The bank of `opp t`
points away from the gap, so the coordinates in the collar are positive. -/
theorem tip_wall_iff (hD : D.Regular r) (ht : t ∈ D.tipEnds) (hj : j < Nat.log 2 r - 1)
    (hg : g.1 ∈ collar (opp t) j) :
    D.wall g ↔ ∃ k : ℤ, (scale j : ℤ) ≤ k ∧ k ≤ 11 * scale j ∧
      (g = along (opp t) k ∨ g = opp (along (opp t) k)) := by
  have hs := level_iff.mp hj
  constructor
  · intro hw
    have ht' : D.wall (opp t) := by rw [hD.wall_opp]; exact (mem_filter.mp ht).2.1
    obtain ⟨i, l, hi, hl, e⟩ := (annulus hD.size hj hg).1
    obtain ⟨k, hk, he⟩ := hD.straight _ _ ht' hw ⟨i, l, by omega, by omega, e⟩
    have bounds : (scale j : ℤ) ≤ k ∧ k ≤ 11 * scale j := by
      rcases he with rfl | rfl
      · rw [along_eq_lift] at hg
        exact longitudinal (f := opp t) (y := 0) hD.size hj hk (by simp) hg
      rw [opp_along_eq_lift] at hg
      exact longitudinal (f := opp t) (y := -1) hD.size hj hk (by simp) hg
    exact ⟨k, bounds.1, bounds.2, he⟩
  rintro ⟨k, hl, hu, he⟩
  have hw := solid_behind hD ht k.toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at hw
  rcases he with rfl | rfl <;> simp only [reverse_along, hD.wall_opp, hw]

/-- Neither bank has a mark in an enlarged tip square, and there are no marked steps there. -/
theorem tip_clear (hD : D.Regular r) (ht : t ∈ D.tipEnds) (hj : j < Nat.log 2 r - 1)
    (hg : g.1 ∈ collar (opp t) j) : ¬D.Mark g ∧ D.source g = none := by
  have hs := level_iff.mp hj
  obtain ⟨hw, hgap⟩ := (mem_filter.mp ht).2
  constructor
  · intro hm
    obtain ⟨k, hl, hu, he⟩ := (tip_wall_iff hD ht hj hg).mp hm.1
    have hp := scale_pos j
    rcases he with rfl | rfl
    · have h := hD.mark_tip _ hm (-k - 1) (by omega) (by omega)
      rw [along_add, show k + (-k - 1) = -1 by omega, reverse_along, neg_neg,
        hD.wall_opp, hgap] at h
      contradiction
    have h := hD.mark_tip _ hm (k + 1) (by omega) (by omega)
    rw [reverse_along t, opp_opp, along_add, neg_add_cancel_left, hgap] at h
    contradiction
  by_contra h
  obtain ⟨i, l, hi, hl, e⟩ := (annulus hD.size hj hg).1
  have hn : Near (4 * r) (opp t).1 g.1 := ⟨i, l, by omega, by omega, e⟩
  have := (hD.source_far g _ h (near_symm hn)).1
  rw [hD.wall_opp, hw] at this
  contradiction

end BankShell

open BankShell

/-- Either endpoint in the scale interval forces a crossing. The visited gap edge
lies outside even the enlarged square. -/
theorem TipCrossing.patch (h : D.TipCrossing r S t a b c) (hM : 16 * r ≤ M)
    {j m : ℕ} (hj : j < Nat.log 2 r - 1) (hm : m = a ∨ m = b)
    (hl : 4 * scale j ≤ m) (hu : m < 8 * scale j) :
    (BankShell.patch (opp t) j).Crosses S := by
  refine ⟨?_, _, h.crosses.2, ?_⟩
  · rcases hm with rfl | rfl
    · refine ⟨_, ((h.ends _).mpr (.inl rfl)).1, ?_⟩
      have e : along t (-m) = opp (along (opp t) m) := by rw [reverse_along, opp_opp]
      rw [e, opp_along_eq_lift]
      have hp := scale_pos j
      change Near (2 * scale j) (place (opp t) (6 * (scale j : ℤ), 0))
        (place (opp t) (m, -1))
      exact near_place (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    refine ⟨_, ((h.ends _).mpr (.inr rfl)).1, ?_⟩
    rw [← reverse_along]
    exact positive_mem (by omega) (by omega)
  have hr := h.size
  have e : opp (along t c) = along (opp t) (-c) := by rw [reverse_along, neg_neg]
  rw [e]
  exact fun hv ↦ negative_out hM hj (by omega) (buffer_subset hv)

/-- The nearer endpoint chooses a level unless it is among the first four sites. -/
theorem TipCrossing.closest (h : D.TipCrossing r S t a b c) (hM : 16 * r ≤ M)
    (hm : 4 ≤ min a b) :
    ∃ j < Nat.log 2 r - 1, 4 * scale j ≤ min a b ∧ min a b < 8 * scale j ∧
      (BankShell.patch (opp t) j).Crosses S := by
  have hr := h.size
  obtain ⟨j, hj, hl, hu⟩ := cover hm (r := r) (by omega)
  exact ⟨j, hj, hl, hu, h.patch hM hj (by omega) hl hu⟩

/-- At most four arcs at one tip meet the first four flags of the chosen bank.
Every other arc contributes to a dyadic count of distinct strands. -/
theorem card_tipStrands_le (hD : D.Regular r) (σ : Tile M → Bool) (t : Flag M) :
    #(D.tipStrands r σ t) ≤
      4 + ∑ j ∈ range (Nat.log 2 r - 1), D.patchCount (patch (opp t) j) σ := by
  let inner := (range 4).image fun i : ℕ ↦ D.strand σ (opp (along t (-i)))
  let sets := fun j ↦ (D.strands σ).filter (patch (opp t) j).Crosses
  have hc : #inner ≤ 4 := card_image_le.trans (card_range _).le
  refine le_trans (b := #(inner ∪ (range (Nat.log 2 r - 1)).biUnion sets)) (card_le_card ?_)
    ((card_union_le _ _).trans (Nat.add_le_add hc card_biUnion_le))
  intro S hs
  obtain ⟨hS, -, a, b, c, h⟩ := mem_filter.mp hs
  by_cases hb : b < 4
  · exact mem_union_left _ (mem_image.mpr ⟨b, mem_range.mpr hb,
      (strand_eq_iff hD.wall_opp hS).mpr ((h.ends _).mpr (.inr rfl)).1⟩)
  have hr := h.size
  obtain ⟨j, hj, hl, hu⟩ := cover (t := b) (r := r) (by omega) (by omega)
  exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_range.mpr hj,
    mem_filter.mpr ⟨hS, h.patch hD.size hj (.inr rfl) hl hu⟩⟩)

/-- A deterministic bound for the aggregate tip exponent by distinct strand counts
at logarithmically many scales per actual tip. -/
theorem arcsAtTips_le_patchCount (hD : D.Regular r) (σ : Tile M → Bool) :
    D.arcsAtTips r σ ≤ ∑ t ∈ D.tipEnds,
      (4 + ∑ j ∈ range (Nat.log 2 r - 1), D.patchCount (patch (opp t) j) σ) := by
  rw [arcsAtTips_eq_sum hD]
  exact sum_le_sum fun t _ ↦ card_tipStrands_le hD σ t

/-- The resulting raw passage majorant is local in each buffer. At a given tip four
colors of scales suffice for disjoint enlarged buffers by `BankShell.disjoint_of_mod_eq`. -/
theorem arcsAtTips_le_rawCounts (hD : D.Regular r) (σ : Tile M → Bool) :
    D.arcsAtTips r σ ≤ ∑ t ∈ D.tipEnds,
      (4 + ∑ j ∈ range (Nat.log 2 r - 1), rawCount D (opp t) j σ) :=
  (arcsAtTips_le_patchCount hD σ).trans (sum_le_sum fun _ _ ↦
    Nat.add_le_add_left (sum_le_sum fun _ _ ↦ patchCount_le_rawCount hD.wall_opp) _)

end StatMech.Tiles.Diagram
