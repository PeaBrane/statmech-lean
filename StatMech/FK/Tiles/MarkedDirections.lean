module

public import StatMech.FK.Tiles.PivotTypes
public import StatMech.FK.Tiles.FrameTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The two rays at a high pivot

The four choices use the first or second edge in each of two directions. Keep both
flags of each edge, including its source and string, in the radius-two box around
the tile center. A reflection exchanges these flags relative to the new direction.
It reverses the quarter turn and the sign of the string, and conjugates the source
and the coefficient. Axis cuts and diagonal products preserve this description.
-/

@[expose] public section
noncomputable section
open scoped ComplexConjugate
open Real Classical
namespace StatMech.Tiles
namespace Diagram
namespace StencilBoxes

variable {M : ℕ}

/-- Successive right-tile flags of the two-step ray from the corner `z`. -/
def ray (z : Tile M) (d : Fin 4) (j : Fin 2) : Flag M :=
  sideAt (if j = 0 then z else step z d) d

/-- The second direction is a left turn in even parity and a right turn in odd parity. -/
def quarter (odd : Bool) : Fin 4 := if odd then 3 else 1

/-- Real angle with the sign of the copy. -/
def oriented (odd : Bool) (θ : ℝ) : ℝ := if odd then -θ else θ

theorem oriented_jump {a : Fin 2 → ℤ} (ha : a 1 = a 0 + 1) (lam : ℝ) (odd : Bool) :
    oriented odd (lam * a 1 / 2) - oriented odd (lam * a 0 / 2) = oriented odd (lam / 2) := by
  rw [ha]
  push_cast
  cases odd <;> simp [oriented] <;> ring

/-- The same quarter turn fixes the coefficient on both steps of the second ray. -/
theorem HasPhase.high_coeff {m : ℕ} {w : Fin (m + 1) → ℂ} {odd : Bool}
    (h : HasPhase w true odd) (i : Fin (m + 1)) (k : Fin 4) (hk : i.val = k.val) :
    w i = if (unpack k).1 = 0 then 1 else Complex.I ^ (quarter odd).val := by
  obtain ⟨rfl, hw⟩ := h
  refine (hw i).trans ?_
  have eq : i = k := Fin.ext hk
  subst i
  change (if odd then conj (Complex.I ^ (unpack k).1.val)
    else Complex.I ^ (unpack k).1.val) = _
  cases odd <;> fin_cases k <;> simp [quarter, unpack, pow_succ]

private theorem HasPhase.unmirror {m : ℕ} {w : Fin (m + 1) → ℂ} {odd : Bool}
    (h : HasPhase (fun j ↦ conj (w j)) true odd) : HasPhase w true (!odd) := by
  simpa using h.mirror

/-- Both flags are in the box. A source has the same value on them, whereas their
string angles have opposite signs. -/
structure RayEdge (v : Tile M) (D : Diagram M) (f : Flag M)
    (src : Option (Bool × ℝ)) (θ : ℝ) : Prop where
  near : Near 2 v f.1
  nearOpp : Near 2 v (opp f).1
  source : D.source f = src
  sourceOpp : D.source (opp f) = src
  string : D.string f = θ
  stringOpp : D.string (opp f) = -θ

private theorem RayEdge.retag {v : Tile M} {D : Diagram M} {f : Flag M}
    {src : Option (Bool × ℝ)} {θ : ℝ} (h : RayEdge v D f src θ) (w : Flag M → ℝ) :
    RayEdge v (D.retag w) f src θ :=
  ⟨h.near, h.nearOpp, h.source, h.sourceOpp, h.string, h.stringOpp⟩

/-- The local drawing of a high insertion. The vertex is a corner, so its image
need not equal the reflected lower left tile index `v`. The directions and vertex
are shared by every assignment. Only the selected edge is marked, and only a mark
on the second edge puts a string on the first. -/
def HighDrawing {α : Type} (lam : ℝ) (a : Fin 2 → ℤ) (odd : Bool) (v : Tile M)
    (D : α → Diagram M) (pick : α → ℕ) : Prop :=
  ∃ (z : Tile M) (d : Fin 2 → Fin 4), d 1 = d 0 + quarter odd ∧
    ∀ x, ∃ k : Fin 4, pick x = k.val ∧ ∀ e j : Fin 2,
      RayEdge v (D x) (ray z (d e) j)
        (if unpack k = (e, j) then some (odd, oriented odd (lam * a e / 2)) else none)
        (if unpack k = (e, 1) ∧ j = 0 then oriented odd (lam + π) else 0)

variable {α β : Type} {a : Fin 2 → ℤ} {lam : ℝ} {odd : Bool} {v u : Tile M}
  {D : α → Diagram M} {E : β → Diagram M} {pick : α → ℕ} {pick' : β → ℕ}

private theorem HighDrawing.keep (h : HighDrawing lam a odd v D pick) (back : β → α)
    (same : ∀ x, pick (back x) = pick' x)
    (data : ∀ x (f : Flag M), Near 2 v f.1 →
      (E x).source f = (D (back x)).source f ∧ (E x).string f = (D (back x)).string f) :
    HighDrawing lam a odd v E pick' := by
  obtain ⟨z, d, hd, h⟩ := h
  refine ⟨z, d, hd, fun x ↦ ?_⟩
  obtain ⟨k, hk, ht⟩ := h (back x)
  refine ⟨k, (same x).symm.trans hk, fun e j ↦ ?_⟩
  have t := ht e j
  obtain ⟨hs, ht⟩ := data x _ t.near
  obtain ⟨hs', ht'⟩ := data x _ t.nearOpp
  exact ⟨t.near, t.nearOpp, hs.trans t.source, hs'.trans t.sourceOpp, ht.trans t.string,
    ht'.trans t.stringOpp⟩

private theorem HighDrawing.mirror (h : HighDrawing lam a (!odd) v D pick) (back : β → α)
    (same : ∀ x, pick (back x) = pick' x)
    (m : Flag M → Flag M) (c : Tile M → Tile M) (r : Fin 4 → Fin 4)
    (swap : ∀ f, m (opp f) = opp (m f))
    (side : ∀ z d j, m (ray z d j) = opp (ray (c z) (r d) j))
    (rotate : ∀ d, r (d + quarter (!odd)) = r d + quarter odd)
    (near : ∀ f : Flag M, Near 2 v f.1 → Near 2 u (m f).1)
    (data : ∀ x (f : Flag M), Near 2 v f.1 →
      (E x).source (m f) = ((D (back x)).source f).map (fun w ↦ (!w.1, -w.2)) ∧
      (E x).string (m f) = (D (back x)).string f) : HighDrawing lam a odd u E pick' := by
  obtain ⟨z, d, hd, h⟩ := h
  refine ⟨c z, r ∘ d, by simp only [Function.comp_apply, hd, rotate], fun x ↦ ?_⟩
  obtain ⟨k, hk, ht⟩ := h (back x)
  refine ⟨k, (same x).symm.trans hk, fun e j ↦ ?_⟩
  have t := ht e j
  have hn := near _ t.near
  have hn' := near _ t.nearOpp
  obtain ⟨hs, ht⟩ := data x _ t.near
  obtain ⟨hs', ht'⟩ := data x _ t.nearOpp
  rw [t.source] at hs
  rw [t.sourceOpp] at hs'
  rw [t.string] at ht
  rw [t.stringOpp] at ht'
  simp only [swap, side, opp_opp] at hn hn' hs hs' ht ht'
  simp only [Function.comp_apply]
  refine ⟨hn', hn, ?_, ?_, ?_, ?_⟩
  · rw [hs']
    split <;> cases odd <;> simp [oriented]
  · rw [hs]
    split <;> cases odd <;> simp [oriented]
  · rw [ht']
    split <;> cases odd <;> simp [oriented]
  · rw [ht]
    split <;> cases odd <;> simp [oriented]

theorem mirror_ray (b : Bool) (k : ZMod M) (z : Tile M) (d : Fin 4) (j : Fin 2) :
    mirror b k (ray z d j) = opp (ray (mirrorCorner b k z) (flipDir b d) j) := by
  have eq : mirrorCorner b k (step z d) = step (mirrorCorner b k z) (flipDir b d) := by
    cases b <;> fin_cases d <;> ext <;> simp [mirrorCorner, step, move, dir, flipDir] <;> ring
  unfold ray
  split <;> simp only [mirror_sideAt, eq]

theorem diagonal_ray (k : ZMod M) (z : Tile M) (d : Fin 4) (j : Fin 2) :
    diagFlag k (ray z d j) = opp (ray (diagCorner k z) (![1, 0, 3, 2] d) j) := by
  have inv : ∀ d : Fin 4, (![1, 0, 3, 2] : Fin 4 → Fin 4) (![1, 0, 3, 2] d) = d := by decide
  have eq : diagCorner k (step z d) = step (diagCorner k z) (![1, 0, 3, 2] d) := by
    fin_cases d <;> ext <;> simp [diagCorner, step, move, dir] <;> ring
  unfold ray
  split <;>
    simp only [← eq, sideAt_diagCorner, inv, (BankReflection.diagonal k).swap, opp_opp]

/-- The two axis directions use `some b`. A diagonal product uses `none`. -/
structure RayMirror (M : ℕ) where
  axis : Option Bool
  offset : ZMod M

namespace RayMirror

/-- Action on a flag, retaining its tile. -/
def flag : RayMirror M → Flag M → Flag M
  | ⟨some b, k⟩ => Diagram.mirror b k
  | ⟨none, k⟩ => diagFlag k

/-- Action on the starting corner of a ray. -/
def corner : RayMirror M → Tile M → Tile M
  | ⟨some b, k⟩ => mirrorCorner b k
  | ⟨none, k⟩ => diagCorner k

/-- Action on the directed step. -/
def direction : RayMirror M → Fin 4 → Fin 4
  | ⟨some b, _⟩ => flipDir b
  | ⟨none, _⟩ => ![1, 0, 3, 2]

private theorem swap (m : RayMirror M) (f : Flag M) : m.flag (opp f) = opp (m.flag f) := by
  match m with
  | ⟨some b, k⟩ => exact mirror_opp b k f
  | ⟨none, k⟩ => exact (BankReflection.diagonal k).swap f

private theorem side (m : RayMirror M) (z : Tile M) (d : Fin 4) (j : Fin 2) :
    m.flag (ray z d j) = opp (ray (m.corner z) (m.direction d) j) := by
  match m with
  | ⟨some b, k⟩ => exact mirror_ray b k z d j
  | ⟨none, k⟩ => exact diagonal_ray k z d j

private theorem rotate (m : RayMirror M) (d : Fin 4) (o : Bool) :
    m.direction (d + quarter o) = m.direction d + quarter (!o) := by
  match m with
  | ⟨some b, k⟩ => cases b <;> cases o <;> fin_cases d <;> rfl
  | ⟨none, k⟩ => cases o <;> fin_cases d <;> rfl

open Seam BoxFrame

/-- For an arbitrary mixed history, the images of east and north turn through the
signed quarter turn. Both steps keep their order. The right flag of any original
ray maps to the left flag of its image exactly in odd parity. -/
theorem history {n : ℕ} (h : Fin n → RayMirror M) (r : Fin n → Bool) (z : Tile M) :
    let c := applyMirrors r (fun i ↦ (h i).corner) z
    let d := applyMirrors r (fun i ↦ (h i).direction)
    let f := applyMirrors r (fun i ↦ (h i).flag)
    let o := reflectionParity r
    d 1 = d 0 + quarter o ∧ ∀ b j,
      f (ray z b j) = if o then opp (ray c (d b) j) else ray c (d b) j := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨turn, edges⟩ := ih (Fin.init h) (Fin.init r)
    let m := h (Fin.last n)
    let d := applyMirrors (Fin.init r) (fun i ↦ ((Fin.init h) i).direction)
    let c := applyMirrors (Fin.init r) (fun i ↦ ((Fin.init h) i).corner) z
    let f := applyMirrors (Fin.init r) (fun i ↦ ((Fin.init h) i).flag)
    let o := reflectionParity (Fin.init r)
    cases hr : r (Fin.last n) <;> simp only [reflectionParity, applyMirrors, hr,
      Bool.false_eq_true, ↓reduceIte]
    · exact ⟨turn, edges⟩
    change m.direction (d 1) = m.direction (d 0) + quarter (!o) ∧ ∀ b j,
      m.flag (f (ray z b j)) = if !o then opp (ray (m.corner c) (m.direction (d b)) j)
        else ray (m.corner c) (m.direction (d b)) j
    change d 1 = d 0 + quarter o at turn
    refine ⟨by rw [turn, rotate], fun b j ↦ ?_⟩
    have edge : f (ray z b j) = if o then opp (ray c (d b) j) else ray c (d b) j := edges b j
    rw [edge]
    cases o <;> simp [side, swap, opp_opp]

end RayMirror

end StencilBoxes

open StencilBoxes

variable {M r n : ℕ} {ι : Type} {p : Boxes M ι} {a : Fin 2 → ℤ} {lam : ℝ}

/-- At every high index the physical source and string in every summand have the
orientation prescribed by the coefficient parity of that index. -/
def Boxes.HighRays (p : Boxes M ι) (lam : ℝ) (a : Fin 2 → ℤ) : Prop :=
  ∀ i odd, HasPhase (p.coeff i) true odd →
    HighDrawing lam a odd (p.center i) p.diagram (fun x ↦ (x i).val)

namespace Boxes.HighRays

theorem restrict (h : p.HighRays lam a) (S : ι → Prop) : (p.restrict S).HighRays lam a := by
  intro i odd hp
  apply (h i.val odd hp).keep (p.extend S)
  · intro x
    simp [extend, i.property]
  exact fun _ _ _ ↦ ⟨rfl, rfl⟩

variable [NeZero M] {b : Bool} {k : ZMod M} {B : BoxFrame M}

private theorem double (h : p.HighRays lam a) (he : Even M) (keep : Bool)
    (half : ∀ i (f : Flag M), Near 2 (p.center i) f.1 → (Half b k f.1 ↔ keep)) :
    (p.double keep b k).HighRays lam a := by
  rintro (i | i) odd hp
  · refine (h i odd hp).keep (fun x j ↦ x (.inl j)) (fun _ ↦ rfl) ?_
    intro x f hn
    have hf := half i f hn
    cases keep <;> simp [Boxes.double, Diagram.join, hf]
  have h₀ := h i (!odd) (HasPhase.unmirror (w := p.coeff i) hp)
  refine h₀.mirror (fun x j ↦ x (.inr j)) (fun _ ↦ rfl) (Diagram.mirror b k)
    (mirrorCorner b k) (flipDir b) (mirror_opp b k) (mirror_ray b k) ?_ ?_ ?_
  · intro d
    cases b <;> cases odd <;> fin_cases d <;> rfl
  · intro f hn
    rw [mirror_eq]
    exact near_mirrorTile b k hn
  intro x f hn
  have hf : Half b k (Diagram.mirror b k f).1 ↔ ¬keep := by
    rw [mirror_eq]
    exact (half_mirrorTile he b k _).trans (not_congr (half i f hn))
  cases keep <;> simp [Boxes.double, Diagram.join, reflect, hf, mirror_mirror]

/-- Either child at an axis seam keeps complete rays on both sides of the product. -/
theorem child {s : BoxFrame.Seam M} (h : B.boxes.HighRays lam a) (he : Even M)
    (hm : B.boxes.Margin r s.1 s.2) (side : Bool) : (B.child s side).boxes.HighRays lam a := by
  have half (i) (f : Flag M) (hn : Near 2 (B.boxes.center i) f.1) :
      Half s.1 s.2 f.1 ↔ B.boxes.inside s.1 s.2 i := by
    obtain ⟨x, y, hx, hy, heq⟩ := hn
    exact half_iff_of_near (hm i) ⟨x, y, by omega, by omega, heq⟩
  cases side
  · exact (h.restrict (B.boxes.inside s.1 s.2)).double he true fun i f hn ↦
      iff_of_true ((half _ f hn).mpr i.property) rfl
  exact (h.restrict fun i ↦ ¬B.boxes.inside s.1 s.2 i).double he false fun i f hn ↦
    iff_of_false (fun hf ↦ i.property ((half _ f hn).mp hf)) (by decide)

/-- Propagate the two high rays along an arbitrary chronological sequence of axis cuts. -/
theorem follow (h : B.boxes.HighRays lam a) (he : Even M) {empty : Comb M → Prop}
    {cs : List (BoxFrame.Seam M × Bool)} (hc : BoxFrame.Free r empty B cs) :
    (B.follow cs).boxes.HighRays lam a := by
  induction cs generalizing B with
  | nil => exact h
  | cons c cs ih =>
    obtain ⟨s, side⟩ := c
    exact ih (h.child he hc.1.1 side) hc.2.2

private theorem bandSide (h : B.boxes.HighRays lam a) {s : Bool} {ys : List (FeatureLog M)}
    (ready : B.BandReady k s ys r)
    (keep : ∀ i, bandHalf k s (B.boxes.center i, 0) → ∀ f : Flag M,
      Near 2 (B.boxes.center i) f.1 → bandEdge k s f) :
    (B.bandSide k s ys).boxes.HighRays lam a := by
  have he : (B.exterior k s).HighRays lam a := h.restrict _
  rintro (i | i) odd hp
  · refine (he i odd hp).keep (fun x j ↦ x (.inl j)) (fun _ ↦ rfl) ?_
    intro x f hn
    have hf := keep i.val i.property f hn
    simp only [BoxFrame.bandSide, bandDouble, bandChild, retag, copyWalls, bandSource,
      bandString, ite_eq_left hf, and_self]
  have h₀ := he i (!odd) (HasPhase.unmirror (w := (B.exterior k s).coeff i) hp)
  refine h₀.mirror (fun x j ↦ x (.inr j)) (fun _ ↦ rfl) (diagFlag k) (diagCorner k)
    ![1, 0, 3, 2] (BankReflection.diagonal k).swap (diagonal_ray k) ?_
    (fun _ hn ↦ near_diagCorner k hn) ?_
  · intro d
    cases odd <;> fin_cases d <;> rfl
  intro x f hn
  have reg := ready.regular 0 0
  have hM : 4 ≤ M := by have := reg.size; have := reg.pos; omega
  have hf : ¬bandEdge k s (diagFlag k f) :=
    fun e ↦ (bandEdge_diagFlag hM reg.even k s f).mp e (keep i.val i.property f hn)
  simp only [BoxFrame.bandSide, bandDouble, bandChild, retag, copyWalls, bandSource,
    bandString, ite_eq_right hf, diagFlag_involutive k f, and_self]

end Boxes.HighRays

open Inventory.Projected

/-- Both norm children preserve the four choices with the parity of their own factor.
The chart and clearance hypotheses of the diagonal model suffice at either seam. -/
theorem BoxFrame.DiagonalModel.bandSide_highRays [NeZero M] {B : BoxFrame M}
    {U : Inventory.Projected} {t lo hi k : ℤ} {tags : List (FeatureLog M)}
    (z : B.DiagonalModel U n r lo hi tags) (band : U.LatticeBand n r t lo hi)
    (hk : k = lo ∨ k = hi) (s : Bool) (ys : List (FeatureLog M)) (h : B.boxes.HighRays lam a) :
    (B.bandSide k s ys).boxes.HighRays lam a := by
  apply h.bandSide (z.ready band hk s ys)
  intro i hi f hf
  obtain ⟨w, hw, hc, hs⟩ := z.centers i
  have hp := band.pivot
  unfold LatticeBand.InChart at hc
  have gap : LatticeBand.Exterior 2 k k (B.boxes.center i) := by
    refine LatticeBand.exterior_of_lift hw le_rfl ?_ (by omega) (by omega)
    rcases hs with hs | ⟨b, hb⟩
    · have := band.solid w hs
      omega
    by_cases he : w = t
    · omega
    have := band.other w b hb he
    omega
  have h₀ : Near 2 (B.boxes.center i) (B.boxes.center i) :=
    ⟨0, 0, by decide, by decide, by simp [move]⟩
  left
  rcases gap with h | h <;> cases s
  · exact ((h (_, 0) h₀).2 hi).elim
  · exact (h f hf).1.mem_half
  · exact (h f hf).1.mem_half
  exact ((h (_, 0) h₀).2 hi).elim

namespace StencilBoxes

private theorem ray_near (z : Tile M) (d : Fin 4) (j : Fin 2) :
    Near 2 z (ray z d j).1 ∧ Near 2 z (opp (ray z d j)).1 := by
  let y := if j = 0 then z else step z d
  have h : Near 1 z y := by
    unfold y
    split
    · exact ⟨0, 0, by decide, by decide, by simp [move]⟩
    have u : ∀ c : Fin 4, |(dir c).1| ≤ 1 ∧ |(dir c).2| ≤ 1 := by decide
    exact ⟨_, _, (u d).1, (u d).2, rfl⟩
  have eq : (opp (sideAt y d)).1 = (sideAt y (d + 1)).1 := by
    fin_cases d <;> simp [opp, sideAt, dir, move, sub_eq_add_neg]
  refine ⟨near_add h (near_sideAt le_rfl _ _), ?_⟩
  change Near 2 z (opp (sideAt y d)).1
  rw [eq]
  exact near_add h (near_sideAt le_rfl _ _)

private theorem ray_eq {d : Fin 2 → Fin 4} {z : Tile M} (hd : d 1 = d 0 + 1)
    (distinct : ∀ e, ray z (d e) 1 ≠ ray z (d e) 0) (e j u i : Fin 2) :
    ray z (d e) j = ray z (d u) i ↔ (u, i) = (e, j) := by
  have inj : Function.Injective d := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [hd]
  constructor
  · intro h
    have : e = u := inj (sideAt_inj.mp h).2
    subst u
    fin_cases j <;> fin_cases i
    · rfl
    · exact (distinct e h.symm).elim
    · exact (distinct e h).elim
    · rfl
  rintro ⟨⟩
  rfl

private theorem ray_ne_opp {d : Fin 2 → Fin 4} {z : Tile M} (hd : d 1 = d 0 + 1)
    (e j u i : Fin 2) : ray z (d e) j ≠ opp (ray z (d u) i) := by
  intro h
  rw [ray, ray, opp_sideAt, sideAt_inj] at h
  have hne : d e ≠ d u + 2 := by
    have check : ∀ x y : Fin 4, y = x + 1 →
        x ≠ x + 2 ∧ x ≠ y + 2 ∧ y ≠ x + 2 ∧ y ≠ y + 2 := by decide
    obtain ⟨h₀, h₁, h₂, h₃⟩ := check _ _ hd
    fin_cases e <;> fin_cases u <;> assumption
  exact hne h.2

private theorem last_eq_ray (v : Tile M) (l : List ℤ) (c : ℤ) (j : Fin 2) :
    lastSide v (l ++ List.replicate j c) c = ray (pathEnd v l) (c : ZMod 4) j := by
  rw [lastSide, pathEnd_append]
  fin_cases j <;> rfl

private theorem Apart.away {v : Tile M} {l m : List ℤ} {c b : ℤ} (h : Apart r v l c m b) :
    ¬(lastSide v l c = lastSide v m b ∨ lastSide v l c = opp (lastSide v m b)) := by
  intro e
  apply h.1
  rcases e with e | e <;> rw [e]
  · exact ⟨0, 0, by simp; omega, by simp; omega, by simp [move]⟩
  apply near_symm
  have u : ∀ d : Fin 4, |(dir d).1| ≤ 1 ∧ |(dir d).2| ≤ 1 := by decide
  obtain ⟨hx, hy⟩ := u (lastSide v m b).2
  exact ⟨(dir (lastSide v m b).2).1, (dir (lastSide v m b).2).2, by omega, by omega, rfl⟩

private theorem seed {D : Diagram M} {v : Tile M} {l m : List ℤ} {b : ℤ} {g : Flag M}
    (lam : ℝ) (ha : a 1 = a 0 + 1) (hs : ∀ f, D.source f = none)
    (ht : ∀ f, D.string (opp f) = -D.string f)
    (hl : ∀ e j : Fin 2, D.Leaves r v (l ++ List.replicate j (a e)) (a e) g)
    (hap : ∀ e j : Fin 2, Apart r v (l ++ List.replicate j (a e)) (a e) m b)
    (u i e j : Fin 2) :
    RayEdge (pathEnd v l) (D.term lam v (l ++ List.replicate i (a u)) (a u) m b)
      (ray (pathEnd v l) (a e : ZMod 4) j)
      (if (u, i) = (e, j) then some (false, lam * a e / 2) else none)
      (if (u, i) = (e, 1) ∧ j = 0 then lam + π else 0) := by
  let z := pathEnd v l
  let d (e : Fin 2) : Fin 4 := (a e : ZMod 4)
  let f := ray z (d e) j
  let L := l ++ List.replicate i (a u)
  have hd : d 1 = d 0 + 1 := by
    change (a 1 : ZMod 4) = (a 0 : ZMod 4) + 1
    rw [ha, Int.cast_add, Int.cast_one]
  have distinct (w : Fin 2) : ray z (d w) 1 ≠ ray z (d w) 0 := by
    have h := (hl w 1).simple.1
    rw [last_eq_ray, sides_append] at h
    intro he
    exact h (List.mem_append_right _ (he.symm ▸ List.mem_cons_self))
  have away := Apart.away (hap e j)
  have left := (hl e j).simple
  have right := (hap e j).2.1
  have base := (hl e j).string
  rw [last_eq_ray] at base
  simp only [last_eq_ray, sides_append, List.mem_append, not_or] at left
  simp only [last_eq_ray] at right away
  have source : (D.term lam v L (a u) m b).source f =
      if (u, i) = (e, j) then some (false, lam * a e / 2) else none := by
    change (if f = lastSide v m b ∨ f = opp (lastSide v m b) then some (false, lam * b / 2)
      else if f = lastSide v L (a u) ∨ f = opp (lastSide v L (a u))
      then some (false, lam * a u / 2) else D.source f) = _
    rw [ite_eq_right away, hs, show lastSide v L (a u) = ray z (d u) i from last_eq_ray ..]
    simp only [f, ray_ne_opp hd, or_false, ray_eq hd distinct]
    split
    · next h => rw [(Prod.mk.inj h).1]
    rfl
  have srcOpp : (D.term lam v L (a u) m b).source (opp f) =
      (D.term lam v L (a u) m b).source f := by
    simp only [term, mark, hs, opp_eq_iff, opp_opp, or_comm]
  have string : (D.term lam v L (a u) m b).string f =
      if (u, i) = (e, 1) ∧ j = 0 then lam + π else 0 := by
    have lp : pathString (lam + π) v l f = 0 :=
      pathString_eq_zero_of_notMem left.1.1 left.2.1
    have rp : pathString (lam + π) v m f = 0 :=
      pathString_eq_zero_of_notMem right.1 right.2
    change D.string f + pathString (lam + π) v L f + pathString (lam + π) v m f = _
    have hbase : D.string f = 0 := base
    unfold L
    rw [hbase, pathString_append, lp, rp]
    fin_cases i
    · simp [pathString]
    change 0 + (0 + ((if f = ray z (d u) 0 then lam + π else 0) -
      (if f = opp (ray z (d u) 0) then lam + π else 0) + 0)) + 0 = _
    simp [f, ray_ne_opp hd, ray_eq hd distinct, eq_comm]
  have strOpp : (D.term lam v L (a u) m b).string (opp f) =
      -(D.term lam v L (a u) m b).string f := by
    simp only [term, mark, ht, pathString_opp, neg_add]
  obtain ⟨hn, hn'⟩ := ray_near z (d e) j
  exact ⟨hn, hn', source, srcOpp.trans source, string, strOpp.trans (congrArg Neg.neg string)⟩

end StencilBoxes

theorem Boxes.HighRays.node [NeZero M] {B : BoxFrame M} (h : B.boxes.HighRays lam a)
    (he : Even M) {cut : List Bool → BoxFrame.Seam M} {hist : List Bool}
    (hc : BoxFrame.Trace.ClearPast B r cut hist) : (B.node cut hist).boxes.HighRays lam a := by
  induction hist with
  | nil => exact h
  | cons side hist ih => exact (ih hc.1).child he hc.2.1 side

namespace BoxFrame

/-- At a listed high pivot the unique physical index carries both rays for
all exterior assignments, with the same parity as its four coefficients. -/
theorem CenterRows.Typed.high_pivot {U : Inventory.Projected} {B : BoxFrame M}
    {z : B.CenterRows U n} {odd : B.ι → Bool} (typed : z.Typed odd)
    (h : B.boxes.HighRays lam a) (hn : 0 < n) {t : ℤ}
    (ht : ((t : ℝ) / n, true) ∈ U.copies) :
    ∃! i, z.row i = t ∧ z.tag i = true ∧ B.boxes.arity i + 1 = 4 ∧
      HasPhase (B.boxes.coeff i) true (odd i) ∧
      HighDrawing lam a (odd i) (B.boxes.center i) B.boxes.diagram (fun x ↦ (x i).val) := by
  obtain ⟨i, ⟨hi, hc, hm, hp⟩, hu⟩ := typed.pivot hn ht
  refine ⟨i, ⟨hi, hc, hm, hp, h i _ hp⟩, ?_⟩
  rintro j ⟨hj, hc', hm', hp', _⟩
  exact hu j ⟨hj, hc', hm', hp'⟩

end BoxFrame

end Diagram

open Diagram Diagram.StencilBoxes

/-- Coherent lifts of the positive axes (or a common rotation) give the initial
drawing of the high box. Only the high paths need the exit test here. -/
theorem TorusStencil.initial_highRays (t : TorusStencil) (lam : ℝ) (G : ℝ → ℝ)
    (T R : Flag t.M → ℝ) {r : ℕ} {g : Flag t.M} (ha : t.a 1 = t.a 0 + 1)
    (hs : ∀ f, t.D.source f = none) (ht : ∀ f, t.D.string (opp f) = -t.D.string f)
    (hl : ∀ e j : Fin 2, t.D.Leaves r t.v (t.l ++ List.replicate j (t.a e)) (t.a e) g)
    (hap : ∀ e i j : Fin 2, Apart r t.v (t.l ++ List.replicate i (t.a e)) (t.a e)
      (t.m ++ List.replicate j t.b) t.b) :
    (t.initial lam G T R).boxes.HighRays lam t.a := by
  rintro (_ | _) odd hp
  · have h : 2 = 4 := hp.choices
    omega
  have parity : odd = false := by
    cases odd
    · rfl
    have h := hp.high_coeff ⟨2, by change 2 < 4; decide⟩ 2 rfl
    change Complex.I ^ 1 = Complex.I ^ 3 at h
    have := congrArg Complex.im h
    simp [pow_succ] at this
    linarith
  subst odd
  refine ⟨pathEnd t.v t.l, fun e ↦ (t.a e : ZMod 4), ?_, ?_⟩
  · change (t.a 1 : ZMod 4) = (t.a 0 : ZMod 4) + 1
    rw [ha, Int.cast_add, Int.cast_one]
  intro x
  refine ⟨x true, rfl, fun e j ↦ ?_⟩
  exact (seed lam ha hs ht hl (fun u i ↦ hap u i (x false)) (unpack (x true)).1
    (unpack (x true)).2 e j).retag (FeatureLog.tags (t.D.featureLogs G T R))

namespace TorusStencil
open Diagram.BoxFrame

variable (t : TorusStencil) (lam : ℝ) (G : ℝ → ℝ) (T R : Flag t.M → ℝ)

local notation "root" => t.initial lam G T R

/-- Every surviving high history of the actual stencil has a physical index with
the same center, parity and four local markings, even for coincident centers. -/
theorem high_copies {r : ℕ} {g : Flag t.M} (ha : t.a 1 = t.a 0 + 1)
    (hs : ∀ f, t.D.source f = none) (ht : ∀ f, t.D.string (opp f) = -t.D.string f)
    (hl : ∀ e j : Fin 2, t.D.Leaves r t.v (t.l ++ List.replicate j (t.a e)) (t.a e) g)
    (hap : ∀ e i j : Fin 2, Apart r t.v (t.l ++ List.replicate i (t.a e)) (t.a e)
      (t.m ++ List.replicate j t.b) t.b)
    (he : Even (t.M : ℕ)) {empty : Comb t.M → Prop} {cs : List (BoxFrame.Seam t.M × Bool)}
    (hc : BoxFrame.Free r empty (root) cs) :
    let B := (root).follow cs
    ∃ b : B.ι ≃ (root).Copies cs, ∀ y, y.val.1 = true →
      let i := b.symm y
      let odd := reflectionParity y.val.2
      B.boxes.center i = destination y ∧ HasPhase (B.boxes.coeff i) true odd ∧
        HighDrawing lam t.a odd (B.boxes.center i) B.boxes.diagram (fun x ↦ (x i).val) := by
  obtain ⟨b, hb⟩ := trace_pivots (p := root) (tag := id) (t.initial_phase lam G T R) cs
  have rays := (t.initial_highRays lam G T R ha hs ht hl hap).follow he hc
  refine ⟨b, fun y hy ↦ ?_⟩
  have hi := hb (b.symm y)
  rw [b.apply_symm_apply, hy] at hi
  exact ⟨hi.1, hi.2, rays _ _ hi.2⟩

end TorusStencil
end StatMech.Tiles
