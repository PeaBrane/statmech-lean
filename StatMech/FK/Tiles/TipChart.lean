module

public import StatMech.FK.Tiles.BankChart
public import StatMech.FK.Tiles.BankPanel

/-!
# The two banks at the end of a slit

Track two corners on the slit, one for each bank. The first free pair
at column 1 can also be split in the path test since both sectors there
belong to the common wire. The annulus itself excludes this column on
the slit. Boundary vertices are wired only for the comparison measure.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.TipChart
open Diagram DiamondCover

variable {M r : ℕ} {b : ZMod 2}

/-- The Boolean records the lower bank, where there are two sectors. -/
abbrev Corner := (ℤ × ℤ) × Bool

def Split (p : ℤ × ℤ) : Prop := p.2 = 0 ∧ p.1 ≤ 1

/-- Choose the sector seen from tile t. -/
def side (t p : ℤ × ℤ) : Corner := (p, decide (Split p ∧ t.2 < 0))

def west (b : ZMod 2) (t : ℤ × ℤ) : Corner := side t (BankChart.west b t)

def east (b : ZMod 2) (t : ℤ × ℤ) : Corner := side t (BankChart.east b t)

def Strip (r : ℕ) (t : ℤ × ℤ) : Prop :=
  |t.1| < 2 * (r : ℤ) ∧ |t.2| < 2 * (r : ℤ)

def Core (r : ℕ) (b : ZMod 2) (p : Corner) : Prop :=
  Primal b p.1 ∧ (p.2 = true → Split p.1) ∧ radius p.1 < 2 * (r : ℤ) - 1

/-- One unit of padding accounts for the shift between a tile and its corners. -/
def band (r : ℕ) (b : ZMod 2) : Finset Corner :=
  (((Icc (-(2 * (r : ℤ))) (2 * r)) ×ˢ (Icc (-(2 * (r : ℤ))) (2 * r))) ×ˢ univ).filter
    fun p ↦ Core r b p ∧ (r : ℤ) + 2 ≤ radius p.1

theorem mem_band {p : Corner} : p ∈ band r b ↔
    Core r b p ∧ (r : ℤ) + 2 ≤ radius p.1 := by
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨?_, h⟩⟩
  simp only [mem_product, mem_Icc, mem_univ]
  have hr := h.1.2.2
  simp only [radius, max_lt_iff, abs_lt] at hr
  exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, trivial⟩

/-- Both endpoints must lie in the induced annulus. -/
abbrev Bond (r : ℕ) (b : ZMod 2) :=
  {t : ℤ × ℤ // west b t ∈ band r b ∧ east b t ∈ band r b}

theorem bond_strip (e : Bond r b) : Strip r e.val := by
  have hw := (mem_band.mp e.property.1).1.2.2
  have he := (mem_band.mp e.property.2).1.2.2
  by_cases hp : Primal b e.val <;>
    simp only [radius, west, east, side, BankChart.west, BankChart.east, hp, ite_true,
      ite_false, max_lt_iff, abs_lt] at hw he <;> simp only [Strip, abs_lt] <;> omega

instance (r : ℕ) (b : ZMod 2) : Fintype (Bond r b) := by
  let S := (Icc (-(2 * (r : ℤ))) (2 * r)) ×ˢ (Icc (-(2 * (r : ℤ))) (2 * r))
  refine Fintype.ofInjective (fun e : Bond r b ↦ (⟨e.val, ?_⟩ : ↥S)) ?_
  · have := bond_strip e
    simp only [S, mem_product, mem_Icc]
    simp only [Strip, abs_lt] at this
    omega
  · intro e f eq
    exact Subtype.ext (congrArg (fun x : ↥S ↦ x.val) eq)

def net (r : ℕ) (b : ZMod 2) : Network ↥(band r b) (Bond r b) where
  src e := ⟨west b e.val, e.property.1⟩
  dst e := ⟨east b e.val, e.property.2⟩

/-- Both rims and both banks, wired together in the law. -/
def boundary (r : ℕ) (b : ZMod 2) : Set ↥(band r b) :=
  {p | Split p.val.1 ∨ radius p.val.1 = r + 2 ∨ radius p.val.1 = 2 * r - 2}

/-- An actual occupied path, without any of the boundary identifications. -/
def crosses (r : ℕ) (b : ZMod 2) (A : Finset (Bond r b)) : Prop :=
  ∃ x y : ↥(band r b), radius x.val.1 = r + 2 ∧ radius y.val.1 = 2 * r - 2 ∧
    (net r b).Linked A x y

def Incident {V : Type} (G : Network V (Tile M)) (f : Flag M) (b : ZMod 2) (r : ℕ)
    (u : Corner → V) (p : Corner) : Prop :=
  ∀ e, G.src e = u p ∨ G.dst e = u p →
    ∃ t, Strip r t ∧ e = place f t ∧ (west b t = p ∨ east b t = p)

/-- All possible nonlocal incidence in the slit square is confined to one vertex. -/
structure Model {V : Type} (G : Network V (Tile M)) (f : Flag M) (b : ZMod 2)
    (r : ℕ) (u : Corner → V) (z : V) : Prop where
  ends : ∀ t, Strip r t → BankChart.Ends G (place f t) (u (west b t)) (u (east b t))
  inside : ∀ p, Core r b p → ¬ Split p.1 ∨ u p ≠ z → Incident G f b r u p
  unique : ∀ p, Core r b p → ¬ Split p.1 → ∀ q, Core r b q → u p = u q → p = q

variable [NeZero M]

/-- The free end of the local sequence of prescribed caps. -/
def hub (D : Diagram M) (cap : Flag M → Flag M) (he : Even M) (f : Flag M) :
    D.Loop cap (checker he 0) :=
  D.port cap (checker he 0) (if D.high f then f else opp f)

/-- On the slit, read the bank flag immediately to the right of the corner. -/
def vertex (D : Diagram M) (cap : Flag M → Flag M) (he : Even M) (f : Flag M)
    (p : Corner) : D.Loop cap (checker he 0) :=
  if Split p.1 then
    D.port cap (checker he 0) (if p.2 then opp (along f p.1.1) else along f p.1.1)
  else BankChart.vertex D cap he f p.1

/-- The only walls in the square are the original interval up to the tip, on both banks. -/
def Panel (D : Diagram M) (f : Flag M) (r : ℕ) : Prop :=
  ∀ t : ℤ × ℤ, |t.1| ≤ 2 * r → |t.2| ≤ 2 * r → ∀ a,
    D.wall (lift f t a) ↔ t.1 ≤ 0 ∧ (t.2 = 0 ∧ a = 3 ∨ t.2 = -1 ∧ a = 1)

end StatMech.Tiles.TipChart
