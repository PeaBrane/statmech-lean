module

public import StatMech.FK.Tiles.MixedDifference
import Mathlib.Tactic.FinCases

/-!
# The four wire changes of a paired polygon

The order of the marks is `p, b, c, d₀`. The exterior intervals run backwards. We compute the
string on the exterior stem from the charge at the vertex, and count the two banks separately.
`Diagram.PolygonMarks.geometry` supplies the mark data of `Diagram.Geometry` before the two
primitive paths are inserted.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

namespace Diagram

/-- The interval bases in interior order `A, B, C, D`. -/
def polygonBase (lam : ℝ) : Fin 4 → ℝ :=
  let s := π / (2 * lam) - 1 / 2
  ![s + 1, 1, s, 0]

/-- Short string charges, indexed by the same intervals but directed in exterior order. -/
def polygonShort (lam : ℝ) : Fin 4 → ℝ :=
  let s := π / (2 * lam) - 1 / 2
  let t := 1 - s
  ![-2 * (2 * s + t), -2 * (s + t), -2 * s, 0]

/-- The flag before the mark on the interior (`false`) or exterior (`true`) bank.
`a i` points from the vertex back along the interior boundary. -/
def polygonBank (v : Fin 4 → Tile M) (a : Fin 4 → Fin 4) (i : Fin 4) (b : Bool) : Flag M :=
  sideAt (v i) (if b then a i + 2 else a i)

/-- Local wall and string data at four distinct vertices. The normal lift has turned once at
`p`. The short string indexed by `i + 3` starts at `i`, and the one indexed by `i` ends there.
The two families of distant strings each carry total charge `-1` out of `p`. -/
structure PolygonMarks (lam : ℝ) (D : Diagram M) (v : Fin 4 → Tile M)
    (a : Fin 4 → Fin 4) : Prop where
  distinct : Function.Injective v
  wall : ∀ i b, D.wall (polygonBank v a i b)
  paired : ∀ i b, D.SameBanks (polygonBank v a i b)
  change : ∀ i, D.high (polygonBank v a i true) = D.high (polygonBank v a i false)
  alternate : ∀ f, D.wall f → D.wall (along f 1) → (∀ i b, f ≠ polygonBank v a i b) →
    D.high (along f 1) ≠ D.high f
  base : ∀ i, ∃ θ : ℝ,
    D.base (polygonBank v a i false) = polygonBase lam (i + 3) + θ + (if i = 0 then 1 else 0) ∧
    D.base (polygonBank v a i true) = polygonBase lam i + θ
  inside : ∀ i, D.string (stem (polygonBank v a i false)) = 0
  charge : ∀ i, D.charge (v i) =
    lam * (polygonShort lam (i + 3) - polygonShort lam i - (if i = 0 then 2 else 0))

namespace PolygonMarks

variable {lam : ℝ} {D : Diagram M} {v : Fin 4 → Tile M} {a : Fin 4 → Fin 4}

/-- Passing to the next port is the same as crossing the wall at the other bank's port. -/
theorem along_bank (i : Fin 4) (b : Bool) :
    along (polygonBank v a i b) 1 = opp (polygonBank v a i (!b)) := by
  have step (u : Tile M) (d : Fin 4) : along (sideAt u d) 1 = opp (sideAt u (d + 2)) := by
    obtain ⟨x, y⟩ := u
    fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp [along, sideAt, dir, opp, move, sub_eq_add_neg]
  have two : ∀ d : Fin 4, d + 2 + 2 = d := by decide
  cases b <;> simp [polygonBank, step, two]

/-- Distinct vertices give eight distinct flags, even when a mark has zero charge. -/
theorem bank_inj (h : PolygonMarks lam D v a) {i j : Fin 4} {b c : Bool}
    (e : polygonBank v a i b = polygonBank v a j c) : i = j ∧ b = c := by
  obtain ⟨ev, ed⟩ := sideAt_inj.mp e
  obtain rfl := h.distinct ev
  have aux : ∀ (d : Fin 4) (x y : Bool),
      (if x then d + 2 else d) = (if y then d + 2 else d) → x = y := by decide
  exact ⟨rfl, aux _ _ _ ed⟩

/-- These flags exhaust the changes of wire colour. -/
theorem mark_iff (h : PolygonMarks lam D v a) (ho : ∀ f, D.wall (opp f) = D.wall f) (f : Flag M) :
    D.Mark f ↔ ∃ i b, f = polygonBank v a i b := by
  constructor
  · rintro ⟨hw, hw', he⟩
    by_contra! hn
    exact h.alternate _ hw hw' hn he
  · rintro ⟨i, b, rfl⟩
    refine ⟨h.wall i b, ?_, ?_⟩
    · rw [along_bank, ho]
      exact h.wall _ _
    · rw [along_bank, (h.paired _ _).2]
      cases b
      · exact h.change i
      · exact (h.change i).symm

private theorem normal (u : Tile M) (d : Fin 4) : stem (sideAt u d) = sideAt u (d + 3) := by
  obtain ⟨x, y⟩ := u
  fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [stem, along, sideAt, dir, move, sub_eq_add_neg]

/-- Each vertex is a mark at which a string can end, before establishing regularity. -/
theorem anchor (h : PolygonMarks lam D v a) (ho : ∀ f, D.wall (opp f) = D.wall f) (i : Fin 4) :
    ∃ f, D.Mark f ∧ stem f = sideAt (v i) (f.2 + 2) := by
  refine ⟨polygonBank v a i false, (h.mark_iff ho _).mpr ⟨_, _, rfl⟩, ?_⟩
  exact (normal (v i) (a i)).trans (congrArg (sideAt (v i))
    (eq_sideAt_of_stem (normal (v i) (a i))).1)

private theorem charge_eq (i : Fin 4) :
    D.charge (v i) =
      D.string (polygonBank v a i false) + D.string (stem (polygonBank v a i true)) +
      D.string (polygonBank v a i true) + D.string (stem (polygonBank v a i false)) := by
  have one : ∀ d : Fin 4, d + 2 + 3 = d + 1 := by decide
  rw [Diagram.charge, ← Equiv.sum_comp (Equiv.addLeft (a i))]
  simp [Fin.sum_univ_four, polygonBank, normal, one]

/-- The two wall directions and the interior stem carry no string. -/
theorem exterior (h : PolygonMarks lam D v a) (hw : ∀ f, D.wall f → D.string f = 0) (i : Fin 4) :
    D.string (stem (polygonBank v a i true)) = D.charge (v i) := by
  rw [charge_eq (a := a), hw _ (h.wall i false), hw _ (h.wall i true), h.inside]
  ring

private def increment (lam : ℝ) (i : Fin 4) : ℝ :=
  polygonBase lam (i + 3) - polygonBase lam i + (if i = 0 then 1 else 0)

private theorem short_eq (lam : ℝ) (i : Fin 4) :
    polygonShort lam (i + 3) - polygonShort lam i - (if i = 0 then 2 else 0) =
      -2 * increment lam i := by
  fin_cases i <;> norm_num [polygonShort, increment, polygonBase] <;> ring

private theorem drop_eq (h : PolygonMarks lam D v a) (hw : ∀ f, D.wall f → D.string f = 0)
    (h₀ : 0 < lam) (i : Fin 4) (b : Bool) : D.drop lam (polygonBank v a i b) = increment lam i := by
  obtain ⟨θ, hl, hr⟩ := h.base i
  rw [drop, along_bank, (h.paired _ _).1]
  cases b
  · rw [Bool.not_false, hl, hr, h.inside, increment]
    ring
  · rw [Bool.not_true, hr, hl, h.exterior hw, h.charge, short_eq,
      mul_div_cancel_left₀ _ h₀.ne', increment]
    ring

/-- The effective drop before inserting the primitive paths, on either bank. -/
theorem drops (h : PolygonMarks lam D v a) (hw : ∀ f, D.wall f → D.string f = 0)
    (h₀ : 0 < lam) (i : Fin 4) (b : Bool) :
    D.drop lam (polygonBank v a i b) =
      ![-(π / (2 * lam) - 1 / 2), π / (2 * lam) - 1 / 2,
        3 / 2 - π / (2 * lam), π / (2 * lam) - 1 / 2] i := by
  rw [h.drop_eq hw h₀]
  fin_cases i <;> norm_num [increment, polygonBase]
  ring

variable [NeZero M] {r : ℕ}

private theorem count (h : PolygonMarks lam D v a) (ho : ∀ f, D.wall (opp f) = D.wall f)
    (P : Flag M → Prop) [DecidablePred P] (S : Finset (Fin 4))
    (hs : ∀ i b, P (polygonBank v a i b) ↔ i ∈ S) :
    #{f | D.Mark f ∧ P f} = #S * 2 := by
  have hc : #(S ×ˢ (univ : Finset Bool)) = #S * 2 := by simp
  rw [← hc]
  symm
  refine card_bij (fun p _ ↦ polygonBank v a p.1 p.2) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (h.mark_iff ho _).mpr ⟨_, _, rfl⟩,
      (hs _ _).mpr (mem_product.mp hp).1⟩
  · intro p _ q _ e
    exact Prod.ext (h.bank_inj e).1 (h.bank_inj e).2
  · intro f hf
    obtain ⟨_, hm, hp⟩ := mem_filter.mp hf
    obtain ⟨i, b, rfl⟩ := (h.mark_iff ho _).mp hm
    exact ⟨(i, b), mem_product.mpr ⟨(hs i b).mp hp, mem_univ b⟩, rfl⟩

/-- Before inserting the paths, `b, d₀` contribute four pairs `(1, 0)` and `c` contributes two
pairs `(1, 2 cos lam)`. At `q = 1` the latter pair is `(1, 1)` and remains distinct. -/
theorem counts (h : PolygonMarks lam D v a) (ho : ∀ f, D.wall (opp f) = D.wall f)
    (hw : ∀ f, D.wall f → D.string f = 0) (h₀ : 0 < lam) (h₁ : lam < π / 2) :
    #{f | D.Mark f} = 8 ∧ D.markCount lam 1 0 = 4 ∧ D.markCount lam 1 (2 * cos lam) = 2 := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₁⟩
  have hd : 2 * cos lam ≠ 0 := (by positivity : 0 < 2 * cos lam).ne'
  obtain ⟨hs, hs'⟩ := arcWeight_s h₀ h₁
  obtain ⟨ht, ht'⟩ := arcWeight_t h₀ h₁
  refine ⟨?_, ?_, ?_⟩
  · simpa using h.count ho (fun _ ↦ True) univ (by simp)
  · unfold markCount
    refine (h.count ho _ {1, 3} ?_).trans (by decide)
    intro i b
    rw [h.drops hw h₀]
    fin_cases i <;> simp [-one_div, -neg_sub, hs, hs', ht, ht', hd]
  · unfold markCount
    refine (h.count ho _ {2} ?_).trans (by decide)
    intro i b
    rw [h.drops hw h₀]
    fin_cases i <;> simp [-one_div, -neg_sub, hs, hs', ht, ht', hd.symm]

/-- Construct the stencil geometry from the four local wire changes, regularity, the path
corridors and the bounds on distant points. No drop or mark count is assumed. -/
theorem geometry (h : PolygonMarks lam D v a) (hD : D.Regular r) (h₀ : 0 < lam)
    (h₁ : lam ≤ π / 3) {J : ℕ} {l m : List ℤ} {u : Fin 2 → ℤ} {w : ℤ}
    (source : ∀ f, D.source f = none)
    (left : ∀ e i : Fin 2, D.Leaves r (v 0) (l ++ List.replicate i (u e)) (u e)
      (polygonBank v a 0 false))
    (right : ∀ j : Fin 2, D.Leaves r (v 0) (m ++ List.replicate j w) w (polygonBank v a 0 true))
    (apart : ∀ e i j : Fin 2, Apart r (v 0) (l ++ List.replicate i (u e)) (u e)
      (m ++ List.replicate j w) w)
    (points : #{x | D.Point x} ≤ J) (charge_pos : ∀ x, D.Point x → 0 < D.charge x) :
    Geometry lam J r D (v 0) l m u w (polygonBank v a 0 false) (polygonBank v a 0 true) := by
  obtain ⟨h8, h4, h2⟩ := h.counts hD.wall_opp hD.string_wall h₀ (by linarith [pi_pos])
  exact ⟨hD, source, fun e ↦ Bool.false_ne_true (h.bank_inj e).2,
    h.drops hD.string_wall h₀ 0 false, h.drops hD.string_wall h₀ 0 true, left, right, apart,
    h8, h4, h2, points, charge_pos⟩

end PolygonMarks
end Diagram
end StatMech.Tiles
