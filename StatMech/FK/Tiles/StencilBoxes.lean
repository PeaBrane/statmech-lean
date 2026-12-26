module

public import StatMech.FK.Tiles.Boxes
public import StatMech.FK.Tiles.Geometry
import Mathlib.Tactic.FinCases

/-!
# The two boxes of a mixed stencil

Only the last two steps at either endpoint can vary. The first endpoint has a choice of
direction as well as of marked step. The second has only a choice of marked step.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ}

namespace StencilBoxes

private theorem near_start (v : Tile M) (l : List ℤ) (c : ℤ) (i : Fin 2) :
    Near 1 (pathEnd v l) (pathEnd v (l ++ List.replicate i c)) := by
  rw [pathEnd_append]
  fin_cases i
  · exact ⟨0, 0, by decide, by decide, by simp [pathEnd, move]⟩
  · have h : ∀ d : Fin 4, |(dir d).1| ≤ 1 ∧ |(dir d).2| ≤ 1 := by decide
    exact ⟨_, _, (h (c : ZMod 4)).1, (h (c : ZMod 4)).2, rfl⟩

-- Both tiles at the marked side touch the corner where that step starts.
private theorem near_flag (v : Tile M) (d : Fin 4) {f : Flag M}
    (h : f = sideAt v d ∨ f = opp (sideAt v d)) : Near 1 v f.1 := by
  rcases h with rfl | rfl
  · exact near_sideAt le_rfl _ _
  have e : (opp (sideAt v d)).1 = (sideAt v (d + 1)).1 := by
    fin_cases d <;> simp [opp, sideAt, dir, move, sub_eq_add_neg]
  rw [e]
  exact near_sideAt le_rfl _ _

private theorem same_mark {D E : Diagram M} {lam : ℝ} {v : Tile M} {l : List ℤ}
    {c c' : ℤ} {i i' : Fin 2} {f : Flag M} (h : D.Same E f)
    (hchoice : Near 2 (pathEnd v l) f.1 → c = c' ∧ i = i') :
    (D.mark lam v (l ++ List.replicate i c) c).Same
      (E.mark lam v (l ++ List.replicate i' c') c') f := by
  refine ⟨h.wall, h.base, h.high, ?_, ?_⟩
  all_goals
    by_cases hn : Near 2 (pathEnd v l) f.1
    · obtain ⟨rfl, rfl⟩ := hchoice hn
      simp only [mark, h.string, h.source]
    have off (j : Fin 2) (d : ℤ) :
        let s := sideAt (pathEnd v (l ++ List.replicate j d)) (d : ZMod 4)
        ¬(f = s ∨ f = opp s) :=
      fun ht ↦ hn (near_add (near_start v l d j) (near_flag _ _ ht))
  · have hs (j : Fin 2) (d : ℤ) (θ : ℝ) :
        pathString θ v (l ++ List.replicate j d) f = pathString θ v l f := by
      have h₀ := off 0 d
      simp only [Fin.val_zero, List.replicate_zero, List.append_nil, not_or] at h₀
      rw [pathString_append]
      fin_cases j <;> simp [pathString, h₀.1, h₀.2]
    simp only [mark, h.string, hs]
  · simp only [mark, ite_eq_right (off i c), ite_eq_right (off i' c'), h.source]

/-- Number of alternatives to the default at each path end. -/
def arity (i : Bool) : ℕ := if i then 3 else 1

/-- Decode the choice of direction and step at the first path end. -/
def unpack : Fin 4 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 0), (1, 1)]

/-- The phase is attached only to the first path end. -/
def coeff : ∀ i, Fin (arity i + 1) → ℂ
  | true, k => Complex.I ^ ((unpack k).1 : ℕ)
  | false, _ => 1

/-- The two independent families in the original order, before any cuts. -/
def boxes (D : Diagram M) (lam : ℝ) (v : Tile M) (l m : List ℤ)
    (a : Fin 2 → ℤ) (b : ℤ) : Boxes M Bool where
  arity := arity
  center i := if i then pathEnd v l else pathEnd v m
  coeff := coeff
  diagram x :=
    let z := unpack (x true)
    D.term lam v (l ++ List.replicate z.2 (a z.1)) (a z.1) (m ++ List.replicate (x false) b) b
  norm i k := by cases i <;> simp [coeff]
  fixed _ _ := ⟨rfl, rfl, rfl⟩
  same x y f h := by
    refine same_mark (same_mark ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_) ?_
    · intro hn
      rw [h true hn]
      exact ⟨rfl, rfl⟩
    · exact fun hn ↦ ⟨rfl, h false hn⟩

private def pack (x : Fin 4 × Fin 2) : Assignment arity
  | true => x.1
  | false => x.2

private def choices : List (Fin 4 × Fin 2) := List.finRange 4 ×ˢ List.finRange 2

-- Match the generic index equality used to enumerate assignments in `Boxes.terms`.
local instance : DecidableEq Bool := fun x y ↦ Classical.propDecidable (x = y)

private theorem choices_perm :
    (choices.map pack).Perm (univ : Finset (Assignment arity)).toList := by
  have hi : Function.Injective pack := fun _ _ h ↦
    Prod.ext (congrFun h true) (congrFun h false)
  apply (List.perm_ext_iff_of_nodup ((show choices.Nodup by decide).map hi)
    (nodup_toList _)).mpr
  intro x
  refine ⟨fun _ ↦ mem_toList.mpr (mem_univ _), fun _ ↦ List.mem_map.mpr ?_⟩
  exact ⟨(x true, x false), (by decide : ∀ y, y ∈ choices) _, by funext i; cases i <;> rfl⟩

end StencilBoxes

open StencilBoxes

/-- Use the specified factors when the same choices are needed at several periods. -/
theorem StencilBoxes.terms_perm (D : Diagram M) (lam : ℝ) (v : Tile M) (l m : List ℤ)
    (a : Fin 2 → ℤ) (b : ℤ) :
    (D.stencilTerms lam v l m a b).Perm (boxes D lam v l m a b).terms := by
  have hc (x : Assignment arity) :
      (∏ i, coeff i (x i)) = Complex.I ^ ((unpack (x true)).1 : ℕ) := by
    rw [Fintype.prod_bool]
    exact mul_one _
  simp only [Boxes.terms, boxes, hc]
  refine List.Perm.trans ?_ (choices_perm.map _)
  rw [List.map_map]
  rfl

/-- The eight terms of a mixed stencil are a product of two local choices, with their
coefficients and multiplicities. The centres are the ends of the two common prefixes. -/
theorem stencil_boxes (D : Diagram M) (lam : ℝ) (v : Tile M) (l m : List ℤ)
    (a : Fin 2 → ℤ) (b : ℤ) :
    ∃ p : Boxes M Bool, p.center true = pathEnd v l ∧ p.center false = pathEnd v m ∧
      (D.stencilTerms lam v l m a b).Perm p.terms :=
  ⟨boxes D lam v l m a b, rfl, rfl, terms_perm D lam v l m a b⟩

end StatMech.Tiles.Diagram
