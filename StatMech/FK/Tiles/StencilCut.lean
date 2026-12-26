module

public import StatMech.FK.Tiles.Geometry
import Mathlib.Tactic.FinCases

/-!
# The first axis cut of a mixed difference

`Diagram.stencil_cut` factors the eight terms at any clear cut. The two extra steps of
each path stay on the side of its endpoint, whereas the common paths may cross the cut.
The two factors meet the local requirements of `Diagram.Scheme.cut`.
-/

@[expose] public section
noncomputable section
open Real Classical
namespace StatMech.Tiles.Diagram

variable {M r : ℕ} {axis : Bool} {k : ZMod M} {v : Tile M} {l m : List ℤ} {c : ℤ}
  {a : Fin 2 → ℤ} {b : ℤ} {lam : ℝ} {D E : Diagram M} {f : Flag M}

namespace StencilCut

private def touches (v : Tile M) (l : List ℤ) (c : ℤ) (i : Fin 2) (f : Flag M) : Prop :=
  let s := lastSide v (l ++ List.replicate i c) c
  f = s ∨ f = opp s

private def Far (r : ℕ) (axis : Bool) (k : ZMod M) (v : Tile M) (l : List ℤ) (c : ℤ) : Prop :=
  ∀ i f, touches v l c i f → ∀ g, OnCut axis k g → ¬Near (4 * r + 1) g.1 f.1

-- Either flag of a marked side is far from the cut. Use the opposite flag to reach
-- the next corner, where the second step starts.
private theorem Far.half (h : Far r axis k v l c) {i : Fin 2} (hf : touches v l c i f) :
    Half axis k f.1 ↔ Half axis k (pathEnd v l) := by
  have step (j : Fin 2) :
      let t := l ++ List.replicate j c
      let s := lastSide v t c
      (Half axis k s.1 ↔ Half axis k (pathEnd v t)) ∧
      (Half axis k (opp s).1 ↔ Half axis k s.1) ∧
      (Half axis k (pathEnd v (t ++ [c])) ↔ Half axis k (opp s).1) := by
    intro t s
    have hs := h j s (.inl rfl)
    have ho := h j (opp s) (.inr rfl)
    refine ⟨(half_iff_of_near hs (near_symm (near_sideAt (by omega) _ _))).symm, ?_, ?_⟩
    · by_contra hn
      exact hs s (fun e ↦ hn e.symm) ⟨0, 0, by simp; omega, by simp; omega, by simp [move]⟩
    · apply half_iff_of_near ho
      rw [pathEnd_append, show s = sideAt (pathEnd v t) (c : ZMod 4) from rfl]
      rw [opp_sideAt (pathEnd v t) (c : ZMod 4)]
      exact near_symm (near_sideAt (by omega) _ _)
  have base : Half axis k (pathEnd v (l ++ List.replicate i c)) ↔ Half axis k (pathEnd v l) := by
    fin_cases i
    · simp
    · obtain ⟨h₁, h₂, h₃⟩ := step 0
      simpa using h₃.trans (h₂.trans h₁)
  obtain ⟨h₁, h₂, -⟩ := step i
  rcases hf with rfl | rfl
  exacts [h₁.trans base, h₂.trans (h₁.trans base)]

private theorem string_off (θ : ℝ) (i : Fin 2) (h : ∀ j, ¬touches v l c j f) :
    pathString θ v (l ++ List.replicate i c) f = pathString θ v l f := by
  have h₀ := h 0
  simp only [touches, lastSide, Fin.val_zero, List.replicate_zero, List.append_nil, not_or] at h₀
  rw [pathString_append]
  fin_cases i <;> simp [pathString, h₀.1, h₀.2]

private theorem same_mark {c' : ℤ} {i i' : Fin 2} (h : D.Same E f)
    (hs : (c = c' ∧ i = i') ∨ ((∀ j, ¬touches v l c j f) ∧ (∀ j, ¬touches v l c' j f))) :
    (D.mark lam v (l ++ List.replicate i c) c).Same
      (E.mark lam v (l ++ List.replicate i' c') c') f := by
  refine ⟨h.wall, h.base, h.high, ?_, ?_⟩
  all_goals
    rcases hs with ⟨rfl, rfl⟩ | ⟨h₁, h₂⟩
    · simp only [mark, h.string, h.source]
    · have hn := h₁ i
      have hn' := h₂ i'
      simp only [touches, lastSide] at hn hn'
      simp only [mark, h.string, h.source, string_off _ _ h₁, string_off _ _ h₂, ite_eq_right hn,
        ite_eq_right hn']

private abbrev Index := (Fin 2 × Fin 2) × Fin 2

-- Freeze the choice of any marker on the other side of the cut.
private def choices (x y : Bool) : List Index :=
  (if x then [(0, 0), (0, 1), (1, 0), (1, 1)] else [(0, 0)]) ×ˢ
    (if y then [0, 1] else [0])

private def merge (x y : Bool) (ij : Index × Index) : Index :=
  (if x then ij.1.1 else ij.2.1, if y then ij.1.2 else ij.2.2)

private theorem choices_perm (x y : Bool) : (choices true true).Perm
    ((choices x y ×ˢ choices (!x) (!y)).map (merge x y)) := by
  cases x <;> cases y <;> decide

private def entry (lam : ℝ) (D : Diagram M) (v : Tile M) (l m : List ℤ) (a : Fin 2 → ℤ)
    (b : ℤ) (i : Index) : Diagram M :=
  D.term lam v (l ++ List.replicate i.1.2 (a i.1.1)) (a i.1.1) (m ++ List.replicate i.2 b) b

private theorem stencil_eq_map :
    D.stencilTerms lam v l m a b = (choices true true).map
      (fun i ↦ (Complex.I ^ (i.1.1 : ℕ), entry lam D v l m a b i)) := rfl

private theorem far_of_clear
    (hc : ∀ p ∈ D.stencilTerms lam v l m a b, p.2.Clear r axis k) :
    (∀ e, Far r axis k v l (a e)) ∧ Far r axis k v m b := by
  have h (e i j : Fin 2) (f : Flag M) (g : Flag M) (hg : OnCut axis k g)
      (hn : Near (4 * r + 1) g.1 f.1) :
      ¬touches v l (a e) i f ∧ ¬touches v m b j f := by
    have hm : ((e, i), j) ∈ choices true true := (by decide : ∀ t, t ∈ choices true true) _
    rw [stencil_eq_map] at hc
    have hs := ((hc _ (List.mem_map_of_mem hm)).flag f g hg hn).2
    simp only [entry, term, mark] at hs
    split_ifs at hs with h₁ h₂
    exact ⟨h₂, h₁⟩
  exact ⟨fun e i f hf g hg hn ↦ (h e i 0 f g hg hn).1 hf,
    fun j f hf g hg hn ↦ (h 0 0 j f g hg hn).2 hf⟩

private theorem same_entry (i j : Index)
    (hz : i.1 = j.1 ∨ ∀ e s, ¬touches v l (a e) s f)
    (hu : i.2 = j.2 ∨ ∀ s, ¬touches v m b s f) :
    (entry lam D v l m a b i).Same (entry lam D v l m a b j) f := by
  refine same_mark (same_mark ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_) ?_
  · rcases hz with h | h
    · exact .inl ⟨by rw [h], by rw [h]⟩
    exact .inr ⟨h _, h _⟩
  · exact hu.elim (fun h ↦ .inl ⟨rfl, h⟩) (fun h ↦ .inr ⟨h, h⟩)

private theorem join_of_same (C : Diagram M) (hD : ∀ f, Half axis k f.1 → C.Same D f)
    (hE : ∀ f, ¬Half axis k f.1 → C.Same E f) : join axis k D E = C := by
  have h : ∀ f, (join axis k D E).Same C f := by
    intro f
    by_cases hf : Half axis k f.1
    · obtain ⟨hw, hb, hh, hs, hp⟩ := hD f hf
      constructor <;> simp only [join, ite_eq_left hf, hw, hb, hh, hs, hp]
    · obtain ⟨hw, hb, hh, hs, hp⟩ := hE f hf
      constructor <;> simp only [join, ite_eq_right hf, hw, hb, hh, hs, hp]
  cases C
  unfold join
  congr 1
  exacts [funext fun f ↦ (h f).wall, funext fun f ↦ (h f).base, funext fun f ↦ (h f).high,
    funext fun f ↦ (h f).string, funext fun f ↦ (h f).source]

private theorem join_entry {x y : Bool} (hz : ∀ e, Far r axis k v l (a e))
    (hu : Far r axis k v m b) (hx : x = true ↔ Half axis k (pathEnd v l))
    (hy : y = true ↔ Half axis k (pathEnd v m)) (i j : Index) :
    join axis k (entry lam D v l m a b i) (entry lam D v l m a b j) =
      entry lam D v l m a b (merge x y (i, j)) := by
  apply join_of_same
  · intro f hf
    apply same_entry
    · by_cases ex : x = true
      · exact .inl (ite_eq_left ex)
      exact .inr fun e s ht ↦ ex (hx.mpr (((hz e).half ht).mp hf))
    · by_cases ey : y = true
      · exact .inl (ite_eq_left ey)
      exact .inr fun s ht ↦ ey (hy.mpr ((hu.half ht).mp hf))
  · intro f hf
    apply same_entry
    · by_cases ex : x = true
      · exact .inr fun e s ht ↦ hf (((hz e).half ht).mpr (hx.mp ex))
      exact .inl (ite_eq_right ex)
    · by_cases ey : y = true
      · exact .inr fun s ht ↦ hf ((hu.half ht).mpr (hy.mp ey))
      exact .inl (ite_eq_right ey)

private def side (lam : ℝ) (D : Diagram M) (v : Tile M) (l m : List ℤ) (a : Fin 2 → ℤ) (b : ℤ)
    (x y : Bool) : Comb M :=
  (choices x y).map fun i ↦
    (if x then Complex.I ^ (i.1.1 : ℕ) else 1, entry lam D v l m a b i)

private theorem map_product (x y : Bool) {α : Type} (A B : Index → α) :
    ((choices x y).map A ×ˢ (choices (!x) (!y)).map B) =
      (choices x y ×ˢ choices (!x) (!y)).map fun p ↦ (A p.1, B p.2) := by
  cases x <;> cases y <;> rfl

private theorem side_perm {x y : Bool} (hz : ∀ e, Far r axis k v l (a e))
    (hu : Far r axis k v m b) (hx : x = true ↔ Half axis k (pathEnd v l))
    (hy : y = true ↔ Half axis k (pathEnd v m)) :
    (D.stencilTerms lam v l m a b).Perm ((side lam D v l m a b x y).join axis k
      (side lam D v l m a b (!x) (!y))) := by
  rw [stencil_eq_map]
  refine ((choices_perm x y).map _).trans ?_
  rw [Comb.join, side, side, map_product, List.map_map, List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  rintro ⟨i, j⟩ _
  exact Prod.ext (by cases x <;> simp [merge]) (join_entry hz hu hx hy i j).symm

private theorem side_props (x y : Bool) (hz : ∀ e, Far r axis k v l (a e))
    (hu : Far r axis k v m b)
    (hc : ∀ p ∈ D.stencilTerms lam v l m a b, p.2.Clear r axis k) :
    (∀ p ∈ side lam D v l m a b x y, p.2.Clear r axis k ∧ ‖p.1‖ ≤ 1) ∧
    ∀ p ∈ side lam D v l m a b x y, ∀ q ∈ side lam D v l m a b x y, p.2.Agree r axis k q.2 := by
  simp only [side, List.forall_mem_map]
  constructor
  · intro i _
    rw [stencil_eq_map] at hc
    have hm : i ∈ choices true true := (by decide : ∀ t, t ∈ choices true true) _
    exact ⟨hc _ (List.mem_map_of_mem hm), by cases x <;> simp⟩
  · intro i _ j _
    refine ⟨rfl, rfl, rfl, fun f g hg hn ↦ ?_⟩
    exact (same_entry (lam := lam) (D := D) (a := a) (b := b) i j
      (.inr fun e s h ↦ hz e s f h g hg hn) (.inr fun s h ↦ hu s f h g hg hn)).string

end StencilCut

open StencilCut

/-- **The first axis cut.** At any cut clear of the eight terms, the choices of marked
steps on its two sides vary independently. Their product gives all terms with multiplicity
and their coefficients, and both factors satisfy the agreement needed by `Scheme.cut`. -/
theorem stencil_cut (hc : ∀ p ∈ D.stencilTerms lam v l m a b, p.2.Clear r axis k) :
    ∃ A B : Comb M, (D.stencilTerms lam v l m a b).Perm (A.join axis k B) ∧
      (∀ p ∈ D.stencilTerms lam v l m a b ++ A ++ B, p.2.Clear r axis k ∧ ‖p.1‖ ≤ 1) ∧
      (∀ p ∈ A, ∀ q ∈ A, p.2.Agree r axis k q.2) ∧
      (∀ p ∈ B, ∀ q ∈ B, p.2.Agree r axis k q.2) := by
  obtain ⟨hz, hu⟩ := far_of_clear hc
  let x := decide (Half axis k (pathEnd v l))
  let y := decide (Half axis k (pathEnd v m))
  obtain ⟨hA, aA⟩ := side_props x y hz hu hc
  obtain ⟨hB, aB⟩ := side_props (!x) (!y) hz hu hc
  refine ⟨_, _, side_perm hz hu decide_eq_true_iff decide_eq_true_iff, ?_, aA, aB⟩
  intro p hp
  simp only [List.mem_append] at hp
  rcases hp with (h | h) | h
  exacts [⟨hc p h, norm_coeff_stencilTerms h⟩, hA p h, hB p h]

end StatMech.Tiles.Diagram
