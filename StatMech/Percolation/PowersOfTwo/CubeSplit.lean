module

public import StatMech.Percolation.PowersOfTwo.Cube
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Large components on the cube

Let `F` and `B` be sets of points of the cube `{0,1}^m`, and `G = F \ B`. Take a point `y` and
directions `i ≠ j`. For most triples `(y, i, j)` let there be, for a positive proportion of the
directions `l`, three points of `F` that lead from `y`, by changes of the digits `l`, `i`, `j`, to a
neighbour of the point with the digits `i` and `j` of `y` changed. If `B` has at most `2^m / m^4`
points, then for most triples one of these paths runs in `G`. By the isoperimetric inequality no
union of components of `G` can then have more than of the order of `2^m / m` points inside and
outside. So one component of `G` contains all but `C 2^m / m` points of `F`.

* `exists_class`: a set that cannot be divided into two large unions of classes has a class that
  contains almost all of it.
* `CubeJoined`: points joined by a path in a set.
* `CubeSplit.exists_component`: the large component.
-/
@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Excess

/-- If every union of classes of `G` has at most `ε` points, or all but at most `ε` points of `G`,
and `G` has more than `3 ε` points, then one class contains all but at most `ε` points of `G`. -/
theorem exists_class {α : Type*} [DecidableEq α] {G : Finset α} {r : α → α → Prop}
    (hr : ∀ x ∈ G, r x x) (ht : ∀ x y z, r x y → r y z → r x z) {ε : ℝ}
    (h : ∀ U ⊆ G, (∀ x ∈ U, ∀ y ∈ G, r x y → y ∈ U) → (#U : ℝ) ≤ ε ∨ (#(G \ U) : ℝ) ≤ ε)
    (hG : 3 * ε < #G) : ∃ x ∈ G, (#{y ∈ G | ¬r x y} : ℝ) ≤ ε := by
  have hε : 0 ≤ ε := by
    rcases h ∅ (empty_subset _) (by simp) with h | h
    · simpa using h
    · rw [sdiff_empty] at h
      have : (0 : ℝ) ≤ #G := Nat.cast_nonneg _
      linarith
  by_contra! hno
  obtain ⟨P, hP⟩ : ∃ P : Finset α → Prop, ∀ U, P U ↔
      (∀ x ∈ U, ∀ y ∈ G, r x y → y ∈ U) ∧ (#U : ℝ) ≤ ε := ⟨_, fun _ ↦ Iff.rfl⟩
  obtain ⟨U, hU, hmax⟩ := exists_max_image (G.powerset.filter P) card ⟨∅, mem_filter.mpr
    ⟨empty_mem_powerset G, (hP _).mpr ⟨fun x hx ↦ (notMem_empty x hx).elim, by simpa using hε⟩⟩⟩
  obtain ⟨hUc, hUε⟩ := (hP U).mp (mem_filter.mp hU).2
  have hUG := mem_powerset.mp (mem_filter.mp hU).1
  obtain ⟨x, hxG, hxU⟩ : ∃ x ∈ G, x ∉ U := by
    by_contra! hall
    have : (#G : ℝ) ≤ #U := Nat.cast_le.mpr (card_le_card hall)
    linarith
  set W := {y ∈ G | r x y} with hW
  have hWG : W ⊆ G := filter_subset _ _
  have hWc (y) (hy : y ∈ W) (z) (hz : z ∈ G) (hyz : r y z) : z ∈ W :=
    mem_filter.mpr ⟨hz, ht _ _ _ (mem_filter.mp hy).2 hyz⟩
  have hWε : (#W : ℝ) ≤ ε := by
    refine (h W hWG hWc).resolve_right fun h' ↦ (hno x hxG).not_ge ?_
    have : G \ W = {y ∈ G | ¬r x y} := by
      ext y
      simp only [hW, mem_sdiff, mem_filter]
      tauto
    rwa [this] at h'
  have hlt : #U < #(U ∪ W) := card_lt_card ⟨subset_union_left, fun h' ↦
    hxU (h' (mem_union_right _ (mem_filter.mpr ⟨hxG, hr x hxG⟩)))⟩
  have hUW : U ∪ W ⊆ G := union_subset hUG hWG
  have hc : ∀ y ∈ U ∪ W, ∀ z ∈ G, r y z → z ∈ U ∪ W := fun y hy z hz hyz ↦
    (mem_union.mp hy).elim (fun h ↦ mem_union_left _ (hUc y h z hz hyz))
      fun h ↦ mem_union_right _ (hWc y h z hz hyz)
  have h₁ : ¬(#(U ∪ W) : ℝ) ≤ ε := fun h' ↦ hlt.not_ge
    (hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hUW, (hP _).mpr ⟨hc, h'⟩⟩))
  have h₂ := (h _ hUW hc).resolve_left h₁
  have h₃ : (#G : ℝ) ≤ #(U ∪ W) + #(G \ (U ∪ W)) := by
    rw [← Nat.cast_add, add_comm, card_sdiff_add_card_eq_card hUW]
  have h₄ : (#(U ∪ W) : ℝ) ≤ #U + #W := by exact_mod_cast card_union_le U W
  linarith

/-- `x` and `y` are joined by a path that changes one digit at a time and whose points after `x`
lie in `F`. -/
def CubeJoined {m : ℕ} (F : Finset (Fin m → Bool)) (x y : Fin m → Bool) : Prop :=
  Relation.ReflTransGen (fun u v ↦ v ∈ F ∧ ∃ i, v = Function.update u i (!u i)) x y

namespace CubeSplit

variable {m : ℕ} {F B G S : Finset (Fin m → Bool)} {q : ℝ}

/-- `x` with the digit `i` changed. -/
abbrev toggle (x : Fin m → Bool) (i : Fin m) : Fin m → Bool := Function.update x i (!x i)

theorem toggle_toggle (x : Fin m → Bool) (i : Fin m) : toggle (toggle x i) i = x := by
  simp [toggle]

theorem toggle_comm (x : Fin m → Bool) (i j : Fin m) :
    toggle (toggle x i) j = toggle (toggle x j) i := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  · funext k
    by_cases hi : k = i
    · subst hi
      simp [toggle, h]
    · by_cases hj : k = j
      · subst hj
        simp [toggle, h.symm]
      · simp [toggle, hi, hj]

theorem toggle_injective (i : Fin m) : Function.Injective fun x : Fin m → Bool ↦ toggle x i :=
  fun x y h ↦ by rw [← toggle_toggle x i, show toggle x i = toggle y i from h, toggle_toggle]

/-! ### Exceptional triples -/

/-- For some direction `l` the points `y + l`, `y + l + i` and `y + l + i + j` lie in `G`. -/
def Via (G : Finset (Fin m → Bool)) (y : Fin m → Bool) (i j : Fin m) : Prop :=
  ∃ l, toggle y l ∈ G ∧ toggle (toggle y l) i ∈ G ∧ toggle (toggle (toggle y l) i) j ∈ G

/-- The triples `(y, i, j)`, `i ≠ j`, without such a direction. -/
def exceptional (G : Finset (Fin m → Bool)) : Finset ((Fin m → Bool) × Fin m × Fin m) :=
  {t | t.2.1 ≠ t.2.2 ∧ ¬Via G t.1 t.2.1 t.2.2}

theorem mem_exceptional {y : Fin m → Bool} {i j : Fin m} (hij : i ≠ j) (h : ¬Via G y i j) :
    (y, i, j) ∈ exceptional G := mem_filter.mpr ⟨mem_univ _, hij, h⟩

/-- The set `S` is a union of components of `G`. -/
def Closed (G S : Finset (Fin m → Bool)) : Prop := ∀ u ∈ S, ∀ i, toggle u i ∈ G → toggle u i ∈ S

/-- The points with a neighbour in `S`. -/
def nbrs (S : Finset (Fin m → Bool)) : Finset (Fin m → Bool) := {x | ∃ i, toggle x i ∈ S}

theorem mem_nbrs {x : Fin m → Bool} : x ∈ nbrs S ↔ ∃ i, toggle x i ∈ S := by simp [nbrs]

theorem card_le_nbrs (hm : 0 < m) (S : Finset (Fin m → Bool)) : #S ≤ #(nbrs S) :=
  card_le_card_of_injOn (fun x ↦ toggle x ⟨0, hm⟩)
    (fun x hx ↦ mem_nbrs.mpr ⟨⟨0, hm⟩, by rw [toggle_toggle]; exact hx⟩) (toggle_injective _).injOn

/-- The points with neighbours both in `S` and in `G \ S`, or in neither. -/
def mixed (G S : Finset (Fin m → Bool)) : Finset (Fin m → Bool) :=
  {x | x ∈ nbrs S ↔ x ∈ nbrs (G \ S)}

theorem card_mixed_le (hm : 2 ≤ m) (hS : Closed G S) :
    #(mixed G S) ≤ 2 * #(exceptional G) := by
  have hsub : mixed G S ⊆ (exceptional G).image (fun t ↦ toggle t.1 t.2.1) ∪
      (exceptional G).image fun t ↦ t.1 := by
    intro x hx
    have hx := (mem_filter.mp hx).2
    by_cases h : x ∈ nbrs S
    · obtain ⟨i, hi⟩ := mem_nbrs.mp h
      obtain ⟨j, hj⟩ := mem_nbrs.mp (hx.mp h)
      have hij : i ≠ j := by
        rintro rfl
        exact (mem_sdiff.mp hj).2 hi
      refine mem_union_left _ (mem_image.mpr ⟨(toggle x i, i, j), mem_exceptional hij ?_,
        toggle_toggle x i⟩)
      rintro ⟨l, h₁, h₂, h₃⟩
      have h₄ := hS _ (hS _ (hS _ hi l h₁) i h₂) j h₃
      have he : toggle (toggle (toggle (toggle (toggle x i) l) i) j) l = toggle x j := by
        rw [toggle_comm (toggle x i) l i, toggle_toggle, toggle_comm (toggle x l) j l, toggle_toggle]
      have h₅ := hS _ h₄ l (by rw [he]; exact (mem_sdiff.mp hj).1)
      rw [he] at h₅
      exact (mem_sdiff.mp hj).2 h₅
    · have h' : x ∉ nbrs (G \ S) := fun h' ↦ h (hx.mpr h')
      refine mem_union_right _ (mem_image.mpr ⟨(x, ⟨0, by omega⟩, ⟨1, by omega⟩),
        mem_exceptional (by simp) ?_, rfl⟩)
      rintro ⟨l, h₁, -, -⟩
      by_cases hl : toggle x l ∈ S
      · exact h (mem_nbrs.mpr ⟨l, hl⟩)
      · exact h' (mem_nbrs.mpr ⟨l, mem_sdiff.mpr ⟨h₁, hl⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h₁ := card_image_le (s := exceptional G) (f := fun t ↦ toggle t.1 t.2.1)
  have h₂ := card_image_le (s := exceptional G) (f := fun t ↦ t.1)
  omega

/-- The points with a neighbour in `S`, but none in `G \ S`. -/
def pure (G S : Finset (Fin m → Bool)) : Finset (Fin m → Bool) := nbrs S \ nbrs (G \ S)

theorem card_boundary_le (hm : 2 ≤ m) (hS : Closed G S) :
    #{e : (Fin m → Bool) × Fin m | e.1 ∈ pure G S ∧
      Function.update e.1 e.2 (!e.1 e.2) ∉ pure G S} ≤ 3 * m * #(exceptional G) := by
  have hsub : ({e : (Fin m → Bool) × Fin m | e.1 ∈ pure G S ∧
      Function.update e.1 e.2 (!e.1 e.2) ∉ pure G S} : Finset _) ⊆
        (exceptional G).image (fun t ↦ (t.1, t.2.1)) ∪
          (mixed G S ×ˢ (univ : Finset (Fin m))).image fun e ↦ (toggle e.1 e.2, e.2) := by
    rintro ⟨x, i⟩ he
    obtain ⟨-, hx, hz⟩ := mem_filter.mp he
    simp only at hx hz
    by_cases hmix : toggle x i ∈ mixed G S
    · exact mem_union_right _ (mem_image.mpr ⟨(toggle x i, i), mem_product.mpr ⟨hmix, mem_univ _⟩,
        by simp only [toggle_toggle]⟩)
    have hx := mem_sdiff.mp hx
    have hz₁ : toggle x i ∉ nbrs S := fun h ↦ by
      by_cases h' : toggle x i ∈ nbrs (G \ S)
      · exact hmix (mem_filter.mpr ⟨mem_univ _, by simp [h, h']⟩)
      · exact hz (mem_sdiff.mpr ⟨h, h'⟩)
    obtain ⟨j, hj⟩ : ∃ j : Fin m, i ≠ j := by
      by_cases h : (i : ℕ) = 0
      · exact ⟨⟨1, by omega⟩, fun h' ↦ by simp [h'] at h⟩
      · exact ⟨⟨0, by omega⟩, fun h' ↦ h (by simp [h'])⟩
    refine mem_union_left _ (mem_image.mpr ⟨(x, i, j), mem_exceptional hj ?_, rfl⟩)
    rintro ⟨l, h₁, h₂, -⟩
    have h₃ : toggle x l ∈ S := by
      by_contra h
      exact hx.2 (mem_nbrs.mpr ⟨l, mem_sdiff.mpr ⟨h₁, h⟩⟩)
    refine hz₁ (mem_nbrs.mpr ⟨l, ?_⟩)
    rw [toggle_comm]
    exact hS _ h₃ i h₂
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h₁ := card_image_le (s := exceptional G) (f := fun t ↦ (t.1, t.2.1))
  have h₂ := card_image_le (s := mixed G S ×ˢ (univ : Finset (Fin m)))
    (f := fun e ↦ (toggle e.1 e.2, e.2))
  rw [card_product, card_univ, Fintype.card_fin] at h₂
  have h₃ := Nat.mul_le_mul_right m (card_mixed_le hm hS)
  have h₄ := Nat.mul_le_mul_right #(exceptional G) (by omega : 1 ≤ m)
  calc _ ≤ #(exceptional G) + 2 * #(exceptional G) * m := by omega
    _ ≤ 1 * #(exceptional G) * m + 2 * #(exceptional G) * m := by nlinarith
    _ = _ := by ring

theorem card_or_card_le (hm : 2 ≤ m) (hS : Closed G S) :
    (#S : ℝ) ≤ 6 * m * #(exceptional G) ∨ (#(G \ S) : ℝ) ≤ 6 * m * #(exceptional G) := by
  have h₁ := edge_boundary m (pure G S)
  have h₂ : (#{e : (Fin m → Bool) × Fin m | e.1 ∈ pure G S ∧
      Function.update e.1 e.2 (!e.1 e.2) ∉ pure G S} : ℝ) ≤ 3 * m * #(exceptional G) := by
    exact_mod_cast card_boundary_le hm hS
  have h₃ : (#(mixed G S) : ℝ) ≤ 2 * #(exceptional G) := by exact_mod_cast card_mixed_le hm hS
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hE : (0 : ℝ) ≤ #(exceptional G) := Nat.cast_nonneg _
  have h₄ : (3 : ℝ) / 2 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hmE : 2 * (#(exceptional G) : ℝ) ≤ m * #(exceptional G) :=
    mul_le_mul_of_nonneg_right hm' hE
  have h₅ : min (#(pure G S) : ℝ) (2 ^ m - #(pure G S)) ≤ 4 * m * #(exceptional G) := by
    by_contra! h
    have h₀ : (0 : ℝ) ≤ min (#(pure G S) : ℝ) (2 ^ m - #(pure G S)) := le_trans (by positivity) h.le
    have := mul_le_mul_of_nonneg_right h₄ h₀
    linarith
  rcases min_le_iff.mp h₅ with h | h
  · left
    have hsub : nbrs S ⊆ pure G S ∪ mixed G S := fun x hx ↦ by
      by_cases h' : x ∈ nbrs (G \ S)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by simp [hx, h']⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h'⟩)
    have h₆ : (#S : ℝ) ≤ #(pure G S) + #(mixed G S) := by
      exact_mod_cast (card_le_nbrs (by omega) S).trans
        ((card_le_card hsub).trans (card_union_le _ _))
    linarith
  · right
    have hsub : nbrs (G \ S) ⊆ (pure G S)ᶜ := fun x hx ↦
      mem_compl.mpr fun h ↦ (mem_sdiff.mp h).2 hx
    have h₆ : (#(G \ S) : ℝ) + #(pure G S) ≤ 2 ^ m := by
      have h₇ := (card_le_nbrs (by omega) (G \ S)).trans (card_le_card hsub)
      have h₈ := card_add_card_compl (pure G S)
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h₈
      have h₉ : #(G \ S) + #(pure G S) ≤ 2 ^ m := by omega
      exact_mod_cast h₉
    have : 0 ≤ (m : ℝ) * #(exceptional G) := by positivity
    linarith

/-! ### Triples with few paths in `F` -/

/-- The directions `l`, other than `i` and `j`, for which the points `y + l`, `y + l + i` and
`y + l + i + j` lie in `F`. -/
def paths (F : Finset (Fin m → Bool)) (y : Fin m → Bool) (i j : Fin m) : Finset (Fin m) :=
  {l | (l ≠ i ∧ l ≠ j) ∧ toggle y l ∈ F ∧ toggle (toggle y l) i ∈ F ∧ toggle (toggle (toggle y l) i) j ∈ F}

/-- The triples `(y, i, j)`, `i ≠ j`, with fewer than `q m` such directions. -/
def few (q : ℝ) (F : Finset (Fin m → Bool)) : Finset ((Fin m → Bool) × Fin m × Fin m) :=
  {t | t.2.1 ≠ t.2.2 ∧ (#(paths F t.1 t.2.1 t.2.2) : ℝ) < q * m}

/-- A point of `B` is met at most once for each choice of the directions. -/
theorem sum_hits_le {I : Type*} [Fintype I] (f : (Fin m → Bool) → I → Fin m → Fin m → Bool)
    (hf : ∀ i l, Function.Injective fun x ↦ f x i l) (B : Finset (Fin m → Bool)) :
    ∑ t : (Fin m → Bool) × I, #{l | f t.1 t.2 l ∈ B} ≤ Fintype.card I * m * #B := by
  simp only [card_filter]
  rw [Fintype.sum_prod_type_right]
  calc _ = ∑ i : I, ∑ l : Fin m, ∑ x, (if f x i l ∈ B then 1 else 0) :=
        sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ i : I, ∑ l : Fin m, #B := sum_le_sum fun i _ ↦ sum_le_sum fun l _ ↦ by
        rw [← card_filter]
        exact card_le_card_of_injOn (fun x ↦ f x i l) (fun x hx ↦ (mem_filter.mp hx).2)
          (hf i l).injOn
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring

theorem card_exceptional_le (hq : 0 < q) (hm : 0 < m) (F B : Finset (Fin m → Bool)) :
    (#(exceptional (F \ B)) : ℝ) ≤ #(few q F) + 3 * m ^ 2 * #B / q := by
  let f₁ (y : Fin m → Bool) (_ : Fin m × Fin m) (l : Fin m) := toggle y l
  let f₂ (y : Fin m → Bool) (p : Fin m × Fin m) (l : Fin m) := toggle (toggle y l) p.1
  let f₃ (y : Fin m → Bool) (p : Fin m × Fin m) (l : Fin m) := toggle (toggle (toggle y l) p.1) p.2
  let hits (t : (Fin m → Bool) × Fin m × Fin m) : ℕ :=
    #{l | f₁ t.1 t.2 l ∈ B} + #{l | f₂ t.1 t.2 l ∈ B} + #{l | f₃ t.1 t.2 l ∈ B}
  have hsum : ∑ t, hits t ≤ 3 * m ^ 3 * #B := by
    have h₁ := sum_hits_le f₁ (fun _ l ↦ toggle_injective l) B
    have h₂ := sum_hits_le f₂ (fun p l ↦ (toggle_injective p.1).comp (toggle_injective l)) B
    have h₃ := sum_hits_le f₃ (fun p l ↦
      (toggle_injective p.2).comp ((toggle_injective p.1).comp (toggle_injective l))) B
    simp only [Fintype.card_prod, Fintype.card_fin] at h₁ h₂ h₃
    simp only [hits, sum_add_distrib]
    calc _ ≤ m * m * m * #B + m * m * m * #B + m * m * m * #B := by omega
      _ = _ := by ring
  have hsub : exceptional (F \ B) ⊆ few q F ∪ univ.filter fun t ↦ q * m ≤ hits t := by
    rintro ⟨y, i, j⟩ ht
    obtain ⟨-, hij, hv⟩ := mem_filter.mp ht
    by_cases hf : (y, i, j) ∈ few q F
    · exact mem_union_left _ hf
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    have h₁ : q * m ≤ #(paths F y i j) := not_lt.mp fun h ↦ hf (mem_filter.mpr ⟨mem_univ _, hij, h⟩)
    refine h₁.trans (Nat.cast_le.mpr ?_)
    have hcov : paths F y i j ⊆ (({l | toggle y l ∈ B} : Finset (Fin m)) ∪
        ({l | toggle (toggle y l) i ∈ B} : Finset (Fin m))) ∪
          ({l | toggle (toggle (toggle y l) i) j ∈ B} : Finset (Fin m)) := fun l hl ↦ by
      obtain ⟨-, -, h₂, h₃, h₄⟩ := mem_filter.mp hl
      by_contra hno
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hno
      exact hv ⟨l, mem_sdiff.mpr ⟨h₂, hno.1.1⟩, mem_sdiff.mpr ⟨h₃, hno.1.2⟩,
        mem_sdiff.mpr ⟨h₄, hno.2⟩⟩
    exact (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hmany : (#(univ.filter fun t ↦ q * m ≤ (hits t : ℝ)) : ℝ) * (q * m) ≤ 3 * m ^ 3 * #B := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun t ↦ (hits t : ℝ)) _ fun t ht ↦ (mem_filter.mp ht).2).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ ↦ Nat.cast_nonneg _).trans ?_
    exact_mod_cast hsum
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h₁ : (#(univ.filter fun t ↦ q * m ≤ (hits t : ℝ)) : ℝ) ≤ 3 * m ^ 2 * #B / q := by
    rw [le_div_iff₀ hq]
    refine le_of_mul_le_mul_right ?_ hm'
    linarith
  have h₂ : (#(exceptional (F \ B)) : ℝ) ≤ #(few q F) +
      #(univ.filter fun t ↦ q * m ≤ (hits t : ℝ)) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith

theorem le_card (hq : 0 ≤ q) (hm : 2 ≤ m) (F : Finset (Fin m → Bool)) :
    q * (2 ^ m - #(few q F)) ≤ #F := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let D : Finset (Fin m → Bool) := {x | (x, ⟨0, by omega⟩, ⟨1, by omega⟩) ∈ few q F}
  have hD : #D ≤ #(few q F) := card_le_card_of_injOn
    (fun x ↦ (x, (⟨0, by omega⟩ : Fin m), (⟨1, by omega⟩ : Fin m)))
    (fun x hx ↦ (mem_filter.mp hx).2) fun x _ y _ h ↦ congrArg Prod.fst h
  have h₁ : ∑ x : Fin m → Bool, #{l | toggle x l ∈ F} ≤ m * #F := by
    have := sum_hits_le (I := Unit) (fun x _ l ↦ toggle x l) (fun _ l ↦ toggle_injective l) F
    rw [Fintype.sum_prod_type] at this
    simpa using this
  have h₂ (x) (hx : x ∈ Dᶜ) : q * m ≤ (#{l | toggle x l ∈ F} : ℝ) := by
    have hx : (x, ⟨0, by omega⟩, ⟨1, by omega⟩) ∉ few q F := fun h ↦
      mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    have h₃ : q * m ≤ #(paths F x ⟨0, by omega⟩ ⟨1, by omega⟩) :=
      not_lt.mp fun h ↦ hx (mem_filter.mpr ⟨mem_univ _, by simp, h⟩)
    exact h₃.trans (Nat.cast_le.mpr (card_le_card fun l hl ↦
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.2.1⟩))
  have h₃ : (#Dᶜ : ℝ) * (q * m) ≤ m * #F := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun x ↦ (#{l | toggle x l ∈ F} : ℝ)) _ h₂).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ ↦ Nat.cast_nonneg _).trans ?_
    exact_mod_cast h₁
  have h₄ : (#D : ℝ) + #Dᶜ = 2 ^ m := by
    have := card_add_card_compl D
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have h₅ : (#Dᶜ : ℝ) * q ≤ #F := le_of_mul_le_mul_right (by linarith) hm'
  have h₆ : (2 : ℝ) ^ m - #(few q F) ≤ #Dᶜ := by
    have : (#D : ℝ) ≤ #(few q F) := Nat.cast_le.mpr hD
    linarith
  exact (mul_le_mul_of_nonneg_left h₆ hq).trans (by linarith)

/-! ### The large component -/

/-- If at most `2^m / m²` triples have few paths in `F`, and `B` has at most `2^m / m⁴` points, then
some component of `F \ B` contains all but of the order of `2^m / m` points of `F`. -/
theorem exists_component (hq : 0 < q) (hq₁ : q ≤ 1) (hm : 2 ≤ m)
    (hmq : (18 * (1 + 3 / q) + 2) / q < m)
    (hF : (#(few q F) : ℝ) ≤ 2 ^ m / m ^ 2) (hB : (#B : ℝ) ≤ 2 ^ m / m ^ 4) :
    ∃ x ∈ F \ B, (#{y ∈ F | ¬CubeJoined (F \ B) x y} : ℝ) ≤ (6 * (1 + 3 / q) + 1) * 2 ^ m / m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  have hT : (0 : ℝ) < 2 ^ m := by positivity
  set T : ℝ := 2 ^ m
  set κ := 1 + 3 / q with hκ
  have hE : (#(exceptional (F \ B)) : ℝ) ≤ κ * T / m ^ 2 := by
    refine (card_exceptional_le hq (by omega) F B).trans ?_
    have h₁ : 3 * (m : ℝ) ^ 2 * #B / q ≤ 3 * m ^ 2 * (T / m ^ 4) / q := by gcongr
    have h₂ : 3 * (m : ℝ) ^ 2 * (T / m ^ 4) / q = 3 / q * (T / m ^ 2) := by field_simp
    have h₃ : κ * T / m ^ 2 = T / m ^ 2 + 3 / q * (T / m ^ 2) := by rw [hκ]; ring
    linarith
  have hε : 6 * m * (#(exceptional (F \ B)) : ℝ) ≤ 6 * κ * T / m := by
    refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq ?_
    field_simp
  have h4 : T / m ^ 4 ≤ T / m :=
    div_le_div_of_nonneg_left hT.le hm₀ (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (#F : ℝ) ≤ #(F \ B) + #B := by exact_mod_cast card_le_card_sdiff_add_card
  have hG : 3 * (6 * κ * T / m) < #(F \ B) := by
    have h₁ := le_card hq.le hm F
    have h₂ : q * (T / m ^ 2) ≤ T / m := by
      refine (mul_le_of_le_one_left (by positivity) hq₁).trans ?_
      exact div_le_div_of_nonneg_left hT.le hm₀ (le_self_pow₀ (by linarith) two_ne_zero)
    have h₅ : (18 * κ + 2) * (T / m) < q * T := by
      rw [div_lt_iff₀ hq] at hmq
      rw [← mul_div_assoc, div_lt_iff₀ hm₀]
      nlinarith
    have h₆ : 3 * (6 * κ * T / m) = 18 * κ * (T / m) := by ring
    have h₇ := mul_le_mul_of_nonneg_left hF hq.le
    linarith
  obtain ⟨x, hx, h⟩ := exists_class (G := F \ B) (r := CubeJoined (F \ B)) (fun _ _ ↦ .refl)
    (fun _ _ _ ↦ Relation.ReflTransGen.trans) (ε := 6 * κ * T / m) (fun U _ hc ↦
      (card_or_card_le hm fun u hu i hi ↦ hc u hu _ hi (.single ⟨hi, i, rfl⟩)).imp
        (·.trans hε) (·.trans hε)) hG
  refine ⟨x, hx, ?_⟩
  have hsub : {y ∈ F | ¬CubeJoined (F \ B) x y} ⊆ {y ∈ F \ B | ¬CubeJoined (F \ B) x y} ∪ B := by
    intro y hy
    obtain ⟨hyF, hy⟩ := mem_filter.mp hy
    by_cases hyB : y ∈ B
    · exact mem_union_right _ hyB
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyF, hyB⟩, hy⟩)
  have h₁ : (#{y ∈ F | ¬CubeJoined (F \ B) x y} : ℝ) ≤
      #{y ∈ F \ B | ¬CubeJoined (F \ B) x y} + #B := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have h₂ : (6 * κ + 1) * T / m = 6 * κ * T / m + T / m := by ring
  linarith

end CubeSplit
end StatMech.Excess
