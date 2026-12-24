module

public import StatMech.Percolation.PowersOfTwo.CubeSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Large components on the cube, with a larger set removed

Let `F` and `B` be sets of points of the cube `{0,1}^m`. For most points `v` and all directions
`a ≠ b` let there be, for a positive proportion of the directions `l`, a path in `F` from `v + a` to
`v + b` through `v + a + l`, `v + l` and `v + b + l`. If `B` has at most `τ 2^m / m` points, where
`τ` is small, then some component of `F \ B` contains all but `δ 2^m` points of `F`.

The bound for `B` has the right order: about `2^m` edges have to be destroyed to cut the cube into
two large pieces, and a point has only `m` edges. The proof is as follows. Let `S` be a union of
components of `F \ B` and `S'` the rest of `F \ B`. A point is *heavy* if a positive proportion of
its neighbours lie in `B`. If `v + a` lies in `S` and `v + b` in `S'`, then one of the points
`v + a`, `v`, `v + b` is heavy. So outside a set of order `|B|` a point has few neighbours in `S` or
few in `S'`, and neighbouring points are of the same kind. The isoperimetric inequality shows that
`S` or `S'` is small.

* `CubeCut.card_or_card_le`: `S` or `S'` is small.
* `CubeCut.exists_component`: the large component.
-/
@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Excess
namespace CubeCut
open CubeSplit

variable {m : ℕ} {F B X Y S : Finset (Fin m → Bool)} {q : ℝ} {v : Fin m → Bool} {a b l : Fin m}

/-! ### Neighbours in a set -/

/-- The number of neighbours of `v` in `X`. -/
def degree (X : Finset (Fin m → Bool)) (v : Fin m → Bool) : ℕ := #{j | toggle v j ∈ X}

theorem sum_degree (X : Finset (Fin m → Bool)) : ∑ v, degree X v = m * #X := by
  have h (j : Fin m) : ∑ v : Fin m → Bool, (if toggle v j ∈ X then 1 else 0) = #X := by
    rw [← card_filter]
    exact card_nbij' (toggle · j) (toggle · j) (fun v hv ↦ (mem_filter.mp hv).2)
      (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, by rwa [toggle_toggle]⟩)
      (fun v _ ↦ toggle_toggle v j) fun v _ ↦ toggle_toggle v j
  simp only [degree, card_filter]
  rw [sum_comm]
  simp [h]

theorem mul_card_le (X : Finset (Fin m → Bool)) (c : ℝ) :
    c * #{v | c ≤ degree X v} ≤ m * #X := by
  calc c * #{v | c ≤ degree X v} = ∑ v ∈ {v | c ≤ degree X v}, c := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ {v | c ≤ degree X v}, (degree X v : ℝ) :=
        sum_le_sum fun v hv ↦ (mem_filter.mp hv).2
    _ ≤ ∑ v, (degree X v : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
    _ = m * #X := by exact_mod_cast sum_degree X

/-- The points with a proportion of at least `q / 3` of their neighbours in `B`. -/
def heavy (q : ℝ) (B : Finset (Fin m → Bool)) : Finset (Fin m → Bool) :=
  {v | q * m / 3 ≤ degree B v}

theorem card_heavy_le (hq : 0 < q) (hm : 0 < m) (B : Finset (Fin m → Bool)) :
    (#(heavy q B) : ℝ) ≤ 3 / q * #B := by
  have h := mul_card_le B (q * m / 3)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_mul_eq_mul_div, le_div_iff₀ hq]
  refine le_of_mul_le_mul_left ?_ hm'
  change q * m / 3 * (#(heavy q B) : ℝ) ≤ _ at h
  linarith

/-! ### Points with few paths -/

/-- The points `v` such that, for some directions `a ≠ b`, few of the paths from `v + a` to `v + b`
lie in `F`. -/
def rare (q : ℝ) (F : Finset (Fin m → Bool)) : Finset (Fin m → Bool) :=
  {v | ∃ a b, (toggle v a, a, b) ∈ few q F}

theorem toggle_cancel (v : Fin m → Bool) (a l : Fin m) :
    toggle (toggle (toggle v a) l) a = toggle v l := by
  rw [toggle_comm (toggle v a) l a, toggle_toggle]

theorem mem_paths_toggle : l ∈ paths F (toggle v a) a b ↔ (l ≠ a ∧ l ≠ b) ∧
    toggle (toggle v a) l ∈ F ∧ toggle v l ∈ F ∧ toggle (toggle v b) l ∈ F := by
  rw [paths, mem_filter, toggle_cancel, toggle_comm v l b]
  simp

theorem le_card_paths (hv : v ∉ rare q F) (hab : a ≠ b) :
    q * m ≤ #(paths F (toggle v a) a b) := by
  by_contra! h
  exact hv (mem_filter.mpr ⟨mem_univ _, a, b, mem_filter.mpr ⟨mem_univ _, hab, h⟩⟩)

theorem exists_ne (hm : 2 ≤ m) (a : Fin m) : ∃ b, a ≠ b := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact (_root_.exists_ne a).imp fun _ ↦ Ne.symm

theorem le_degree (hm : 2 ≤ m) (hv : v ∉ rare q F) : q * m ≤ degree F v := by
  obtain ⟨b, hb⟩ := exists_ne hm ⟨0, by omega⟩
  refine (le_card_paths hv hb).trans (Nat.cast_le.mpr (card_le_card fun l hl ↦ ?_))
  exact mem_filter.mpr ⟨mem_univ _, (mem_paths_toggle.mp hl).2.2.1⟩

/-- The set `F` has a positive proportion of all points. -/
theorem le_card (hm : 2 ≤ m) (F : Finset (Fin m → Bool)) (hq : 0 ≤ q) :
    q * (2 ^ m - #(rare q F)) ≤ #F := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h₁ : (2 : ℝ) ^ m - #(rare q F) ≤ #{v : Fin m → Bool | q * m ≤ degree F v} := by
    have h₂ : (univ : Finset (Fin m → Bool)) ⊆
        ({v | q * m ≤ degree F v} : Finset (Fin m → Bool)) ∪ rare q F := by
      intro v _
      by_cases hv : v ∈ rare q F
      · exact mem_union_right _ hv
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, le_degree hm hv⟩)
    have h₃ := (card_le_card h₂).trans (card_union_le _ _)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h₃
    have h₄ : (2 : ℝ) ^ m ≤ #{v : Fin m → Bool | q * m ≤ degree F v} + #(rare q F) := by
      exact_mod_cast h₃
    linarith
  have h₂ := mul_card_le F (q * m)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ q * m)
  refine le_of_mul_le_mul_left ?_ hm'
  linarith

/-! ### The cut -/

/-- The points that have to be left out: those with few paths, the heavy points, and those with many
heavy neighbours. -/
def bad (q : ℝ) (F B : Finset (Fin m → Bool)) : Finset (Fin m → Bool) :=
  rare q F ∪ heavy q B ∪ ({v | q * m / 12 ≤ degree (heavy q B) v} : Finset (Fin m → Bool))

theorem card_bad_le (hq : 0 < q) (hm : 0 < m) (F B : Finset (Fin m → Bool)) :
    (#(bad q F B) : ℝ) ≤ #(rare q F) + (1 + 12 / q) * (3 / q) * #B := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h₁ : (#(bad q F B) : ℝ) ≤ #(rare q F) + #(heavy q B) +
      #{v : Fin m → Bool | q * m / 12 ≤ degree (heavy q B) v} := by
    exact_mod_cast (card_union_le _ _).trans (add_le_add_left (card_union_le _ _) _)
  have h₂ := card_heavy_le hq hm B
  have h₃ : (#{v : Fin m → Bool | q * m / 12 ≤ degree (heavy q B) v} : ℝ) ≤
      12 / q * #(heavy q B) := by
    have h := mul_card_le (heavy q B) (q * m / 12)
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    refine le_of_mul_le_mul_left ?_ hm'
    linarith
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 12 / q)
  linarith

/-- If `v + a` lies in `S` and `v + b` in the rest of `F \ B`, then `v + a`, `v` or `v + b` is
heavy. -/
theorem heavy_of_mem (hS : Closed (F \ B) S) (hv : v ∉ rare q F) (hv' : v ∉ heavy q B)
    (ha : toggle v a ∈ S) (hb : toggle v b ∈ (F \ B) \ S) :
    toggle v a ∈ heavy q B ∨ toggle v b ∈ heavy q B := by
  have hab : a ≠ b := by
    rintro rfl
    exact (mem_sdiff.mp hb).2 ha
  by_contra! h
  have hlt {u : Fin m → Bool} (hu : u ∉ heavy q B) : (degree B u : ℝ) < q * m / 3 := by
    by_contra! h'
    exact hu (mem_filter.mpr ⟨mem_univ _, h'⟩)
  have hsub : paths F (toggle v a) a b ⊆ ({j | toggle (toggle v a) j ∈ B} : Finset (Fin m)) ∪
      ({j | toggle v j ∈ B} : Finset (Fin m)) ∪
      ({j | toggle (toggle v b) j ∈ B} : Finset (Fin m)) := by
    intro l hl
    obtain ⟨_, h₁, h₂, h₃⟩ := mem_paths_toggle.mp hl
    by_contra hno
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hno
    obtain ⟨⟨n₁, n₂⟩, n₃⟩ := hno
    have s₁ := hS _ ha l (mem_sdiff.mpr ⟨h₁, n₁⟩)
    have s₂ := hS _ s₁ a (by rw [toggle_cancel]; exact mem_sdiff.mpr ⟨h₂, n₂⟩)
    rw [toggle_cancel] at s₂
    have s₃ := hS _ s₂ b (by rw [toggle_comm]; exact mem_sdiff.mpr ⟨h₃, n₃⟩)
    rw [toggle_comm] at s₃
    have s₄ := hS _ s₃ l (by rw [toggle_toggle]; exact (mem_sdiff.mp hb).1)
    rw [toggle_toggle] at s₄
    exact (mem_sdiff.mp hb).2 s₄
  have h₁ := le_card_paths hv hab
  have h₂ : (#(paths F (toggle v a) a b) : ℝ) ≤
      degree B (toggle v a) + degree B v + degree B (toggle v b) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (add_le_add_left (card_union_le _ _) _))
  linarith [hlt h.1, hlt h.2, hlt hv']

/-- Outside the bad set a point has few neighbours in `S`, or few in the rest of `F \ B`. -/
theorem degree_lt_or_lt (hS : Closed (F \ B) S) (hv : v ∉ bad q F B) :
    (degree S v : ℝ) < q * m / 12 ∨ (degree ((F \ B) \ S) v : ℝ) < q * m / 12 := by
  simp only [bad, mem_union, mem_filter, mem_univ, true_and, not_or, not_le] at hv
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hv
  by_cases h : ∃ a, toggle v a ∈ S ∧ toggle v a ∉ heavy q B
  · obtain ⟨a, ha, ha'⟩ := h
    refine .inr (lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card fun b hb ↦ ?_)) h₃)
    exact mem_filter.mpr ⟨mem_univ _,
      (heavy_of_mem hS h₁ h₂ ha (mem_filter.mp hb).2).resolve_left ha'⟩
  · push Not at h
    refine .inl (lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card fun a ha ↦ ?_)) h₃)
    exact mem_filter.mpr ⟨mem_univ _, h a (mem_filter.mp ha).2⟩

/-- The points outside the bad set with few neighbours outside `S`. -/
def side (q : ℝ) (F B S : Finset (Fin m → Bool)) : Finset (Fin m → Bool) :=
  {v | v ∉ bad q F B ∧ (degree ((F \ B) \ S) v : ℝ) < q * m / 12}

theorem degree_heavy_lt (hv : v ∉ bad q F B) : (degree B v : ℝ) < q * m / 3 := by
  simp only [bad, heavy, mem_union, mem_filter, mem_univ, true_and, not_or, not_le] at hv
  exact hv.1.2

theorem not_mem_rare (hv : v ∉ bad q F B) : v ∉ rare q F := fun h ↦
  hv (mem_union_left _ (mem_union_left _ h))

/-- An edge that leaves the side of `S` ends in the bad set. -/
theorem mem_bad_of_edge (hq : 0 < q) (hm : 2 ≤ m) (hS : Closed (F \ B) S) (hv : v ∈ side q F B S)
    (hv' : toggle v a ∉ side q F B S) : toggle v a ∈ bad q F B := by
  by_contra hbad
  obtain ⟨h₁, h₂⟩ := (mem_filter.mp hv).2
  have h₃ : (degree S (toggle v a) : ℝ) < q * m / 12 :=
    (degree_lt_or_lt hS hbad).resolve_right fun h ↦ hv' (mem_filter.mpr ⟨mem_univ _, hbad, h⟩)
  obtain ⟨b, hb⟩ := exists_ne hm a
  have hsub : paths F (toggle v a) a b ⊆ ({j | toggle v j ∈ B} : Finset (Fin m)) ∪
      ({j | toggle (toggle v a) j ∈ B} : Finset (Fin m)) ∪
      ({j | toggle v j ∈ (F \ B) \ S} : Finset (Fin m)) ∪
      ({j | toggle (toggle v a) j ∈ S} : Finset (Fin m)) := by
    intro l hl
    obtain ⟨_, p₁, p₂, _⟩ := mem_paths_toggle.mp hl
    by_contra hno
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hno
    obtain ⟨⟨⟨n₁, n₂⟩, n₃⟩, n₄⟩ := hno
    have s₁ : toggle v l ∈ S := by
      by_contra h
      exact n₃ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨p₂, n₁⟩, h⟩)
    have s₂ := hS _ s₁ a (by rw [toggle_comm]; exact mem_sdiff.mpr ⟨p₁, n₂⟩)
    rw [toggle_comm] at s₂
    exact n₄ s₂
  have h₄ := le_card_paths (not_mem_rare h₁) hb
  have h₅ : (#(paths F (toggle v a) a b) : ℝ) ≤ degree B v + degree B (toggle v a) +
      degree ((F \ B) \ S) v + degree S (toggle v a) := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add_left
      ((card_union_le _ _).trans (add_le_add_left (card_union_le _ _) _)) _))
  have h₆ : 0 < q * m := mul_pos hq (Nat.cast_pos.mpr (by omega))
  linarith [degree_heavy_lt h₁, degree_heavy_lt hbad]

theorem degree_eq_zero_of_mem (hS : Closed (F \ B) S) (hv : v ∈ S) :
    degree ((F \ B) \ S) v = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ h ↦ ?_)
  exact (mem_sdiff.mp h).2 (hS _ hv j (mem_sdiff.mp h).1)

theorem degree_eq_zero_of_mem' (hS : Closed (F \ B) S) (hv : v ∈ (F \ B) \ S) :
    degree S v = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ h ↦ ?_)
  have := hS _ h j (by rw [toggle_toggle]; exact (mem_sdiff.mp hv).1)
  rw [toggle_toggle] at this
  exact (mem_sdiff.mp hv).2 this

theorem not_mem_side (hq : 0 < q) (hm : 2 ≤ m) (hS : Closed (F \ B) S)
    (hv : v ∈ (F \ B) \ S) : v ∉ side q F B S := by
  intro h
  obtain ⟨h₁, h₂⟩ := (mem_filter.mp h).2
  have h₃ := le_degree hm (not_mem_rare h₁)
  have h₄ : degree F v ≤ degree B v + degree S v + degree ((F \ B) \ S) v := by
    refine (card_le_card fun j hj ↦ ?_).trans
      ((card_union_le _ _).trans (add_le_add_left (card_union_le _ _) _))
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_sdiff] at hj ⊢
    tauto
  rw [degree_eq_zero_of_mem' hS hv, add_zero] at h₄
  have h₅ : (degree F v : ℝ) ≤ degree B v + degree ((F \ B) \ S) v := by exact_mod_cast h₄
  have h₆ : 0 < q * m := mul_pos hq (Nat.cast_pos.mpr (by omega))
  linarith [degree_heavy_lt h₁]

/-- A union of components of `F \ B`, or the rest of `F \ B`, is small. -/
theorem card_or_card_le (hq : 0 < q) (hm : 2 ≤ m) (hS : Closed (F \ B) S) :
    (#S : ℝ) ≤ 3 * m * #(bad q F B) ∨ (#((F \ B) \ S) : ℝ) ≤ 3 * m * #(bad q F B) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hb₀ : (0 : ℝ) ≤ #(bad q F B) := Nat.cast_nonneg _
  have h₁ := edge_boundary m (side q F B S)
  have h₂ : (#{e : (Fin m → Bool) × Fin m | e.1 ∈ side q F B S ∧
      Function.update e.1 e.2 (!e.1 e.2) ∉ side q F B S} : ℝ) ≤ m * #(bad q F B) := by
    have h : #{e : (Fin m → Bool) × Fin m | e.1 ∈ side q F B S ∧
        Function.update e.1 e.2 (!e.1 e.2) ∉ side q F B S} ≤
        #(bad q F B ×ˢ (univ : Finset (Fin m))) := by
      refine card_le_card_of_injOn (fun e ↦ (toggle e.1 e.2, e.2)) (fun e he ↦ ?_)
        fun e _ e' _ h ↦ ?_
      · obtain ⟨h, h'⟩ := (mem_filter.mp he).2
        exact mem_product.mpr ⟨mem_bad_of_edge hq hm hS h h', mem_univ _⟩
      · obtain ⟨h, h'⟩ := Prod.mk.injEq .. ▸ h
        refine Prod.ext ?_ h'
        rw [← h'] at h
        exact toggle_injective _ h
    rw [card_product, card_univ, Fintype.card_fin, mul_comm] at h
    exact_mod_cast h
  have h₃ : (#S : ℝ) ≤ #(side q F B S) + #(bad q F B) := by
    refine mod_cast (card_le_card fun v hv ↦ ?_).trans (card_union_le _ _)
    by_cases h : v ∈ bad q F B
    · exact mem_union_right _ h
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h, ?_⟩)
      rw [degree_eq_zero_of_mem hS hv, Nat.cast_zero]
      have : 0 < q * m := mul_pos hq (by linarith)
      linarith
  have h₄ : (#((F \ B) \ S) : ℝ) ≤ 2 ^ m - #(side q F B S) := by
    have h : #((F \ B) \ S) + #(side q F B S) ≤ 2 ^ m := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun v hv ↦ not_mem_side hq hm hS hv)]
      refine (card_le_univ _).trans_eq ?_
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h' : (#((F \ B) \ S) : ℝ) + #(side q F B S) ≤ 2 ^ m := by exact_mod_cast h
    linarith
  have h₅ : 1 ≤ √3 / 2 * 2 := by
    have : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
    linarith
  have h₆ : min (#(side q F B S) : ℝ) (2 ^ m - #(side q F B S)) ≤ 2 * (m * #(bad q F B)) := by
    have h₇ : 0 ≤ min (#(side q F B S) : ℝ) (2 ^ m - #(side q F B S)) :=
      le_min (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h₄)
    have h₈ := mul_le_mul_of_nonneg_right h₅ h₇
    linarith [h₁.trans h₂]
  have h₇ : 2 * (#(bad q F B) : ℝ) ≤ m * #(bad q F B) := mul_le_mul_of_nonneg_right hm' hb₀
  rcases min_le_iff.mp h₆ with h | h
  · left
    linarith
  · right
    linarith

/-! ### The large component -/

/-- If `B` and the set of the points with few paths have at most `τ 2^m / m` points, where `τ` is
small, then some component of `F \ B` contains all but `δ 2^m` points of `F`. -/
theorem exists_component (hq : 0 < q) (hq₁ : q ≤ 1) (hm : 2 ≤ m) {δ τ : ℝ} (hδ : 0 < δ)
    (hδq : δ ≤ q / 4) (hτ : 0 < τ) (hτδ : 6 * τ * (1 + (1 + 12 / q) * (3 / q)) ≤ δ)
    (hF : (#(rare q F) : ℝ) ≤ τ * 2 ^ m / m) (hB : (#B : ℝ) ≤ τ * 2 ^ m / m) :
    ∃ x ∈ F \ B, (#{y ∈ F | ¬CubeJoined (F \ B) x y} : ℝ) ≤ δ * 2 ^ m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  have hT : (0 : ℝ) < 2 ^ m := by positivity
  set T : ℝ := 2 ^ m
  set κ := (1 + 12 / q) * (3 / q) with hκ
  have hκ₀ : 0 < κ := by positivity
  have hτT : 0 < τ * T := by positivity
  have hdiv : τ * T / m ≤ τ * T / 2 := div_le_div_of_nonneg_left hτT.le two_pos hm'
  have hτ₂ : 6 * τ ≤ δ := by
    have : 0 < τ * κ := by positivity
    linarith
  have hτ₃ := mul_le_mul_of_nonneg_right hτ₂ hT.le
  have hε : 3 * m * (#(bad q F B) : ℝ) ≤ δ / 2 * T := by
    have h₁ := card_bad_le hq (by omega) F B
    have h₂ := mul_le_mul_of_nonneg_left hB hκ₀.le
    have h₃ : (#(bad q F B) : ℝ) ≤ (1 + κ) * (τ * T / m) := by linarith
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
    have h₄ : 3 * m * ((1 + κ) * (τ * T / m)) = 6 * τ * (1 + κ) / 2 * T := by field_simp; ring
    rw [h₄]
    gcongr
  have hcard : (#F : ℝ) ≤ #(F \ B) + #B := by exact_mod_cast card_le_card_sdiff_add_card
  have hG : 3 * (δ / 2 * T) < #(F \ B) := by
    have h₁ := le_card hm F hq.le
    have h₂ := mul_le_mul_of_nonneg_left hF hq.le
    have h₃ : q * (τ * T / m) ≤ τ * T / m := mul_le_of_le_one_left (by positivity) hq₁
    have h₄ := mul_le_mul_of_nonneg_right hδq hT.le
    have h₅ : 0 < q * T := by positivity
    linarith
  obtain ⟨x, hx, h⟩ := exists_class (G := F \ B) (r := CubeJoined (F \ B)) (fun _ _ ↦ .refl)
    (fun _ _ _ ↦ Relation.ReflTransGen.trans) (ε := δ / 2 * T) (fun U _ hc ↦
      (card_or_card_le hq hm fun u hu i hi ↦ hc u hu _ hi (.single ⟨hi, i, rfl⟩)).imp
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
  linarith

end CubeCut
end StatMech.Excess
