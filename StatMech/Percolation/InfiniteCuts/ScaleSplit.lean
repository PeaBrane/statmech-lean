module

public import StatMech.Percolation.CutCount.CutSum
public import StatMech.Percolation.InfiniteCuts.Defs

/-!
# Split edges

An edge is split by a set `A` if exactly one of its ends lies in `A`. On a connected set of points
the split edges and the side of one point determine `A`. This gives a weighted count of the parts of
`A` in the outer layer of a cube.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount.ScaleSplit

variable {d : ℕ} {K K' A B : Set (Fin d → ℤ)}

theorem split_subset_inner (K A : Set (Fin d → ℤ)) : split K A ⊆ CutGlue.inner (grid d) K := by
  rintro _ ⟨x, hx, y, hy, h, rfl⟩
  refine ⟨h, fun v hv ↦ ?_⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  exacts [hx.1, hy.1]

theorem finite_split (hK : K.Finite) (A : Set (Fin d → ℤ)) : (split K A).Finite :=
  (CutGlue.finite_inner _ hK).subset (split_subset_inner K A)

theorem split_mono (h : K ⊆ K') : split K A ⊆ split K' A := by
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  exact ⟨x, ⟨h hx.1, hx.2⟩, y, ⟨h hy.1, hy.2⟩, hxy, rfl⟩

theorem split_inter (h : K ⊆ K') : split K (K' ∩ A) = split K A := by
  ext e
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, ⟨hx.1, hx.2.2⟩, y, ⟨hy.1, fun hA ↦ hy.2 ⟨h hy.1, hA⟩⟩, hxy, rfl⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, ⟨hx.1, h hx.1, hx.2⟩, y, ⟨hy.1, fun hA ↦ hy.2 hA.2⟩, hxy, rfl⟩

theorem mem_split_iff {x y : Fin d → ℤ} (hx : x ∈ K) (hy : y ∈ K) (h : (grid d).Adj x y) :
    s(x, y) ∈ split K A ↔ (x ∈ A ↔ y ∉ A) := by
  constructor
  · rintro ⟨a, ha, b, hb, -, hab⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iff_of_true ha.2 hb.2
    · exact iff_of_false hb.2 (not_not.mpr ha.2)
  · intro hxy
    by_cases hA : x ∈ A
    · exact ⟨x, ⟨hx, hA⟩, y, ⟨hy, hxy.mp hA⟩, h, rfl⟩
    · exact ⟨y, ⟨hy, not_not.mp fun hy' ↦ hA (hxy.mpr hy')⟩, x, ⟨hx, hA⟩, h.symm, Sym2.eq_swap⟩

/-- On a connected set the split edges and the side of one point determine all sides. -/
theorem mem_iff_of_split_eq (hK : ((grid d).induce K).Preconnected) (h : split K A = split K B)
    {x y : Fin d → ℤ} (hx : x ∈ K) (hy : y ∈ K) (hAB : x ∈ A ↔ x ∈ B) : y ∈ A ↔ y ∈ B := by
  have hw : ∀ {a b : K} (_ : ((grid d).induce K).Walk a b),
      ((a : Fin d → ℤ) ∈ A ↔ (a : Fin d → ℤ) ∈ B) →
        ((b : Fin d → ℤ) ∈ A ↔ (b : Fin d → ℤ) ∈ B) := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a c b hac w ih =>
      refine fun ha ↦ ih ?_
      have h1 := mem_split_iff (A := A) a.2 c.2 hac
      rw [h, mem_split_iff (A := B) a.2 c.2 hac] at h1
      tauto
  obtain ⟨w⟩ := hK ⟨x, hx⟩ ⟨y, hy⟩
  exact hw w hAB

/-- **Weighted count of the parts of a set in a connected set `K`.** The weight is a power of the
number of split edges. -/
theorem sum_pow_split_le (hK : K.Finite) (hc : ((grid d).induce K).Connected) {M : ℕ}
    (hM : (CutGlue.inner (grid d) K).ncard ≤ M) {w : ℝ} (hw : 0 ≤ w)
    (F : Finset (Set (Fin d → ℤ))) (hF : ∀ B ∈ F, B ⊆ K) :
    ∑ B ∈ F, w ^ (split K B).ncard ≤ 2 * (1 + w) ^ M := by
  classical
  obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
  set E := (CutGlue.finite_inner (grid d) hK).toFinset with hE
  let f : Set (Fin d → ℤ) → Bool × Finset (Sym2 (Fin d → ℤ)) :=
    fun B ↦ (decide (x ∈ B), (finite_split hK B).toFinset)
  have hf : Set.InjOn f F := by
    intro A hA B hB hAB
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hAB
    have h1' : x ∈ A ↔ x ∈ B := decide_eq_decide.mp h1
    have h2' : split K A = split K B := Set.Finite.toFinset_inj.mp h2
    ext y
    by_cases hy : y ∈ K
    · exact mem_iff_of_split_eq hc.preconnected h2' hx hy h1'
    · exact iff_of_false (fun h ↦ hy (hF A hA h)) fun h ↦ hy (hF B hB h)
  have hsub : F.image f ⊆ univ ×ˢ E.powerset := by
    intro p hp
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hp
    refine mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr fun e he ↦ ?_⟩
    exact (Set.Finite.mem_toFinset _).mpr
      (split_subset_inner K B ((Set.Finite.mem_toFinset _).mp he))
  have hEM : #E ≤ M := by rwa [hE, ← Set.ncard_eq_toFinset_card _ _]
  calc ∑ B ∈ F, w ^ (split K B).ncard = ∑ B ∈ F, w ^ #(f B).2 :=
        sum_congr rfl fun B _ ↦ by rw [Set.ncard_eq_toFinset_card _ (finite_split hK B)]
    _ = ∑ p ∈ F.image f, w ^ #p.2 := (sum_image (f := fun p ↦ w ^ #p.2) hf).symm
    _ ≤ ∑ p ∈ univ ×ˢ E.powerset, w ^ #p.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hw _
    _ = 2 * (1 + w) ^ #E := by
        have h := sum_pow_mul_eq_add_pow w 1 E
        simp only [one_pow, mul_one] at h
        rw [sum_product]
        simp only [h, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
        rw [add_comm]
    _ ≤ 2 * (1 + w) ^ M := by
        gcongr
        linarith

/-! ### Cubes -/

theorem finite_cube (d n : ℕ) : (cube d n).Finite :=
  CutSum.cube_eq_tile d n ▸ CutPlace.finite_tile _ _

/-- A cube of side `n` has at most `d n^d` edges. -/
theorem ncard_inner_cube_le (d n : ℕ) :
    (CutGlue.inner (grid d) (cube d n)).ncard ≤ d * n ^ d := by
  classical
  have h : CutGlue.inner (grid d) (cube d n) ⊆
      ↑((CutPlace.box (0 : Fin d → ℤ) n ×ˢ univ).image CutPlace.edge) := by
    rintro e ⟨he, hv⟩
    obtain ⟨⟨x, i⟩, rfl⟩ := CutSum.exists_edge he
    have hx : x ∈ cube d n := hv x (Sym2.mem_mk_left _ _)
    refine mem_coe.mpr (mem_image_of_mem _ (mem_product.mpr ⟨?_, Finset.mem_univ _⟩))
    exact CutPlace.mem_box.mpr fun j ↦ by simpa using hx j
  refine (Set.ncard_le_ncard h (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine card_image_le.trans ?_
  rw [card_product, CutPlace.card_box, card_univ, Fintype.card_fin, mul_comm]

/-- A point of a cube with a neighbor outside the cube lies in the outer layer. -/
theorem mem_shell {n : ℕ} {x y : Fin d → ℤ} (hx : x ∈ cube d n) (hy : y ∉ cube d n)
    (h : (grid d).Adj x y) : x ∈ shell d n := by
  obtain ⟨i, hi⟩ := not_forall.mp hy
  have h1 := abs_le.mp (StatMech.CMR.Torus.adj_bound h i)
  have h2 := hx i
  exact ⟨hx, i, by omega⟩

/-! ### Translations along the diagonal -/

/-- The translation by `(v, …, v)`. -/
def slide (v : ℤ) : grid d ≃g grid d where
  toEquiv := Equiv.addRight fun _ ↦ v
  map_rel_iff' := by
    intro x y
    refine exists_congr fun i ↦ ?_
    simp only [Equiv.coe_addRight, add_right_comm _ _ (unit i), add_left_inj]

theorem slide_apply (v : ℤ) (x : Fin d → ℤ) (i : Fin d) : slide v x i = x i + v := rfl

theorem mem_slide {v : ℤ} {x : Fin d → ℤ} : x ∈ slide v '' A ↔ (fun i ↦ x i - v) ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [slide_apply] using hy
  · exact fun h ↦ ⟨_, h, by ext i; simp [slide_apply]⟩

theorem slide_slide (u v : ℤ) (A : Set (Fin d → ℤ)) :
    slide u '' (slide v '' A) = slide (v + u) '' A := by
  ext x
  simp only [mem_slide, sub_sub, add_comm v u]

theorem split_image (g : grid d ≃g grid d) (K A : Set (Fin d → ℤ)) :
    split (g '' K) (g '' A) = Sym2.map g '' split K A := by
  ext e
  constructor
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hxA⟩, _, ⟨⟨y, hy, rfl⟩, hyA⟩, h, rfl⟩
    exact ⟨s(x, y), ⟨x, ⟨hx, g.injective.mem_set_image.mp hxA⟩, y,
      ⟨hy, fun h' ↦ hyA (Set.mem_image_of_mem g h')⟩, g.map_adj_iff.mp h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, y, hy, h, rfl⟩, rfl⟩
    exact ⟨g x, ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩, g y,
      ⟨⟨y, hy.1, rfl⟩, fun h' ↦ hy.2 (g.injective.mem_set_image.mp h')⟩, g.map_adj_iff.mpr h, rfl⟩

theorem ncard_split_image (g : grid d ≃g grid d) (K A : Set (Fin d → ℤ)) :
    (split (g '' K) (g '' A)).ncard = (split K A).ncard := by
  rw [split_image, Set.ncard_image_of_injective _ (Sym2.map.injective g.injective)]

end StatMech.CutCount.ScaleSplit
