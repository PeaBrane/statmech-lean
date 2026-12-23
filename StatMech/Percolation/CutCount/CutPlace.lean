module

public import StatMech.Percolation.CutCount.CutGlue
public import StatMech.Percolation.CutCount.CutGrid

/-!
# Copies of a family of cuts in a cube

A translation and a coordinate permutation move any edge of `ℤ^d` to any other edge. A finite family
of cuts through one edge has a copy at every edge of a cube that is not too close to its boundary.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph Real
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount.CutPlace
open CutGlue CutGrid

variable {d : ℕ}

/-! ### Moving edges -/

theorem unit_swap (i j l k : Fin d) : unit l (Equiv.swap i j k) = unit (Equiv.swap i j l) k := by
  simp only [unit]
  congr 1
  rw [← (Equiv.swap i j).injective.eq_iff, Equiv.swap_apply_self]

/-- The symmetry of `ℤ^d` that moves the edge from `x` in direction `i` to the edge from `y` in
direction `j`. -/
def place (x y : Fin d → ℤ) (i j : Fin d) : grid d ≃g grid d where
  toFun z k := z (Equiv.swap i j k) - x (Equiv.swap i j k) + y k
  invFun z k := z (Equiv.swap i j k) - y (Equiv.swap i j k) + x k
  left_inv z := by ext k; simp
  right_inv z := by ext k; simp
  map_rel_iff' {a b} := by
    have h (a b : Fin d → ℤ) (l : Fin d) :
        ((fun k ↦ b (Equiv.swap i j k) - x (Equiv.swap i j k) + y k) =
          (fun k ↦ a (Equiv.swap i j k) - x (Equiv.swap i j k) + y k) + unit (Equiv.swap i j l)) ↔
        b = a + unit l := by
      constructor
      · intro h
        ext k
        have h' := congrFun h (Equiv.swap i j k)
        rw [Pi.add_apply, ← unit_swap, Equiv.swap_apply_self] at h'
        rw [Pi.add_apply]
        omega
      · rintro rfl
        ext k
        rw [Pi.add_apply, Pi.add_apply, unit_swap]
        ring
    change (∃ l, _ ∨ _) ↔ ∃ l, _ ∨ _
    rw [← (Equiv.swap i j).exists_congr_right]
    exact exists_congr fun l ↦ or_congr (h a b l) (h b a l)

theorem place_apply (x y z : Fin d → ℤ) (i j k : Fin d) :
    place x y i j z k = z (Equiv.swap i j k) - x (Equiv.swap i j k) + y k := rfl

theorem place_self (x y : Fin d → ℤ) (i j : Fin d) : place x y i j x = y := by
  ext k
  simp [place_apply]

theorem place_add_unit (x y : Fin d → ℤ) (i j : Fin d) :
    place x y i j (x + unit i) = y + unit j := by
  ext k
  rw [place_apply, Pi.add_apply, Pi.add_apply, unit_swap, Equiv.swap_apply_left]
  ring

theorem boundary_image {V : Type*} {G : SimpleGraph V} (g : G ≃g G) (A : Set V) :
    boundary G (g '' A) = Sym2.map g '' boundary G A := by
  ext e
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, h, rfl⟩
    refine ⟨s(x, g.symm y), ⟨x, hx, g.symm y, fun h' ↦ hy ⟨_, h', by simp⟩, ?_, rfl⟩, by simp⟩
    rw [← g.map_adj_iff]
    simpa using h
  · rintro ⟨_, ⟨x, hx, y, hy, h, rfl⟩, rfl⟩
    refine ⟨g x, ⟨x, hx, rfl⟩, g y, ?_, g.map_adj_iff.mpr h, rfl⟩
    rintro ⟨z, hz, h'⟩
    exact hy (g.injective h' ▸ hz)

theorem connected_image {V : Type*} {G : SimpleGraph V} (g : G ≃g G) {A : Set V}
    (hA : (G.induce A).Connected) : (G.induce (g '' A)).Connected := by
  let f : G.induce A →g G.induce (g '' A) :=
    ⟨fun x ↦ ⟨g x, x, x.2, rfl⟩, fun h ↦ g.map_adj_iff.mpr h⟩
  refine hA.map f ?_
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-! ### Boxes and their edges -/

/-- The cube of side `n` with corner `c`. -/
def tile (c : Fin d → ℤ) (n : ℕ) : Set (Fin d → ℤ) := {x | ∀ i, c i ≤ x i ∧ x i < c i + n}

/-- The points of a box with corner `c` and side `n`. -/
def box (c : Fin d → ℤ) (n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Ico (c i) (c i + n)

theorem mem_box {c x : Fin d → ℤ} {n : ℕ} : x ∈ box c n ↔ ∀ i, c i ≤ x i ∧ x i < c i + n := by
  simp [box, Fintype.mem_piFinset]

theorem coe_box (c : Fin d → ℤ) (n : ℕ) : (box c n : Set (Fin d → ℤ)) = tile c n := by
  ext x
  rw [mem_coe, mem_box]
  rfl

theorem card_box (c : Fin d → ℤ) (n : ℕ) : #(box c n) = n ^ d := by
  simp [box, Fintype.card_piFinset]

theorem ncard_tile (c : Fin d → ℤ) (n : ℕ) : (tile c n).ncard = n ^ d := by
  rw [← coe_box, Set.ncard_coe_finset, card_box]

theorem finite_tile (c : Fin d → ℤ) (n : ℕ) : (tile c n).Finite := coe_box c n ▸ finite_toSet _

/-- The edge from `a.1` in direction `a.2`. -/
def edge (a : (Fin d → ℤ) × Fin d) : Sym2 (Fin d → ℤ) := s(a.1, a.1 + unit a.2)

theorem edge_injective : Function.Injective (edge (d := d)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h1
    have h3 := congrFun (add_left_cancel h2) i
    by_cases hij : j = i
    · rw [hij]
    · simp [unit, hij] at h3
  · simp only at h1 h2
    exfalso
    have h3 := congrFun h1 i
    have h4 := congrFun h2 i
    simp only [Pi.add_apply, unit, ite_true] at h3 h4
    split_ifs at h3 <;> omega

theorem unit_nonneg (i j : Fin d) : 0 ≤ unit i j ∧ unit i j ≤ 1 := by
  unfold unit
  split_ifs <;> omega

/-- A cube of side `n + 1` has at least `d n^d` edges. -/
theorem le_ncard_inner (c : Fin d → ℤ) (n : ℕ) :
    d * n ^ d ≤ (inner (grid d) (tile c (n + 1))).ncard := by
  classical
  have h : (((box c n ×ˢ univ).image edge : Finset _) : Set (Sym2 (Fin d → ℤ))) ⊆
      inner (grid d) (tile c (n + 1)) := by
    intro e he
    obtain ⟨⟨x, i⟩, hx, rfl⟩ := mem_image.mp (mem_coe.mp he)
    have hx' := mem_box.mp (mem_product.mp hx).1
    simp only at hx'
    refine ⟨StatMech.CMR.Torus.adj_add x i, ?_⟩
    simp only [edge, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    constructor <;> intro k <;> have h1 := hx' k <;> have h2 := unit_nonneg i k <;>
      (try simp only [Pi.add_apply]) <;> push_cast <;> omega
  have h' := Set.ncard_le_ncard h (finite_inner _ (finite_tile c (n + 1)))
  rw [Set.ncard_coe_finset, card_image_of_injective _ edge_injective, card_product, card_box] at h'
  simpa [mul_comm] using h'

/-- A cube is connected. -/
theorem tile_connected (c : Fin d → ℤ) {n : ℕ} (hn : 0 < n) :
    ((grid d).induce (tile c n)).Connected := by
  have h : tile c n = Set.univ.pi fun i ↦ Set.Ico (c i) (c i + n) := by
    ext x
    simp [tile]
  have hp : ((grid d).induce (tile c n)).Preconnected := by
    rw [h]
    exact box_preconnected fun i ↦ Set.ordConnected_Ico
  have : Nonempty (tile c n) := ⟨⟨c, fun i ↦ ⟨le_rfl, by omega⟩⟩⟩
  exact ⟨hp⟩

/-- A cube of side at least two minus a set in its interior is connected if the set has a connected
complement. -/
theorem tile_sdiff_connected (hd : 2 ≤ d) {c : Fin d → ℤ} {n : ℕ} {A : Set (Fin d → ℤ)}
    (hn : 0 < n) (hA : ∀ x ∈ A, ∀ i, c i < x i ∧ x i + 1 < c i + n)
    (hc : ((grid d).induce Aᶜ).Connected) : ((grid d).induce (tile c n \ A)).Connected := by
  have hK := frame_connected hd (I := fun i ↦ Set.Ico (c i) (c i + n)) (J := fun i ↦ {c i})
    (J' := fun i ↦ {c i + n - 1}) (fun _ ↦ Set.ordConnected_Ico)
    (fun _ ↦ Set.ordConnected_singleton) (fun _ ↦ Set.ordConnected_singleton)
    (fun i ↦ by simpa using hn) (fun i ↦ by simp; omega) (fun _ ↦ Set.singleton_nonempty _)
    (fun _ ↦ Set.singleton_nonempty _)
  refine connected_of_exit ?_ (fun x hx ↦ hx.2) hK hc.preconnected ?_
  · rintro x ⟨hx, i, hi⟩
    refine ⟨fun k ↦ by simpa using hx k (Set.mem_univ k), fun hxA ↦ ?_⟩
    have := hA x hxA i
    simp only [Set.mem_singleton_iff] at hi
    omega
  · rintro x ⟨hx, -⟩ y hyA hxy hy
    refine ⟨fun k _ ↦ hx k, ?_⟩
    have hy' : ¬∀ i, c i ≤ y i ∧ y i < c i + n := fun h ↦ hy ⟨h, hyA⟩
    push Not at hy'
    obtain ⟨i, hi⟩ := hy'
    refine ⟨i, ?_⟩
    have h1 := hx i
    have h2 := abs_le.mp (StatMech.CMR.Torus.adj_bound hxy i)
    simp only [Set.mem_singleton_iff]
    by_cases h : c i ≤ y i
    · have := hi h
      omega
    · omega

/-! ### The family in a tile -/

/-- **A tile full of cuts.** Let every cut in `F` have a finite connected side `side C` through the
edge from `x` in direction `i`, with connected complement and within distance `r` of `x`. Then every
cube of side `n` is a tile whose weight is the sum over `F` times the number `d (n - 2 (r + 1))^d`
of edges in its interior. -/
theorem isTile (hd : 2 ≤ d) (κ : ℝ) {x : Fin d → ℤ} {i : Fin d}
    (F : Finset (Finset (Sym2 (Fin d → ℤ))))
    (side : Finset (Sym2 (Fin d → ℤ)) → Set (Fin d → ℤ)) {r : ℕ}
    (hr : ∀ C ∈ F, ∀ z ∈ side C, ∀ k, |z k - x k| ≤ r)
    (hside : ∀ C ∈ F, ((grid d).induce (side C)).Connected ∧
      ((grid d).induce (side C)ᶜ).Connected ∧ (C : Set _) = boundary (grid d) (side C))
    (hF : ∀ C ∈ F, edge (x, i) ∈ C) (c : Fin d → ℤ) {n : ℕ} (hn : 0 < n) :
    IsTile (grid d) κ (d * ((n - 2 * (r + 1) : ℕ) : ℝ) ^ d * ∑ C ∈ F, exp (-(κ * (#C - 1))))
      (tile c n) := by
  classical
  have : Nonempty (Fin d) := ⟨i⟩
  set P : Finset ((Fin d → ℤ) × Fin d) :=
    box (fun k ↦ c k + (r + 1)) (n - 2 * (r + 1)) ×ˢ univ with hP
  set inv := Function.invFun (edge (d := d)) with hinv
  have hinv' (a) : inv (edge a) = a := Function.leftInverse_invFun edge_injective a
  set copy : (Fin d → ℤ) × Fin d → Finset (Sym2 (Fin d → ℤ)) → Set (Fin d → ℤ) :=
    fun a C ↦ place x a.1 i a.2 '' side C with hcopy
  have hPmem {a : (Fin d → ℤ) × Fin d} (ha : a ∈ P) (k : Fin d) :
      c k + (r + 1) ≤ a.1 k ∧ a.1 k + (r + 1) < c k + n := by
    have h := mem_box.mp (mem_product.mp ha).1 k
    omega
  have hin {a : (Fin d → ℤ) × Fin d} (ha : a ∈ P) {C} (hC : C ∈ F) :
      ∀ z ∈ copy a C, ∀ k, c k < z k ∧ z k + 1 < c k + n := by
    rintro _ ⟨z, hz, rfl⟩ k
    have h1 := hPmem ha k
    have h2 := abs_le.mp (hr C hC z hz (Equiv.swap i a.2 k))
    rw [place_apply]
    omega
  have hbd (a : (Fin d → ℤ) × Fin d) {C} (hC : C ∈ F) :
      boundary (grid d) (copy a C) = Sym2.map (place x a.1 i a.2) '' (C : Set _) := by
    rw [hcopy, boundary_image, (hside C hC).2.2]
  have hinj (a : (Fin d → ℤ) × Fin d) : Set.InjOn (copy a) F := by
    intro C hC C' hC' h
    have h' : side C = side C' := (place x a.1 i a.2).injective.image_injective h
    rw [← coe_inj, (hside C hC).2.2, (hside C' hC').2.2, h']
  refine ⟨c, fun k ↦ ⟨le_rfl, by omega⟩, P.image edge, fun f ↦ F.image (copy (inv f)), ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
    simp only [edge, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    constructor <;> intro k <;> have h1 := hPmem ha k <;> have h2 := unit_nonneg a.2 k <;>
      (try simp only [Pi.add_apply]) <;> omega
  · intro f hf A hA
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hA
    rw [hinv']
    have h := hin ha hC
    refine ⟨?_, fun z hz k ↦ ?_, fun hz ↦ ?_, fun z hz y hzy k ↦ ?_, ?_, ?_⟩
    · rw [hbd a hC]
      refine ⟨_, mem_coe.mpr (hF C hC), ?_⟩
      simp only [edge, Sym2.map_mk, place_self, place_add_unit]
    · have := h z hz k
      omega
    · exact lt_irrefl _ (h c hz i).1
    · have h1 := h z hz k
      have h2 := abs_le.mp (StatMech.CMR.Torus.adj_bound hzy k)
      omega
    · exact connected_image _ (hside C hC).1
    · refine tile_sdiff_connected hd hn h ?_
      rw [hcopy, ← Set.image_compl_eq (place x a.1 i a.2).bijective]
      exact connected_image _ (hside C hC).2.1
  · rw [sum_image edge_injective.injOn]
    have h (a) (_ : a ∈ P) : ∑ A ∈ F.image (copy (inv (edge a))),
        exp (-(κ * ((boundary (grid d) A).ncard - 1))) = ∑ C ∈ F, exp (-(κ * (#C - 1))) := by
      rw [hinv', sum_image (hinj a)]
      refine sum_congr rfl fun C hC ↦ ?_
      rw [hbd a hC, Set.ncard_image_of_injective _
        (Sym2.map.injective (place x a.1 i a.2).injective), Set.ncard_coe_finset]
    rw [sum_congr rfl h, sum_const, hP, card_product, card_box, nsmul_eq_mul]
    simp [mul_comm]

end StatMech.CutCount.CutPlace
