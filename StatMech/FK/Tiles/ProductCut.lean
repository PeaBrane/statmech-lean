module

public import StatMech.FK.Tiles.Menu

/-!
# Axis cuts of independent choices

A list of choices on either side of a cut indexes a rectangular array of diagrams. The
restrictions to the two halves depend on the corresponding choices separately. Freezing
one choice on each side gives representatives that are themselves terms of the array.
`ProductCut.axis` constructs the cut and displays the two independent choices in each child.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles.Diagram
namespace ProductCut

variable {M r : ℕ} {ax : Bool} {k : ZMod M} {N : Comb M}
variable {I J : Type*} {xs : List I} {ys : List J} {a : I → ℂ} {b : J → ℂ}
  {D : I → J → Diagram M} {i₀ : I} {j₀ : J}

/-- The full product of two lists of choices, retaining order and multiplicities. -/
def terms (xs : List I) (ys : List J) (a : I → ℂ) (b : J → ℂ) (D : I → J → Diagram M) :
    Comb M :=
  (xs ×ˢ ys).map fun p ↦ (a p.1 * b p.2, D p.1 p.2)

/-- At a flag only the choices in the half containing its tile can affect the data. -/
structure Separated (xs : List I) (ys : List J) (ax : Bool) (k : ZMod M)
    (D : I → J → Diagram M) : Prop where
  inside : ∀ i ∈ xs, ∀ j ∈ ys, ∀ j' ∈ ys, ∀ f, Half ax k f.1 → (D i j).Same (D i j') f
  outside : ∀ j ∈ ys, ∀ i ∈ xs, ∀ i' ∈ xs, ∀ f, ¬Half ax k f.1 → (D i j).Same (D i' j) f

/-- One list of representatives, with the coefficients for that side alone. -/
def parts (xs : List I) (a : I → ℂ) (X : I → Diagram M) : Comb M :=
  xs.map fun i ↦ (a i, X i)

private theorem map_product {α β : Type*} (xs : List I) (ys : List J) (f : I → α) (g : J → β) :
    (xs.map f ×ˢ ys.map g) = (xs ×ˢ ys).map (fun p ↦ (f p.1, g p.2)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, List.product_cons, List.map_append,
      List.map_map, ih, Function.comp_def]

theorem join_parts (ax : Bool) (k : ZMod M) (xs : List I) (ys : List J)
    (a : I → ℂ) (b : J → ℂ) (X : I → Diagram M) (Y : J → Diagram M) :
    (parts xs a X).join ax k (parts ys b Y) =
      terms xs ys a b (fun i j ↦ join ax k (X i) (Y j)) := by
  rw [Comb.join, parts, parts, map_product, List.map_map]
  rfl

private theorem same_trans {A B C : Diagram M} {f : Flag M} (h : A.Same B f) (g : C.Same B f) :
    A.Same C f :=
  ⟨h.wall.trans g.wall.symm, h.base.trans g.base.symm, h.high.trans g.high.symm,
    h.string.trans g.string.symm, h.source.trans g.source.symm⟩

private theorem eq_of_same {A B : Diagram M} (h : ∀ f, A.Same B f) : A = B := by
  cases A
  cases B
  congr 1
  exacts [funext fun f ↦ (h f).wall, funext fun f ↦ (h f).base, funext fun f ↦ (h f).high,
    funext fun f ↦ (h f).string, funext fun f ↦ (h f).source]

/-- Recombining the frozen representatives recovers the array term for term. -/
theorem Separated.factor (hs : Separated xs ys ax k D) (hi₀ : i₀ ∈ xs) (hj₀ : j₀ ∈ ys)
    (a : I → ℂ) (b : J → ℂ) :
    terms xs ys a b D = (parts xs a (fun i ↦ D i j₀)).join ax k (parts ys b (D i₀)) := by
  rw [join_parts, terms, terms]
  apply List.map_congr_left
  rintro ⟨i, j⟩ h
  obtain ⟨hi, hj⟩ := List.mem_product.mp h
  refine Prod.ext rfl (eq_of_same fun f ↦ ?_)
  by_cases hf : Half ax k f.1
  · exact same_trans (hs.inside i hi j hj j₀ hj₀ f hf) (same_join_left _ _ f hf)
  exact same_trans (hs.outside j hj i hi i₀ hi₀ f hf) (same_join_right _ _ f hf)

/-- The child that keeps the first half. Its second index selects an independent mirror. -/
def leftCopy (ax : Bool) (k : ZMod M) (X : I → Diagram M) (i i' : I) : Diagram M :=
  join ax k (X i) ((X i').reflect ax k)

/-- The child that keeps the second half. Its first index selects an independent mirror. -/
def rightCopy (ax : Bool) (k : ZMod M) (Y : J → Diagram M) (j j' : J) : Diagram M :=
  join ax k ((Y j).reflect ax k) (Y j')

theorem separated_join (xs : List I) (ys : List J) (ax : Bool) (k : ZMod M)
    (X : I → Diagram M) (Y : J → Diagram M) :
    Separated xs ys ax k (fun i j ↦ join ax k (X i) (Y j)) where
  inside _ _ _ _ _ _ f hf := same_trans (same_join_left _ _ f hf) (same_join_left _ _ f hf)
  outside _ _ _ _ _ _ f hf := same_trans (same_join_right _ _ f hf) (same_join_right _ _ f hf)

theorem reflect_parts (ax : Bool) (k : ZMod M) (xs : List I) (a : I → ℂ) (X : I → Diagram M) :
    (parts xs a X).reflect ax k =
      parts xs (fun i ↦ starRingEnd ℂ (a i)) (fun i ↦ (X i).reflect ax k) := by
  rw [Comb.reflect, parts, List.map_map]
  rfl

theorem left_terms (ax : Bool) (k : ZMod M) (xs : List I) (a : I → ℂ) (X : I → Diagram M) :
    (parts xs a X).join ax k ((parts xs a X).reflect ax k) =
      terms xs xs a (fun i ↦ starRingEnd ℂ (a i)) (leftCopy ax k X) := by
  rw [reflect_parts, join_parts]
  rfl

theorem right_terms (ax : Bool) (k : ZMod M) (ys : List J) (b : J → ℂ) (Y : J → Diagram M) :
    ((parts ys b Y).reflect ax k).join ax k (parts ys b Y) =
      terms ys ys (fun j ↦ starRingEnd ℂ (b j)) b (rightCopy ax k Y) := by
  rw [reflect_parts, join_parts]
  rfl

theorem mem_terms {p : ℂ × Diagram M} :
    p ∈ terms xs ys a b D ↔ ∃ i ∈ xs, ∃ j ∈ ys, (a i * b j, D i j) = p := by
  simp only [terms, List.mem_map, Prod.exists, List.mem_product]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, e⟩
    exact ⟨i, hi, j, hj, e⟩
  · rintro ⟨i, hi, j, hj, e⟩
    exact ⟨i, j, ⟨hi, hj⟩, e⟩

theorem norm_terms (ha : ∀ i ∈ xs, ‖a i‖ ≤ 1) (hb : ∀ j ∈ ys, ‖b j‖ ≤ 1) :
    ∀ p ∈ terms xs ys a b D, ‖p.1‖ ≤ 1 := by
  intro p hp
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_terms.mp hp
  rw [norm_mul]
  exact (mul_le_mul (ha _ hi) (hb _ hj) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem props_parts {X : I → Diagram M}
    (hm : ∀ i ∈ xs, ∃ c, (c, X i) ∈ N) (ha : ∀ i ∈ xs, ‖a i‖ ≤ 1)
    (hc : ∀ p ∈ N, p.2.Clear r ax k)
    (hg : ∀ p ∈ N, ∀ q ∈ N, p.2.Agree r ax k q.2) :
    (∀ p ∈ parts xs a X, p.2.Clear r ax k ∧ ‖p.1‖ ≤ 1) ∧
      ∀ p ∈ parts xs a X, ∀ q ∈ parts xs a X, p.2.Agree r ax k q.2 := by
  simp only [parts, List.forall_mem_map]
  constructor
  · intro i hi
    obtain ⟨c, h⟩ := hm i hi
    exact ⟨hc _ h, ha _ hi⟩
  intro i hi j hj
  obtain ⟨c, h⟩ := hm i hi
  obtain ⟨d, g⟩ := hm j hj
  exact hg _ h _ g

/-- **Cut a rectangular array.** The inactive choices are frozen at actual indices.
Both children enumerate a full square of choices, with conjugation on the reflected side.
No join decomposition of `N` is required. -/
theorem axis (hN : N.Perm (terms xs ys a b D)) (hs : Separated xs ys ax k D)
    (hi₀ : i₀ ∈ xs) (hj₀ : j₀ ∈ ys)
    (ha : ∀ i ∈ xs, ‖a i‖ ≤ 1) (hb : ∀ j ∈ ys, ‖b j‖ ≤ 1)
    (hc : ∀ p ∈ N, p.2.Clear r ax k)
    (hg : ∀ p ∈ N, ∀ q ∈ N, p.2.Agree r ax k q.2) :
    Axis r N
      (terms xs xs a (fun i ↦ starRingEnd ℂ (a i)) (leftCopy ax k fun i ↦ D i j₀))
      (terms ys ys (fun j ↦ starRingEnd ℂ (b j)) b (rightCopy ax k (D i₀))) := by
  have mem (i) (hi : i ∈ xs) (j) (hj : j ∈ ys) : (a i * b j, D i j) ∈ N :=
    hN.mem_iff.mpr (mem_terms.mpr ⟨i, hi, j, hj, rfl⟩)
  obtain ⟨hA, gA⟩ := props_parts (X := fun i ↦ D i j₀)
    (fun i hi ↦ ⟨_, mem i hi j₀ hj₀⟩) ha hc hg
  obtain ⟨hB, gB⟩ := props_parts (X := D i₀)
    (fun j hj ↦ ⟨_, mem i₀ hi₀ j hj⟩) hb hc hg
  have perm := hN.trans (List.Perm.of_eq (hs.factor hi₀ hj₀ a b))
  have cut := Axis.cut ax k perm (by
    intro p hp
    simp only [List.mem_append] at hp
    rcases hp with (h | h) | h
    · exact ⟨hc _ h, norm_terms ha hb _ (hN.mem_iff.mp h)⟩
    · exact hA p h
    exact hB p h) gA gB
  rw [left_terms, right_terms] at cut
  exact cut

end ProductCut

open ProductCut

/-- Recover the independent products also when a cut is given abstractly, for instance
by the first cut of a stencil. The factors themselves serve as the lists of choices. -/
theorem Axis.products {M r : ℕ} {N L R : Comb M} (h : Axis r N L R) (hne : N ≠ []) :
    ∃ ax k, ∃ A B : Comb M, N.Perm (A.join ax k B) ∧ A ≠ [] ∧ B ≠ [] ∧
      (∀ p ∈ A ++ B, ‖p.1‖ ≤ 1) ∧
      L = terms A A Prod.fst (fun p ↦ starRingEnd ℂ p.1) (leftCopy ax k Prod.snd) ∧
      R = terms B B (fun p ↦ starRingEnd ℂ p.1) Prod.fst (rightCopy ax k Prod.snd) := by
  cases h with
  | @cut A B ax k hN hk _ _ =>
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N hne
    have hm := hN.mem_iff.mp hp
    simp only [Comb.join, List.mem_map, Prod.exists, List.mem_product] at hm
    obtain ⟨c, X, d, Y, ⟨ha, hb⟩, -⟩ := hm
    refine ⟨ax, k, A, B, hN, List.ne_nil_of_mem ha, List.ne_nil_of_mem hb, ?_, ?_, ?_⟩
    · intro p hp
      exact (hk p (by simp only [List.mem_append, or_assoc] at hp ⊢; exact .inr hp)).2
    · simpa [parts] using left_terms ax k A Prod.fst Prod.snd
    · simpa [parts] using right_terms ax k B Prod.fst Prod.snd

end StatMech.Tiles.Diagram
