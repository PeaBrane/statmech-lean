module

public import StatMech.FK.DualWeight
public import StatMech.Potts.Association
public import StatMech.Finite.Forest.Basic

/-!
# Cluster sizes in a finite network

A sum over clusters is written as a sum over vertices, each weighted by the inverse size of its
cluster. Adding an edge between two clusters replaces their two terms by one.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Excess

variable {V E V' E' : Type*} [Fintype V] [Fintype V'] (G : Network V E) (G' : Network V' E')

/-- The number of vertices in the cluster of `x`. -/
def size (A : Finset E) (x : V) : ℕ := (univ.filter fun y ↦ G.Linked A x y).card

theorem size_pos (A : Finset E) (x : V) : 0 < size G A x :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, rfl⟩⟩

theorem size_mono {A B : Finset E} (h : A ⊆ B) (x : V) : size G A x ≤ size G B x :=
  card_le_card fun _ hy ↦ mem_filter.mpr
    ⟨mem_univ _, G.linked_mono A h (mem_filter.mp hy).2⟩

theorem size_eq_of_linked {A : Finset E} {x y : V} (h : G.Linked A x y) :
    size G A x = size G A y := by
  have h : G.block A x = G.block A y := h
  unfold size Network.Linked
  rw [h]

/-- The sum of `f |C|` over the clusters `C`, written as a sum over vertices. -/
def clusterSum (A : Finset E) (f : ℕ → ℝ) : ℝ := ∑ x, f (size G A x) / size G A x

/-- The sum of `f |C|` over the vertices of one cluster `C`, each divided by `|C|`, is `f |C|`. -/
theorem sum_cluster (A : Finset E) (f : ℕ → ℝ) (x : V) :
    ∑ y with G.Linked A x y, f (size G A y) / size G A y = f (size G A x) := by
  rw [sum_congr rfl fun y hy ↦ by rw [← size_eq_of_linked G (mem_filter.mp hy).2], sum_const,
    nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (size_pos G A x).ne')

/-- The vertex sum is the sum over clusters. -/
theorem clusterSum_one (A : Finset E) : clusterSum G A (fun _ ↦ 1) = G.count A := by
  unfold clusterSum
  rw [← sum_fiberwise univ (G.block A)]
  rw [sum_congr rfl (g := fun _ ↦ (1 : ℝ)), sum_const, card_univ, nsmul_one]
  · rfl
  · intro c _
    refine Quotient.inductionOn c fun x ↦ ?_
    refine Eq.trans (sum_congr (filter_congr fun y _ ↦ ?_) fun _ _ ↦ rfl)
      (sum_cluster G A (fun _ ↦ 1) x)
    exact eq_comm

variable [DecidableEq E]

/-- An edge joining two different clusters replaces them by one cluster of the total size. -/
theorem clusterSum_insert (A : Finset E) (e : E) (f : ℕ → ℝ)
    (h : ¬G.Linked A (G.src e) (G.dst e)) :
    clusterSum G (insert e A) f = clusterSum G A f - f (size G A (G.src e)) -
      f (size G A (G.dst e)) + f (size G A (G.src e) + size G A (G.dst e)) := by
  let S := univ.filter fun y ↦ G.Linked A (G.src e) y
  let T := univ.filter fun y ↦ G.Linked A (G.dst e) y
  have hS {y : V} : y ∈ S ↔ G.Linked A (G.src e) y := by simp [S]
  have hT {y : V} : y ∈ T ↔ G.Linked A (G.dst e) y := by simp [T]
  have hd : Disjoint S T := disjoint_left.mpr fun y hy hy' ↦
    h (Eq.trans (hS.mp hy) (Eq.symm (hT.mp hy')))
  have hn (x : V) (hx : x ∈ S ∪ T) : size G (insert e A) x = S.card + T.card := by
    rw [← card_union_of_disjoint hd]
    unfold size
    congr 1
    ext y
    rw [mem_filter, G.linked_insert, mem_union, hS, hT]
    simp only [mem_univ, true_and]
    rcases mem_union.mp hx with hx | hx
    · have hx : G.block A (G.src e) = G.block A x := hS.mp hx
      simp only [Network.Linked, ← hx] at h ⊢
      tauto
    · have hx : G.block A (G.dst e) = G.block A x := hT.mp hx
      simp only [Network.Linked, ← hx] at h ⊢
      have h' : G.block A (G.dst e) ≠ G.block A (G.src e) := fun h' ↦ h h'.symm
      tauto
  have ho (x : V) (hx : x ∉ S ∪ T) : size G (insert e A) x = size G A x := by
    rw [mem_union, hS, hT] at hx
    unfold size
    congr 1
    ext y
    rw [mem_filter, G.linked_insert, mem_filter]
    simp only [Network.Linked] at hx ⊢
    have h₁ : G.block A x ≠ G.block A (G.src e) := fun h' ↦ hx (.inl h'.symm)
    have h₂ : G.block A x ≠ G.block A (G.dst e) := fun h' ↦ hx (.inr h'.symm)
    tauto
  have split (g : V → ℝ) : ∑ x, g x = ∑ x ∈ S ∪ T, g x + ∑ x ∈ (S ∪ T)ᶜ, g x :=
    (sum_add_sum_compl _ _).symm
  have hs : (S.card + T.card : ℕ) ≠ 0 := by
    have : 0 < S.card := size_pos G A (G.src e)
    omega
  have new : ∑ x ∈ S ∪ T, f (size G (insert e A) x) / size G (insert e A) x =
      f (S.card + T.card) := by
    rw [sum_congr rfl fun x hx ↦ by rw [hn x hx], sum_const, card_union_of_disjoint hd,
      nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs)
  have old : ∑ x ∈ S ∪ T, f (size G A x) / size G A x =
      f (size G A (G.src e)) + f (size G A (G.dst e)) := by
    rw [sum_union hd, sum_cluster G A f, sum_cluster G A f]
  unfold clusterSum
  rw [split, new, sum_congr rfl fun x hx ↦ by rw [ho x (mem_compl.mp hx)], split (fun x ↦ _ / _),
    old]
  change _ = _ + f (S.card + T.card)
  ring

/-- An edge inside a cluster changes no cluster. -/
theorem size_insert_of_linked (A : Finset E) (e : E) (h : G.Linked A (G.src e) (G.dst e)) (x : V) :
    size G (insert e A) x = size G A x := by
  unfold size
  congr 1
  ext y
  rw [mem_filter, G.linked_insert, mem_filter]
  simp only [Network.Linked] at h ⊢
  rw [h]
  constructor
  · rintro ⟨-, h | ⟨h, h'⟩ | ⟨h, h'⟩⟩
    exacts [⟨mem_univ _, h⟩, ⟨mem_univ _, h.trans h'⟩, ⟨mem_univ _, h.trans h'⟩]
  · exact fun h ↦ ⟨mem_univ _, .inl h.2⟩

/-- An added edge that does not touch the cluster of `x` leaves it unchanged. -/
theorem size_insert_of_not_touch (A : Finset E) (e : E) (x : V)
    (hs : ¬G.Linked A x (G.src e)) (hd : ¬G.Linked A x (G.dst e)) :
    size G (insert e A) x = size G A x := by
  unfold size
  congr 1
  ext y
  rw [mem_filter, G.linked_insert, mem_filter]
  tauto

/-- One edge lowers the number of components by at most one. -/
theorem count_le_insert (A : Finset E) (e : E) : G.count A ≤ G.count (insert e A) + 1 := by
  have := G.count_insert A e
  split_ifs at this <;> omega

/-- The number of vertices is at most the number of components plus the number of open edges. -/
theorem card_le_count_add (A : Finset E) : Fintype.card V ≤ G.count A + A.card := by
  induction A using Finset.induction_on with
  | empty => rw [G.count_empty, card_empty, add_zero]
  | insert e A he ih =>
    rw [card_insert_of_notMem he]
    have := count_le_insert G A e
    omega

/-! ### Embedded networks -/

section Embed
variable {G G'} {f : V' → V} {ι : E' → E}

omit [Fintype V] [Fintype V'] [DecidableEq E] in
/-- A map of networks preserves connections. -/
theorem linked_map (hs : ∀ e, G.src (ι e) = f (G'.src e)) (hd : ∀ e, G.dst (ι e) = f (G'.dst e))
    {A' : Finset E'} {A : Finset E} (hA : ∀ e ∈ A', ι e ∈ A) {x y : V'}
    (h : G'.Linked A' x y) : G.Linked A (f x) (f y) :=
  G'.eq_of_compatible A' (σ := fun v ↦ G.block A (f v))
    (fun e he ↦ by
      have := G.edge_linked A (hA e he)
      rw [hs, hd] at this
      exact this) h

omit [DecidableEq E] in
theorem size_map (hf : f.Injective) (hs : ∀ e, G.src (ι e) = f (G'.src e))
    (hd : ∀ e, G.dst (ι e) = f (G'.dst e)) {A' : Finset E'} {A : Finset E}
    (hA : ∀ e ∈ A', ι e ∈ A) (x : V') : size G' A' x ≤ size G A (f x) := by
  unfold size
  rw [← card_image_of_injective _ hf]
  refine card_le_card fun y hy ↦ ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_univ _, linked_map hs hd hA (mem_filter.mp hz).2⟩

omit [Fintype V] [Fintype V'] in
theorem linked_image_iff (hf : f.Injective) (hs : ∀ e, G.src (ι e) = f (G'.src e))
    (hd : ∀ e, G.dst (ι e) = f (G'.dst e)) (A' : Finset E') (x y : V') :
    G.Linked (A'.image ι) (f x) (f y) ↔ G'.Linked A' x y := by
  refine ⟨fun h ↦ ?_, linked_map hs hd fun e he ↦ mem_image_of_mem ι he⟩
  let σ : V → Option (G'.Cluster A') := fun v ↦
    if h : ∃ x, f x = v then some (G'.block A' h.choose) else none
  have hσ (x : V') : σ (f x) = some (G'.block A' x) := by
    have h : ∃ z, f z = f x := ⟨x, rfl⟩
    simp only [σ, dite_eq_left h, hf h.choose_spec]
  have hc : G.Compatible (A'.image ι) σ := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    rw [hs, hd, hσ, hσ]
    exact congrArg some (G'.edge_linked A' he)
  have := G.eq_of_compatible _ hc h
  rw [hσ, hσ] at this
  exact Option.some.inj this

/-- Vertices outside the image of an embedding are isolated and add one component each. -/
theorem count_image (hf : f.Injective) (hs : ∀ e, G.src (ι e) = f (G'.src e))
    (hd : ∀ e, G.dst (ι e) = f (G'.dst e)) (A' : Finset E') :
    G.count (A'.image ι) + Fintype.card V' = G'.count A' + Fintype.card V := by
  induction A' using Finset.induction_on with
  | empty => rw [image_empty, G.count_empty, G'.count_empty, add_comm]
  | insert e A' _ ih =>
    rw [image_insert]
    have h₁ := G.count_insert (A'.image ι) (ι e)
    have h₂ := G'.count_insert A' e
    rw [hs, hd, linked_image_iff hf hs hd] at h₁
    split_ifs at h₁ h₂ <;> omega

end Embed

omit [DecidableEq E] in
/-- If two networks cover the vertices, their component counts add up to at least the whole. -/
theorem count_le_add {V₁ V₂ E₁ E₂ : Type*} [Fintype V₁] [Fintype V₂] {G₁ : Network V₁ E₁}
    {G₂ : Network V₂ E₂} {f₁ : V₁ → V} {f₂ : V₂ → V} {ι₁ : E₁ → E} {ι₂ : E₂ → E}
    (hs₁ : ∀ e, G.src (ι₁ e) = f₁ (G₁.src e)) (hd₁ : ∀ e, G.dst (ι₁ e) = f₁ (G₁.dst e))
    (hs₂ : ∀ e, G.src (ι₂ e) = f₂ (G₂.src e)) (hd₂ : ∀ e, G.dst (ι₂ e) = f₂ (G₂.dst e))
    (cover : ∀ v, (∃ x, f₁ x = v) ∨ ∃ x, f₂ x = v)
    {A : Finset E} {A₁ : Finset E₁} {A₂ : Finset E₂} (h₁ : ∀ e ∈ A₁, ι₁ e ∈ A)
    (h₂ : ∀ e ∈ A₂, ι₂ e ∈ A) : G.count A ≤ G₁.count A₁ + G₂.count A₂ := by
  let g : G₁.Cluster A₁ ⊕ G₂.Cluster A₂ → G.Cluster A := Sum.elim
    (Quotient.lift (fun x ↦ G.block A (f₁ x)) fun _ _ h ↦ linked_map hs₁ hd₁ h₁ (Quotient.sound h))
    (Quotient.lift (fun x ↦ G.block A (f₂ x)) fun _ _ h ↦ linked_map hs₂ hd₂ h₂ (Quotient.sound h))
  unfold Network.count
  rw [← Fintype.card_sum]
  refine Fintype.card_le_of_surjective g fun c ↦ Quotient.inductionOn c fun v ↦ ?_
  rcases cover v with ⟨x, rfl⟩ | ⟨x, rfl⟩
  exacts [⟨.inl (G₁.block A₁ x), rfl⟩, ⟨.inr (G₂.block A₂ x), rfl⟩]

end StatMech.Excess
