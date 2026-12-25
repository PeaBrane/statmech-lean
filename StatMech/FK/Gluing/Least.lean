module

public import StatMech.FK.Separation

/-!
# The smallest open path

Let `U x y` be a number for every pair of vertices. A path from `x` to a set `B` inside a set `D` is
the smallest one (`Least`) if at every vertex it takes the open edge with the smallest number among
all the edges from which `B` can still be reached without going back to the earlier vertices.

* `exists_least`: there is a smallest path if `B` can be reached.
* `Least.unique`: it is unique if the numbers at each vertex are different.
* `Least.transfer`: a condition under which the smallest path stays the smallest one when the open
  edges and the numbers are changed.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E : Type*} [Fintype E] (G : Network V E)

/-! ### Edges and connections inside a set -/

/-- The edges with both ends in `D`. -/
def within (D : Set V) : Finset E := {e | G.src e ∈ D ∧ G.dst e ∈ D}

variable {G} {A A' : Finset E} {D D' : Set V} {x y z : V}

theorem mem_within {e : E} : e ∈ G.within D ↔ G.src e ∈ D ∧ G.dst e ∈ D := by simp [within]

theorem within_mono (h : D ⊆ D') : G.within D ⊆ G.within D' := fun _ he ↦
  mem_within.mpr ⟨h (mem_within.mp he).1, h (mem_within.mp he).2⟩

theorem linked_within_mono (hA : A ⊆ A') (hD : D ⊆ D') (h : G.Linked (A ∩ G.within D) x y) :
    G.Linked (A' ∩ G.within D') x y :=
  G.linked_mono _ (inter_subset_inter hA (within_mono hD)) h

variable (G) in
/-- Some edge of `A` has the ends `x` and `y`. -/
def Touch (A : Finset E) (x y : V) : Prop :=
  ∃ e ∈ A, G.src e = x ∧ G.dst e = y ∨ G.src e = y ∧ G.dst e = x

omit [Fintype E] in
theorem Touch.symm (h : G.Touch A x y) : G.Touch A y x := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

omit [Fintype E] in
theorem Touch.mono (hA : A ⊆ A') (h : G.Touch A x y) : G.Touch A' x y := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, hA he, h⟩

omit [Fintype E] in
theorem Touch.linked (h : G.Touch A x y) : G.Linked A x y := by
  obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact G.edge_linked A he
  · exact (G.edge_linked A he).symm

theorem touch_within : G.Touch (A ∩ G.within D) x y ↔ G.Touch A x y ∧ x ∈ D ∧ y ∈ D := by
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨he, h'⟩ := mem_inter.mp he
    refine ⟨⟨e, he, h⟩, ?_⟩
    obtain ⟨h₁, h₂⟩ := mem_within.mp h'
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    exacts [⟨h₁, h₂⟩, ⟨h₂, h₁⟩]
  · rintro ⟨⟨e, he, h⟩, hx, hy⟩
    refine ⟨e, mem_inter.mpr ⟨he, mem_within.mpr ?_⟩, h⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    exacts [⟨hx, hy⟩, ⟨hy, hx⟩]

omit [Fintype E] in
/-- A set that no edge of `A` leaves contains the whole cluster of each of its points. -/
theorem mem_of_linked {S : Set V} (hS : ∀ x y, G.Touch A x y → x ∈ S → y ∈ S)
    (h : G.Linked A x y) (hx : x ∈ S) : y ∈ S := by
  have h' := G.eq_of_compatible A (σ := fun z ↦ z ∈ S) (fun e he ↦ propext
    ⟨hS _ _ ⟨e, he, .inl ⟨rfl, rfl⟩⟩, hS _ _ ⟨e, he, .inr ⟨rfl, rfl⟩⟩⟩) h
  exact h'.mp hx

variable (G) in
/-- The set `B` can be reached from `x` inside `D`. -/
def Reaches (A : Finset E) (B D : Set V) (x : V) : Prop :=
  x ∈ D ∧ ∃ z ∈ B, z ∈ D ∧ G.Linked (A ∩ G.within D) x z

variable {B : Set V} {U U' : V → V → ℕ} {l : List V}

theorem Reaches.mono (hA : A ⊆ A') (hD : D ⊆ D') (h : G.Reaches A B D x) :
    G.Reaches A' B D' x := by
  obtain ⟨hx, z, hz, hzD, h⟩ := h
  exact ⟨hD hx, z, hz, hD hzD, linked_within_mono hA hD h⟩

theorem Reaches.of_touch (h : G.Reaches A B D y) (hx : x ∈ D) (hxy : G.Touch A x y) :
    G.Reaches A B D x := by
  obtain ⟨hy, z, hz, hzD, h⟩ := h
  exact ⟨hx, z, hz, hzD, (touch_within.mpr ⟨hxy, hx, hy⟩).linked.trans h⟩

/-! ### The smallest path -/

variable (G) in
/-- The list `l` is the smallest open path from `x` to `B` inside `D`, for the numbers `U`. -/
inductive Least (A : Finset E) (B : Set V) (U : V → V → ℕ) : Set V → V → List V → Prop
  | last {D : Set V} {x : V} : x ∈ D → x ∈ B → Least A B U D x [x]
  | cons {D : Set V} {x y : V} {l : List V} : x ∈ D → x ∉ B → G.Touch A x y →
      (∀ y', G.Touch A x y' → G.Reaches A B (D \ {x}) y' → U x y ≤ U x y') →
      Least A B U (D \ {x}) y l → Least A B U D x (x :: l)

theorem Least.eq_cons (h : G.Least A B U D x l) : ∃ l', l = x :: l' := by
  cases h <;> exact ⟨_, rfl⟩

theorem Least.head_mem (h : G.Least A B U D x l) : x ∈ l := by
  obtain ⟨l', rfl⟩ := h.eq_cons
  exact List.mem_cons_self

theorem Least.mem (h : G.Least A B U D x l) : ∀ w ∈ l, w ∈ D := by
  induction h with
  | last hx _ =>
    intro w hw
    rwa [List.mem_singleton.mp hw]
  | cons hx _ _ _ _ ih =>
    intro w hw
    obtain rfl | hw := List.mem_cons.mp hw
    exacts [hx, (ih w hw).1]

theorem Least.reaches (h : G.Least A B U D x l) : ∀ w ∈ l, G.Reaches A B D w := by
  induction h with
  | last hx hB =>
    intro w hw
    rw [List.mem_singleton.mp hw]
    exact ⟨hx, _, hB, hx, rfl⟩
  | cons hx _ hxy _ h ih =>
    intro w hw
    obtain rfl | hw := List.mem_cons.mp hw
    · exact ((ih _ h.head_mem).mono subset_rfl Set.sdiff_subset).of_touch hx hxy
    · exact (ih w hw).mono subset_rfl Set.sdiff_subset

theorem Least.exists_mem (h : G.Least A B U D x l) : ∃ z ∈ l, z ∈ B := by
  induction h with
  | last _ hB => exact ⟨_, List.mem_cons_self, hB⟩
  | cons _ _ _ _ _ ih =>
    obtain ⟨z, hz, hB⟩ := ih
    exact ⟨z, List.mem_cons_of_mem _ hz, hB⟩

/-- The vertices of the path are joined by its edges. -/
theorem Least.linked (h : G.Least A B U D x l) :
    ∀ w ∈ l, G.Linked (A ∩ G.within {w | w ∈ l}) x w := by
  induction h with
  | last _ _ =>
    intro w hw
    rw [List.mem_singleton.mp hw]
    rfl
  | @cons D x y l _ _ hxy _ h ih =>
    intro w hw
    obtain rfl | hw := List.mem_cons.mp hw
    · rfl
    · refine (touch_within.mpr ⟨hxy, List.mem_cons_self,
        List.mem_cons_of_mem _ h.head_mem⟩).linked.trans ?_
      exact linked_within_mono subset_rfl (fun _ h ↦ List.mem_cons_of_mem _ h) (ih w hw)

/-- If `B` can be reached from `x ∉ B`, then it can be reached after the first step without going
back to `x`. -/
theorem Reaches.exists_step (h : G.Reaches A B D x) (hx : x ∉ B) :
    ∃ y, G.Touch A x y ∧ G.Reaches A B (D \ {x}) y := by
  by_contra! hno
  obtain ⟨-, z, hz, hzD, h⟩ := h
  have hzx : z ≠ x := fun h ↦ hx (h ▸ hz)
  have hS : ∀ w w', G.Touch (A ∩ G.within D) w w' → w ∈ {w | G.Reaches A B (D \ {x}) w} →
      w' ∈ {w | G.Reaches A B (D \ {x}) w} := by
    intro w w' hw hwS
    obtain ⟨hw, -, hw'⟩ := touch_within.mp hw
    by_cases hx' : w' = x
    · subst hx'
      exact absurd hwS (hno w hw.symm)
    · exact Reaches.of_touch hwS ⟨hw', hx'⟩ hw.symm
  have h₁ : z ∈ {w | G.Reaches A B (D \ {x}) w} := ⟨⟨hzD, hzx⟩, z, hz, ⟨hzD, hzx⟩, rfl⟩
  exact (mem_of_linked hS h.symm h₁).1.2 rfl

theorem exists_least [Finite V] (U : V → V → ℕ) (h : G.Reaches A B D x) :
    ∃ l, G.Least A B U D x l := by
  have _ := Fintype.ofFinite V
  induction hn : D.ncard using Nat.strong_induction_on generalizing D x with
  | _ n ih =>
    by_cases hx : x ∈ B
    · exact ⟨_, .last h.1 hx⟩
    obtain ⟨y₀, hy₀⟩ := h.exists_step hx
    obtain ⟨y, hy, hmin⟩ := exists_min_image
      ({y | G.Touch A x y ∧ G.Reaches A B (D \ {x}) y} : Finset V) (U x)
      ⟨y₀, mem_filter.mpr ⟨mem_univ _, hy₀⟩⟩
    obtain ⟨-, hy₁, hy₂⟩ := mem_filter.mp hy
    obtain ⟨l, hl⟩ := ih _ (hn ▸ Set.ncard_sdiff_singleton_lt_of_mem h.1) hy₂ rfl
    exact ⟨_, .cons h.1 hx hy₁
      (fun y' h₁ h₂ ↦ hmin y' (mem_filter.mpr ⟨mem_univ _, h₁, h₂⟩)) hl⟩

theorem Least.unique (hU : ∀ x, Function.Injective (U x)) (h : G.Least A B U D x l) :
    ∀ l', G.Least A B U D x l' → l = l' := by
  induction h with
  | last _ hB =>
    intro l' h'
    cases h' with
    | last _ _ => rfl
    | cons _ hB' _ _ _ => exact absurd hB hB'
  | cons _ hB h₁ h₂ h ih =>
    intro l' h'
    cases h' with
    | last _ hB' => exact absurd hB' hB
    | cons _ _ h₁' h₂' h' =>
      obtain rfl := hU _ (le_antisymm (h₂ _ h₁' (h'.reaches _ h'.head_mem))
        (h₂' _ h₁ (h.reaches _ h.head_mem)))
      rw [ih _ h']

/-- The vertex after `g` in a list. -/
def next : List V → V → Option V
  | x :: y :: l, g => if g = x then some y else next (y :: l) g
  | _, _ => none

theorem mem_of_next {g y : V} : ∀ {l : List V}, next l g = some y → g ∈ l
  | [], h => by simp [next] at h
  | [_], h => by simp [next] at h
  | x :: y' :: l, h => by
    rw [next] at h
    split_ifs at h with h'
    · exact h' ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_next h)

/-- **The smallest path after a change.** Let `Γ` be the set of its vertices. Its edges stay open.
Suppose that every new way out of a vertex of the path has a larger number than the path, or that it
existed before. Then the path is still the smallest one. -/
theorem Least.transfer {Γ D₀ : Set V} {P : V → V → Prop}
    (hkeep : ∀ x y, x ∈ Γ → y ∈ Γ → G.Touch A x y → G.Touch A' x y)
    (hstep : ∀ D₁ x y y', D₁ ⊆ D₀ → x ∈ Γ → P x y → (∀ w ∈ Γ, w ∈ D₁ → G.Reaches A B D₁ w) →
      G.Touch A' x y' → G.Reaches A' B D₁ y' → U' x y ≤ U' x y' ∨
        (G.Touch A x y' ∧ G.Reaches A B D₁ y' ∧ (U x y ≤ U x y' → U' x y ≤ U' x y')))
    (h : G.Least A B U D x l) (hD : D ⊆ D₀) (hΓ : ∀ w, w ∈ l ↔ w ∈ Γ ∧ w ∈ D)
    (hP : ∀ g y, next l g = some y → P g y) : G.Least A' B U' D x l := by
  induction h with
  | last hx hB => exact .last hx hB
  | @cons D x y l hx hB hxy hmin h ih =>
    have hxl : ∀ w ∈ l, w ≠ x := fun w hw ↦ (h.mem w hw).2
    have hΓ' : ∀ w, w ∈ l ↔ w ∈ Γ ∧ w ∈ D \ {x} := fun w ↦ by
      constructor
      · exact fun hw ↦ ⟨((hΓ w).mp (List.mem_cons_of_mem _ hw)).1, h.mem w hw⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact (List.mem_cons.mp ((hΓ w).mpr ⟨h₁, h₂⟩)).resolve_left h₃
    have hxΓ := ((hΓ x).mp List.mem_cons_self).1
    obtain ⟨l', hl'⟩ := h.eq_cons
    have hnext : next (x :: l) x = some y := by rw [hl', next, ite_eq_left rfl]
    refine .cons hx hB (hkeep x y hxΓ ((hΓ' y).mp h.head_mem).1 hxy) (fun y' h₁ h₂ ↦ ?_)
      (ih (Set.sdiff_subset.trans hD) hΓ' fun g y' hg ↦ hP g y' ?_)
    · obtain h₃ | ⟨h₃, h₄, h₅⟩ := hstep (D \ {x}) x y y' (Set.sdiff_subset.trans hD) hxΓ
        (hP x y hnext) (fun w hw hw' ↦ h.reaches w ((hΓ' w).mpr ⟨hw, hw'⟩)) h₁ h₂
      · exact h₃
      · exact h₅ (hmin y' h₃ h₄)
    · rw [hl'] at hg ⊢
      rw [next, ite_eq_right (hxl g (hl' ▸ mem_of_next hg)), hg]

end StatMech.Network
