module

public import StatMech.Potts.Cubic.Tree.Segment
public import StatMech.Potts.Cubic.Tree.Count

/-!
# Families of separated leaves with general gaps

A crossing to distance `R k` contains `2 ^ k` shortest open paths of `n` sites. Leaves whose
indices first agree after division by `2 ^ (j + 1)` are at distance at least `D j`, for any gaps
with `2 * R j + D j ≤ R (j + 1)`. The construction is that of `Tree.Extract`, which has the gaps
`n * (3 / 2) ^ j`. Here each fork is counted by a sphere and not by a ball.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Sparse

open StatMech.Cubic.Tree

variable {d N n k : ℕ} [NeZero N] {A : Finset (Fin d × Torus d N)} {R D : ℕ → ℕ}

/-! ### Spheres -/

def sphere (x : Torus d N) (r : ℕ) : Finset (Torus d N) := {y | torusDist x y = r}

/-- On a sphere the first coordinate is given by its sign and the other coordinates. -/
theorem card_sphere (hd : 0 < d) (x : Torus d N) (r : ℕ) :
    #(sphere x r) ≤ 2 * (2 * r + 1) ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hc : #((univ : Finset Bool) ×ˢ box m r) = 2 * (2 * r + 1) ^ m := by
    rw [card_product, card_univ, Fintype.card_bool]
    simp only [box, Fintype.card_piFinset_const, Int.card_Icc]
    congr 2
    omega
  change #(sphere x r) ≤ 2 * (2 * r + 1) ^ m
  rw [← hc]
  refine card_le_card_of_injOn (fun y ↦ (decide (0 ≤ (x 0 - y 0).valMinAbs),
    fun i ↦ (x i.succ - y i.succ).valMinAbs)) (fun y hy ↦ ?_) ?_
  · refine mem_product.mpr ⟨mem_univ _, mem_box.mpr fun i ↦ ?_⟩
    refine le_trans ?_ (mem_filter.mp hy).2.le
    exact single_le_sum (f := fun i ↦ (x i - y i).valMinAbs.natAbs) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ i.succ)
  · intro y hy z hz h
    have hy := (mem_filter.mp hy).2
    have hz := (mem_filter.mp hz).2
    rw [torusDist, Fin.sum_univ_succ] at hy hz
    obtain ⟨h0, h1⟩ := Prod.ext_iff.mp h
    have h1 (i : Fin m) : (x i.succ - y i.succ).valMinAbs = (x i.succ - z i.succ).valMinAbs :=
      congrFun h1 i
    simp only [h1] at hy
    have h0 : (0 ≤ (x 0 - y 0).valMinAbs) ↔ 0 ≤ (x 0 - z 0).valMinAbs := by simpa using h0
    have h2 : (x 0 - y 0).valMinAbs = (x 0 - z 0).valMinAbs := by omega
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact sub_right_injective (ZMod.injective_valMinAbs h2)
    · exact sub_right_injective (ZMod.injective_valMinAbs (h1 i))

/-! ### Counting families -/

/-- Families of `2 ^ k` leaves in which a fork at height `j` moves by exactly `R j`. -/
def families (n : ℕ) (R : ℕ → ℕ) : (k : ℕ) → Torus d N → Finset (Fin (2 ^ k) → Fin n → Torus d N)
  | 0, x => {s | ∀ a, IsLeaf x (s a)}
  | k + 1, x => {s | ∃ y ∈ sphere x (R (k + 1)),
      (fun a ↦ s (lo a)) ∈ families n R k x ∧ (fun a ↦ s (hi a)) ∈ families n R k y}

theorem mem_families_zero {x : Torus d N} {s : Fin (2 ^ 0) → Fin n → Torus d N} :
    s ∈ families n R 0 x ↔ ∀ a, IsLeaf x (s a) := by simp [families]

theorem mem_families_succ {x : Torus d N} {s : Fin (2 ^ (k + 1)) → Fin n → Torus d N} :
    s ∈ families n R (k + 1) x ↔ ∃ y ∈ sphere x (R (k + 1)),
      (fun a ↦ s (lo a)) ∈ families n R k x ∧ (fun a ↦ s (hi a)) ∈ families n R k y := by
  simp [families]

/-- The number of families with `S` paths per leaf and one sphere per fork. -/
def familyCount (d S : ℕ) (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => S
  | k + 1 => 2 * (2 * R (k + 1) + 1) ^ (d - 1) * familyCount d S R k ^ 2

theorem card_families (hd : 0 < d) (R : ℕ → ℕ) (m k : ℕ) (x : Torus d N) :
    #(families (m + 2) R k x) ≤ familyCount d (2 * d * (2 * d - 1) ^ m) R k := by
  induction k generalizing x with
  | zero =>
    refine (card_le_card_of_injOn (fun s ↦ s 0) (fun s hs ↦ ?_) ?_).trans (card_leaf x m)
    · exact mem_filter.mpr ⟨mem_univ _, mem_families_zero.mp hs 0⟩
    · intro s _ t _ h
      funext a
      obtain rfl : a = 0 := Fin.ext (by have := a.2; simp only [pow_zero] at this; omega)
      exact h
  | succ k ih =>
    let T := (sphere x (R (k + 1))).biUnion fun y ↦
      families (m + 2) R k x ×ˢ families (m + 2) R k y
    have hT : #T ≤ familyCount d (2 * d * (2 * d - 1) ^ m) R (k + 1) := by
      refine (card_biUnion_le_card_mul _ _ _ fun y _ ↦ ?_).trans
        (Nat.mul_le_mul_right _ (card_sphere hd x _))
      rw [card_product, sq]
      exact Nat.mul_le_mul (ih x) (ih y)
    refine (card_le_card_of_injOn (t := T)
      (fun s ↦ (fun a ↦ s (lo a), fun a ↦ s (hi a))) (fun s hs ↦ ?_) ?_).trans hT
    · obtain ⟨y, hy, h⟩ := mem_families_succ.mp hs
      exact mem_biUnion.mpr ⟨y, hy, mem_product.mpr h⟩
    · intro s _ t _ h
      funext a
      rcases lo_or_hi a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact congrFun (congrArg Prod.fst h) b
      · exact congrFun (congrArg Prod.snd h) b

/-! ### Separation -/

/-- Leaves that split at height `j + 1` are at distance at least `D j`. -/
def Apart (D : ℕ → ℕ) (s : Fin (2 ^ k) → Fin n → Torus d N) : Prop :=
  ∀ (a b : Fin (2 ^ k)) (j : ℕ), a.val / 2 ^ (j + 1) = b.val / 2 ^ (j + 1) →
    a.val / 2 ^ j ≠ b.val / 2 ^ j → ∀ i i', D j ≤ torusDist (s a i) (s b i')

omit [NeZero N] in
/-- The analogue of `Tree.spread_join`, with the same case analysis of the indices. -/
theorem apart_join {s t : Fin (2 ^ k) → Fin n → Torus d N} (hs : Apart D s) (ht : Apart D t)
    (hst : ∀ a b i i', D k ≤ torusDist (s a i) (t b i')) : Apart D (join s t) := by
  have hpos : 0 < 2 ^ k := by positivity
  have top {c e : ℕ} (hc : c < 2 ^ k) (he : e < 2 ^ k) {j : ℕ}
      (h : c / 2 ^ (j + 1) = (2 ^ k + e) / 2 ^ (j + 1)) (h' : c / 2 ^ j ≠ (2 ^ k + e) / 2 ^ j) :
      j = k := by
    rcases lt_trichotomy j k with hj | hj | hj
    · have hp : 2 ^ k = 2 ^ (j + 1) * 2 ^ (k - (j + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      have hlt : c / 2 ^ (j + 1) < 2 ^ (k - (j + 1)) := Nat.div_lt_of_lt_mul (hp ▸ hc)
      rw [h, hp, Nat.mul_add_div (by positivity)] at hlt
      exact absurd hlt (not_lt.mpr (Nat.le_add_right _ _))
    · exact hj
    · have hp : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj
      rw [pow_succ] at hp
      rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at h'
      exact absurd rfl h'
  have low {c e : ℕ} (hc : c < 2 ^ k) (he : e < 2 ^ k) {j : ℕ}
      (h : (2 ^ k + c) / 2 ^ (j + 1) = (2 ^ k + e) / 2 ^ (j + 1))
      (h' : (2 ^ k + c) / 2 ^ j ≠ (2 ^ k + e) / 2 ^ j) :
      c / 2 ^ (j + 1) = e / 2 ^ (j + 1) ∧ c / 2 ^ j ≠ e / 2 ^ j := by
    rcases lt_or_ge j k with hj | hj
    · have hp : 2 ^ k = 2 ^ (j + 1) * 2 ^ (k - (j + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      have hp' : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hp, Nat.mul_add_div (by positivity), Nat.mul_add_div (by positivity)] at h
      rw [hp', Nat.mul_add_div (by positivity), Nat.mul_add_div (by positivity)] at h'
      exact ⟨by omega, by omega⟩
    · obtain ⟨u, hu⟩ : ∃ u, 2 ^ j = 2 ^ k * u := ⟨2 ^ (j - k), by
        rw [← pow_add]
        congr 1
        omega⟩
      rw [hu, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_left _ hpos,
        Nat.add_div_left _ hpos, Nat.div_eq_of_lt hc, Nat.div_eq_of_lt he] at h'
      exact absurd rfl h'
  intro a b j h h' i i'
  rcases lo_or_hi a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases lo_or_hi b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [join_lo, join_hi]
  · exact hs a b j h h' i i'
  · obtain rfl := top a.2 b.2 h h'
    exact hst a b i i'
  · obtain rfl := top b.2 a.2 h.symm h'.symm
    rw [dist_comm]
    exact hst b a i' i
  · obtain ⟨g, g'⟩ := low a.2 b.2 h h'
    exact ht a b j g g' i i'

/-! ### Extraction from a crossing -/

theorem isLeaf_of_geodesic {γ : ℕ → Torus d N} (h : Geodesic A γ n) :
    IsLeaf (γ 0) fun i : Fin n ↦ γ i := by
  refine ⟨fun i hi ↦ congrArg γ hi, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> beta_reduce
  · rw [hij]
    exact adj_univ (h.step i i.2)
  · rw [hij]
    exact h.turn (by omega)

/-- A segment of radius `R k` contains a counted family of `2 ^ k` separated leaves. -/
theorem segment_family (h0 : n ≤ R 0) (hR : ∀ j, 2 * R j + D j ≤ R (j + 1))
    {γ : ℕ → Torus d N} {m : ℕ} (h : Segment A γ m (R k)) :
    ∃ s ∈ families n R k (γ 0), (∀ a, ∃ δ, Geodesic A δ n ∧ ∀ i, s a i = δ i) ∧
      (∀ a i, ∃ l ≤ m, s a i = γ l) ∧ Apart D s := by
  induction k generalizing γ m with
  | zero =>
    have hn : n ≤ m := (h0.trans h.hit).trans (h.toGeodesic.dist_le le_rfl)
    have hg := h.toGeodesic.take hn
    refine ⟨fun _ i ↦ γ i, mem_families_zero.mpr fun _ ↦ isLeaf_of_geodesic hg,
      fun _ ↦ ⟨γ, hg, fun _ ↦ rfl⟩, fun _ i ↦ ⟨i, i.2.le.trans hn, rfl⟩, fun a b j _ h' ↦ ?_⟩
    exact absurd (by have := a.2; have := b.2; congr 1; simp only [pow_zero] at *; omega) h'
  | succ k ih =>
    have hk := hR k
    obtain ⟨⟨m₁, hm₁, h₁⟩, m₂, hm₂, h₂⟩ := h.split (by omega : R k ≤ R (k + 1))
    obtain ⟨s, hs, gs, bs, fs⟩ := ih h₁
    obtain ⟨t, ht, gt, bt, ft⟩ := ih h₂
    simp only [Nat.sub_zero] at ht
    have hd := h.dist_eq
    refine ⟨join s t, mem_families_succ.mpr ⟨γ m, mem_filter.mpr ⟨mem_univ _, hd⟩, ?_, ?_⟩,
      fun a ↦ ?_, fun a i ↦ ?_, apart_join fs ft fun a b i i' ↦ ?_⟩
    · simpa only [join_lo] using hs
    · simpa only [join_hi] using ht
    · rcases lo_or_hi a with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · simpa only [join_lo] using gs a
      · simpa only [join_hi] using gt a
    · rcases lo_or_hi a with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · obtain ⟨l, hl, e⟩ := bs a i
        exact ⟨l, hl.trans hm₁, (congrFun (join_lo s t a) i).trans e⟩
      · obtain ⟨l, _, e⟩ := bt a i
        exact ⟨m - l, Nat.sub_le _ _, (congrFun (join_hi s t a) i).trans e⟩
    · obtain ⟨l, hl, e⟩ := bs a i
      obtain ⟨l', hl', e'⟩ := bt b i'
      have h1 := h₁.dist_le hl
      have h2 := h₂.dist_le hl'
      simp only [Nat.sub_zero] at h2
      rw [← e] at h1
      rw [← e'] at h2
      have h3 := dist_triangle (γ 0) (s a i) (γ m)
      have h4 := dist_triangle (s a i) (t b i') (γ m)
      rw [dist_comm (t b i') (γ m)] at h4
      omega

/-- An open connection to distance `R k` links a counted family of separated self-avoiding leaves
to the origin. -/
theorem exists_family (h0 : n ≤ R 0) (hR : ∀ j, 2 * R j + D j ≤ R (j + 1))
    (hA : Reaches d N A (R k)) : ∃ s ∈ families n R k (0 : Torus d N),
      (∀ a, Function.Injective (s a)) ∧ Apart D s ∧
        ∀ a i, (torusNet d N).Linked A 0 (s a i) := by
  obtain ⟨γ, m, hγ, h⟩ := exists_segment hA
  obtain ⟨s, hs, hgeo, -, hfar⟩ := segment_family h0 hR h
  rw [hγ] at hs
  refine ⟨s, hs, fun a i i' hi ↦ ?_, hfar, fun a i ↦ ?_⟩ <;> obtain ⟨δ, hδ, e⟩ := hgeo a
  · rw [e, e] at hi
    exact Fin.ext (hδ.inj i.2.le i'.2.le hi)
  · rw [e]
    exact hδ.linked i.2.le

end StatMech.Cubic.Sparse
