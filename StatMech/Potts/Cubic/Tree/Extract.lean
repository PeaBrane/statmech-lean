module

public import StatMech.Potts.Cubic.Tree.Segment
public import StatMech.Potts.Cubic.Tree.Count

/-!
# Splitting a segment into separated leaves

Repeated splitting from both ends gives `2 ^ k` shortest open paths. The two halves of a
fork at height `j + 1` stay in balls of radius `R j` whose centres are at distance `R (j + 1)`.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Tree

variable {d N n k : ℕ} [NeZero N] {A : Finset (Fin d × Torus d N)} {R : ℕ → ℕ}

/-- The separation required of leaves that split at height `j + 1`. -/
def Spread (s : Fin (2 ^ k) → Fin n → Torus d N) : Prop :=
  ∀ (a b : Fin (2 ^ k)) (j : ℕ), a.val / 2 ^ (j + 1) = b.val / 2 ^ (j + 1) →
    a.val / 2 ^ j ≠ b.val / 2 ^ j → ∀ i i', (n : ℝ) * (3 / 2) ^ j ≤ torusDist (s a i) (s b i')

theorem Geodesic.isLeaf {γ : ℕ → Torus d N} (h : Geodesic A γ n) :
    IsLeaf (γ 0) fun i : Fin n ↦ γ i := by
  refine ⟨fun i hi ↦ congrArg γ hi, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> beta_reduce
  · rw [hij]
    exact adj_univ (h.step i i.2)
  · rw [hij]
    exact h.turn (by omega)

omit [NeZero N] in
theorem spread_join {s t : Fin (2 ^ k) → Fin n → Torus d N} (hs : Spread s) (ht : Spread t)
    (hst : ∀ a b i i', (n : ℝ) * (3 / 2) ^ k ≤ torusDist (s a i) (t b i')) :
    Spread (join s t) := by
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

/-- A segment of radius `R k` contains `2 ^ k` separated leaves of one of the counted shapes. -/
theorem Segment.leaves (h0 : n ≤ R 0) (hR : ∀ j, (2 * R j + n * (3 / 2) ^ j : ℝ) ≤ R (j + 1))
    {γ : ℕ → Torus d N} {m : ℕ} (h : Segment A γ m (R k)) :
    ∃ s ∈ shapes n R k (γ 0), (∀ a, ∃ δ, Geodesic A δ n ∧ ∀ i, s a i = δ i) ∧
      (∀ a i, ∃ l ≤ m, s a i = γ l) ∧ Spread s := by
  induction k generalizing γ m with
  | zero =>
    have hn : n ≤ m := (h0.trans h.hit).trans (h.toGeodesic.dist_le le_rfl)
    have hg := h.toGeodesic.take hn
    refine ⟨fun _ i ↦ γ i, mem_shapes_zero.mpr fun _ ↦ hg.isLeaf, fun _ ↦ ⟨γ, hg, fun _ ↦ rfl⟩,
      fun _ i ↦ ⟨i, i.2.le.trans hn, rfl⟩, fun a b j _ h' ↦ ?_⟩
    exact absurd (by have := a.2; have := b.2; congr 1; simp only [pow_zero] at *; omega) h'
  | succ k ih =>
    have hk := hR k
    have hle : R k ≤ R (k + 1) := by
      have : (0 : ℝ) ≤ n * (3 / 2) ^ k := by positivity
      have : (R k : ℝ) ≤ R (k + 1) := by linarith [(R k).cast_nonneg (α := ℝ)]
      exact_mod_cast this
    obtain ⟨⟨m₁, hm₁, h₁⟩, m₂, hm₂, h₂⟩ := h.split hle
    obtain ⟨s, hs, gs, bs, fs⟩ := ih h₁
    obtain ⟨t, ht, gt, bt, ft⟩ := ih h₂
    simp only [Nat.sub_zero] at ht
    have hd := h.dist_eq
    refine ⟨join s t, mem_shapes_succ.mpr ⟨γ m, mem_filter.mpr ⟨mem_univ _, hd.le⟩, ?_, ?_⟩,
      fun a ↦ ?_, fun a i ↦ ?_, spread_join fs ft fun a b i i' ↦ ?_⟩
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
      have : (R (k + 1) : ℝ) ≤ 2 * R k + torusDist (s a i) (t b i') := by
        exact_mod_cast (by omega : R (k + 1) ≤ 2 * R k + torusDist (s a i) (t b i'))
      linarith

end StatMech.Cubic.Tree
