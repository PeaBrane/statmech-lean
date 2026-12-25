module

public import StatMech.FK.Domains.Crossing
public import StatMech.FK.Domains.Disjoint
public import StatMech.FK.Domains.Glue
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval

/-!
# Connections between boxes in the plane

The event `Big M u D z z'` says that a cluster in `D` meets the boxes of radius `u` around `z` and
`z'` and has two points at distance more than `2 M`. The event `Uniq L z u M` says that all clusters
in the box of radius `M` around `z` that meet the box of radius `u` and come close to the boundary
are equal. On `Uniq` connections can be chained (`Big.trans`).
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.FKDomain
open StatMech.Network

/-- The points of the lattice `ℤ²`. -/
abbrev Pt := Fin 2 → ℤ

/-! ### Rectangles -/

/-- A rectangle in `ℤ²`. -/
def rect (a b c d : ℤ) : Finset Pt := Finset.Icc ![a, c] ![b, d]

theorem mem_rect {a b c d : ℤ} {x : Pt} :
    x ∈ rect a b c d ↔ a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d := by
  simp only [rect, Finset.mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  tauto

/-- The box of radius `u` around `z`. -/
def box (z : Pt) (u : ℕ) : Finset Pt := rect (z 0 - u) (z 0 + u) (z 1 - u) (z 1 + u)

theorem mem_box {z x : Pt} {u : ℕ} : x ∈ box z u ↔ ∀ i, |x i - z i| ≤ u := by
  simp only [box, mem_rect, Fin.forall_fin_two, abs_le]
  omega

theorem box_mono {z : Pt} {u u' : ℕ} (h : u ≤ u') : box z u ⊆ box z u' := fun x hx ↦ by
  rw [mem_box] at hx ⊢
  exact fun i ↦ (hx i).trans (by exact_mod_cast h)

theorem dist_le_iff {x y : Pt} {m : ℕ} : dist x y ≤ m ↔ ∀ i, |x i - y i| ≤ m := by
  rw [dist_pi_le_iff (Nat.cast_nonneg m)]
  refine forall_congr' fun i ↦ ?_
  rw [Int.dist_eq]
  exact_mod_cast Iff.rfl

theorem lt_dist_iff {x y : Pt} {m : ℕ} : (m : ℝ) < dist x y ↔ ∃ i, m < |x i - y i| := by
  rw [← not_le, dist_le_iff]
  push Not
  rfl

/-! ### Events -/

/-- All open pairs have range at most `L`. -/
def Short (L : ℕ) (ω : Finset (Sym2 Pt)) : Prop := ∀ x y, s(x, y) ∈ ω → ∀ i, |x i - y i| ≤ L

/-- The sets `S` and `T` are joined in `D`. -/
def Meet (D S T : Set Pt) (ω : Finset (Sym2 Pt)) : Prop := ∃ x ∈ S, ∃ y ∈ T, Conn D ω x y

/-- A cluster in `D` with two points at distance more than `2 M` meets the boxes of radius `u`
around `z` and `z'`. -/
def Big (M u : ℕ) (D : Set Pt) (z z' : Pt) (ω : Finset (Sym2 Pt)) : Prop :=
  ∃ x ∈ box z u, ∃ y ∈ box z' u, Conn D ω x y ∧
    ∃ p p', Conn D ω x p ∧ Conn D ω x p' ∧ ∃ i, 2 * M < |p i - p' i|

/-- All clusters in the box of radius `M` that meet the box of radius `u` and come close to the
boundary are equal. -/
def Uniq (L : ℕ) (z : Pt) (u M : ℕ) (ω : Finset (Sym2 Pt)) : Prop :=
  ∀ x ∈ box z u, ∀ y ∈ box z u, ∀ x' y', (∃ i, M < |x' i - z i| + L) → (∃ i, M < |y' i - z i| + L) →
    Conn (box z M) ω x x' → Conn (box z M) ω y y' → Conn (box z M) ω x y

variable {L M u u' : ℕ} {D D' : Set Pt} {z z' z'' : Pt} {ω ω' : Finset (Sym2 Pt)}
  {S S' T T' : Set Pt}

theorem Meet.mono (hD : D ⊆ D') (hS : S ⊆ S') (hT : T ⊆ T') (hω : ω ⊆ ω') (h : Meet D S T ω) :
    Meet D' S' T' ω' := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, hS hx, y, hT hy, h.mono hD hω⟩

theorem monotone_meet : Monotone (Meet D S T) := fun _ _ h h' ↦
  h'.mono subset_rfl subset_rfl subset_rfl h

theorem Big.mono (hD : D ⊆ D') (hω : ω ⊆ ω') (h : Big M u D z z' ω) : Big M u D' z z' ω' := by
  obtain ⟨x, hx, y, hy, h, p, p', hp, hp', hpp⟩ := h
  exact ⟨x, hx, y, hy, h.mono hD hω, p, p', hp.mono hD hω, hp'.mono hD hω, hpp⟩

theorem monotone_big : Monotone (Big M u D z z') := fun _ _ h h' ↦ h'.mono subset_rfl h

theorem Big.symm (h : Big M u D z z' ω) : Big M u D z' z ω := by
  obtain ⟨x, hx, y, hy, h, p, p', hp, hp', hpp⟩ := h
  exact ⟨y, hy, x, hx, h.symm, p, p', h.symm.trans hp, h.symm.trans hp', hpp⟩

theorem Big.meet (h : Big M u D z z' ω) : Meet D (box z u) (box z' u) ω := by
  obtain ⟨x, hx, y, hy, h, -⟩ := h
  exact ⟨x, hx, y, hy, h⟩

/-- A connection between distant boxes has two distant points. -/
theorem Meet.big (h : Meet D (box z u) (box z' u) ω) {i : Fin 2}
    (hz : 2 * M + 2 * u < |z i - z' i|) : Big M u D z z' ω := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  refine ⟨x, hx, y, hy, h, x, y, .refl, h, i, ?_⟩
  have h₁ := abs_le.mp (mem_box.mp hx i)
  have h₂ := abs_le.mp (mem_box.mp hy i)
  rcases abs_cases (z i - z' i) with h₃ | h₃ <;> rcases abs_cases (x i - y i) with h₄ | h₄ <;> omega

/-- A cluster with two distant points comes close to the boundary of every small box that it
meets. -/
theorem exists_far (hω : Short L ω) (hM : (box z M : Set Pt) ⊆ D) {x p p' : Pt} (hx : x ∈ box z M)
    (hp : Conn D ω x p) (hp' : Conn D ω x p') (hpp : ∃ i, 2 * M < |p i - p' i|) :
    ∃ y, (∃ i, M < |y i - z i| + L) ∧ Conn (box z M) ω x y := by
  have key : ∀ p, Conn D ω x p → p ∉ box z M →
      ∃ y, (∃ i, M < |y i - z i| + L) ∧ Conn (box z M) ω x y := by
    intro p hp hpM
    obtain h | ⟨a, b, h, ha, -, hb, hab⟩ := hp.exists_exit (S' := box z M) hx
    · exact absurd (h.mem ⟨hM hx, hx⟩).2 hpM
    · refine ⟨a, ?_, h.mono Set.inter_subset_right subset_rfl⟩
      rw [mem_coe, mem_box] at hb
      push Not at hb
      obtain ⟨i, hi⟩ := hb
      refine ⟨i, ?_⟩
      have h₁ := hω a b hab i
      have h₂ := abs_sub_abs_le_abs_sub (b i - z i) (a i - z i)
      rw [show b i - z i - (a i - z i) = -(a i - b i) by ring, abs_neg] at h₂
      omega
  by_cases h₁ : p ∈ box z M
  · refine key p' hp' fun h₂ ↦ ?_
    obtain ⟨i, hi⟩ := hpp
    have h₃ := mem_box.mp h₁ i
    have h₄ := mem_box.mp h₂ i
    have h₅ := abs_sub (p i - z i) (p' i - z i)
    rw [show p i - z i - (p' i - z i) = p i - p' i by ring] at h₅
    omega
  · exact key p hp h₁

/-- **Chaining.** -/
theorem Big.trans (hω : Short L ω) (hu : u ≤ u') (huM : u ≤ M) (hM : (box z' M : Set Pt) ⊆ D)
    (hU : Uniq L z' u' M ω) (h : Big M u D z z' ω) (h' : Big M u D z' z'' ω) :
    Big M u D z z'' ω := by
  obtain ⟨x, hx, y, hy, h, p, p', hp, hp', hpp⟩ := h
  obtain ⟨x', hx', y', hy', h', w, w', hw, hw', hww⟩ := h'
  obtain ⟨t, ht, hyt⟩ := exists_far hω hM (box_mono huM hy) (h.symm.trans hp) (h.symm.trans hp') hpp
  obtain ⟨t', ht', hxt⟩ := exists_far hω hM (box_mono huM hx') hw hw' hww
  have h₁ := (hU y (box_mono hu hy) x' (box_mono hu hx') t t' ht ht' hyt hxt).mono hM subset_rfl
  exact ⟨x, hx, y', hy', (h.trans h₁).trans h', p, p', hp, hp', hpp⟩

/-! ### Translations -/

/-- The translation by `z`. -/
def shift (z : Pt) : Pt ↪ Pt := (Equiv.addRight z).toEmbedding

theorem shift_apply (z x : Pt) : shift z x = x + z := rfl

theorem Conn.shift {x y : Pt} (h : Conn S ω x y) (hS : ∀ x ∈ S, x + z ∈ S') :
    Conn S' (ω.map (shift z).sym2Map) (x + z) (y + z) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨hS _ h.1, hS _ h.2.1, mem_map.mpr ⟨_, h.2.2, rfl⟩⟩

theorem Meet.shift (h : Meet D S T ω) (hD : ∀ x ∈ D, x + z ∈ D') (hS : ∀ x ∈ S, x + z ∈ S')
    (hT : ∀ x ∈ T, x + z ∈ T') : Meet D' S' T' (ω.map (shift z).sym2Map) := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨_, hS x hx, _, hT y hy, h.shift hD⟩

theorem add_mem_box {x w : Pt} (hx : x ∈ box z u) : x + w ∈ box (z + w) u := by
  rw [mem_box] at hx ⊢
  intro i
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
  exact hx i

theorem Big.shift {w : Pt} (h : Big M u D z z' ω) (hD : ∀ x ∈ D, x + w ∈ D') :
    Big M u D' (z + w) (z' + w) (ω.map (shift w).sym2Map) := by
  obtain ⟨x, hx, y, hy, h, p, p', hp, hp', i, hi⟩ := h
  refine ⟨_, add_mem_box hx, _, add_mem_box hy, h.shift hD, _, _, hp.shift hD, hp'.shift hD, i, ?_⟩
  rwa [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]

variable {J : Sym2 Pt → ℝ≥0} {q : ℝ} {hq : 1 ≤ q}

/-- An event in a translated set. If the set is larger than the translate, then increasing events
become more likely. -/
theorem pr_shift_le (hJ : ∀ z x y, J s(x + z, y + z) = J s(x, y)) (w : Pt) {D D' : Finset Pt}
    (hD : ∀ x ∈ D, x + w ∈ D') {𝓔 𝓕 : Finset (Sym2 Pt) → Prop} (h𝓕 : Monotone 𝓕)
    (h : ∀ ω, 𝓔 ω → 𝓕 (ω.map (shift w).sym2Map)) : pr J hq D 𝓔 ≤ pr J hq D' 𝓕 := by
  refine (pr_mono fun ω _ ↦ h ω).trans ?_
  rw [← pr_map (shift w) (hJ w)]
  refine pr_mono_set (fun x hx ↦ ?_) h𝓕
  obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
  exact hD x hx'

/-! ### Straight lines -/

/-- A straight line in the lattice can be followed in small steps. -/
theorem steps_line (hL : 1 ≤ L) (k : Fin 2) {x y : Pt} (hxy : ∀ i, i ≠ k → x i = y i) {S : Set Pt}
    (hS : ∀ w : Pt, (∀ i, i ≠ k → w i = x i) → min (x k) (y k) ≤ w k → w k ≤ max (x k) (y k) →
      w ∈ S) : Steps L S x y := by
  have key : ∀ (m : ℕ) (x : Pt), (y k - x k).natAbs = m → (∀ i, i ≠ k → x i = y i) →
      (∀ w : Pt, (∀ i, i ≠ k → w i = x i) → min (x k) (y k) ≤ w k → w k ≤ max (x k) (y k) →
        w ∈ S) → Steps L S x y := by
    intro m
    induction m with
    | zero =>
      intro x hm hxy _
      have : x = y := funext fun i ↦ by
        by_cases hi : i = k
        · subst hi
          omega
        · exact hxy i hi
      rw [this]
      exact .refl
    | succ m ih =>
      intro x hm hxy hS
      set x' : Pt := Function.update x k (x k + (y k - x k).sign) with hx'
      have h₁ : x' k = x k + (y k - x k).sign := Function.update_self ..
      have h₂ : ∀ i, i ≠ k → x' i = x i := fun i hi ↦ Function.update_of_ne hi ..
      have h₃ : (0 < y k - x k ∧ (y k - x k).sign = 1) ∨
          (y k - x k < 0 ∧ (y k - x k).sign = -1) := by
        rcases lt_trichotomy (y k - x k) 0 with h | h | h
        · exact .inr ⟨h, Int.sign_eq_neg_one_of_neg h⟩
        · omega
        · exact .inl ⟨h, Int.sign_eq_one_of_pos h⟩
      refine Relation.ReflTransGen.head ⟨hS x (fun _ _ ↦ rfl) (min_le_left _ _) (le_max_left _ _),
        hS x' h₂ ?_ ?_, fun i ↦ ?_⟩ (ih x' ?_ (fun i hi ↦ (h₂ i hi).trans (hxy i hi))
          fun w hw h₄ h₅ ↦ hS w (fun i hi ↦ (hw i hi).trans (h₂ i hi)) ?_ ?_)
      · rcases h₃ with h₃ | h₃ <;> omega
      · rcases h₃ with h₃ | h₃ <;> omega
      · by_cases hi : i = k
        · subst hi
          rw [h₁, abs_le]
          rcases h₃ with h₃ | h₃ <;> omega
        · rw [h₂ i hi, sub_self, abs_zero]
          omega
      · rcases h₃ with h₃ | h₃ <;> omega
      · rcases h₃ with h₃ | h₃ <;> omega
      · rcases h₃ with h₃ | h₃ <;> omega
  exact key _ x rfl hxy hS

/-- An open connection as a path with small steps. -/
theorem Conn.steps (hω : Short L ω) {x y : Pt} (h : Conn S ω x y)
    (hT : ∀ w, Conn S ω x w → w ∈ T) : Steps L T x y := by
  induction h with
  | refl => exact .refl
  | @tail y z h h' ih => exact ih.tail ⟨hT _ h, hT _ (h.tail h'), hω _ _ h'.2.2⟩

theorem Steps.symm {x y : Pt} {L : ℤ} (h : Steps L S x y) : Steps L S y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.2.1, h.1, fun i ↦ abs_sub_comm (α := ℤ) _ _ ▸ h.2.2 i⟩ ih

theorem Steps.mono {x y : Pt} {L : ℤ} (hS : S ⊆ T) (h : Steps L S x y) : Steps L T x y := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨hS h.1, hS h.2.1, h.2.2⟩

/-- Any two points of a box are joined in the box by small steps. -/
theorem steps_box (hL : 1 ≤ L) {x y : Pt} (hx : x ∈ box z u) (hy : y ∈ box z u) :
    Steps L (box z u) x y := by
  have hx := fun i ↦ abs_le.mp (mem_box.mp hx i)
  have hy := fun i ↦ abs_le.mp (mem_box.mp hy i)
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hy 0
  have h₃ := hy 1
  refine Relation.ReflTransGen.trans (b := ![y 0, x 1]) (steps_line hL 0 (fun i hi ↦ ?_)
    fun w hw h₄ h₅ ↦ ?_) (steps_line hL 1 (fun i hi ↦ ?_) fun w hw h₄ h₅ ↦ ?_)
  · obtain rfl : i = 1 := by omega
    rfl
  · have h₆ := hw 1 (by decide)
    simp only [Matrix.cons_val_zero] at h₄ h₅
    rw [mem_coe, mem_box, Fin.forall_fin_two, abs_le, abs_le]
    omega
  · obtain rfl : i = 0 := by omega
    rfl
  · have h₆ := hw 0 (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₄ h₅ h₆
    rw [mem_coe, mem_box, Fin.forall_fin_two, abs_le, abs_le]
    omega

end StatMech.FKDomain
