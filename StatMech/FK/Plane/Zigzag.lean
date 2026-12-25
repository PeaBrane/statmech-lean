module

public import StatMech.FK.Plane.Legs

/-!
# Long crossings of thin rectangles

Suppose that rectangles of the size `12 p × 4 r` and `4 p × 12 r` are crossed in their long
direction with high probability. A zigzag of such rectangles crosses a rectangle of the height
`12 r` and of any given length (`Fine.not_zigzag_le`, `cross_of_meet`).
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.FKDomain

/-! ### Rectangles with a given axis -/

/-- The rectangle `[a, b] × [c, d]`, where the first interval is for the coordinate `k`. -/
def slab (k : Fin 2) (a b c d : ℤ) : Finset Pt := if k = 0 then rect a b c d else rect c d a b

theorem mem_slab {k : Fin 2} {a b c d : ℤ} {x : Pt} :
    x ∈ slab k a b c d ↔ a ≤ x k ∧ x k ≤ b ∧ c ≤ x (k + 1) ∧ x (k + 1) ≤ d := by
  fin_cases k
  · exact mem_rect
  · refine mem_rect.trans ?_
    change _ ↔ a ≤ x 1 ∧ x 1 ≤ b ∧ c ≤ x 0 ∧ x 0 ≤ d
    tauto

/-- The point with the coordinate `a` for `k` and `b` for the other coordinate. -/
def point (k : Fin 2) (a b : ℤ) : Pt := fun i ↦ if i = k then a else b

theorem point_self (k : Fin 2) (a b : ℤ) : point k a b k = a := ite_eq_left rfl

theorem point_other (k : Fin 2) (a b : ℤ) : point k a b (k + 1) = b :=
  ite_eq_right (by fin_cases k <;> decide)

/-- The rectangle that is crossed along the axis `k` in the positive direction. -/
def leg (k : Fin 2) (a b c d : ℤ) : Leg := ⟨k, 1, 1, a, b, c, d⟩

variable {J : Sym2 Pt → ℝ≥0} {a b q : ℝ} {c L R : ℕ} {hq : 1 ≤ q}

/-- The two crossings at the scale `U` fail with probability at most `χ`. -/
def Fine (J : Sym2 Pt → ℝ≥0) {q : ℝ} (hq : 1 ≤ q) (L : ℕ) (U : Fin 2 → ℕ) (χ : ℝ) : Prop :=
  ∀ k, pr J hq (slab k (-(4 * U k)) (16 * U k) (-U (k + 1)) (5 * U (k + 1)))
    (fun ω ↦ ¬ (leg k 0 (12 * U k) 0 (4 * U (k + 1))).Cr L ω) ≤ χ

/-- By translation and reversal, all rectangles of this size have the same crossing property. -/
theorem Fine.cross {U : Fin 2 → ℕ} {χ : ℝ} (h : Fine J hq L U χ)
    (hJ : ∀ z x y, J s(x + z, y + z) = J s(x, y)) {Q : Leg} (hτ : Q.τ = 1 ∨ Q.τ = -1)
    (hτ' : Q.τ' = 1 ∨ Q.τ' = -1) (hs : Q.e = Q.s + 12 * U Q.k) (hc : Q.d = Q.c + 4 * U (Q.k + 1))
    {D : Finset Pt} (hD : ∀ z : Pt, Q.s - 4 * U Q.k ≤ Q.τ * z Q.k → Q.τ * z Q.k ≤ Q.e + 4 * U Q.k →
      Q.c - U (Q.k + 1) ≤ Q.τ' * z (Q.k + 1) → Q.τ' * z (Q.k + 1) ≤ Q.d + U (Q.k + 1) → z ∈ D) :
    pr J hq D (fun ω ↦ ¬ Q.Cr L ω) ≤ χ := by
  refine le_trans ?_ (h Q.k)
  obtain ⟨k, τ, τ', s, e, c, d⟩ := Q
  simp only at hτ hτ' hs hc hD ⊢
  let w : Pt := point k (if τ = 1 then s else -e) (if τ' = 1 then c else -d)
  have hw₀ : w k = if τ = 1 then s else -e := point_self _ _ _
  have hw₁ : w (k + 1) = if τ' = 1 then c else -d := point_other _ _ _
  have hpts {z : Pt} (hz : z ∈ (leg k 0 (12 * U k) 0 (4 * U (k + 1))).pts) :
      z + w ∈ Leg.pts ⟨k, τ, τ', s, e, c, d⟩ := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
    simp only [leg, one_mul] at h₁ h₂ h₃ h₄
    change s ≤ τ * (z k + w k) ∧ τ * (z k + w k) ≤ e ∧ c ≤ τ' * (z (k + 1) + w (k + 1)) ∧
      τ' * (z (k + 1) + w (k + 1)) ≤ d
    rw [hw₀, hw₁]
    rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl <;> norm_num <;> omega
  rw [pr_not, pr_not]
  refine sub_le_sub_left (pr_shift_le hJ w (fun z hz ↦ ?_) monotone_meet fun ω hω ↦ ?_) 1
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_slab.mp hz
    refine hD _ ?_ ?_ ?_ ?_ <;> rw [Pi.add_apply] <;> simp only [hw₀, hw₁] <;>
      rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl <;> norm_num <;> omega
  · obtain ⟨x, ⟨hx, hx'⟩, y, ⟨hy, hy'⟩, hxy⟩ := hω
    have h₁ := hxy.shift (S' := Leg.pts ⟨k, τ, τ', s, e, c, d⟩) (z := w) fun z hz ↦ hpts hz
    have hxk : (x + w) k = x k + w k := rfl
    have hyk : (y + w) k = y k + w k := rfl
    simp only [leg, one_mul] at hx' hy'
    rcases hτ with rfl | rfl
    · refine ⟨x + w, ⟨hpts hx, ?_⟩, y + w, ⟨hpts hy, ?_⟩, h₁⟩
      · simp only [hxk, hw₀]
        norm_num
        omega
      · simp only [hyk, hw₀]
        norm_num
        omega
    · refine ⟨y + w, ⟨hpts hy, ?_⟩, x + w, ⟨hpts hx, ?_⟩, h₁.symm⟩
      · simp only [hyk, hw₀]
        norm_num
        omega
      · simp only [hxk, hw₀]
        norm_num
        omega

/-! ### Crossings from paths -/

theorem Conn.exists_last {S T : Set Pt} {ω : Finset (Sym2 Pt)} {x y : Pt} (h : Conn S ω x y)
    (hx : x ∉ T) (hy : y ∈ T) : ∃ z w, z ∉ T ∧ w ∈ T ∧ w ∈ S ∧ s(z, w) ∈ ω ∧
      Conn (S ∩ T) ω w y := by
  induction h with
  | refl => exact absurd hy hx
  | @tail z' y' _ h ih =>
    by_cases hz : z' ∈ T
    · obtain ⟨z, w, h₁, h₂, h₃, h₄, h₅⟩ := ih hz
      exact ⟨z, w, h₁, h₂, h₃, h₄, h₅.tail ⟨⟨h.1, hz⟩, ⟨h.2.1, hy⟩, h.2.2⟩⟩
    · exact ⟨z', y', hz, hy, h.2.1, h.2.2, .refl⟩

/-- A path in a strip from one side of a rectangle to the other side contains a crossing. -/
theorem cross_of_meet {k : Fin 2} {s e c d : ℤ} (hse : s + L ≤ e) {E B₁ B₂ : Set Pt}
    {ω : Finset (Sym2 Pt)} (hω : Short L ω) (hE : ∀ z ∈ E, c ≤ z (k + 1) ∧ z (k + 1) ≤ d)
    (h₁ : ∀ z ∈ B₁, z k < s) (h₂ : ∀ z ∈ B₂, e < z k) (h : Meet E B₁ B₂ ω) :
    (leg k s e c d).Cr L ω := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hx := h₁ x hx
  have hy := h₂ y hy
  obtain ⟨z, w, hz, hw, hwE, hzw, hwy⟩ := hxy.exists_last (T := {z | s ≤ z k})
    (fun h : s ≤ x k ↦ by omega) (show s ≤ y k by omega)
  have hz' : z k < s := not_le.mp hz
  have h₃ := abs_le.mp (hω z w hzw k)
  have hw' : s ≤ w k := hw
  have hwe : w k ≤ e := by omega
  have hmem {v : Pt} (hv : v ∈ (E ∩ {z | s ≤ z k}) ∩ {z | z k ≤ e}) :
      v ∈ (leg k s e c d).pts := by
    have h₄ := hE v hv.1.1
    have h₅ : s ≤ v k := hv.1.2
    have h₆ : v k ≤ e := hv.2
    change s ≤ 1 * v k ∧ 1 * v k ≤ e ∧ c ≤ 1 * v (k + 1) ∧ 1 * v (k + 1) ≤ d
    omega
  have hwm := hmem ⟨⟨hwE, hw⟩, hwe⟩
  rcases hwy.exists_exit (S' := {z | z k ≤ e}) hwe with h₄ | ⟨a, b, h₄, ha, hb, hb', hab⟩
  · have h₅ : y k ≤ e := (h₄.mem ⟨⟨hwE, hw⟩, hwe⟩).2
    omega
  · have h₅ := abs_le.mp (hω a b hab k)
    have h₆ : e < b k := not_le.mp hb'
    refine ⟨w, ⟨hwm, ?_⟩, a, ⟨hmem (h₄.mem ⟨⟨hwE, hw⟩, hwe⟩), ?_⟩,
      h₄.mono (fun v hv ↦ hmem hv) subset_rfl⟩
    · change 1 * w k < s + L
      omega
    · change e - L < 1 * a k
      omega

/-! ### The zigzag -/

/-- The region of the zigzag after a horizontal leg that starts at `x`. The sign `ζ` says if this
leg is in the lower or in the upper part of the strip. -/
def region (k : Fin 2) (p r R : ℕ) (x₁ x ζ o : ℤ) : Set Pt :=
  {z | x₁ - R ≤ z k ∧ o - R ≤ ζ * z (k + 1) ∧ ζ * z (k + 1) ≤ 12 * r + o + R ∧
    (z k ≤ x + 6 * p + R ∨ (z k ≤ x + 12 * p + R ∧ r + o - R ≤ ζ * z (k + 1) ∧
      ζ * z (k + 1) ≤ 5 * r + o + R))}

/-- The horizontal leg. -/
def flat (k : Fin 2) (p r : ℕ) (x ζ o : ℤ) : Leg := ⟨k, 1, ζ, x, x + 12 * p, r + o, 5 * r + o⟩

/-- The vertical leg. -/
def rise (k : Fin 2) (p r : ℕ) (x ζ o : ℤ) : Leg :=
  ⟨k + 1, ζ, 1, o, 12 * r + o, x + 7 * p, x + 11 * p⟩

variable {k : Fin 2} {p r : ℕ} {x₁ x ζ o : ℤ}

theorem Model.rise_le (hJ : Model J a b c L R) {κ : ℝ} (hglue : Glues J hq κ (8 * L : ℕ) R)
    (hζ : ζ = 1 ∨ ζ = -1) (hx : x₁ ≤ x) (hp : 20 * L + 4 * R < p) (_ : 20 * L + 4 * R < r)
    {D : Finset Pt} {B₁ : Set Pt} (hB : ∀ z ∈ B₁, z k ≤ x₁ + L) (hBE : B₁ ⊆ region k p r R x₁ x ζ o)
    (hD : ∀ z : Pt, x₁ - R ≤ z k → z k ≤ x + 12 * p + R → o - R ≤ ζ * z (k + 1) →
      ζ * z (k + 1) ≤ 12 * r + o + R → z ∈ D) :
    pr J hq D (fun ω ↦ ¬ Meet (region k p r R x₁ x ζ o ∪ {z | x + 7 * p - R ≤ z k ∧
      z k ≤ x + 11 * p + R ∧ o - R ≤ ζ * z (k + 1) ∧ ζ * z (k + 1) ≤ 12 * r + o + R}) B₁
        ((rise k p r x ζ o).en L) ω) ≤
      pr J hq D (fun ω ↦ ¬ Meet (region k p r R x₁ x ζ o) B₁ ((flat k p r x ζ o).en L) ω) +
        4 * pr J hq D (fun ω ↦ ¬ (rise k p r x ζ o).Cr L ω) ^ κ := by
  refine hJ.glue_leg hglue (g := o) hζ (.inl rfl) (by simp only [rise]; omega)
    Set.subset_union_left (fun z hz y hy ↦ .inr ?_) (fun z hz ↦ ?_) hBE (fun z hz ↦ .inl ?_)
    (fun z hz ↦ ?_) (fun z hz h ↦ .inr ?_) (fun z hz y hy ↦ ?_) (fun z hz y hy ↦ ?_)
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
    have h₅ := abs_le.mp (hy k)
    have h₆ := abs_le.mp (hy (k + 1))
    simp only [rise, fin_add_two] at h₁ h₂ h₃ h₄
    simp only [Set.mem_ofPred_eq]
    rcases hζ with rfl | rfl <;> omega
  · rcases hz with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · exact hD z h₁ (by omega) h₂ h₃
    · exact hD z (by omega) (by omega) h₃ h₄
  · have h₁ := hB z hz
    simp only [rise, fin_add_two]
    omega
  · obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := hz
    simp only [flat] at h₁ h₂ h₃ h₄ h₅
    simp only [rise, fin_add_two]
    omega
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
    simp only [rise, fin_add_two] at h ⊢
    omega
  · obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := hz
    obtain ⟨h₆, h₇, h₈, h₉⟩ := hy
    simp only [rise, fin_add_two] at h₁ h₂ h₃ h₄ h₅
    rcases h₉ with h₉ | h₉
    · refine ⟨k, ?_⟩
      rcases abs_cases (z k - y k) with h | h <;> push_cast <;> omega
    · refine ⟨k + 1, ?_⟩
      rcases abs_cases (z (k + 1) - y (k + 1)) with h | h <;> push_cast <;>
        rcases hζ with rfl | rfl <;> omega
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
    simp only [rise, fin_add_two] at h₁ h₂ h₃ h₄
    have h₅ := hB y hy
    refine ⟨k, ?_⟩
    rcases abs_cases (z k - y k) with h | h <;> omega

theorem region_next (hζ : ζ = 1 ∨ ζ = -1) (hx : x₁ ≤ x) (hp : 20 * L + 4 * R < p) :
    region k p r R x₁ x ζ o ∪ {z | x + 7 * p - R ≤ z k ∧
      z k ≤ x + 11 * p + R ∧ o - R ≤ ζ * z (k + 1) ∧ ζ * z (k + 1) ≤ 12 * r + o + R} ⊆
      region k p r R x₁ (x + 6 * p) (-ζ) (-12 * r - o) := by
  rintro z (⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩)
  · refine ⟨h₁, ?_⟩
    rcases hζ with rfl | rfl <;> omega
  · refine ⟨by omega, ?_⟩
    rcases hζ with rfl | rfl <;> omega

theorem Model.flat_le (hJ : Model J a b c L R) {κ : ℝ} (hglue : Glues J hq κ (8 * L : ℕ) R)
    (hζ : ζ = 1 ∨ ζ = -1) (hx : x₁ ≤ x) (hp : 20 * L + 4 * R < p) (hr : 20 * L + 4 * R < r)
    {D : Finset Pt} {B₁ : Set Pt} (hB : ∀ z ∈ B₁, z k ≤ x₁ + L) (hBE : B₁ ⊆ region k p r R x₁ x ζ o)
    (hD : ∀ z : Pt, x₁ - R ≤ z k → z k ≤ x + 18 * p + R → o - R ≤ ζ * z (k + 1) →
      ζ * z (k + 1) ≤ 12 * r + o + R → z ∈ D) :
    pr J hq D (fun ω ↦ ¬ Meet (region k p r R x₁ (x + 6 * p) (-ζ) (-12 * r - o)) B₁
        ((flat k p r (x + 6 * p) (-ζ) (-12 * r - o)).en L) ω) ≤
      pr J hq D (fun ω ↦ ¬ Meet (region k p r R x₁ x ζ o ∪ {z | x + 7 * p - R ≤ z k ∧
        z k ≤ x + 11 * p + R ∧ o - R ≤ ζ * z (k + 1) ∧ ζ * z (k + 1) ≤ 12 * r + o + R}) B₁
          ((rise k p r x ζ o).en L) ω) +
        4 * pr J hq D (fun ω ↦ ¬ (⟨k, 1, ζ, x + 6 * p, x + 18 * p, 7 * r + o, 11 * r + o⟩ :
          Leg).Cr L ω) ^ κ := by
  have hen : (⟨k, 1, ζ, x + 6 * p, x + 18 * p, 7 * r + o, 11 * r + o⟩ : Leg).en L ⊆
      (flat k p r (x + 6 * p) (-ζ) (-12 * r - o)).en L := by
    rintro z ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩
    simp only at h₁ h₂ h₃ h₄ h₅
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [flat] <;> rcases hζ with rfl | rfl <;> omega
  refine (pr_mono fun ω _ h h' ↦ h (h'.mono subset_rfl subset_rfl hen subset_rfl)).trans
    (hJ.glue_leg hglue (g := x + 6 * p + R) (.inl rfl) hζ (by simp only; omega)
      (region_next hζ hx hp) (fun z hz y hy ↦ ?_) (fun z hz ↦ ?_)
      (hBE.trans Set.subset_union_left) (fun z hz ↦ .inr ?_) (fun z hz ↦ ?_) (fun z hz h ↦ ?_)
      (fun z hz y hy ↦ ?_) (fun z hz y hy ↦ ?_))
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
    have h₅ := abs_le.mp (hy k)
    have h₆ := abs_le.mp (hy (k + 1))
    simp only at h₁ h₂ h₃ h₄
    refine ⟨by omega, ?_⟩
    rcases hζ with rfl | rfl <;> omega
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
    refine hD z h₁ (by omega) ?_ ?_ <;> rcases hζ with rfl | rfl <;> omega
  · have h₁ := hB z hz
    simp only
    omega
  · obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := hz
    simp only [rise, fin_add_two] at h₁ h₂ h₃ h₄ h₅
    simp only
    omega
  · simp only at h ⊢
    rcases hz with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;> omega
  · obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := hz
    simp only at h₁ h₂ h₃ h₄ h₅
    refine ⟨k, ?_⟩
    rcases abs_cases (z k - y k) with h | h <;>
      rcases hy with ⟨h₆, h₇, h₈, h₉⟩ | ⟨h₆, h₇, h₈, h₉⟩ <;> push_cast <;> omega
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
    simp only at h₁ h₂ h₃ h₄
    have h₅ := hB y hy
    refine ⟨k, ?_⟩
    rcases abs_cases (z k - y k) with h | h <;> omega

end StatMech.FKDomain
