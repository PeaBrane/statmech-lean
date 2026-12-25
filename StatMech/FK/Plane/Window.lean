module

public import StatMech.FK.Plane.Events

/-!
# The window on one side of a rectangle

Let `Om n` be the rectangle of width `2 n` and height `108 n ^ 3` around the origin. Suppose that a
small box is joined to the left or to the right side of `Om n` with high probability. Then this side
can be divided into three parts, and the box is joined to each of them with high probability
(`Model.exists_window`). The middle part, the window, is not short, because all edges at a short
part are closed with a probability that is bounded below.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.FKDomain
open StatMech.Network

/-! ### Closing a few edges -/

theorem chance_le_of_closed {W E : Type*} [Fintype W] [Fintype E] {G : Network W E} {v : E → ℝ}
    {q Z : ℝ} (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (hZ : 1 ≤ Z) (hvZ : ∀ e, v e ≤ Z) {m : ℕ}
    {F : Finset E} (hF : #F ≤ m) {P : Finset E → Prop}
    (h : ∀ A B : Finset E, (∀ e ∈ A, v e ≠ 0) → (∀ e ∈ B, e ∈ A ∧ e ∉ F) → ¬ P B) :
    chance (G.fk v hv q (zero_lt_one.trans_le hq)) P ≤
      (2 * Z) ^ m * chance (G.fk v hv q (zero_lt_one.trans_le hq)) fun A ↦ ¬ P A := by
  set μ := G.fk v hv q (zero_lt_one.trans_le hq) with hμ
  have hq₀ := zero_lt_one.trans_le hq
  rw [chance_eq, chance_eq, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ μ.pos.le
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  have h₀ : ∑ A with P A, μ.mass A = ∑ A with (∀ e ∈ A, v e ≠ 0) ∧ P A, μ.mass A := by
    refine (sum_subset (fun A hA ↦ ?_) fun A hA hA' ↦ ?_).symm
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).2.2⟩
    · by_contra hne
      exact hA' (mem_filter.mpr ⟨mem_univ _, fun e he ↦ act_ne_zero _ hne he, (mem_filter.mp hA).2⟩)
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
  rw [h₀, mul_pow, mul_comm (2 ^ m : ℝ)]
  refine (sum_le_of_map (N := 2 ^ m) (fun A ↦ A \ F) (fun A hA ↦ ?_) (fun A ↦ μ.nonneg A)
    (pow_nonneg hZ₀ m) (fun A _ ↦ ?_) fun A' _ ↦ ?_).trans_eq (by push_cast; rfl)
  · exact mem_filter.mpr ⟨mem_univ _, h A _ (mem_filter.mp hA).2.1
      fun e he ↦ mem_sdiff.mp he⟩
  · refine (fk_mass_le hv hq hq₀ hZ hvZ (by rwa [div_self hq₀.ne']) fun e he he' ↦
      absurd (mem_sdiff.mp he).1 he').trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ ?_)
        (μ.nonneg _))
    refine (card_le_card fun e he ↦ ?_).trans hF
    simp only [mem_union, mem_sdiff] at he
    tauto
  · refine (card_le_card_of_injOn (t := F.powerset) (fun A ↦ A ∩ F)
      (fun A _ ↦ mem_powerset.mpr inter_subset_right) fun A₁ hA₁ A₂ hA₂ h₁₂ ↦ ?_).trans ?_
    · have h₁ := (mem_filter.mp hA₁).2
      have h₂ := (mem_filter.mp hA₂).2
      rw [← sdiff_union_inter A₁ F, ← sdiff_union_inter A₂ F, h₁, h₂]
      exact congrArg _ h₁₂
    · rw [card_powerset]
      exact Nat.pow_le_pow_right two_pos hF

/-- If an event fails whenever a few given pairs are closed, then it fails with a probability that
is bounded below. -/
theorem pr_le_of_closed {V : Type*} {J : Sym2 V → ℝ≥0} {q b : ℝ} {hq : 1 ≤ q} {D : Finset V}
    (hb : ∀ e, Real.exp (J e) - 1 ≤ b) {m : ℕ} {F : Finset (Sym2 V)} (hF : #F ≤ m)
    {𝓔 : Finset (Sym2 V) → Prop}
    (h : ∀ ω : Finset (Sym2 V), (∀ e ∈ ω, e ∈ D.sym2 ∧ J e ≠ 0) → (∀ e ∈ F, e ∉ ω) → ¬ 𝓔 ω) :
    pr J hq D 𝓔 ≤ (2 * max 1 b) ^ m * pr J hq D fun ω ↦ ¬ 𝓔 ω := by
  let F' : Finset D.sym2 := {e | e.val ∈ F}
  have hF' : #F' ≤ m := by
    refine le_trans ?_ hF
    rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩]
    refine card_le_card fun e he ↦ ?_
    obtain ⟨e, he', rfl⟩ := mem_map.mp he
    exact (mem_filter.mp he').2
  refine chance_le_of_closed (G := boxNet D) (v := fun e : D.sym2 ↦ Real.exp (J e) - 1)
    (fun e ↦ act_nonneg J e) hq (le_max_left _ _)
    (fun e ↦ (hb e).trans (le_max_right _ _)) hF'
    fun A B hA hB ↦ h _ (fun e he ↦ ?_) fun e he he' ↦ ?_
  · obtain ⟨h₁, h₂⟩ := mem_toPairs.mp he
    refine ⟨h₁, fun h₀ ↦ hA _ (hB _ h₂).1 ?_⟩
    rw [show J e = 0 from h₀, NNReal.coe_zero, Real.exp_zero, sub_self]
  · obtain ⟨h₁, h₂⟩ := mem_toPairs.mp he'
    exact (hB _ h₂).2 (mem_filter.mpr ⟨mem_univ _, he⟩)

/-! ### Couplings on the plane -/

/-- Translation invariant couplings of range `L` on `ℤ²`, with the local constants of the gluing
lemma for the length `8 L`. -/
structure Model (J : Sym2 Pt → ℝ≥0) (a b : ℝ) (c L R : ℕ) : Prop where
  inv : ∀ z x y, J s(x + z, y + z) = J s(x, y)
  pos : 0 < a
  one_le : 1 ≤ L
  range : ∀ x y, J s(x, y) ≠ 0 → ∀ i, |x i - y i| ≤ L
  loc : Local J a b c (8 * L : ℕ) R

theorem Model.short {J : Sym2 Pt → ℝ≥0} {a b : ℝ} {c L R : ℕ} (hJ : Model J a b c L R)
    {D : Finset Pt} {ω : Finset (Sym2 Pt)} (hω : ∀ e ∈ ω, e ∈ D.sym2 ∧ J e ≠ 0) : Short L ω :=
  fun x y h ↦ hJ.range x y (hω _ h).2

/-- Half of the height of the rectangle `Om n`. -/
def hgt (n : ℕ) : ℤ := 54 * n ^ 3

/-- The rectangle of width `2 n` and height `108 n ^ 3`. -/
def Om (n : ℕ) : Finset Pt := rect (-n) n (-hgt n) (hgt n)

theorem mem_Om {n : ℕ} {x : Pt} : x ∈ Om n ↔ -n ≤ x 0 ∧ x 0 ≤ n ∧ -hgt n ≤ x 1 ∧ x 1 ≤ hgt n :=
  mem_rect

theorem le_hgt (n : ℕ) : (54 * n : ℤ) ≤ hgt n := by
  rw [hgt]
  have : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  exact_mod_cast Nat.mul_le_mul_left 54 this

/-- The box of radius `u` is joined in `Om n` to the part of the left or right side with second
coordinate in `I`. The side is given by the sign `σ`. -/
def Exit (L u : ℕ) (σ : ℤ) (n : ℕ) (I : Set ℤ) : Finset (Sym2 Pt) → Prop :=
  Meet (Om n) (box 0 u) {x | n - L < σ * x 0 ∧ x 1 ∈ I}

theorem monotone_exit {L u n : ℕ} {σ : ℤ} {I : Set ℤ} : Monotone (Exit L u σ n I) := monotone_meet

section Window
variable {J : Sym2 Pt → ℝ≥0} {q a b : ℝ} {hq : 1 ≤ q} {c L R u n : ℕ} {σ : ℤ} {I I' K : Set ℤ}

/-- Only the coordinates that occur in `Om n` matter. -/
theorem Exit.mono {ω : Finset (Sym2 Pt)} (hun : u ≤ n)
    (hI : ∀ y, -hgt n ≤ y → y ≤ hgt n → y ∈ I → y ∈ I') (h : Exit L u σ n I ω) :
    Exit L u σ n I' ω := by
  obtain ⟨x, hx, y, ⟨hy, hyI⟩, h⟩ := h
  have hx' : x ∈ (Om n : Set Pt) := by
    have h₁ := abs_le.mp (mem_box.mp hx 0)
    have h₂ := abs_le.mp (mem_box.mp hx 1)
    have h₃ := le_hgt n
    rw [mem_coe, mem_Om]
    simp only [Pi.zero_apply] at h₁ h₂
    omega
  obtain ⟨-, -, h₁, h₂⟩ := mem_Om.mp (h.mem hx')
  exact ⟨x, hx, y, ⟨hy, hI _ h₁ h₂ hyI⟩, h⟩

theorem not_exit_mono (hun : u ≤ n) (hI : ∀ y, -hgt n ≤ y → y ≤ hgt n → y ∈ I → y ∈ I') :
    pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n I' ω) ≤ pr J hq (Om n) fun ω ↦ ¬ Exit L u σ n I ω :=
  pr_mono fun _ _ h h' ↦ h (h'.mono hun hI)

/-- The square root trick for two parts of a side. -/
theorem not_exit_mul_le (hun : u ≤ n)
    (hI : ∀ y, -hgt n ≤ y → y ≤ hgt n → y ∈ K → y ∈ I ∨ y ∈ I') :
    pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n I ω) * pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n I' ω) ≤
      pr J hq (Om n) fun ω ↦ ¬ Exit L u σ n K ω := by
  refine (pr_not_mul_le monotone_exit monotone_exit).trans (pr_mono fun ω _ h h' ↦ h ?_)
  obtain ⟨x, hx, y, ⟨hy, hyI⟩, h'⟩ := h'.mono (I' := I ∪ I') hun hI
  exact hyI.imp (fun hyI ↦ ⟨x, hx, y, ⟨hy, hyI⟩, h'⟩) fun hyI ↦ ⟨x, hx, y, ⟨hy, hyI⟩, h'⟩

theorem not_exit_eq_one (hun : u ≤ n) (hI : ∀ y, -hgt n ≤ y → y ≤ hgt n → y ∉ I) :
    pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n I ω) = 1 := by
  refine le_antisymm pr_le_one ?_
  rw [pr_not]
  have h : pr J hq (Om n) (Exit L u σ n I) ≤ pr J hq (Om n) fun _ ↦ False := by
    refine pr_mono fun ω _ h ↦ ?_
    obtain ⟨x, hx, y, ⟨hy, hyI⟩, h'⟩ := h.mono (I' := ∅) hun fun y h₁ h₂ h₃ ↦ hI y h₁ h₂ h₃
    exact hyI
  have h₀ : pr J hq (Om n) (fun _ ↦ False) = 0 := by
    rw [pr, chance_eq]
    simp
  linarith

theorem card_rect (a b c d : ℤ) : #(rect a b c d) = (b + 1 - a).toNat * (d + 1 - c).toNat := by
  rw [rect, Pi.card_Icc, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.card_Icc]

/-- The constant for closing all edges at a part of length `100 L` of a side. -/
def closeConst (b : ℝ) (c L : ℕ) : ℝ := (2 * max 1 b) ^ (L * (100 * L + 1) * c)

/-- A short part of a side is missed with a probability that is bounded below. -/
theorem Model.exit_le (hJ : Model J a b c L R) (hσ : σ = 1 ∨ σ = -1) (hn : u + L < n) {s : ℤ}
    (hI : I ⊆ Set.Icc s (s + 100 * L)) : pr J hq (Om n) (Exit L u σ n I) ≤
      closeConst b c L * pr J hq (Om n) fun ω ↦ ¬ Exit L u σ n I ω := by
  let Y : Finset Pt := {y ∈ Om n | n - L < σ * y 0 ∧ y 1 ∈ I}
  let F : Finset (Sym2 Pt) := Y.biUnion fun y ↦ {e ∈ (Om n).sym2 | J e ≠ 0 ∧ y ∈ e}
  have hY : #Y ≤ L * (100 * L + 1) := by
    have h₁ (x₀ : ℤ) : #(rect (x₀ + 1) (x₀ + L) s (s + 100 * L)) = L * (100 * L + 1) := by
      rw [card_rect]
      congr 1 <;> omega
    rcases hσ with rfl | rfl
    · rw [← h₁ (n - L)]
      refine card_le_card fun y hy ↦ ?_
      obtain ⟨hy, h₂, h₃⟩ := mem_filter.mp hy
      have h₄ := hI h₃
      rw [mem_Om] at hy
      rw [mem_rect]
      simp only [Set.mem_Icc] at h₄
      omega
    · rw [← h₁ (-n - 1)]
      refine card_le_card fun y hy ↦ ?_
      obtain ⟨hy, h₂, h₃⟩ := mem_filter.mp hy
      have h₄ := hI h₃
      rw [mem_Om] at hy
      rw [mem_rect]
      simp only [Set.mem_Icc] at h₄
      omega
  have hF : #F ≤ L * (100 * L + 1) * c := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ c fun y _ ↦ ?_).trans ?_)
    · refine hJ.loc.card_le y _ fun e he ↦ ⟨(mem_filter.mp he).2.1, y, (mem_filter.mp he).2.2, ?_⟩
      rw [dist_self]
      positivity
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right c hY
  refine pr_le_of_closed hJ.loc.act_le hF fun ω hω hF ⟨x, hx, y, hy, h⟩ ↦ ?_
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨w, -, -, hyD, hwy⟩
  · have h₁ := abs_le.mp (mem_box.mp hx 0)
    have h₂ := hy.1
    simp only [Pi.zero_apply] at h₁
    rcases hσ with rfl | rfl <;> omega
  · refine hF _ (mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hyD, hy⟩, mem_filter.mpr ⟨(hω _ hwy).1,
      (hω _ hwy).2, Sym2.mem_mk_right _ _⟩⟩) hwy

/-- **The window.** -/
theorem Model.exists_window (hJ : Model J a b c L R) (hσ : σ = 1 ∨ σ = -1) (hn : u + L < n) {μ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (hμ : μ * (1 + closeConst b c L) < 1)
    (h : pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n Set.univ ω) ≤ μ ^ 4) :
    ∃ s t : ℤ, -hgt n ≤ s ∧ t ≤ hgt n ∧ s + 100 * L < t ∧
      pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n (Set.Iic s) ω) ≤ μ ∧
      pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n (Set.Icc s t) ω) ≤ μ ∧
      pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n (Set.Ici t) ω) ≤ μ := by
  have hun : u ≤ n := by omega
  set f : Set ℤ → ℝ := fun I ↦ pr J hq (Om n) fun ω ↦ ¬ Exit L u σ n I ω with hf
  have h₀ (I : Set ℤ) : 0 ≤ f I := pr_nonneg
  have hh := le_hgt n
  have hμ₂ : μ ^ 2 ≤ μ := by nlinarith
  have hμ₄ : μ ^ 4 ≤ μ ^ 2 := pow_le_pow_of_le_one hμ₀.le hμ₁ (by norm_num)
  obtain ⟨t, ⟨ht, hft⟩, htmax⟩ := Int.exists_greatest_of_bdd
    (P := fun t ↦ t ≤ hgt n ∧ f (Set.Ici t) ≤ μ ^ 2) ⟨hgt n, fun z hz ↦ hz.1⟩
    ⟨-hgt n, by omega, (not_exit_mono hun fun y h₁ _ _ ↦ h₁).trans (h.trans hμ₄)⟩
  have h₁ : μ ^ 2 < f (Set.Ici (t + 1)) := by
    by_contra! h₁
    by_cases h₂ : t + 1 ≤ hgt n
    · have := htmax _ ⟨h₂, h₁⟩
      omega
    · have h₃ : f (Set.Ici (t + 1)) = 1 := not_exit_eq_one hun fun y _ hy hy' ↦ by
        simp only [Set.mem_Ici] at hy'
        omega
      have h₄ : (1 : ℝ) ≤ μ := (h₃ ▸ h₁).trans hμ₂
      have h₅ : (0 : ℝ) ≤ closeConst b c L := by
        rw [closeConst]
        positivity
      nlinarith
  have h₂ : f (Set.Iic t) ≤ μ ^ 2 := by
    have h₃ : f (Set.Iic t) * f (Set.Ici (t + 1)) ≤ μ ^ 4 := (not_exit_mul_le hun fun y _ _ _ ↦ by
      simp only [Set.mem_Iic, Set.mem_Ici]
      omega).trans h
    have h₄ := h₀ (Set.Iic t)
    by_contra! h₅
    have h₆ := mul_lt_mul'' h₅ h₁ (by positivity) (by positivity)
    nlinarith
  have h₃ : -hgt n ≤ t := by
    by_contra! h₄
    have h₅ : f (Set.Iic t) = 1 := not_exit_eq_one hun fun y hy _ hy' ↦ by
      simp only [Set.mem_Iic] at hy'
      omega
    have h₆ := h₀ (Set.Ici (t + 1))
    have h₇ : (0 : ℝ) ≤ closeConst b c L := by
      rw [closeConst]
      positivity
    nlinarith
  have hf₃ : f (Set.Icc (-hgt n) t) ≤ μ := (not_exit_mono (I := Set.Iic t)
    (I' := Set.Icc (-hgt n) t) hun fun y h₄ _ h₅ ↦ ⟨h₄, h₅⟩).trans (h₂.trans hμ₂)
  obtain ⟨s, ⟨hs, hfs⟩, hsmax⟩ := Int.exists_greatest_of_bdd
    (P := fun s ↦ s ≤ t ∧ f (Set.Icc s t) ≤ μ) ⟨t, fun z hz ↦ hz.1⟩
    ⟨-hgt n, h₃, hf₃⟩
  have h₄ : s + 100 * L < t := by
    by_contra! h₄
    have h₅ := hJ.exit_le (hq := hq) (I := Set.Icc s t) hσ hn (s := s) (Set.Icc_subset_Icc_right h₄)
    have h₆ : f (Set.Icc s t) = 1 - pr J hq (Om n) (Exit L u σ n (Set.Icc s t)) := pr_not
    change _ ≤ _ * f (Set.Icc s t) at h₅
    have h₇ : (0 : ℝ) ≤ closeConst b c L := by
      rw [closeConst]
      positivity
    have h₈ := mul_le_mul_of_nonneg_right hfs (by linarith : 0 ≤ 1 + closeConst b c L)
    linarith
  have h₅ : μ < f (Set.Icc (s + 1) t) := by
    by_contra! h₅
    have := hsmax _ ⟨by omega, h₅⟩
    omega
  refine ⟨s, t, hsmax _ ⟨h₃, hf₃⟩, ht, h₄, ?_, hfs, hft.trans hμ₂⟩
  · have h₆ : f (Set.Iic s) * f (Set.Icc (s + 1) t) ≤ μ ^ 2 := (not_exit_mul_le hun
      fun y _ _ hy ↦ by
        simp only [Set.mem_Iic, Set.mem_Icc] at hy ⊢
        omega).trans h₂
    change f (Set.Iic s) ≤ μ
    by_contra! h₇
    have h₈ := mul_lt_mul'' h₇ h₅ hμ₀.le hμ₀.le
    nlinarith

end Window

end StatMech.FKDomain
