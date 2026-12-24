module

public import StatMech.FK.Tiles.Strands

/-!
# The value of a diagram as a sum over strands

* `Diagram.value_eq`: the sum over the arrows, for each choice of switches.
* `Diagram.norm_sum_le`: for given switches the sum is a product over the strands.
* `Diagram.part_eq`: the factor of a strand without a marked step is a cosine.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable {lam : ℝ} {D : Diagram M} {σ : Tile M → Bool} {f : Flag M}

/-- The factor of a flag for given switches and for the arrow `b`. -/
def flagWeight (D : Diagram M) (lam : ℝ) (σ : Tile M → Bool) (f : Flag M) (b : Bool) : ℂ :=
  D.sideWeight lam f b *
    Complex.exp (Complex.I * (lam / 4 * if b then 0 else (turn (σ f.1) f.2 : ℝ) : ℝ))

/-- The arrows are possible for the given switches. -/
def Valid (D : Diagram M) (σ : Tile M → Bool) (c : Flag M → Bool) : Prop :=
  D.Fits c ∧ ∀ f, c (pass σ f) = !c f

theorem value_eq (D : Diagram M) (lam : ℝ) : D.value lam = ∑ σ : Tile M → Bool,
    (switchWeight lam : ℂ) ^ (M ^ 2) *
      ∑ c : Flag M → Bool, if D.Valid σ c then ∏ f, D.flagWeight lam σ f (c f) else 0 := by
  have key : ∀ c : Flag M → Bool, ∏ t : Tile M, tileWeight 1 lam (fun d ↦ c (t, d)) =
      ∑ σ : Tile M → Bool, (switchWeight lam : ℂ) ^ (M ^ 2) *
        if ∀ f, c (pass σ f) = !c f then ∏ f : Flag M, Complex.exp (Complex.I *
          (lam / 4 * if c f then 0 else (turn (σ f.1) f.2 : ℝ) : ℝ)) else 0 := by
    intro c
    have hcard : Fintype.card (Tile M) = M ^ 2 := by simp [Tile, ZMod.card, sq]
    simp only [tileWeight]
    rw [prod_mul_distrib, prod_const, card_univ, hcard, prod_univ_sum, Fintype.piFinset_univ,
      mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [Fintype.prod_ite_zero]
    refine ite_congr (propext ⟨fun h f ↦ h f.1 f.2, fun h t d ↦ h (t, d)⟩) (fun _ ↦ ?_) fun _ ↦ rfl
    refine Eq.trans ?_ (Fintype.prod_prod_type _).symm
    refine prod_congr rfl fun t _ ↦ ?_
    rw [← Complex.exp_sum, ← mul_sum, ← Complex.ofReal_sum, ← mul_sum, one_mul]
  rw [value]
  have : ∀ c : Flag M → Bool, (if D.Fits c then
      (∏ t : Tile M, tileWeight 1 lam fun d ↦ c (t, d)) * ∏ f, D.sideWeight lam f (c f) else 0) =
      ∑ σ : Tile M → Bool, (switchWeight lam : ℂ) ^ (M ^ 2) *
        if D.Valid σ c then ∏ f, D.flagWeight lam σ f (c f) else 0 := by
    intro c
    by_cases hc : D.Fits c
    · rw [ite_eq_left hc, key, sum_mul]
      refine sum_congr rfl fun σ _ ↦ ?_
      by_cases hp : ∀ f, c (pass σ f) = !c f
      · rw [ite_eq_left hp, ite_eq_left ⟨hc, hp⟩, mul_assoc, ← prod_mul_distrib]
        congr 1
        exact prod_congr rfl fun f _ ↦ mul_comm _ _
      · rw [ite_eq_right hp, ite_eq_right fun h ↦ hp h.2, mul_zero, zero_mul]
    · rw [ite_eq_right hc]
      exact (sum_eq_zero fun σ _ ↦ by rw [ite_eq_right fun h ↦ hc h.1, mul_zero]).symm
  rw [sum_congr rfl fun c _ ↦ this c, sum_comm]
  exact sum_congr rfl fun σ _ ↦ (mul_sum _ _ _).symm

/-! ### The product over the strands -/

/-- The two choices of the arrows on a strand, or one choice if there is a marked step. -/
def choices (D : Diagram M) (S : Finset (Flag M)) : Finset Bool :=
  if ∀ f ∈ S, D.source f = none then univ else {false}

/-- The factor of a strand, for arrows which are possible. -/
def part (D : Diagram M) (lam : ℝ) (σ : Tile M → Bool) (c : Flag M → Bool)
    (S : Finset (Flag M)) : ℂ :=
  ∑ e ∈ D.choices S, ∏ f ∈ S, D.flagWeight lam σ f (xor (c f) e)

private theorem Valid.xor_eq (hw : ∀ f, D.wall (opp f) = D.wall f)
    (hs : ∀ f, D.source (opp f) = D.source f) {c c' : Flag M → Bool} (h : D.Valid σ c)
    (h' : D.Valid σ c') {g : Flag M} (hg : g ∈ D.strand σ f) :
    xor (c' g) (c g) = xor (c' f) (c f) := by
  rw [mem_strand] at hg
  induction hg with
  | refl => rfl
  | @tail x y _ hxy ih =>
    rw [← ih]
    rcases hxy with rfl | ⟨hx, rfl⟩
    · have e₁ := h.2 x
      have e₂ := h'.2 x
      rw [pass] at e₁ e₂
      rw [e₁, e₂]; simp
    · have e₁ := h.1 x hx
      have e₂ := h'.1 x hx
      have e₃ := h.1 (opp x) (by rw [hw, hx])
      have e₄ := h'.1 (opp x) (by rw [hw, hx])
      rw [hs] at e₃ e₄
      cases c : D.source x with
      | none =>
        simp only [c] at e₁ e₂
        rw [e₁, e₂]; simp
      | some s =>
        simp only [c] at e₁ e₂ e₃ e₄
        rw [e₁, e₂, e₃, e₄]

theorem mem_choices {S : Finset (Flag M)} {e : Bool} :
    e ∈ D.choices S ↔ (e = true → ∀ f ∈ S, D.source f = none) := by
  unfold choices
  split_ifs with h
  · exact ⟨fun _ _ ↦ h, fun _ ↦ mem_univ _⟩
  · rw [mem_singleton]
    exact ⟨fun e₁ e₂ ↦ absurd (e₁.symm.trans e₂) (by simp), fun h' ↦ by
      cases e
      · rfl
      · exact absurd (h' rfl) h⟩

/-- **The sum over the arrows is a product over the strands**, for given switches. -/
theorem norm_sum_le (hw : ∀ f, D.wall (opp f) = D.wall f)
    (hs : ∀ f, D.source (opp f) = D.source f) (hsw : ∀ f, D.source f ≠ none → D.wall f = false)
    {B : Finset (Flag M) → ℝ}
    (hB₀ : ∀ S ∈ D.strands σ, 0 ≤ B S)
    (hB : ∀ c, D.Valid σ c → ∀ S ∈ D.strands σ, ‖D.part lam σ c S‖ ≤ B S) :
    ‖∑ c : Flag M → Bool, if D.Valid σ c then ∏ f, D.flagWeight lam σ f (c f) else 0‖ ≤
      ∏ S ∈ D.strands σ, B S := by
  by_cases hex : ∃ c, D.Valid σ c
  swap
  · push Not at hex
    rw [sum_eq_zero fun c _ ↦ ite_eq_right (hex c), norm_zero]
    exact prod_nonneg hB₀
  obtain ⟨c₀, h₀⟩ := hex
  let ι := {S // S ∈ D.strands σ}
  have hrep : ∀ S : ι, ∃ f, f ∈ S.1 := fun S ↦ by
    obtain ⟨f, -, e⟩ := mem_image.1 S.2
    exact ⟨f, e ▸ mem_strand_self⟩
  choose rep hr using hrep
  let str : Flag M → ι := fun f ↦ ⟨D.strand σ f, strand_mem D σ f⟩
  have hstr : ∀ (f : Flag M) (S : ι), str f = S ↔ f ∈ S.1 := fun f S ↦ by
    rw [← strand_eq_iff hw S.2, Subtype.ext_iff]
  have hstr_pass : ∀ f, str (pass σ f) = str f := fun f ↦
    (hstr _ _).2 (pass_mem (strand_mem D σ f) mem_strand_self)
  have hstr_opp : ∀ f, D.wall f = false → str (opp f) = str f := fun f h ↦
    (hstr _ _).2 (opp_mem (strand_mem D σ f) mem_strand_self h)
  have key : ∑ c : Flag M → Bool, (if D.Valid σ c then ∏ f, D.flagWeight lam σ f (c f) else 0) =
      ∏ S : ι, D.part lam σ c₀ S.1 := by
    simp only [part]
    rw [prod_univ_sum, ← sum_filter]
    symm
    refine sum_nbij' (fun p f ↦ xor (c₀ f) (p (str f)))
      (fun c S ↦ xor (c (rep S)) (c₀ (rep S))) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Fintype.mem_piFinset] at hp
      refine mem_filter.2 ⟨mem_univ _, fun f hf ↦ ?_, fun f ↦ ?_⟩
      · have e := h₀.1 f hf
        cases c : D.source f with
        | none =>
          simp only [c] at e ⊢
          rw [hstr_opp f hf, e]; simp
        | some s =>
          simp only [c] at e ⊢
          have : p (str f) = false := by
            by_contra hp'
            have := mem_choices.1 (hp (str f)) (by simpa using hp') f mem_strand_self
            rw [c] at this
            exact absurd this (by simp)
          rw [this, e]; simp
      · simp only
        rw [hstr_pass, h₀.2]; simp
    · intro c hc
      have hc := (mem_filter.1 hc).2
      rw [Fintype.mem_piFinset]
      intro S
      rw [mem_choices]
      intro he f hf
      have e₁ := h₀.xor_eq hw hs hc (f := f) (g := rep S)
        (by rw [(strand_eq_iff hw S.2).2 hf]; exact hr S)
      rw [he] at e₁
      by_contra hne
      obtain ⟨s, hs'⟩ := Option.ne_none_iff_exists'.1 hne
      have e₂ := hsw f hne
      have e₃ := h₀.1 f e₂
      have e₄ := hc.1 f e₂
      simp only [hs'] at e₃ e₄
      rw [e₃, e₄] at e₁
      simp at e₁
    · intro p hp
      funext S
      have : str (rep S) = S := (hstr _ _).2 (hr S)
      simp only [this]
      cases c₀ (rep S) <;> cases p S <;> rfl
    · intro c hc
      have hc := (mem_filter.1 hc).2
      funext f
      have := h₀.xor_eq hw hs hc (hr (str f))
      simp only [this]
      cases c f <;> cases c₀ f <;> rfl
    · intro p _
      rw [← prod_fiberwise univ str]
      refine prod_congr rfl fun S _ ↦ ?_
      have : univ.filter (fun f ↦ str f = S) = S.1 := by
        ext f; simp [hstr]
      rw [this]
      exact prod_congr rfl fun f hf ↦ by simp only [(hstr f S).2 hf]
  rw [key, norm_prod, ← prod_coe_sort (D.strands σ)]
  exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun S _ ↦ hB c₀ h₀ S.1 S.2

/-! ### The factor of a strand -/

/-- The absolute weight of a flag. -/
def amp (D : Diagram M) (lam : ℝ) (f : Flag M) : ℝ :=
  if D.wall f then (2 * sin lam) ^ (-(1 / 2) : ℝ) else 1

/-- The angle of a flag, for an arrow which leaves its tile. -/
def slope (D : Diagram M) (lam : ℝ) (f : Flag M) : ℝ :=
  if D.wall f then -D.phase lam f else D.string f / 2

omit [NeZero M] in
theorem amp_nonneg (hlam : 0 ≤ sin lam) (f : Flag M) : 0 ≤ D.amp lam f := by
  unfold amp; split_ifs <;> positivity

omit [NeZero M] in
theorem flagWeight_eq (h : D.source f = none) (b : Bool) : D.flagWeight lam σ f b =
    D.amp lam f * Complex.exp (Complex.I * (sign b * D.slope lam f +
      lam / 4 * if b then 0 else (turn (σ f.1) f.2 : ℝ) : ℝ)) := by
  unfold flagWeight sideWeight amp slope
  rw [h]
  by_cases hw : D.wall f = true
  · simp only [hw, ite_true]
    rw [mul_assoc, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    congr 4
    ring
  · simp only [hw, ite_false, Bool.false_eq_true]
    rw [Complex.ofReal_one, one_mul, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    congr 3
    ring

omit [NeZero M] in
theorem norm_flagWeight (hlam : 0 ≤ sin lam) (b : Bool) :
    ‖D.flagWeight lam σ f b‖ = D.amp lam f := by
  have e : ∀ x : ℝ, ‖Complex.exp (Complex.I * x)‖ = 1 := fun x ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  unfold flagWeight sideWeight amp
  rw [norm_mul, e, mul_one]
  split_ifs with hw
  · rw [norm_mul, e, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · cases D.source f <;> simp only [e]

theorem norm_part_le_of_source (hlam : 0 ≤ sin lam) {c : Flag M → Bool} {S : Finset (Flag M)}
    (h : ∃ f ∈ S, D.source f ≠ none) : ‖D.part lam σ c S‖ = ∏ f ∈ S, D.amp lam f := by
  have : D.choices S = {false} := by
    unfold choices
    rw [ite_eq_right]
    push Not
    exact h
  rw [part, this, sum_singleton, norm_prod]
  exact prod_congr rfl fun f _ ↦ norm_flagWeight hlam _

omit [NeZero M] in
/-- The turning of a strand on the torus. -/
theorem sum_turn (σ : Tile M → Bool) (f : Flag M) (n : ℕ) :
    ∑ j ∈ range n, turn (σ (run σ f j).1) (run σ f j).2 =
      turning (fun j ↦ right σ (run σ f j)) n :=
  sum_congr rfl fun _ _ ↦ turn_eq _ _

/-- **The factor of a strand without a marked step.** -/
theorem part_eq (he : Even M) {n : ℕ} (h : D.Runs σ f n)
    (hS : ∀ g ∈ D.strand σ f, D.source g = none) {c : Flag M → Bool} (hc : D.Valid σ c) :
    D.part lam σ c (D.strand σ f) = ((∏ g ∈ D.strand σ f, D.amp lam g) * (2 *
      cos (lam / 4 * turning (fun j ↦ right σ (run σ f j)) n + ∑ j ∈ range n,
        (D.slope lam (pass σ (run σ f j)) - D.slope lam (run σ f j))) : ℝ) : ℝ) := by
  have hmem : ∀ j < n, run σ f j ∈ D.strand σ f ∧ pass σ (run σ f j) ∈ D.strand σ f := fun j hj ↦
    ⟨h.mem_iff.2 ⟨j, hj, .inl rfl⟩, h.mem_iff.2 ⟨j, hj, .inr rfl⟩⟩
  have hconst : ∀ j < n, c (run σ f j) = c f := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' := hmem j (by omega)
      have := hc.1 _ (h.inner j hj)
      rw [hS _ hj'.2] at this
      simp only at this
      rw [run, this, hc.2, ih (by omega), Bool.not_not]
  set Θ : ℝ := lam / 4 * turning (fun j ↦ right σ (run σ f j)) n + ∑ j ∈ range n,
    (D.slope lam (pass σ (run σ f j)) - D.slope lam (run σ f j)) with hΘ
  have hβ : ∀ β : Bool, ∏ j ∈ range n, D.flagWeight lam σ (run σ f j) β *
      D.flagWeight lam σ (pass σ (run σ f j)) (!β) =
        (∏ g ∈ D.strand σ f, D.amp lam g : ℝ) * Complex.exp (Complex.I * (-sign β * Θ : ℝ)) := by
    intro β
    rw [h.prod_strand he, Complex.ofReal_prod, hΘ, ← sum_turn, Int.cast_sum, mul_sum,
      ← sum_add_distrib, mul_sum, Complex.ofReal_sum, mul_sum, Complex.exp_sum,
      ← prod_mul_distrib]
    refine prod_congr rfl fun j hj ↦ ?_
    have hj' := hmem j (mem_range.1 hj)
    have ht : (turn (σ (pass σ (run σ f j)).1) (pass σ (run σ f j)).2 : ℝ) =
        -(turn (σ (run σ f j).1) (run σ f j).2 : ℝ) := by rw [turn_pass]; push_cast; rfl
    rw [flagWeight_eq (hS _ hj'.1), flagWeight_eq (hS _ hj'.2), mul_mul_mul_comm,
      ← Complex.exp_add, ← Complex.ofReal_mul]
    congr 2
    cases β <;> simp only [sign, ht, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true,
      ite_false] <;> push_cast <;> ring
  have hch : D.choices (D.strand σ f) = univ := by
    unfold choices; rw [ite_eq_left hS]
  have hx : ∀ e : Bool, ∏ g ∈ D.strand σ f, D.flagWeight lam σ g (xor (c g) e) =
      (∏ g ∈ D.strand σ f, D.amp lam g : ℝ) *
        Complex.exp (Complex.I * (-sign (xor (c f) e) * Θ : ℝ)) := by
    intro e
    rw [h.prod_strand he, ← hβ]
    refine prod_congr rfl fun j hj ↦ ?_
    rw [hc.2, hconst j (mem_range.1 hj)]
    cases c f <;> cases e <;> rfl
  have hcos : Complex.exp (Complex.I * (Θ : ℝ)) + Complex.exp (Complex.I * (-Θ : ℝ)) =
      2 * ((cos Θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    rw [mul_comm Complex.I, mul_comm Complex.I]
    ring
  rw [part, hch, sum_congr rfl fun e _ ↦ hx e, Fintype.sum_bool, ← mul_add,
    Complex.ofReal_mul (∏ g ∈ D.strand σ f, D.amp lam g), Complex.ofReal_mul 2,
    Complex.ofReal_ofNat,
    ← hcos]
  congr 1
  cases c f
  · simp only [sign, Bool.xor_true, Bool.xor_false, Bool.not_false, ite_true, Bool.false_eq_true,
      ite_false, neg_neg, one_mul, neg_mul]
    exact add_comm _ _
  · simp only [sign, Bool.xor_true, Bool.xor_false, Bool.not_true, ite_true, Bool.false_eq_true,
      ite_false, neg_neg, one_mul, neg_mul]

end Diagram
end StatMech.Tiles
