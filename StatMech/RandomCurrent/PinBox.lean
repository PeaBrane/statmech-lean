module

public import StatMech.RandomCurrent.PinEnergy
public import StatMech.RandomCurrent.Pins

/-! Volume comparison for plus spins, Griffiths (iii) in §2 of the Ising one-arm paper.
Pin the exterior to the ghost. Restriction is then a bijection, and the contribution of
the exterior to both the spin sum and its partition function cancels. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V W E D : Type*}

/-- The sites outside a finite embedded region. -/
def outside [Fintype W] (f : V → W) : Finset W :=
  univ.filter fun y ↦ y ∉ Set.range f

@[simp] theorem mem_outside [Fintype W] {f : V → W} {y : W} :
    y ∈ outside f ↔ y ∉ Set.range f := by
  simp [outside]

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Restrict assignments pinned off the range. The reference vertex may be an auxiliary
ghost or an actual site used to represent the spin of all exterior sites. -/
theorem sum_pinned_outside {f : V → W} (hinj : Function.Injective f) (v : V)
    (F : (W → Bit) → ℝ) (H : (V → Bit) → ℝ)
    (h : ∀ τ, Pinned (f v) (outside f) τ → F τ = H (τ ∘ f)) :
    (∑ τ, if Pinned (f v) (outside f) τ then F τ else 0) = ∑ σ, H σ := by
  rw [← sum_filter]
  refine sum_bij (fun τ _ ↦ τ ∘ f) (fun _ _ ↦ mem_univ _) ?_ ?_
    (fun τ hτ ↦ h τ (mem_filter.mp hτ).2)
  · intro τ hτ τ' hτ' heq
    funext y
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hy
      exact congrFun heq x
    have hp : y ∈ outside f := mem_outside.mpr hy
    rw [(mem_filter.mp hτ).2 _ hp, (mem_filter.mp hτ').2 _ hp]
    exact congrFun heq v
  · intro σ _
    let τ := Function.extend f σ (fun _ ↦ σ v)
    have he : ∀ x, τ (f x) = σ x := hinj.extend_apply σ _
    refine ⟨τ, mem_filter.mpr ⟨mem_univ _, ?_⟩, funext he⟩
    intro y hy
    exact (Function.extend_apply' σ (fun _ ↦ σ v) y (mem_outside.mp hy)).trans (he v).symm

variable [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]

/-- Pinning the exterior increases correlations in a ferromagnet. A common positive
weight factor under restriction suffices for every additive source. -/
theorem corr_le_of_pin_embedding
    (G : Network V E) (H : Network W D) (J : E → ℝ) (K : D → ℝ)
    (hK : ∀ e, 0 ≤ K e) {f : V → W} (hinj : Function.Injective f) (v : V)
    {C : ℝ} (hC : 0 < C)
    (hw : ∀ τ : W → Bit, Pinned (f v) (outside f) τ →
      spinWeight H K τ = C * spinWeight G J (τ ∘ f))
    (a : (V → Bit) → Bit) (ha : ∀ σ τ, a (σ + τ) = a σ + a τ) :
    corr H K (fun τ ↦ a (τ ∘ f)) ≤ corr G J a := by
  refine (corr_le_pinned H hK (f v) (outside f) (fun τ ↦ a (τ ∘ f))
    (fun σ τ ↦ ha (σ ∘ f) (τ ∘ f))).trans_eq ?_
  conv_rhs => rw [corr_eq_spin G J a ha, ← mul_div_mul_left _ _ hC.ne', mul_sum, mul_sum]
  unfold pinSum
  congr 1
  · refine sum_pinned_outside hinj v _ _ fun τ hτ ↦ ?_
    rw [hw τ hτ, mul_left_comm]
  · exact sum_pinned_outside hinj v _ _ hw

/-- Specialization in which both graphs have their own ghost. -/
theorem corr_le_of_ghost_embedding
    (G : Network (Option V) E) (H : Network (Option W) D) (J : E → ℝ) (K : D → ℝ)
    (hK : ∀ e, 0 ≤ K e) {f : V → W} (hinj : Function.Injective f) {C : ℝ} (hC : 0 < C)
    (hw : ∀ τ : Option W → Bit, (∀ y, y ∉ Set.range f → τ (some y) = τ none) →
      spinWeight H K τ = C * spinWeight G J (τ ∘ Option.map f))
    (a : (Option V → Bit) → Bit) (ha : ∀ σ τ, a (σ + τ) = a σ + a τ) :
    corr H K (fun τ ↦ a (τ ∘ Option.map f)) ≤ corr G J a := by
  refine corr_le_of_pin_embedding G H J K hK (Option.map_injective hinj) none hC ?_ a ha
  intro τ hτ
  refine hw τ fun y hy ↦ hτ _ (mem_outside.mpr ?_)
  rintro ⟨_ | x, hx⟩
  · contradiction
  · exact hy ⟨x, Option.some.inj hx⟩

namespace Box

variable {m n : ℕ}

/-- Place an axis-aligned cube at lower corner `v`. -/
def translate (v : Fin 3 → ℕ) (hv : ∀ i, v i + m ≤ n) (x : Vertex m) : Vertex n :=
  fun i ↦ ⟨v i + (x i).val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (x i).isLt _) (hv i)⟩

@[simp] theorem translate_val (v : Fin 3 → ℕ) (hv : ∀ i, v i + m ≤ n)
    (x : Vertex m) (i : Fin 3) : (translate v hv x i).val = v i + (x i).val := rfl

/-- Plus boundary comparison for any source supported in a translated subcube. -/
theorem corr_le_of_shift (f : Vertex m → Vertex n) (v : Fin 3 → ℕ)
    (hf : ∀ x i, (f x i).val = v i + (x i).val) {β : ℝ} (hβ : 0 ≤ β)
    (a : (Option (Vertex m) → Bit) → Bit) (ha : ∀ σ τ, a (σ + τ) = a σ + a τ) :
    corr (fullGraph n) (fullCoupling n β) (fun τ ↦ a (τ ∘ Option.map f)) ≤
      corr (fullGraph m) (fullCoupling m β) a := by
  obtain ⟨C, hC, hw⟩ := exists_weight_factor f v hf β
  refine corr_le_of_ghost_embedding _ _ _ _ (fullCoupling_nonneg hβ)
    (translation_injective f v hf) hC ?_ a ha
  exact fun τ hτ ↦ hw _ τ rfl (fun _ ↦ rfl) hτ

theorem plus_le_of_shift (f : Vertex m → Vertex n) (v : Fin 3 → ℕ)
    (hf : ∀ x i, (f x i).val = v i + (x i).val) {β : ℝ} (hβ : 0 ≤ β) (x y : Vertex m) :
    plus β (f x) (f y) ≤ plus β x y :=
  corr_le_of_shift f v hf hβ (pair (some x) (some y)) fun σ τ ↦
    add_add_add_comm (σ (some x)) (τ (some x)) (σ (some y)) (τ (some y))

theorem magnetization_le_of_shift (f : Vertex m → Vertex n) (v : Fin 3 → ℕ)
    (hf : ∀ x i, (f x i).val = v i + (x i).val) {β : ℝ} (hβ : 0 ≤ β) (x : Vertex m) :
    magnetization β (f x) ≤ magnetization β x :=
  corr_le_of_shift f v hf hβ (pair (some x) none) fun σ τ ↦
    add_add_add_comm (σ (some x)) (τ (some x)) (σ none) (τ none)

theorem plus_translate_le (v : Fin 3 → ℕ) (hv : ∀ i, v i + m ≤ n)
    {β : ℝ} (hβ : 0 ≤ β) (x y : Vertex m) :
    plus β (translate v hv x) (translate v hv y) ≤ plus β x y :=
  plus_le_of_shift _ v (translate_val v hv) hβ x y

theorem magnetization_translate_le (v : Fin 3 → ℕ) (hv : ∀ i, v i + m ≤ n)
    {β : ℝ} (hβ : 0 ≤ β) (x : Vertex m) :
    magnetization β (translate v hv x) ≤ magnetization β x :=
  magnetization_le_of_shift _ v (translate_val v hv) hβ x

end Box
end StatMech.RandomCurrent
