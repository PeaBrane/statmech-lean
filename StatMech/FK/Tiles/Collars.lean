module

public import StatMech.FK.Tiles.LeafMean

/-!
# Factorisation across collars

Step 5 of [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534).
A comparison of the conditional law in each patch to its marginal gives the upper bound
`LeafInputs.indep`. Each bank counts separately. The tips stay together in the exterior.
The choice of separated patches and the scale-uniform density comparison are inputs.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable {lam c K : ℝ} {r : ℕ} {D : Diagram M} {cap : Flag M → Flag M}
  {I R : Finset (Tile M)} {X Y : (Tile M → Bool) → ℝ}

/-! ### Conditioning by a finite sum -/

/-- The switches on a set of tiles, extended by `false` elsewhere. -/
def switchTrace (R : Finset (Tile M)) (σ : Tile M → Bool) (t : Tile M) : Bool :=
  if t ∈ R then σ t else false

/-- The value of the observable is determined by the switches on `R`. -/
def SwitchLocal (R : Finset (Tile M)) (X : (Tile M → Bool) → ℝ) : Prop :=
  ∀ σ τ, (∀ t ∈ R, σ t = τ t) → X σ = X τ

private theorem sum_by_trace (hX : SwitchLocal R X) (s : Finset (Tile M → Bool))
    (w : (Tile M → Bool) → ℝ) :
    ∑ σ ∈ s, w σ * X σ = ∑ η, (∑ σ ∈ s with switchTrace R σ = η, w σ) * X η := by
  rw [← sum_fiberwise s (switchTrace R)]
  refine sum_congr rfl fun η _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun σ hσ ↦ congrArg (w σ * ·) (hX σ η ?_)
  intro t ht
  rw [← (mem_filter.1 hσ).2, switchTrace, ite_eq_left ht]

/-- The conditional mass of each inner pattern given the exterior of `R` is at most `exp c`
times its marginal mass. Multiplying through by the exterior mass includes empty fibers. -/
def CollarDensity (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (I R : Finset (Tile M))
    (c : ℝ) : Prop :=
  ∀ η ξ, (∑ σ ∈ univ.filter (fun σ ↦ switchTrace Rᶜ σ = η) with switchTrace I σ = ξ,
      D.capWeight lam cap σ) ≤
    exp c * ((∑ σ with switchTrace I σ = ξ, D.capWeight lam cap σ) / ∑ σ, D.capWeight lam cap σ) *
      ∑ σ with switchTrace Rᶜ σ = η, D.capWeight lam cap σ

/-- The conditional upper bound for a single observable given all switches outside `R`. -/
def CollarBound (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (R : Finset (Tile M))
    (c : ℝ) (X : (Tile M → Bool) → ℝ) : Prop :=
  ∀ η, (∑ σ with switchTrace Rᶜ σ = η, D.capWeight lam cap σ * X σ) ≤
    exp c * D.capMean lam cap X * ∑ σ with switchTrace Rᶜ σ = η, D.capWeight lam cap σ

/-- Sum the density comparison against a nonnegative function of the inner switches. -/
theorem CollarDensity.bound (h : D.CollarDensity lam cap I R c) (hX : SwitchLocal I X)
    (hx : ∀ σ, 0 ≤ X σ) : D.CollarBound lam cap R c X := by
  intro η
  rw [sum_by_trace hX, capMean, sum_by_trace hX univ (D.capWeight lam cap), div_eq_mul_inv,
    sum_mul, mul_sum univ _ (exp c), sum_mul univ]
  refine sum_le_sum fun ξ _ ↦ (mul_le_mul_of_nonneg_right (h η ξ) (hx ξ)).trans_eq ?_
  rw [div_eq_mul_inv]
  ac_rfl

/-- A single collar bound can be used with any nonnegative exterior factor. -/
theorem CollarBound.mul_le (h : D.CollarBound lam cap R c X) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hY : SwitchLocal Rᶜ Y) (hy : ∀ σ, 0 ≤ Y σ) :
    D.capMean lam cap (fun σ ↦ X σ * Y σ) ≤ exp c * D.capMean lam cap X * D.capMean lam cap Y := by
  unfold capMean
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sum_nonneg fun σ _ ↦ capWeight_nonneg h₀ h₁ cap σ)
  simp only [← mul_assoc]
  rw [sum_by_trace hY, sum_by_trace hY univ (D.capWeight lam cap), mul_sum]
  refine sum_le_sum fun η _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h η) (hy η)

/-- Apply one collar bound per factor. No independence of the exterior switches is required. -/
theorem capMean_prod_mul_le {ι : Type*} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (s : Finset ι) (F : ι → (Tile M → Bool) → ℝ) (U : ι → Finset (Tile M))
    (hF : ∀ i ∈ s, ∀ σ, 0 ≤ F i σ) (hy : ∀ σ, 0 ≤ Y σ)
    (hY : ∀ i ∈ s, SwitchLocal (U i)ᶜ Y)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → SwitchLocal (U i)ᶜ (F j))
    (h : ∀ i ∈ s, D.CollarBound lam cap (U i) c (F i)) :
    D.capMean lam cap (fun σ ↦ (∏ i ∈ s, F i σ) * Y σ) ≤
      exp (s.card * c) * (∏ i ∈ s, D.capMean lam cap (F i)) * D.capMean lam cap Y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have sub : s ⊆ insert i s := subset_insert _ _
    have hm := mem_insert_self i s
    have hp : SwitchLocal (U i)ᶜ (fun σ ↦ (∏ j ∈ s, F j σ) * Y σ) := by
      intro σ τ he
      refine congrArg₂ (· * ·) (prod_congr rfl fun j hj ↦ ?_) (hY i hm σ τ he)
      exact hsep i hm j (sub hj) (by rintro rfl; contradiction) σ τ he
    have hn : ∀ σ, 0 ≤ (∏ j ∈ s, F j σ) * Y σ := fun σ ↦
      mul_nonneg (prod_nonneg fun j hj ↦ hF j (sub hj) σ) (hy σ)
    simp only [prod_insert hi, mul_assoc]
    refine ((h i hm).mul_le h₀ h₁ hp hn).trans ?_
    have hb := ih (fun j hj ↦ hF j (sub hj)) (fun j hj ↦ hY j (sub hj))
      (fun j hj k hk ↦ hsep j (sub hj) k (sub hk)) (fun j hj ↦ h j (sub hj))
    refine (mul_le_mul_of_nonneg_left hb
      (mul_nonneg (exp_pos _).le (capMean_nonneg h₀ h₁ cap (hF i hm)))).trans_eq ?_
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add]
    ac_rfl

/-! ### Switches used by the local counts -/

/-- All tiles visited by a strand satisfying `P` for some switch assignment. -/
def strandSupport (D : Diagram M) (P : Finset (Flag M) → Prop) : Finset (Tile M) :=
  univ.filter fun t ↦ ∃ σ, ∃ S ∈ D.strands σ, P S ∧ ∃ f ∈ S, f.1 = t

private theorem strand_eq_of_agree {σ τ : Tile M → Bool} {f : Flag M}
    (h : ∀ g ∈ D.strand σ f, σ g.1 = τ g.1) : D.strand σ f = D.strand τ f := by
  ext g
  rw [mem_strand, mem_strand]
  constructor
  · intro hg
    induction hg with
    | refl => exact .refl
    | tail h₁ h₂ ih =>
      apply ih.tail
      simpa only [Link, h _ (mem_strand.2 h₁)] using h₂
  · intro hg
    induction hg with
    | refl => exact .refl
    | tail _ h₂ ih =>
      apply ih.tail
      simpa only [Link, h _ (mem_strand.2 ih)] using h₂

/-- A count only uses the switches on the strands it can count. In particular this holds
for the indicator of absence, corresponding to the base `0`. -/
theorem strandPower_local (D : Diagram M) (P : Finset (Flag M) → Prop) (x : ℝ) :
    SwitchLocal (D.strandSupport P) (fun σ ↦ x ^ #{S ∈ D.strands σ | P S}) := by
  have sub : ∀ σ τ, (∀ t ∈ D.strandSupport P, σ t = τ t) →
      (D.strands σ).filter P ⊆ (D.strands τ).filter P := by
    intro σ τ he S hS
    obtain ⟨hs, hp⟩ := mem_filter.1 hS
    obtain ⟨f, -, rfl⟩ := mem_image.1 hs
    refine mem_filter.2 ⟨?_, hp⟩
    have e : D.strand σ f = D.strand τ f := strand_eq_of_agree fun g hg ↦
      he _ (mem_filter.2 ⟨mem_univ _, σ, _, hs, hp, g, hg, rfl⟩)
    rw [e]
    exact D.strand_mem τ f
  intro σ τ he
  exact congrArg (fun s : Finset (Finset (Flag M)) ↦ x ^ s.card)
    (Subset.antisymm (sub σ τ he) (sub τ σ fun t ht ↦ (he t ht).symm))

/-- Marked banks and distant points, with distinct indices even for opposite banks. -/
def sites (D : Diagram M) : Finset (Flag M ⊕ Tile M) :=
  (univ.filter D.Mark).disjSum (univ.filter D.Point)

/-- Tiles on which the count at a given bank or point can depend. -/
def siteSupport (D : Diagram M) (r : ℕ) : Flag M ⊕ Tile M → Finset (Tile M)
  | .inl f => D.strandSupport fun S ↦ D.Over r S f
  | .inr v => D.strandSupport fun S ↦ D.Around r S v

/-- The individual factor for one bank or one distant point. -/
def siteFactor (D : Diagram M) (lam : ℝ) (r : ℕ) : Flag M ⊕ Tile M → (Tile M → Bool) → ℝ
  | .inl f, σ => arcWeight lam (D.drop lam f) ^ D.arcsOver r σ f
  | .inr v, σ => (|cos (lam + D.charge v)| / cos lam) ^ D.loopsAround r σ v

theorem siteFactor_local (D : Diagram M) (lam : ℝ) (r : ℕ) (i : Flag M ⊕ Tile M) :
    SwitchLocal (D.siteSupport r i) (D.siteFactor lam r i) := by
  cases i with
  | inl f =>
    have e : ∀ σ, D.arcsOver r σ f = #{S ∈ D.strands σ | D.Over r S f} := fun _ ↦
      congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
    unfold siteFactor
    simp only [e]
    exact D.strandPower_local (fun S ↦ D.Over r S f) _
  | inr v =>
    have e : ∀ σ, D.loopsAround r σ v = #{S ∈ D.strands σ | D.Around r S v} := fun _ ↦
      congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
    unfold siteFactor
    simp only [e]
    exact D.strandPower_local (fun S ↦ D.Around r S v) _

theorem siteFactor_nonneg (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (D : Diagram M) (r : ℕ)
    (i : Flag M ⊕ Tile M) (σ : Tile M → Bool) : 0 ≤ D.siteFactor lam r i σ := by
  have hs : 0 < sin lam := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  cases i <;> simp only [siteFactor, arcWeight] <;> positivity

/-- Disjoint patches containing the possible counted strands, with tip arcs outside them. -/
structure CollarRegions (D : Diagram M) (r : ℕ) (U : Flag M ⊕ Tile M → Finset (Tile M)) : Prop where
  contains : ∀ i ∈ D.sites, D.siteSupport r i ⊆ U i
  separate : ∀ i ∈ D.sites, ∀ j ∈ D.sites, i ≠ j → Disjoint (U i) (U j)
  tips : ∀ i ∈ D.sites, Disjoint (U i) (D.strandSupport (D.AtTip r))

private theorem SwitchLocal.outside (h : SwitchLocal I X) (hd : Disjoint R I) :
    SwitchLocal Rᶜ X := fun σ τ he ↦
  h σ τ fun t ht ↦ he t (mem_compl.2 fun ht' ↦ disjoint_left.1 hd ht' ht)

variable {U : Flag M ⊕ Tile M → Finset (Tile M)}

/-- A density bound in each patch gives the required individual conditional bounds. -/
theorem siteFactor_collarBound (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hd : ∀ i ∈ D.sites, D.CollarDensity lam cap (D.siteSupport r i) (U i) c) :
    ∀ i ∈ D.sites, D.CollarBound lam cap (U i) c (D.siteFactor lam r i) :=
  fun i hi ↦ (hd i hi).bound (D.siteFactor_local lam r i) (D.siteFactor_nonneg h₀ h₁ r i)

/-- (I1) for the actual local factor. Each mark bank and each distant point costs at most
`c` in the logarithm. The aggregate tip factor needs no collar comparison. -/
theorem capMean_localFactor_le (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hu : D.CollarRegions r U)
    (h : ∀ i ∈ D.sites, D.CollarBound lam cap (U i) c (D.siteFactor lam r i))
    (hK : (#{f | D.Mark f} + #{v | D.Point v} : ℝ) * c ≤ K) :
    D.capMean lam cap (D.localFactor lam r) ≤ exp K *
      (∏ f with D.Mark f,
        D.capMean lam cap fun σ ↦ arcWeight lam (D.drop lam f) ^ D.arcsOver r σ f) *
      D.capMean lam cap (fun σ ↦ (cos lam / sin lam) ^ D.arcsAtTips r σ) *
      ∏ v with D.Point v, D.capMean lam cap
        fun σ ↦ (|cos (lam + D.charge v)| / cos lam) ^ D.loopsAround r σ v := by
  let T := fun σ ↦ (cos lam / sin lam) ^ D.arcsAtTips r σ
  have ht : SwitchLocal (D.strandSupport (D.AtTip r)) T := by
    have e : ∀ σ, D.arcsAtTips r σ = #{S ∈ D.strands σ | D.AtTip r S} := fun _ ↦
      congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
    simp only [T, e]
    exact D.strandPower_local (D.AtTip r) _
  have ht₀ : ∀ σ, 0 ≤ T σ := by
    have hs : 0 < sin lam := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
    have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    intro σ
    exact pow_nonneg (div_pos hc hs).le _
  have eq : D.localFactor lam r = fun σ ↦ (∏ i ∈ D.sites, D.siteFactor lam r i σ) * T σ := by
    funext σ
    simp only [localFactor, sites, prod_disjSum, siteFactor, T]
    ac_rfl
  rw [eq]
  refine (capMean_prod_mul_le h₀ h₁ D.sites (D.siteFactor lam r) U
    (fun i _ ↦ D.siteFactor_nonneg h₀ h₁ r i) ht₀ (fun i hi ↦ ht.outside (hu.tips i hi))
    (fun i hi j hj hij ↦ (D.siteFactor_local lam r j).outside
      ((hu.separate i hi j hj hij).mono_right (hu.contains j hj))) h).trans ?_
  have hcost : D.sites.card * c ≤ K := by simpa only [sites, card_disjSum, Nat.cast_add] using hK
  have hp : 0 ≤ ∏ i ∈ D.sites, D.capMean lam cap (D.siteFactor lam r i) :=
    prod_nonneg fun i _ ↦ capMean_nonneg h₀ h₁ cap (D.siteFactor_nonneg h₀ h₁ r i)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_le_exp.2 hcost) hp)
    (capMean_nonneg h₀ h₁ cap ht₀)).trans_eq ?_
  simp only [sites, prod_disjSum, T]
  ac_rfl

end Diagram
end StatMech.Tiles
