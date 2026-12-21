module

public import StatMech.Potts.CircuitRatio
public import StatMech.Potts.HitFactor
public import StatMech.Potts.Increment

/-!
# Relative circuit losses in the FK block-hit comparison

In T6 §4.1, Lemma 1Q(a), the events `J` and `J'` use exterior clusters to witness
the far requirements before and after replacing one ball by its centre. The two
circuit implications and the one-arm response estimate are geometric inputs.
Positive association is applied to the original finite FK law, before any conditioning.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState
namespace SpinMesh

variable {M : SpinMesh} {H H' X J J' : Finset M.E → Prop} {θ ε : ℝ}

private theorem event_le_of_imp {P Q : Finset M.E → Prop} (h : ∀ A, P A → Q A) :
    M.event 0 P ≤ M.event 0 Q := by
  simp only [event, pow_zero, one_mul]
  apply Weight.expect_mono
  intro A
  by_cases hA : P A
  · simp [hA, h A hA]
  simp only [ite_eq_right hA]
  split <;> simp

open Classical in
/-- Partition a target event by the restriction of the bonds to a fixed edge set. -/
def Increments.byEdges (M : SpinMesh) (J : Finset M.E → Prop) (D : Finset M.E) :
    M.Increments (ι := Finset M.E) J where
  event d A := A ∩ D = d ∧ J A
  cover _ := ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  unique hi hj := hi.1.symm.trans hj.1

/-- Partition `J` by exterior history. Only histories of positive joint mass need a
conditional estimate. The weights already include the probability of the target arm. -/
theorem Increments.relative_response {ι : Type} [Fintype ι] (a : M.Increments (ι := ι) J)
    (h : ∀ i, 0 < M.event 0 (a.event i) →
      |M.event 0 (fun A ↦ X A ∧ a.event i A) / M.event 0 (a.event i) - θ| ≤ ε * θ) :
    |M.event 0 (fun A ↦ X A ∧ J A) - θ * M.event 0 J| ≤ ε * (θ * M.event 0 J) := by
  let b : M.Increments (ι := ι) (fun A ↦ X A ∧ J A) :=
    { event := fun i A ↦ X A ∧ a.event i A
      cover := fun A ↦ by simp only [a.cover, exists_and_left]
      unique := fun hi hj ↦ a.unique hi.2 hj.2 }
  rw [b.event_sum, a.event_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rcases (M.event_nonneg 0 (a.event i)).eq_or_lt with hi | hi
  · have hz : M.event 0 (b.event i) = 0 := le_antisymm
      ((event_le_of_imp (fun _ hA ↦ hA.2)).trans hi.ge) (M.event_nonneg _ _)
    simp [hz, ← hi]
  have he := mul_le_mul_of_nonneg_right (h i hi) hi.le
  rw [← abs_of_pos hi, ← abs_mul] at he
  rw [abs_of_pos hi, sub_mul, div_mul_cancel₀ _ hi.ne', mul_assoc ε θ] at he
  exact he

/-- Logical inclusions for the two exterior witnesses. One outer circuit works for
both stages. The arm test `X` and the exterior target event `J` are increasing. -/
structure CircuitSandwich (M : SpinMesh) (H H' X J J' : Finset M.E → Prop) (ε : ℝ) : Prop where
  test_mono : Monotone X
  target_mono : Monotone J
  prev : ∀ A, J A → H A
  next : ∀ A, J' A → H' A
  arm : ∀ A, J' A → X A ∧ J A
  outer : ∃ O : Finset M.E → Prop, Monotone O ∧ 1 - ε ≤ M.event 0 O ∧
    (∀ A, H A → O A → J A) ∧ (∀ A, H' A → O A → J' A)
  inner : ∃ I : Finset M.E → Prop, Monotone I ∧ 1 - ε ≤ M.event 0 I ∧
    ∀ A, X A ∧ J A → I A → J' A

/-- The relative error is uniform down to zero mass. The comparison with `J` costs
`4 * ε`, and the return from `J` to the original event costs at most another `ε`. -/
theorem CircuitSandwich.bound (h : M.CircuitSandwich H H' X J J' ε)
    (hH : Monotone H) (hH' : Monotone H') (hθ : 0 ≤ θ) (he : 0 ≤ ε) (hs : ε ≤ 1 / 2)
    (hr : |M.event 0 (fun A ↦ X A ∧ J A) - θ * M.event 0 J| ≤ ε * (θ * M.event 0 J)) :
    |M.event 0 H' - θ * M.event 0 H| ≤ 5 * ε * (θ * M.event 0 H) := by
  obtain ⟨O, hO, ho, ho₀, ho₁⟩ := h.outer
  obtain ⟨I, hI, hi, hi₁⟩ := h.inner
  have hr' : M.CircuitRatio H' X J θ ε :=
    { test_mono := h.test_mono
      target_mono := h.target_mono
      inner := ⟨I, hI, hi, fun A hA hC ↦ h.next A (hi₁ A hA hC)⟩
      outer := ⟨O, hO, ho, fun A hA hC ↦ h.arm A (ho₁ A hA hC)⟩
      nonneg := hθ
      one_arm_lower := by linarith only [(abs_le.mp hr).1]
      one_arm_upper := by linarith only [(abs_le.mp hr).2] }
  obtain ⟨hl, hu⟩ := hr'.bounds hH' he hs
  have h₀ : (1 - ε) * M.event 0 H ≤ M.event 0 J :=
    (mul_le_mul_of_nonneg_right ho (M.event_nonneg 0 H)).trans
      (M.event_product hO hH (fun A hC hA ↦ ho₀ A hA hC) 0 0)
  have h₁ := mul_le_mul_of_nonneg_left (event_le_of_imp (M := M) h.prev) hθ
  have h₂ := mul_le_mul_of_nonneg_left h₁ he
  apply abs_le.mpr
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_left h₀ hθ, h₂]
  · linarith only [hu, h₁, h₂, mul_nonneg he (mul_nonneg hθ (M.event_nonneg 0 H))]

/-- A finite-volume circuit comparison, with the response taken on the exterior event. -/
def CircuitStep (M : SpinMesh) (H H' : Finset M.E → Prop) (θ ε : ℝ) : Prop :=
  ∃ X J J' : Finset M.E → Prop, M.CircuitSandwich H H' X J J' ε ∧
    |M.event 0 (fun A ↦ X A ∧ J A) - θ * M.event 0 J| ≤ ε * (θ * M.event 0 J)

/-- Supply the response bound separately on every positive exterior history. -/
theorem CircuitSandwich.of_histories (h : M.CircuitSandwich H H' X J J' ε)
    {ι : Type} [Fintype ι] (a : M.Increments (ι := ι) J)
    (hr : ∀ i, 0 < M.event 0 (a.event i) →
      |M.event 0 (fun A ↦ X A ∧ a.event i A) / M.event 0 (a.event i) - θ| ≤ ε * θ) :
    M.CircuitStep H H' θ ε :=
  ⟨X, J, J', h, a.relative_response hr⟩

theorem CircuitStep.bound (h : M.CircuitStep H H' θ ε)
    (hH : Monotone H) (hH' : Monotone H') (hθ : 0 ≤ θ) (he : 0 ≤ ε) (hs : ε ≤ 1 / 2) :
    |M.event 0 H' - θ * M.event 0 H| ≤ 5 * ε * (θ * M.event 0 H) := by
  obtain ⟨X, J, J', hc, hr⟩ := h
  exact hc.bound hH hH' hθ he hs hr

end SpinMesh

namespace SquareBox

variable {k n : ℕ} {B : Setoid (Fin n)} {p : Fin n → ℤ × ℤ} {r : Fin n → ℝ} {θ ε : ℝ}

section Exterior
open Classical SpinExhaustion

/-- The requirement at label `j` after the first `l` balls have been replaced. -/
def stageRequirement (k : ℕ) (p : Fin n → ℤ × ℤ) (r : Fin n → ℝ) (l : ℕ) (j : Fin n)
    {m : ℕ} (y : Vertex m) : Prop :=
  if j.val < l then y.val = p j else
    ‖squarePoint 0 y.val - squarePoint 0 (p j)‖ < (k + 1 : ℝ) * r j

/-- Use the same sites as witnesses in the full configuration and its exterior.
Within every block, all labels except the moving mark must already be linked outside. -/
def exteriorHit (k : ℕ) (B : Setoid (Fin n)) (p : Fin n → ℤ × ℤ) (r : Fin n → ℝ)
    (i : Fin n) (l : ℕ) {m : ℕ} (outside A : Finset (Edge m)) : Prop :=
  ∃ x : Fin n → Vertex m,
    (∀ j, stageRequirement k p r l j (x j)) ∧
    (∀ j t, B j t → (net m).Linked A (x j) (x t)) ∧
    ∀ j t, j ≠ i → t ≠ i → B j t → (net m).Linked (A ∩ outside) (x j) (x t)

variable {i : Fin n} {m : ℕ} {outside : Finset (Edge m)}

/-- After exposing `D`, keep the possible witnesses at one fixed far label `j`
in the moving block. The target is empty if another block lacks exterior witnesses. -/
def farTarget (k : ℕ) (B : Setoid (Fin n)) (p : Fin n → ℤ × ℤ) (r : Fin n → ℝ)
    (i j : Fin n) (D : Finset (Edge m)) : Set (Vertex m) :=
  {z | ∃ x : Fin n → Vertex m, x j = z ∧
    (∀ t, t ≠ i → stageRequirement k p r i.val t (x t)) ∧
    ∀ a b, a ≠ i → b ≠ i → B a b → (net m).Linked D (x a) (x b)}

/-- With the exterior fixed, the joint event is an arm to a deterministic target.
A single representative in each eligible exterior cluster suffices for connectivity. -/
theorem exteriorHit_iff_target {j : Fin n} (hj : j ≠ i) (hb : B j i)
    {A D : Finset (Edge m)} (hD : A ∩ outside = D) :
    exteriorHit k B p r i i.val outside A ↔
      ∃ y : Vertex m, stageRequirement k p r i.val i y ∧
        ∃ z ∈ farTarget k B p r i j D, (net m).Linked A y z := by
  subst D
  constructor
  · rintro ⟨x, hx, hl, he⟩
    exact ⟨x i, hx i, x j, ⟨x, rfl, fun t _ ↦ hx t, he⟩, hl i j (B.symm hb)⟩
  rintro ⟨y, hy, _, ⟨x, rfl, hx, he⟩, hl⟩
  let w := Function.update x i y
  have same (t) (ht : t ≠ i) : w t = x t := Function.update_of_ne ht _ _
  have wi : w i = y := Function.update_self _ _ _
  have link {a b} (ha : a ≠ i) (hb : b ≠ i) (hab : B a b) :
      (net m).Linked A (x a) (x b) :=
    (net m).linked_mono _ Finset.inter_subset_left (he a b ha hb hab)
  have arm (t) (ht : B i t) : (net m).block A (w i) = (net m).block A (w t) := by
    by_cases h : t = i
    · rw [h]
    rw [wi, same t h]
    exact Eq.trans hl (link hj h (B.trans hb ht))
  refine ⟨w, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = i
    · rw [ht, wi]
      exact hy
    rw [same t ht]
    exact hx t ht
  · intro a b hab
    by_cases ha : a = i
    · subst a
      exact arm b hab
    by_cases hb : b = i
    · subst b
      exact (arm a (B.symm hab)).symm
    rw [same a ha, same b hb]
    exact link ha hb hab
  intro a b ha hb hab
  rw [same a ha, same b hb]
  exact he a b ha hb hab

/-- The exterior answers and the arm required on that history. -/
def targetHistory (k : ℕ) (B : Setoid (Fin n)) (p : Fin n → ℤ × ℤ) (r : Fin n → ℝ)
    (i j : Fin n) (outside D A : Finset (Edge m)) : Prop :=
  A ∩ outside = D ∧ ∃ y : Vertex m, stageRequirement k p r i.val i y ∧
    ∃ z ∈ farTarget k B p r i j D, (net m).Linked A y z

/-- The target in each conditional response depends only on the exterior answers.
Empty targets and other impossible histories need no conditional estimate. -/
theorem exteriorHit_of_responses {j : Fin n} (hj : j ≠ i) (hb : B j i)
    {X : Finset (Edge m) → Prop}
    (h : (unscaled k m).CircuitSandwich (hitStageEvent k B p r i.val m)
      (hitStageEvent k B p r (i.val + 1) m) X
      (exteriorHit k B p r i i.val outside) (exteriorHit k B p r i (i.val + 1) outside) ε)
    (hr : ∀ D, let T := targetHistory k B p r i j outside D
      0 < (unscaled k m).event 0 T →
      |(unscaled k m).event 0 (fun A ↦ X A ∧ T A) / (unscaled k m).event 0 T - θ| ≤ ε * θ) :
    (unscaled k m).CircuitStep (hitStageEvent k B p r i.val m)
      (hitStageEvent k B p r (i.val + 1) m) θ ε := by
  let a : (unscaled k m).Increments (ι := Finset (Edge m)) (exteriorHit k B p r i i.val outside) :=
    { event := targetHistory k B p r i j outside
      cover := fun A ↦ by
        constructor
        · intro hA
          exact ⟨A ∩ outside, rfl, (exteriorHit_iff_target hj hb rfl).mp hA⟩
        rintro ⟨D, hd, ha⟩
        exact (exteriorHit_iff_target hj hb hd).mpr ha
      unique := fun hi hj ↦ hi.1.symm.trans hj.1 }
  exact h.of_histories a hr

theorem exteriorHit_mono (l : ℕ) : Monotone (exteriorHit k B p r i l outside) := by
  rintro A D h ⟨x, hx, hl, ho⟩
  exact ⟨x, hx, fun j t hjt ↦ (net m).linked_mono A h (hl j t hjt),
    fun j t hj ht hjt ↦ (net m).linked_mono _ (Finset.inter_subset_inter_right h)
      (ho j t hj ht hjt)⟩

private theorem stageRequirement_same {j : Fin n} (hj : j ≠ i) (y : Vertex m) :
    stageRequirement k p r (i.val + 1) j y ↔ stageRequirement k p r i.val j y := by
  have e : j.val < i.val + 1 ↔ j.val < i.val := by omega
  simp only [stageRequirement, e]

/-- Reduce the circuit implications to two statements about paths. On `O`, connections
between far sites survive deletion of the interior edges. On `I`, the test arm joins
every arm from the marked ball to a far site. The non-singleton condition supplies
one such site in the marked block. -/
theorem exteriorHit_sandwich (hB : NoSingleton B) (hr : 0 < r i)
    (c : Vertex m) (hc : c.val = p i) (far : Set (Vertex m))
    (hf : ∀ j, j ≠ i → ∀ y : Vertex m, stageRequirement k p r i.val j y → y ∈ far)
    {X I O : Finset (Edge m) → Prop} (hX : Monotone X) (hI : Monotone I) (hO : Monotone O)
    (hi : 1 - ε ≤ (unscaled k m).event 0 I) (ho : 1 - ε ≤ (unscaled k m).event 0 O)
    (ha : ∀ A, ∀ z ∈ far, (net m).Linked A c z → X A)
    (hout : ∀ A, O A → ∀ y ∈ far, ∀ z ∈ far,
      (net m).Linked A y z → (net m).Linked (A ∩ outside) y z)
    (hin : ∀ A, X A → I A → ∀ y : Vertex m, stageRequirement k p r i.val i y →
      ∀ z ∈ far, (net m).Linked A y z → (net m).Linked A c y) :
    (unscaled k m).CircuitSandwich (hitStageEvent k B p r i.val m)
      (hitStageEvent k B p r (i.val + 1) m) X
      (exteriorHit k B p r i i.val outside) (exteriorHit k B p r i (i.val + 1) outside) ε := by
  obtain ⟨j, hj, hb⟩ := hB i
  have prev {x : Fin n → Vertex m} (hx : ∀ t, stageRequirement k p r (i.val + 1) t (x t)) :
      ∀ t, stageRequirement k p r i.val t (x t) := by
    intro t
    by_cases ht : t = i
    · subst t
      have he : (x i).val = p i := by simpa [stageRequirement] using hx i
      simpa [stageRequirement, he] using mul_pos (by positivity : 0 < (k + 1 : ℝ)) hr
    exact (stageRequirement_same ht _).mp (hx t)
  refine ⟨hX, exteriorHit_mono _, ?_, ?_, ?_, ⟨O, hO, ho, ?_, ?_⟩, ⟨I, hI, hi, ?_⟩⟩
  · rintro A ⟨x, hx, hl, _⟩
    exact (hitStageEvent_iff _ _ _ _ _ _ _).mpr ⟨x, hx, hl⟩
  · rintro A ⟨x, hx, hl, _⟩
    exact (hitStageEvent_iff _ _ _ _ _ _ _).mpr ⟨x, hx, hl⟩
  · rintro A ⟨x, hx, hl, he⟩
    refine ⟨ha A (x j) (hf j hj _ (prev hx j)) ?_, x, prev hx, hl, he⟩
    have hx' : (x i).val = p i := by simpa [stageRequirement] using hx i
    have heq : c = x i := Subtype.ext (hc.trans hx'.symm)
    rw [heq]
    exact hl i j (B.symm hb)
  · intro A hA hC
    obtain ⟨x, hx, hl⟩ := (hitStageEvent_iff _ _ _ _ _ _ _).mp hA
    exact ⟨x, hx, hl, fun a b ha hb hab ↦
      hout A hC _ (hf a ha _ (hx a)) _ (hf b hb _ (hx b)) (hl a b hab)⟩
  · intro A hA hC
    obtain ⟨x, hx, hl⟩ := (hitStageEvent_iff _ _ _ _ _ _ _).mp hA
    exact ⟨x, hx, hl, fun a b ha hb hab ↦
      hout A hC _ (hf a ha _ (prev hx a)) _ (hf b hb _ (prev hx b)) (hl a b hab)⟩
  rintro A ⟨hA, x, hx, hl, he⟩ hC
  have hc' := hin A hA hC (x i) (hx i) (x j) (hf j hj _ (hx j)) (hl i j (B.symm hb))
  let y := Function.update x i c
  have same (t) (ht : t ≠ i) : y t = x t := Function.update_of_ne ht _ _
  have link (t) : (net m).block A (y t) = (net m).block A (x t) := by
    by_cases ht : t = i
    · subst t
      simpa only [y, Function.update_self, Network.Linked] using hc'
    rw [same t ht]
  refine ⟨y, ?_, fun a b hab ↦ (link a).trans ((hl a b hab).trans (link b).symm), ?_⟩
  · intro t
    by_cases ht : t = i
    · subst t
      simp [stageRequirement, y, hc]
    rw [same t ht, stageRequirement_same ht]
    exact hx t
  intro a b ha hb hab
  rw [same a ha, same b hb]
  exact he a b ha hb hab

/-- In the one-arm calibration the far target is deterministic, so the outer
circuit can be taken to be the sure event. -/
theorem ballArm_sandwich {s : ℝ} (hs : 0 < s) (he : 0 ≤ ε)
    {X I : Finset (Edge m) → Prop} (hX : Monotone X) (hI : Monotone I)
    (hi : 1 - ε ≤ (unscaled k m).event 0 I)
    (ha : ∀ A, armEvent (k + 1 : ℝ) m A → X A)
    (hin : ∀ A, X A → I A → ∀ y z : Vertex m, ‖squarePoint 0 y.val‖ < (k + 1 : ℝ) * s →
      (k + 1 : ℝ) ≤ ‖squarePoint 0 z.val‖ → (net m).Linked A y z →
      (net m).Linked A (armOrigin m) y) :
    (unscaled k m).CircuitSandwich (ballArmEvent k s m) (armEvent (k + 1 : ℝ) m) X
      (ballArmEvent k s m) (armEvent (k + 1 : ℝ) m) ε := by
  refine ⟨hX, ballArmEvent_mono _ _ _, fun _ h ↦ h, fun _ h ↦ h, ?_, ?_, ⟨I, hI, hi, ?_⟩⟩
  · intro A hA
    refine ⟨ha A hA, ?_⟩
    obtain ⟨z, hz, hl⟩ := hA
    refine ⟨armOrigin m, z, ?_, hz, hl⟩
    simpa [armOrigin, squarePoint] using mul_pos (by positivity : 0 < (k + 1 : ℝ)) hs
  · refine ⟨fun _ ↦ True, monotone_const, ?_, fun _ h _ ↦ h, fun _ h _ ↦ h⟩
    simpa [SpinMesh.event] using sub_le_self (1 : ℝ) he
  rintro A ⟨hA, y, z, hy, hz, hl⟩ hC
  exact ⟨z, hz, Eq.trans (hin A hA hC y z hy hz hl) hl⟩

end Exterior

/-- Take the free volume limit with the mesh and the reference response fixed.
The circuit events and the exterior target may depend on the volume. -/
theorem hitStage_of_circuits (i : Fin n) (hθ : 0 ≤ θ) (he : 0 ≤ ε) (hs : ε ≤ 1 / 2)
    (h : ∀ᶠ m in atTop, (unscaled k m).CircuitStep (hitStageEvent k B p r i.val m)
      (hitStageEvent k B p r (i.val + 1) m) θ ε) :
    |hitStage k B p r (i.val + 1) - θ * hitStage k B p r i.val| ≤
      5 * ε * (θ * hitStage k B p r i.val) := by
  have ht := (hitStage_tendsto k B p r i.val).const_mul θ
  refine le_of_tendsto_of_tendsto
    (((hitStage_tendsto k B p r (i.val + 1)).sub ht).abs) (ht.const_mul (5 * ε)) ?_
  filter_upwards [h] with m hm
  exact hm.bound (hitStageEvent_mono _ _ _ _ _ _) (hitStageEvent_mono _ _ _ _ _ _) hθ he hs

/-- Calibrate at the origin using the same FK law at activity `√3`. -/
theorem ballArm_of_circuits {s : ℝ} (hθ : 0 ≤ θ) (he : 0 ≤ ε) (hs : ε ≤ 1 / 2)
    (h : ∀ᶠ m in atTop, (unscaled k m).CircuitStep (ballArmEvent k s m)
      (armEvent (k + 1 : ℝ) m) θ ε) :
    |euclideanArm (k + 1 : ℝ) - θ * ballArm k s| ≤ 5 * ε * (θ * ballArm k s) := by
  have ht := (ballArm_tendsto k s).const_mul θ
  refine le_of_tendsto_of_tendsto
    (((euclideanArm_tendsto (k + 1 : ℝ)).sub ht).abs) (ht.const_mul (5 * ε)) ?_
  filter_upwards [h] with m hm
  exact hm.bound (ballArmEvent_mono _ _ _) (armEvent_mono _ _) hθ he hs

/-- Sufficient finite-volume hypotheses for the local factors in T6. The mesh cutoff
can depend on the fixed radii. Both comparisons use the same reference response at a mark. -/
theorem BallData.localFactors_of_circuits {D : BallData}
    (h : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B →
      ∀ x, Function.Injective x → ∀ s : Fin n → ℝ, (∀ i, 0 < s i) →
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ j in atTop, 0 ≤ δ j ∧
        ∀ᶠ t in approaching x, let r := fun i ↦ s i * D.ρ j
        ∀ i : Fin n, ∃ θ : ℝ, 0 ≤ θ ∧ ∀ᶠ m in atTop,
          (unscaled t.1 m).CircuitStep (hitStageEvent t.1 B t.2 r i.val m)
            (hitStageEvent t.1 B t.2 r (i.val + 1) m) θ (δ j) ∧
          (unscaled t.1 m).CircuitStep (ballArmEvent t.1 (r i) m)
            (armEvent (t.1 + 1 : ℝ) m) θ (δ j)) :
    D.LocalFactors := by
  intro n B hB x hx s hs
  obtain ⟨δ, hδ, ht⟩ := h B hB x hx s hs
  refine ⟨fun j ↦ 5 * δ j, by simpa using hδ.const_mul 5, ?_⟩
  filter_upwards [ht, hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj hj'
  filter_upwards [hj.2] with t hti
  intro r H i
  obtain ⟨θ, hθ, hm⟩ := hti i
  exact ⟨θ, hitStage_of_circuits i hθ hj.1 hj'.le (hm.mono fun _ hv ↦ hv.1),
    ballArm_of_circuits hθ hj.1 hj'.le (hm.mono fun _ hv ↦ hv.2)⟩

end SquareBox
end StatMech.ThreeState
