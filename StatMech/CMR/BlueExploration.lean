module

public import StatMech.CMR.BlueFloor
public import StatMech.CMR.BlueScale
public import StatMech.CMR.BondHistory
public import StatMech.Percolation.OneAttempt

/-! One-attempt comparison for the finite fair-sign model, retaining arbitrary
observations outside the search region. In particular we may prescribe the
overlap at the root before attempting any new vertices. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace StatMech.CMR

variable {T E : Type*} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  (G : Network T E) (β : ℝ) (R : (T → Bool) → Finset E → Prop)

/-- Unnormalized blue law restricted to a joint overlap and bond event. -/
def restrictedBlue (A : Finset E) : ℝ :=
  ∑ σ, ∑ τ, ∑ η, if R (fun x => σ x ^^ τ x) A then annealedMass G β η σ τ A else 0

def Away (v : T) : Prop :=
  ∀ q A q' B, (∀ x, x ≠ v → q x = q' x) →
    (∀ a, G.src a ≠ v → G.dst a ≠ v → (a ∈ A ↔ a ∈ B)) → (R q A ↔ R q' B)

theorem restrictedBlue_nonneg (hβ : 0 ≤ β) (A : Finset E) : 0 ≤ restrictedBlue G β R A := by
  refine sum_nonneg fun σ _ => sum_nonneg fun τ _ => sum_nonneg fun η _ => ?_
  split
  · exact annealedMass_nonneg G β hβ _ _ _ _
  exact le_rfl

theorem restrictedBlue_sum (f : Finset E → ℝ) :
    ∑ A, restrictedBlue G β R A * f A =
      ∑ σ, ∑ τ, ∑ η, pairMass G β η σ τ *
        bondHistory G β η σ τ (fun A => if R (fun x => σ x ^^ τ x) A then f A else 0) := by
  simp only [restrictedBlue, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun η _ => ?_
  rw [bondHistory, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  split <;> simp [annealedMass, mul_assoc]

omit [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E] in
private theorem away_test {v : T} (ho : Away G R v) {f : Finset E → ℝ}
    (hf : G.OffStar v f) (σ τ : T → Bool) :
    G.OffStar v (fun A => if R (fun x => σ x ^^ τ x) A then f A else 0) := by
  intro A B h
  simp only [hf A B h, ho (fun x => σ x ^^ τ x) A (fun x => σ x ^^ τ x) B (by simp) h]

omit [Fintype T] [DecidableEq T] in
private theorem away_history {v : T} (ho : Away G R v) {f : Finset E → ℝ}
    (hf : G.OffStar v f) (σ τ τ' : T → Bool) (η η' : E → Bool)
    (hτ : ∀ x, x ≠ v → τ x = τ' x)
    (hη : ∀ a, G.src a ≠ v → G.dst a ≠ v → η a = η' a) :
    bondHistory G β η σ τ (fun A => if R (fun x => σ x ^^ τ x) A then f A else 0) =
      bondHistory G β η' σ τ' (fun A => if R (fun x => σ x ^^ τ' x) A then f A else 0) := by
  rw [bondHistory_congr G β (away_test G R ho hf σ τ) hη (fun _ _ => rfl) hτ]
  congr 1
  funext A
  rw [ho _ A (fun x => σ x ^^ τ' x) A (fun x hx => by rw [hτ x hx]) (by simp)]

/-- Observing a joint event outside a fresh star preserves its opening floor. -/
theorem restrictedBlue_floor (hβ : 0 ≤ β) (p : T → Set.Icc (0 : ℝ) 1)
    (v : T) (ho : Away G R v)
    (hp : (p v).val ≤ blueFloor β (univ.filter fun a => G.src a = v ∨ G.dst a = v).card) :
    G.FloorAt p (restrictedBlue G β R) v := by
  intro e hne he f hf hoff
  refine (mul_le_mul_of_nonneg_right hp (sum_nonneg fun A _ =>
    mul_nonneg (restrictedBlue_nonneg G β R hβ A) (hf A))).trans ?_
  rw [restrictedBlue_sum]
  refine (pairMass_open_floor G β hβ v e hne he _
    (fun σ τ η => bondHistory_nonneg G hβ η σ τ (fun A => by split <;> simp [hf]))
    (away_history G β R ho hoff)).trans_eq ?_
  have hrewrite (A : Finset E) :
      (if e ∈ A then restrictedBlue G β R A * f A else 0) =
        restrictedBlue G β R A * (if e ∈ A then f A else 0) := by split <;> simp
  simp_rw [hrewrite]
  rw [restrictedBlue_sum]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => sum_congr rfl fun η _ => ?_
  rw [mul_assoc, mul_comm (bondHistory ..), ← bondHistory_open G β η σ τ
    (away_test G R ho hoff σ τ) he]
  congr 1
  unfold bondHistory
  refine sum_congr rfl fun A _ => ?_
  by_cases hr : R (fun x => σ x ^^ τ x) A <;> by_cases he' : e ∈ A <;> simp [hr, he']

/-- Conditioning may include the root, which is never an attempted target. -/
theorem restrictedBlue_coupling (hβ : 0 ≤ β) (p : T → Set.Icc (0 : ℝ) 1) (o : T)
    (hf : ∀ v, v ≠ o → 0 < (p v).val → Away G R v ∧
      (p v).val ≤ blueFloor β (univ.filter fun a => G.src a = v ∨ G.dst a = v).card) :
    Nonempty (G.OneAttemptCoupling p o (restrictedBlue G β R)) := by
  apply G.oneAttempt_of_pos p o _ (restrictedBlue_nonneg G β R hβ)
  intro v hv hp
  exact restrictedBlue_floor G β R hβ p v (hf v hv hp).1 (hf v hv hp).2

/-- Joint observables can also be summed by sampling the spins first. -/
theorem restrictedBlue_raw :
    ∑ A, restrictedBlue G β R A =
      ∑ σ, ∑ τ, ∑ η, ∑ A, if R (fun x => σ x ^^ τ x) A
        then annealedMass G β η σ τ A else 0 := by
  unfold restrictedBlue
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun τ _ => sum_comm

def labelFloor (β : ℝ) (D : ℕ) : ℝ :=
  1 / (1 + (cosh (4 * β) / cosh (2 * β)) ^ D)

theorem labelFloor_pos (D : ℕ) : 0 < labelFloor β D := by
  unfold labelFloor
  have := cosh_pos (4 * β)
  have := cosh_pos (2 * β)
  positivity

theorem restrictedBlue_label (hβ : 0 ≤ β) (v : T) (s : Bool) (ho : Away G R v)
    (D : ℕ) (hD : (univ.filter fun a => G.src a = v ∨ G.dst a = v).card ≤ D) :
    labelFloor β D * (∑ A, restrictedBlue G β R A) ≤
      ∑ A, restrictedBlue G β (fun q A => R q A ∧ q v = s) A := by
  have hc : labelFloor β D ≤
      labelFloor β (univ.filter fun a => G.src a = v ∨ G.dst a = v).card := by
    unfold labelFloor
    have hr := BlueFloor.ratio_one_le β
    have hr' := zero_le_one.trans hr
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (pow_le_pow_right₀ hr hD) _)
  refine (mul_le_mul_of_nonneg_right hc (sum_nonneg fun A _ =>
    restrictedBlue_nonneg G β R hβ A)).trans ?_
  have ht := restrictedBlue_sum G β R (fun _ => 1)
  have ht' := restrictedBlue_sum G β (fun q A => R q A ∧ q v = s) (fun _ => 1)
  simp only [mul_one] at ht ht'
  rw [ht, ht']
  have hoff : G.OffStar v (fun _ => 1) := by intro _ _ _; rfl
  refine (pairMass_label_floor G β hβ v s _
    (fun σ τ η => bondHistory_nonneg G hβ η σ τ (fun A => by split <;> simp))
    (away_history G β R ho hoff)).trans_eq ?_
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => sum_congr rfl fun η _ => ?_
  by_cases h : (σ v ^^ τ v) = s <;> simp [h, bondHistory]

end StatMech.CMR
