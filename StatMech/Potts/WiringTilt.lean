module

public import StatMech.Potts.Association
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joining two boundary blocks in a random-cluster measure

The wiring change has two effects. It changes the probability law and can also
change whether the connection event holds on a given bond configuration.
Only the first effect contributes to the covariance identity.
-/

@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.Wiring

variable {Ω : Type*} [Fintype Ω]

def event (μ : Weight Ω) (A : Ω → Prop) : ℝ :=
  μ.expect (fun ω ↦ if A ω then (1 : ℝ) else 0)

def cov (μ : Weight Ω) (A J : Ω → Prop) : ℝ :=
  event μ (fun ω ↦ A ω ∧ J ω) - event μ A * event μ J

/-- A join leaves the weight unchanged on `J` and divides it by `q` otherwise. -/
def Join (μ ν : Weight Ω) (J : Ω → Prop) (q : ℝ) : Prop :=
  ∀ ω, q * ν.mass ω = (if J ω then q else 1) * μ.mass ω

theorem event_nonneg (μ : Weight Ω) (A : Ω → Prop) : 0 ≤ event μ A := by
  unfold event
  rw [← μ.expect_const (0 : ℝ)]
  exact μ.expect_mono fun ω ↦ by split <;> simp

private theorem total_event (μ : Weight Ω) (A : Ω → Prop) :
    μ.total * event μ A = ∑ ω, if A ω then μ.mass ω else 0 := by
  simp only [event, Weight.expect, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact mul_inv_cancel_left₀ μ.total_pos.ne' _

namespace Join

variable {μ ν : Weight Ω} {A A' J : Ω → Prop} {q u err : ℝ}

/-- Ratio of the two partition functions, before dividing by `q`. -/
theorem total (h : Join μ ν J q) :
    q * ν.total = μ.total * (1 + (q - 1) * event μ J) := by
  rw [mul_add, mul_one, mul_left_comm μ.total, total_event]
  simp only [Weight.total, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [h ω]
  by_cases hj : J ω <;> simp [hj]
  ring

theorem cross (h : Join μ ν J q) (A : Ω → Prop) :
    (1 + (q - 1) * event μ J) * event ν A =
      event μ A + (q - 1) * event μ (fun ω ↦ A ω ∧ J ω) := by
  apply mul_left_cancel₀ μ.total_pos.ne'
  rw [← mul_assoc, ← h.total, mul_assoc, total_event, mul_add,
    mul_left_comm μ.total (q - 1), total_event, total_event]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ ↦ ?_
  by_cases ha : A ω
  · simp only [ha, ite_true, true_and, h ω]
    by_cases hj : J ω <;> simp [hj]
    ring
  · simp [ha]

/-- Exact increase of the probability of a *fixed* event under a wiring change. -/
theorem difference (h : Join μ ν J q) (hq : 0 < q) (A : Ω → Prop) :
    event ν A - event μ A = (q - 1) * cov μ A J / (1 + (q - 1) * event μ J) := by
  have hd : 0 < 1 + (q - 1) * event μ J :=
    pos_of_mul_pos_right (h.total ▸ mul_pos hq ν.total_pos) μ.total_pos.le
  rw [eq_div_iff hd.ne', mul_comm, mul_sub, h.cross, cov]
  ring

/-- Remove any increase accounted for solely by changing the observable. -/
theorem lower_sub (h : Join μ ν J q) (hq : 1 < q) (hpos : err ≤ u)
    (hboost : u ≤ event ν A' - event μ A)
    (herr : event ν (fun ω ↦ A' ω ∧ ¬ A ω) ≤ err) :
    (u - err) / (q - 1) ≤ cov μ A J := by
  have hs : event ν A' ≤ event ν A + event ν (fun ω ↦ A' ω ∧ ¬ A ω) := by
    unfold event
    rw [← Weight.expect_add]
    exact ν.expect_mono fun ω ↦ by by_cases ha : A ω <;> by_cases hb : A' ω <;> simp [ha, hb]
  have he : u - err ≤ event ν A - event μ A := by linarith
  rw [h.difference (zero_lt_one.trans hq)] at he
  have hd : 1 ≤ 1 + (q - 1) * event μ J :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq.le) (event_nonneg μ J))
  rw [div_le_iff₀ (sub_pos.mpr hq), mul_comm]
  exact (le_mul_of_one_le_right (sub_nonneg.mpr hpos) hd).trans
    ((le_div_iff₀ (zero_lt_one.trans_le hd)).mp he)

/-- At `q = 3` the covariance retains at least half the remaining improvement. -/
theorem lower_three_sub (h : Join μ ν J 3) (hpos : err ≤ u)
    (hboost : u ≤ event ν A' - event μ A)
    (herr : event ν (fun ω ↦ A' ω ∧ ¬ A ω) ≤ err) :
    (u - err) / 2 ≤ cov μ A J := by
  simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
    h.lower_sub (by norm_num) hpos hboost herr

/-- A witness error at most half the boost gives a quarter of the boost. -/
theorem lower_three (h : Join μ ν J 3) (hu : 0 ≤ u)
    (hboost : u ≤ event ν A' - event μ A)
    (herr : event ν (fun ω ↦ A' ω ∧ ¬ A ω) ≤ u / 2) :
    u / 4 ≤ cov μ A J := by
  linarith [h.lower_three_sub (by linarith : u / 2 ≤ u) hboost herr]

/-- An increasing join favours every increasing observable whenever the original
law satisfies the FKG lattice inequality. -/
theorem expect_mono [DistribLattice Ω] [OrderBot Ω]
    (h : Join μ ν J q) (hq : 1 ≤ q) (hJ : Monotone J)
    (hμ : ∀ a b, μ.mass a * μ.mass b ≤ μ.mass (a ⊓ b) * μ.mass (a ⊔ b))
    {f : Ω → ℝ} (hf : Monotone f) : μ.expect f ≤ ν.expect f := by
  have hq' := zero_lt_one.trans_le hq
  refine Weight.expect_holley μ ν (fun a b ↦ ?_) hf
  apply le_of_mul_le_mul_left _ hq'
  have hj : (if J b then q else (1 : ℝ)) ≤ (if J (a ⊔ b) then q else 1) := by
    by_cases hb : J b
    · simp [hb, hJ le_sup_right hb]
    · simp only [ite_eq_right hb]
      split <;> simp [hq]
  rw [mul_left_comm q, h, mul_left_comm q, h, mul_left_comm (μ.mass a),
    mul_left_comm (μ.mass (a ⊓ b))]
  exact mul_le_mul hj (hμ a b) (mul_nonneg (μ.nonneg _) (μ.nonneg _))
    (by split <;> simp [hq'.le])

end Join

/-- The same operation makes sense after conditioning on any history that has
positive mass. It does not require a change of the sample space. -/
def joined (μ : Weight Ω) (J : Ω → Prop) (q : ℝ) (hq : 0 < q) : Weight Ω where
  mass ω := (if J ω then q else 1) * μ.mass ω / q
  nonneg ω := div_nonneg (mul_nonneg (by split <;> simp [hq.le]) (μ.nonneg ω)) hq.le
  pos := by
    obtain ⟨ω, hω⟩ : ∃ ω, 0 < μ.mass ω := by
      by_contra! h
      exact μ.pos.not_ge (sum_nonpos fun x _ ↦ h x)
    exact sum_pos' (fun x _ ↦
      div_nonneg (mul_nonneg (by split <;> simp [hq.le]) (μ.nonneg x)) hq.le)
      ⟨ω, mem_univ _, div_pos (mul_pos (by split <;> simp [hq]) hω) hq⟩

theorem joined_spec (μ : Weight Ω) (J : Ω → Prop) (q : ℝ) (hq : 0 < q) :
    Join μ (joined μ J q hq) J q :=
  fun _ ↦ mul_div_cancel₀ _ hq.ne'

theorem Join.eq_joined {μ ν : Weight Ω} {J : Ω → Prop} {q : ℝ} (h : Join μ ν J q)
    (hq : 0 < q) : ν = joined μ J q hq := by
  have hm : ν.mass = (joined μ J q hq).mass :=
    funext fun ω ↦ mul_left_cancel₀ hq.ne' ((h ω).trans (joined_spec μ J q hq ω).symm)
  generalize joined μ J q hq = ν' at hm ⊢
  cases ν
  cases ν'
  congr

end StatMech.Wiring

namespace StatMech.Network

variable {V E : Type*}

/-- The second marked point is represented by the first. -/
def wireMap (x y z : V) : {w : V // w ≠ y ∨ x = y} :=
  if h : z = y then ⟨x, (Classical.em (x = y)).symm⟩ else ⟨z, Or.inl h⟩

theorem wireMap_val (x y : V) (z : {w : V // w ≠ y ∨ x = y}) :
    wireMap x y z.val = z := by
  apply Subtype.ext
  unfold wireMap
  split
  · exact z.property.resolve_left (not_not.mpr ‹z.val = y›) |>.trans ‹z.val = y›.symm
  · rfl

theorem wireMap_eq (x y u v : V) : wireMap x y u = wireMap x y v ↔
    u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  rw [Subtype.ext_iff]
  unfold wireMap
  split_ifs <;> simp_all
  grind

variable (G : Network V E)

/-- Contract a pair of boundary vertices. The edge labels, loops and parallel
edges stay in the graph so the two measures use the very same subsets. -/
def wire (x y : V) : Network {w : V // w ≠ y ∨ x = y} E where
  src e := wireMap x y (G.src e)
  dst e := wireMap x y (G.dst e)

private theorem map_wireMap {W : Type*} (f : V → W) (x y u : V) :
    wireMap (f x) (f y) (f (wireMap x y u).val) = wireMap (f x) (f y) (f u) := by
  by_cases h : u = y
  · subst u
    simpa only [wireMap, dite_eq_left, Subtype.coe_mk] using
      (wireMap_eq (f x) (f y) (f x) (f y)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · simp [wireMap, h]

def wireBlock (x y : V) (A : Finset E) :
    G.Cluster A → (G.wire x y).Cluster A :=
  Quotient.lift (fun u ↦ (G.wire x y).block A (wireMap x y u)) fun _ _ h ↦
    G.eq_of_compatible A (σ := fun u ↦ (G.wire x y).block A (wireMap x y u))
      (fun _ he ↦ (G.wire x y).edge_linked A he) (Quotient.sound h)

private theorem projectBlock_wire (x y : V) (A : Finset E) (z : G.Cluster A) :
    G.wireBlock x y A (wireMap (G.block A x) (G.block A y) z).val =
      G.wireBlock x y A z := by
  unfold wireMap
  split
  · rw [‹z = G.block A y›]
    exact congrArg ((G.wire x y).block A)
      ((wireMap_eq x y x y).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · rfl

/-- Clustering after the contraction is equivalent to contracting the two
marked clusters of the original graph. -/
def wireClusterEquiv (x y : V) (A : Finset E) :
    (G.wire x y).Cluster A ≃ {c : G.Cluster A // c ≠ G.block A y ∨ G.Linked A x y} where
  toFun := Quotient.lift (fun u ↦ wireMap (G.block A x) (G.block A y) (G.block A u.val))
    (fun _ _ h ↦ (G.wire x y).eq_of_compatible A
      (σ := fun u ↦ wireMap (G.block A x) (G.block A y) (G.block A u.val))
      (fun e he ↦ by
        simp only [wire, map_wireMap, show G.block A (G.src e) =
          G.block A (G.dst e) from G.edge_linked A he]) (Quotient.sound h))
  invFun z := G.wireBlock x y A z.val
  left_inv c := by
    induction c using Quotient.inductionOn with
    | _ u =>
      exact (G.projectBlock_wire x y A (G.block A u.val)).trans
        (congrArg ((G.wire x y).block A) (wireMap_val x y u))
  right_inv c := by
    rcases c with ⟨c, hc⟩
    induction c using Quotient.inductionOn with
    | _ z =>
      exact (map_wireMap (G.block A) x y z).trans
        (wireMap_val (G.block A x) (G.block A y) ⟨G.block A z, hc⟩)

theorem wire_linked (x y : V) (A : Finset E) (u v : V) :
    (G.wire x y).Linked A (wireMap x y u) (wireMap x y v) ↔
      G.Linked A u v ∨ (G.Linked A u x ∧ G.Linked A v y) ∨
        (G.Linked A u y ∧ G.Linked A v x) := by
  unfold Linked
  rw [← (G.wireClusterEquiv x y A).injective.eq_iff]
  change wireMap (G.block A x) (G.block A y) (G.block A (wireMap x y u).val) =
      wireMap (G.block A x) (G.block A y) (G.block A (wireMap x y v).val) ↔ _
  rw [map_wireMap, map_wireMap, wireMap_eq]

private theorem wire_card [Fintype V] (x y : V) [Decidable (x = y)]
    [Fintype {z : V // z ≠ y ∨ x = y}] :
    Fintype.card {z : V // z ≠ y ∨ x = y} + (if x = y then 0 else 1) = Fintype.card V := by
  by_cases h : x = y
  · rw [ite_eq_left h, add_zero]
    exact Fintype.card_congr
      ⟨Subtype.val, fun z ↦ ⟨z, Or.inr h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [ite_eq_right h, Fintype.card_congr (Equiv.subtypeEquivRight
    (q := fun z ↦ ¬ z = y) (fun z ↦ by simp [h])), Fintype.card_subtype_compl (· = y),
    Fintype.card_subtype_eq, Nat.sub_add_cancel hpos]

variable [Fintype V]

/-- A new identification costs exactly one component unless the vertices
already belong to the same open cluster. -/
theorem count_wire (x y : V) (A : Finset E) :
    (G.wire x y).count A + (if G.Linked A x y then 0 else 1) = G.count A := by
  unfold count
  rw [Fintype.card_congr (G.wireClusterEquiv x y A)]
  exact @wire_card _ _ (G.block A x) (G.block A y) (propDecidable _)
    (inferInstanceAs (Fintype {c : G.Cluster A // c ≠ G.block A y ∨ G.Linked A x y}))

theorem fkMass_wire (x y : V) (v : E → ℝ) (q : ℝ) (A : Finset E) :
    q * (G.wire x y).fkMass v q A =
      (if G.Linked A x y then q else 1) * G.fkMass v q A := by
  unfold fkMass
  rw [← G.count_wire x y A]
  by_cases h : G.Linked A x y
  · simp [h]
  · simp [h, pow_succ]
    ring

variable [Fintype E]

theorem fk_wire (x y : V) (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (q : ℝ) (hq : 0 < q) :
    Wiring.Join (G.fk v hv q hq) ((G.wire x y).fk v hv q hq) (fun A ↦ G.Linked A x y) q :=
  G.fkMass_wire x y v q

/-- Joining two marked vertices increases all increasing FK event probabilities. -/
theorem fk_wire_mono (x y : V) (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (q : ℝ) (hq : 1 ≤ q)
    {A : Finset E → Prop} (ha : Monotone A) :
    Wiring.event (G.fk v hv q (zero_lt_one.trans_le hq)) A ≤
      Wiring.event ((G.wire x y).fk v hv q (zero_lt_one.trans_le hq)) A := by
  refine (G.fk_wire x y v hv q (zero_lt_one.trans_le hq)).expect_mono hq
    (fun a b h ↦ G.linked_mono a h) (G.fkMass_fkg hv hq) ?_
  intro a b hab
  by_cases h : A a
  · simp [h, ha hab h]
  · simp only [ite_eq_right h]
    split <;> simp

end StatMech.Network
