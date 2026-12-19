module

public import StatMech.CMR.Annealed

/-! Finite-volume box filling for fair signed couplings. The lower bound depends
only on the inverse temperature and the numbers of sites and edges being reset.
It applies after testing against an arbitrary nonnegative exterior observable. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace StatMech.CMR

variable {V E : Type*} [DecidableEq V] [Fintype E]
  (G : Network V E) (Λ : Finset V)

/-- Edges touching the box, including its boundary edges. -/
def boxEdges : Finset E := univ.filter fun e => G.src e ∈ Λ ∨ G.dst e ∈ Λ

@[simp] theorem mem_boxEdges (e : E) :
    e ∈ boxEdges G Λ ↔ G.src e ∈ Λ ∨ G.dst e ∈ Λ := by
  simp [boxEdges]

/-- Every site in the box has overlap `s`. On the incident edges blue bonds
are present exactly when the two endpoint overlaps agree. -/
def BoxFilled (s : Bool) (q : V → Bool) (A : Finset E) : Prop :=
  (∀ x ∈ Λ, q x = s) ∧
  ∀ e ∈ boxEdges G Λ, e ∈ A ↔ q (G.src e) = q (G.dst e)

/-- Exterior tests may use both replicas outside the box and all signs
and blue indicators on edges disjoint from the box. -/
def BoxExterior (f : (V → Bool) → (V → Bool) → (E → Bool) → Finset E → ℝ) : Prop :=
  ∀ σ τ η A σ' τ' η' A',
    (∀ x, x ∉ Λ → σ x = σ' x ∧ τ x = τ' x) →
    (∀ e, e ∉ boxEdges G Λ → η e = η' e ∧ (e ∈ A ↔ e ∈ A')) →
    f σ τ η A = f σ' τ' η' A'

/-- Any two sites with the prescribed sign adjacent to a connected box are
joined on the filling event, regardless of the state of the other edges. -/
theorem BoxFilled.linked {G : Network V E} {Λ : Finset V} {s : Bool} {q : V → Bool}
    {A : Finset E} (h : BoxFilled G Λ s q A)
    (hconn : ∀ x ∈ Λ, ∀ y ∈ Λ,
      G.Linked (univ.filter fun e => G.src e ∈ Λ ∧ G.dst e ∈ Λ) x y)
    {u v : V} (hu : q u = s) (hv : q v = s)
    (huΛ : ∃ e, (G.src e = u ∧ G.dst e ∈ Λ) ∨ (G.dst e = u ∧ G.src e ∈ Λ))
    (hvΛ : ∃ e, (G.src e = v ∧ G.dst e ∈ Λ) ∨ (G.dst e = v ∧ G.src e ∈ Λ)) :
    G.Linked A u v := by
  have enter (w : V) (hw : q w = s)
      (hwΛ : ∃ e, (G.src e = w ∧ G.dst e ∈ Λ) ∨ (G.dst e = w ∧ G.src e ∈ Λ)) :
      ∃ x ∈ Λ, G.Linked A w x := by
    obtain ⟨e, ⟨rfl, hx⟩ | ⟨rfl, hx⟩⟩ := hwΛ
    · exact ⟨_, hx, G.edge_linked A ((h.2 e ((mem_boxEdges ..).mpr (.inr hx))).mpr
        (hw.trans (h.1 _ hx).symm))⟩
    · exact ⟨_, hx, Eq.symm (G.edge_linked A ((h.2 e ((mem_boxEdges ..).mpr (.inl hx))).mpr
        ((h.1 _ hx).trans hw.symm)))⟩
  obtain ⟨x, hx, hux⟩ := enter u hu huΛ
  obtain ⟨y, hy, hvy⟩ := enter v hv hvΛ
  refine Eq.trans hux (Eq.trans (G.linked_mono _ ?_ (hconn x hx y hy)) (Eq.symm hvy))
  intro e he
  obtain ⟨_, hs, hd⟩ := mem_filter.mp he
  exact (h.2 e ((mem_boxEdges ..).mpr (.inl hs))).mpr ((h.1 _ hs).trans (h.1 _ hd).symm)

/-- `b` counts sites in the box, `r` counts edges touching it. -/
def boxFillingFloor (β : ℝ) (b r : ℕ) : ℝ :=
  (1 - exp (-4 * β)) ^ r / (exp (8 * β * r) * (2 ^ b * 4 ^ r))

theorem boxFillingFloor_pos {β : ℝ} (hβ : 0 < β) (b r : ℕ) :
    0 < boxFillingFloor β b r :=
  div_pos (pow_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) _)
    (mul_pos (exp_pos _) (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)))

/-- Bounding the numbers of box vertices and incident edges from above
yields a single floor valid along a sequence of larger graphs. -/
theorem boxFillingFloor_antitone {β : ℝ} (hβ : 0 ≤ β) {b r b' r' : ℕ}
    (hb : b ≤ b') (hr : r ≤ r') :
    boxFillingFloor β b' r' ≤ boxFillingFloor β b r := by
  have hc : 0 ≤ 1 - exp (-4 * β) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  refine div_le_div₀ (pow_nonneg hc _)
    (pow_le_pow_of_le_one hc (sub_le_self _ (exp_pos _).le) hr)
    (mul_pos (exp_pos _) (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))) ?_
  have h := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr)
    (show 0 ≤ 8 * β by linarith))
  refine mul_le_mul h ?_ (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
    (exp_pos _).le
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hb) (pow_le_pow_right₀ (by norm_num) hr)
    (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)

namespace BoxFilling

/-- A local modification accompanied by a record of the erased bits is injective.
Summing over the auxiliary record bounds its multiplicity, including on zero-mass
configurations. -/
private theorem sum_reset {X Y : Type*} [Fintype X] [Fintype Y] (T : X → X) (bits : X → Y)
    (inj : Function.Injective fun x => (bits x, T x))
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x, w (T x) ≤ Fintype.card Y * ∑ x, w x := by
  let enc : X → Y × X := fun x => (bits x, T x)
  calc
    ∑ x, w (T x) = ∑ z ∈ univ.image enc, w z.2 :=
      (sum_image (f := fun z => w z.2) (g := enc) inj.injOn).symm
    _ ≤ ∑ z : Y × X, w z.2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hw z.2
    _ = _ := by simp [Fintype.sum_prod_type]

private abbrev State (V E : Type*) := (V → Bool) × (E → Bool) × Finset E

private abbrev Record (Λ : Finset V) (S : Finset E) :=
  (Λ → Bool) × (S → Bool × Bool)

variable [DecidableEq E]

private def record (S : Finset E) (x : State V E) : Record Λ S :=
  (fun i => x.1 i, fun e => (x.2.1 e, decide (e.val ∈ x.2.2)))

omit [Fintype E] in
private theorem record_card (S : Finset E) :
    (Fintype.card (Record Λ S) : ℝ) = 2 ^ Λ.card * 4 ^ S.card := by
  norm_num [Record, Fintype.card_fun, Fintype.card_prod]

variable (s : Bool) (σ : V → Bool)

/-- Keep the first replica fixed. Choose the second replica to give the requested
overlap, satisfy the first replica on each incident edge, then open every doubly
satisfied incident edge. -/
private def reset (x : State V E) : State V E :=
  let τ := fun i => if i ∈ Λ then σ i ^^ s else x.1 i
  let η := fun e => if e ∈ boxEdges G Λ then σ (G.src e) ^^ σ (G.dst e) else x.2.1 e
  let A := univ.filter fun e =>
    if e ∈ boxEdges G Λ then (τ (G.src e) ^^ τ (G.dst e)) = η e else e ∈ x.2.2
  (τ, η, A)

private theorem reset_site (x : State V E) (i : V) (hi : i ∉ Λ) :
    (reset G Λ s σ x).1 i = x.1 i := by
  simp [reset, hi]

private theorem reset_off (x : State V E) (e : E) (he : e ∉ boxEdges G Λ) :
    (reset G Λ s σ x).2.1 e = x.2.1 e ∧ (e ∈ (reset G Λ s σ x).2.2 ↔ e ∈ x.2.2) := by
  simp only [reset, mem_filter, mem_univ, ite_eq_right he, true_and, and_self, iff_self]

private theorem reset_filled (x : State V E) :
    BoxFilled G Λ s (fun i => σ i ^^ (reset G Λ s σ x).1 i) (reset G Λ s σ x).2.2 := by
  constructor
  · intro i hi
    simp [reset, hi]
  intro e he
  have hx (a b c d : Bool) : (c ^^ d) = (a ^^ b) ↔ (a ^^ c) = (b ^^ d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  simp only [reset, mem_filter, mem_univ, true_and, ite_eq_left he]
  exact hx _ _ _ _

private theorem reset_injective :
    Function.Injective fun x => (record Λ (boxEdges G Λ) x, reset G Λ s σ x) := by
  intro x y heq
  obtain ⟨hr, ht⟩ := Prod.mk.inj heq
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun e => ?_) (Finset.ext fun e => ?_))
  · by_cases hi : i ∈ Λ
    · exact congrArg (fun r => r.1 ⟨i, hi⟩) hr
    rw [← reset_site G Λ s σ x i hi, ← reset_site G Λ s σ y i hi, ht]
  · by_cases he : e ∈ boxEdges G Λ
    · exact congrArg (fun r => (r.2 ⟨e, he⟩).1) hr
    rw [← (reset_off G Λ s σ x e he).1, ← (reset_off G Λ s σ y e he).1, ht]
  · by_cases he : e ∈ boxEdges G Λ
    · have h : decide (e ∈ x.2.2) = decide (e ∈ y.2.2) :=
        congrArg (fun r => (r.2 ⟨e, he⟩).2) hr
      simpa using congrArg (· = true) h
    rw [← (reset_off G Λ s σ x e he).2, ← (reset_off G Λ s σ y e he).2, ht]


private theorem reset_τ (x : State V E) (e : E) (he : e ∉ boxEdges G Λ) :
    (x.1 (G.src e) ^^ x.1 (G.dst e)) =
    ((reset G Λ s σ x).1 (G.src e) ^^ (reset G Λ s σ x).1 (G.dst e)) := by
  rw [mem_boxEdges, not_or] at he
  rw [reset_site G Λ s σ x _ he.1, reset_site G Λ s σ x _ he.2]

variable (β : ℝ)

private def piece (x : State V E) (e : E) : ℝ :=
  let p := openProb G (fun _ => β) x.2.1 σ x.1 e
  if e ∈ x.2.2 then p else 1 - p

omit [DecidableEq V] [Fintype E] in
private theorem piece_range (hβ : 0 ≤ β) (x : State V E) (e : E) :
    0 ≤ piece G σ β x e ∧ piece G σ β x e ≤ 1 := by
  have hp : 0 ≤ openProb G (fun _ => β) x.2.1 σ x.1 e ∧
      openProb G (fun _ => β) x.2.1 σ x.1 e ≤ 1 := blue_range hβ _ _ _
  unfold piece
  dsimp only
  split
  · exact hp
  · exact ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩

private theorem reset_piece (hβ : 0 ≤ β) (x : State V E) (e : E) :
    (if e ∈ boxEdges G Λ then 1 - exp (-4 * β) else 1) * piece G σ β x e ≤
      piece G σ β (reset G Λ s σ x) e := by
  by_cases he : e ∈ boxEdges G Λ
  · rw [ite_eq_left he]
    have h : 0 ≤ 1 - exp (-4 * β) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    refine (mul_le_of_le_one_right h (piece_range G σ β hβ x e).2).trans ?_
    have hopen (p : Prop) [Decidable p] :
        1 - exp (-4 * β) ≤
        if p then (if p then 1 - exp (-4 * β) else 0)
        else 1 - (if p then 1 - exp (-4 * β) else 0) := by
      by_cases hp : p
      · simp [hp]
      · simp [hp, (exp_pos _).le]
    simp only [piece, openProb, blue, reset, mem_filter, mem_univ, true_and, ite_eq_left he]
    exact hopen _
  · obtain ⟨hη, hA⟩ := reset_off G Λ s σ x e he
    simp only [ite_eq_right he, one_mul, piece, openProb, hη, hA, ← reset_τ G Λ s σ x e he]
    exact le_rfl

private theorem reset_bonds (hβ : 0 ≤ β) (x : State V E) :
    (1 - exp (-4 * β)) ^ (boxEdges G Λ).card *
      (∏ e, piece G σ β x e) ≤ ∏ e, piece G σ β (reset G Λ s σ x) e := by
  have h : 0 ≤ 1 - exp (-4 * β) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hprod : (1 - exp (-4 * β)) ^ (boxEdges G Λ).card =
      ∏ e : E, if e ∈ boxEdges G Λ then 1 - exp (-4 * β) else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [hprod, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun e _ => mul_nonneg ?_ (piece_range G σ β hβ x e).1)
    (fun e _ => reset_piece G Λ s σ β hβ x e)
  split
  · exact h
  · exact zero_le_one

variable [Fintype V]

private def mass (x : State V E) : ℝ := annealedMass G β x.2.1 σ x.1 x.2.2

private theorem reset_mass (hβ : 0 ≤ β) (x : State V E) :
    (1 - exp (-4 * β)) ^ (boxEdges G Λ).card * mass G σ β x ≤
      exp (8 * β * (boxEdges G Λ).card) * mass G σ β (reset G Λ s σ x) := by
  have h := pairMass_le_of_eq_off G β hβ (boxEdges G Λ)
    x.2.1 (reset G Λ s σ x).2.1 σ x.1 σ (reset G Λ s σ x).1
    (fun e he => (reset_off G Λ s σ x e he).1.symm) (fun _ _ => rfl) (reset_τ G Λ s σ x)
  have hc : 0 ≤ 1 - exp (-4 * β) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  rw [mass, mass, annealedMass, annealedMass, mul_left_comm, ← mul_assoc (exp _)]
  exact mul_le_mul h (reset_bonds G Λ s σ β hβ x)
    (mul_nonneg (pow_nonneg hc _) (prod_nonneg fun e _ => (piece_range G σ β hβ x e).1))
    ((pairMass_nonneg G _ _ _ _).trans h)


private theorem fixed_replica (hβ : 0 < β)
    (f : (V → Bool) → (V → Bool) → (E → Bool) → Finset E → ℝ)
    (hf : ∀ σ τ η A, 0 ≤ f σ τ η A) (hext : BoxExterior G Λ f) :
    boxFillingFloor β Λ.card (boxEdges G Λ).card *
      (∑ x : State V E, mass G σ β x * f σ x.1 x.2.1 x.2.2) ≤
    ∑ x : State V E, if BoxFilled G Λ s (fun i => σ i ^^ x.1 i) x.2.2
      then mass G σ β x * f σ x.1 x.2.1 x.2.2 else 0 := by
  let w := fun x : State V E => if BoxFilled G Λ s (fun i => σ i ^^ x.1 i) x.2.2
    then mass G σ β x * f σ x.1 x.2.1 x.2.2 else 0
  have hw (x : State V E) : 0 ≤ w x := by
    unfold w
    split
    · exact mul_nonneg (annealedMass_nonneg G β hβ.le _ _ _ _) (hf ..)
    · exact le_rfl
  have hsum := sum_reset (reset G Λ s σ) (record Λ (boxEdges G Λ))
    (reset_injective G Λ s σ) w hw
  rw [record_card] at hsum
  have hd : 0 < exp (8 * β * (boxEdges G Λ).card) *
      ((2 : ℝ) ^ Λ.card * 4 ^ (boxEdges G Λ).card) :=
    mul_pos (exp_pos _) (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))
  rw [boxFillingFloor, div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm _ (exp _ * _), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (exp_pos _).le)
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro x _
  have htest := hext σ (reset G Λ s σ x).1 (reset G Λ s σ x).2.1 (reset G Λ s σ x).2.2
    σ x.1 x.2.1 x.2.2 (fun i hi => ⟨rfl, reset_site G Λ s σ x i hi⟩) (reset_off G Λ s σ x)
  unfold w
  rw [ite_eq_left (reset_filled G Λ s σ x), htest, ← mul_assoc, ← mul_assoc (exp _)]
  exact mul_le_mul_of_nonneg_right (reset_mass G Λ s σ β hβ.le x) (hf ..)

end BoxFilling

variable [Fintype V] [DecidableEq E]

/-- Finite CMR box filling with a uniform lower bound. Cancelling the common
factor for the fair signs gives the identical bound for normalized expectations.
Taking an exterior event as test yields the corresponding conditional estimate
whenever the event has positive probability. -/
theorem box_filling (G : Network V E) (β : ℝ) (hβ : 0 < β) (Λ : Finset V) (s : Bool)
    (f : (V → Bool) → (V → Bool) → (E → Bool) → Finset E → ℝ)
    (hf : ∀ σ τ η A, 0 ≤ f σ τ η A) (hext : BoxExterior G Λ f) :
    boxFillingFloor β Λ.card (boxEdges G Λ).card *
      (∑ σ, ∑ τ, ∑ η, ∑ A, annealedMass G β η σ τ A * f σ τ η A) ≤
    ∑ σ, ∑ τ, ∑ η, ∑ A, if BoxFilled G Λ s (fun i => σ i ^^ τ i) A
      then annealedMass G β η σ τ A * f σ τ η A else 0 := by
  rw [mul_sum]
  apply sum_le_sum
  intro σ _
  simpa only [BoxFilling.State, Fintype.sum_prod_type, BoxFilling.mass] using
    BoxFilling.fixed_replica G Λ s σ β hβ f hf hext

end StatMech.CMR
