module

public import StatMech.Potts.Association
public import StatMech.FK.DualWeight

/-!
# Comparison of random-cluster laws on two finite networks

A map of vertices that respects the edges orders the two laws. This covers enlarging a free
network, wiring a set of vertices, and forgetting edges whose endpoints become identified.
All activities are equal to one constant. The cluster weight is any real number at least one.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Volume

section Count
variable {V V' E E' : Type*} [Fintype V] [Fintype V'] (G : Network V E) (H : Network V' E')

/-- Supermodularity of the number of components across a map of vertices. The edges in `C`
are open on the left and become connected on the right; those in `D` are open on the right
or are images of edges open on the left. -/
theorem count_hom (f : V → V') {A C : Finset E} {B D : Finset E'}
    (hC : ∀ e ∈ C, e ∈ A ∧ H.Linked B (f (G.src e)) (f (G.dst e)))
    (hD : ∀ e ∈ D, e ∈ B ∨ ∃ a ∈ A, f (G.src a) = H.src e ∧ f (G.dst a) = H.dst e) :
    G.count A + H.count B ≤ G.count C + H.count D := by
  -- Count binary colorings, subtracting the pullback of the right one from the left one.
  let S := {σ : V → Fin 2 // G.Compatible A σ}
  let T := {τ : V' → Fin 2 // H.Compatible B τ}
  let diff : S × T → {σ : V → Fin 2 // G.Compatible C σ} := fun p ↦
    ⟨p.1.val - p.2.val ∘ f, fun e he ↦ by
      obtain ⟨ha, hb⟩ := hC e he
      exact congrArg₂ (· - ·) (p.1.property e ha) (H.eq_of_compatible B p.2.property hb)⟩
  have same (p r : S × T) (h : diff p = diff r) :
      p.1.val - r.1.val = p.2.val ∘ f - r.2.val ∘ f :=
    sub_eq_sub_iff_sub_eq_sub.mp (congrArg Subtype.val h)
  let : Nonempty (S × T) := ⟨⟨⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩, ⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩⟩⟩
  let rep := Function.invFun diff
  have hrep (p : S × T) : diff p = diff (rep (diff p)) := (Function.invFun_eq ⟨p, rfl⟩).symm
  let encode : S × T → {σ : V → Fin 2 // G.Compatible C σ} ×
      {τ : V' → Fin 2 // H.Compatible D τ} := fun p ↦
    ⟨diff p, ⟨p.2.val - (rep (diff p)).2.val, fun e he ↦ by
      rcases hD e he with hb | ⟨a, ha, hs, hd⟩
      · exact congrArg₂ (· - ·) (p.2.property e hb) ((rep (diff p)).2.property e hb)
      · rw [← hs, ← hd]
        have h := same p _ (hrep p)
        have h₁ := congrFun h (G.src a)
        have h₂ := congrFun h (G.dst a)
        simp only [Pi.sub_apply, Function.comp_apply] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]
        exact congrArg₂ (· - ·) (p.1.property a ha) ((rep (diff p)).1.property a ha)⟩⟩
  have hinj : Function.Injective encode := by
    intro p r h
    have hd : diff p = diff r := congrArg Prod.fst h
    have ht : p.2.val - (rep (diff p)).2.val = r.2.val - (rep (diff r)).2.val :=
      congrArg (fun s ↦ s.2.val) h
    rw [hd] at ht
    have h₂ := sub_left_inj.mp ht
    have h₁ : p.1.val - p.2.val ∘ f = r.1.val - r.2.val ∘ f := congrArg Subtype.val hd
    rw [h₂] at h₁
    exact Prod.ext (Subtype.ext (sub_left_inj.mp h₁)) (Subtype.ext h₂)
  have h := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_prod, S, T, Network.count_compatible, Fintype.card_fin, ← pow_add,
    Nat.pow_le_pow_iff_right (show 1 < 2 by decide)] using h

variable {G H}

omit [Fintype V] [Fintype V'] in
/-- Open connections survive a map of vertices whose edges stay connected. -/
theorem linked_map (f : V → V') {A : Finset E} {B : Finset E'}
    (h : ∀ e ∈ A, H.Linked B (f (G.src e)) (f (G.dst e))) {x y : V} (hxy : G.Linked A x y) :
    H.Linked B (f x) (f y) :=
  G.eq_of_compatible A (σ := H.block B ∘ f) h hxy

/-- Identifying vertices does not increase the number of components. -/
theorem count_le_of_surjective (f : V → V') (hf : Function.Surjective f) {A : Finset E}
    {B : Finset E'} (h : ∀ e ∈ A, H.Linked B (f (G.src e)) (f (G.dst e))) :
    H.count B ≤ G.count A := by
  let g : G.Cluster A → H.Cluster B := Quotient.lift (H.block B ∘ f) fun _ _ hxy ↦
    linked_map f h (Quotient.sound hxy)
  refine Fintype.card_le_of_surjective g fun c ↦ ?_
  induction c using Quotient.inductionOn with
  | _ y =>
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨G.block A x, rfl⟩

end Count

section Push
variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

/-- Image of a finite law under an injective map. -/
def push (j : Ω ↪ Γ) (μ : Weight Ω) : Weight Γ where
  mass := Function.extend j μ.mass 0
  nonneg y := by
    by_cases h : ∃ x, j x = y
    · obtain ⟨x, rfl⟩ := h
      rw [j.injective.extend_apply]
      exact μ.nonneg x
    · exact (Function.extend_apply' μ.mass (0 : Γ → ℝ) y h).ge
  pos := by
    refine μ.pos.trans_eq (Fintype.sum_of_injective j j.injective μ.mass
      (Function.extend j μ.mass 0) (fun y hy ↦ ?_) fun x ↦ ?_)
    · exact Function.extend_apply' μ.mass (0 : Γ → ℝ) y hy
    · exact (j.injective.extend_apply μ.mass (0 : Γ → ℝ) x).symm

theorem push_mass (j : Ω ↪ Γ) (μ : Weight Ω) (x : Ω) : (push j μ).mass (j x) = μ.mass x :=
  j.injective.extend_apply _ _ x

theorem push_mass_out (j : Ω ↪ Γ) (μ : Weight Ω) {y : Γ} (h : ¬∃ x, j x = y) :
    (push j μ).mass y = 0 :=
  Function.extend_apply' _ _ _ h

theorem expect_push (j : Ω ↪ Γ) (μ : Weight Ω) (f : Γ → ℝ) :
    (push j μ).expect f = μ.expect fun x ↦ f (j x) := by
  have hs (f : Γ → ℝ) : ∑ x, μ.mass x * f (j x) = ∑ y, (push j μ).mass y * f y :=
    Fintype.sum_of_injective j j.injective _ _
      (fun y hy ↦ mul_eq_zero_of_left (push_mass_out j μ hy) _) fun x ↦ by rw [push_mass]
  have ht : (push j μ).total = μ.total := by simpa [Weight.total] using (hs fun _ ↦ 1).symm
  simp only [Weight.expect, smul_eq_mul, hs, ht]

/-- Holley's comparison when the lower law lives on a subset of the lattice. -/
theorem expect_le_of_push [DistribLattice Γ] [OrderBot Γ] (j : Ω ↪ Γ) (μ : Weight Ω)
    (ν : Weight Γ) (h : ∀ x y, ∃ z, j z = j x ⊓ y ∧
      μ.mass x * ν.mass y ≤ μ.mass z * ν.mass (j x ⊔ y)) {f : Γ → ℝ} (hf : Monotone f) :
    μ.expect (fun x ↦ f (j x)) ≤ ν.expect f := by
  rw [← expect_push]
  refine Weight.expect_holley _ _ (fun a b ↦ ?_) hf
  by_cases ha : ∃ x, j x = a
  · obtain ⟨x, rfl⟩ := ha
    obtain ⟨z, hz, hm⟩ := h x b
    rwa [← hz, push_mass, push_mass]
  · rw [push_mass_out j μ ha, zero_mul]
    exact mul_nonneg ((push j μ).nonneg _) (ν.nonneg _)

/-- Holley's comparison when the upper law lives on a subset of the lattice. -/
theorem expect_le_push [DistribLattice Γ] [OrderBot Γ] (j : Ω ↪ Γ) (μ : Weight Γ)
    (ν : Weight Ω) (h : ∀ x y, ∃ z, j z = x ⊔ j y ∧
      μ.mass x * ν.mass y ≤ μ.mass (x ⊓ j y) * ν.mass z) {f : Γ → ℝ} (hf : Monotone f) :
    μ.expect f ≤ ν.expect fun y ↦ f (j y) := by
  rw [← expect_push]
  refine Weight.expect_holley _ _ (fun a b ↦ ?_) hf
  by_cases hb : ∃ y, j y = b
  · obtain ⟨y, rfl⟩ := hb
    obtain ⟨z, hz, hm⟩ := h a y
    rwa [← hz, push_mass, push_mass]
  · rw [push_mass_out j ν hb, mul_zero]
    exact mul_nonneg (μ.nonneg _) ((push j ν).nonneg _)

end Push

section FK
variable {V V' E E' : Type*} [Fintype V] [Fintype V'] [Fintype E] [Fintype E']
  {G : Network V E} {H : Network V' E'} {t q : ℝ}

omit [Fintype E] in
theorem fkMass_const (G : Network V E) (t q : ℝ) (A : Finset E) :
    G.fkMass (fun _ ↦ t) q A = t ^ #A * q ^ G.count A := by
  simp [Network.fkMass, Network.bondMass]

private theorem mass_mul_le (ht : 0 ≤ t) (hq : 1 ≤ q) {a b c d k l m n : ℕ} (h : a + b = c + d)
    (hk : k + l ≤ m + n) :
    t ^ a * q ^ k * (t ^ b * q ^ l) ≤ t ^ c * q ^ m * (t ^ d * q ^ n) := by
  rw [mul_mul_mul_comm, mul_mul_mul_comm (t ^ c), ← pow_add, ← pow_add, ← pow_add, ← pow_add, h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hk) (pow_nonneg ht _)

/-- A map of networks, injective on edges, sends open edges to a stochastically smaller set
than the random-cluster law of the target. It need not be injective on vertices. -/
theorem fk_le_of_hom (f : V → V') (i : E ↪ E') (hs : ∀ e, H.src (i e) = f (G.src e))
    (hd : ∀ e, H.dst (i e) = f (G.dst e)) (ht : 0 ≤ t) (hq : 1 ≤ q)
    {g : Finset E' → ℝ} (hg : Monotone g) :
    (G.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)).expect (fun A ↦ g (A.map i)) ≤
      (H.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)).expect g := by
  refine expect_le_of_push (Finset.mapEmbedding i).toEmbedding _ _ (fun A B ↦ ?_) hg
  refine ⟨A.filter fun e ↦ i e ∈ B, ?_, ?_⟩
  · change (A.filter fun e ↦ i e ∈ B).map i = A.map i ∩ B
    ext e
    simp only [mem_map, mem_filter, mem_inter]
    constructor
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hb⟩
    · rintro ⟨⟨a, ha, rfl⟩, hb⟩
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
  change G.fkMass _ q A * H.fkMass _ q B ≤ G.fkMass _ q _ * H.fkMass _ q (A.map i ∪ B)
  simp only [fkMass_const]
  refine mass_mul_le ht hq ?_ (count_hom G H f (fun e he ↦ ?_) fun e he ↦ ?_)
  · have h : A.map i ∩ B = (A.filter fun e ↦ i e ∈ B).map i := by
      ext e
      simp only [mem_map, mem_filter, mem_inter]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hb⟩
        exact ⟨a, ⟨ha, hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, hb⟩
    rw [← card_map i (s := A), ← card_union_add_card_inter, h, card_map, add_comm]
  · obtain ⟨ha, hb⟩ := mem_filter.mp he
    refine ⟨ha, ?_⟩
    rw [← hs, ← hd]
    exact H.edge_linked B hb
  · rcases mem_union.mp he with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp h
      exact .inr ⟨a, ha, (hs a).symm, (hd a).symm⟩
    · exact .inl h

/-- Identify vertices so that every edge outside the image of `i` becomes a loop. The open
edges in that image are stochastically smaller than the random-cluster law after identification.
This is the comparison of a wired law with the wired law of a smaller set. -/
theorem fk_le_of_contract (f : V → V') (i : E' ↪ E) (hs : ∀ e, f (G.src (i e)) = H.src e)
    (hd : ∀ e, f (G.dst (i e)) = H.dst e)
    (hc : ∀ e, e ∉ Set.range i → f (G.src e) = f (G.dst e)) (ht : 0 ≤ t) (hq : 1 ≤ q)
    {g : Finset E' → ℝ} (hg : Monotone g) :
    (G.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)).expect
        (fun A ↦ g (A.preimage i i.injective.injOn)) ≤
      (H.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)).expect g := by
  -- Open all edges outside the image of `i` in the upper law.
  let R : Finset E := univ.filter fun e ↦ e ∉ Set.range i
  have hdis (B : Finset E') : Disjoint (B.map i) R := by
    refine Finset.disjoint_left.mpr fun e he hr ↦ ?_
    obtain ⟨b, _, rfl⟩ := mem_map.mp he
    exact (mem_filter.mp hr).2 ⟨b, rfl⟩
  have hpre (B : Finset E') : (B.map i ∪ R).preimage i i.injective.injOn = B := by
    ext e
    simp only [mem_preimage, mem_union, mem_map', R, mem_filter, mem_univ, true_and,
      Set.mem_range_self, not_true, or_false]
  let j : Finset E' ↪ Finset E := ⟨fun B ↦ B.map i ∪ R, fun B C h ↦ by
    rw [← hpre B, ← hpre C]
    exact congrArg (fun A : Finset E ↦ A.preimage i i.injective.injOn) h⟩
  have hj (B : Finset E') : j B = B.map i ∪ R := rfl
  have key := expect_le_push j (G.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq))
    (H.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)) (fun A B ↦ ?_)
    (f := fun A ↦ g (A.preimage i i.injective.injOn))
    (fun A B h ↦ hg fun e he ↦ mem_preimage.mpr (h (mem_preimage.mp he)))
  · simpa only [hj, hpre] using key
  have hz : j (A.preimage i i.injective.injOn ∪ B) = A ∪ j B := by
    ext e
    by_cases h : e ∈ Set.range i
    · obtain ⟨b, rfl⟩ := h
      simp [hj, R]
    · have hr : e ∈ R := by simpa [R] using h
      simp [hj, hr]
  refine ⟨_, hz, ?_⟩
  change G.fkMass _ q A * H.fkMass _ q B ≤ G.fkMass _ q (A ∩ j B) * H.fkMass _ q _
  simp only [fkMass_const]
  refine mass_mul_le ht hq ?_ (count_hom G H f (fun e he ↦ ?_) fun e he ↦ ?_)
  · have h (B : Finset E') : #(j B) = #B + #R := by
      rw [hj, card_union_of_disjoint (hdis B), card_map]
    have hu := card_union_add_card_inter A (j B)
    rw [← hz, h, h] at hu
    omega
  · obtain ⟨ha, hb⟩ := mem_inter.mp he
    refine ⟨ha, ?_⟩
    by_cases h : e ∈ Set.range i
    · obtain ⟨b, rfl⟩ := h
      rw [hs, hd]
      refine H.edge_linked B ?_
      simpa [hj, R] using hb
    · exact congrArg (H.block B) (hc e h)
  · rcases mem_union.mp he with h | h
    · exact .inr ⟨i e, mem_preimage.mp h, hs e, hd e⟩
    · exact .inl h

/-- An event forced by the left configuration, for an increasing event on the right. -/
theorem event_le_of_hom (f : V → V') (i : E ↪ E') (hs : ∀ e, H.src (i e) = f (G.src e))
    (hd : ∀ e, H.dst (i e) = f (G.dst e)) (ht : 0 ≤ t) (hq : 1 ≤ q)
    {P : Finset E → Prop} {Q : Finset E' → Prop} [DecidablePred P] [DecidablePred Q]
    (hQ : Monotone Q) (h : ∀ A, P A → Q (A.map i)) :
    (G.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)).expect
        (fun A ↦ if P A then (1 : ℝ) else 0) ≤
      (H.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)).expect
        (fun B ↦ if Q B then (1 : ℝ) else 0) := by
  refine (Weight.expect_mono _ fun A ↦ ?_).trans (fk_le_of_hom f i hs hd ht hq
    (g := fun B ↦ if Q B then (1 : ℝ) else 0) fun A B hab ↦ ?_)
  · by_cases hp : P A
    · simp [hp, h A hp]
    · rw [ite_eq_right hp]
      split <;> simp
  · by_cases hp : Q A
    · simp [hp, hQ hab hp]
    · simp only [ite_eq_right hp]
      split <;> simp

theorem event_le_of_contract (f : V → V') (i : E' ↪ E) (hs : ∀ e, f (G.src (i e)) = H.src e)
    (hd : ∀ e, f (G.dst (i e)) = H.dst e)
    (hc : ∀ e, e ∉ Set.range i → f (G.src e) = f (G.dst e)) (ht : 0 ≤ t) (hq : 1 ≤ q)
    {P : Finset E → Prop} {Q : Finset E' → Prop} [DecidablePred P] [DecidablePred Q]
    (hQ : Monotone Q) (h : ∀ A, P A → Q (A.preimage i i.injective.injOn)) :
    (G.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)).expect
        (fun A ↦ if P A then (1 : ℝ) else 0) ≤
      (H.fk (fun _ ↦ t) (fun _ ↦ ht) q (zero_lt_one.trans_le hq)).expect
        (fun B ↦ if Q B then (1 : ℝ) else 0) := by
  refine (Weight.expect_mono _ fun A ↦ ?_).trans (fk_le_of_contract f i hs hd hc ht hq
    (g := fun B ↦ if Q B then (1 : ℝ) else 0) fun A B hab ↦ ?_)
  · by_cases hp : P A
    · simp [hp, h A hp]
    · rw [ite_eq_right hp]
      split <;> simp
  · by_cases hp : Q A
    · simp [hp, hQ hab hp]
    · simp only [ite_eq_right hp]
      split <;> simp

end FK

section Events

theorem indicator_monotone {Γ : Type*} [Preorder Γ] {P : Γ → Prop} [DecidablePred P]
    (h : Monotone P) : Monotone fun x ↦ if P x then (1 : ℝ) else 0 := by
  intro x y hxy
  by_cases hp : P x
  · simp [hp, h hxy hp]
  · simp only [ite_eq_right hp]
    split <;> simp

variable {Ω : Type*} [Fintype Ω] (μ : Weight Ω)

theorem prob_nonneg (P : Ω → Prop) [DecidablePred P] :
    0 ≤ μ.expect fun x ↦ if P x then (1 : ℝ) else 0 := by
  rw [← μ.expect_const (0 : ℝ)]
  exact μ.expect_mono fun _ ↦ by split <;> simp

theorem prob_le_one (P : Ω → Prop) [DecidablePred P] :
    (μ.expect fun x ↦ if P x then (1 : ℝ) else 0) ≤ 1 := by
  rw [← μ.expect_const (1 : ℝ)]
  exact μ.expect_mono fun _ ↦ by split <;> simp

theorem prob_mono {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x → Q x) :
    (μ.expect fun x ↦ if P x then (1 : ℝ) else 0) ≤
      μ.expect fun x ↦ if Q x then (1 : ℝ) else 0 :=
  μ.expect_mono fun x ↦ by
    by_cases hp : P x
    · simp [hp, h x hp]
    · rw [ite_eq_right hp]
      split <;> simp

end Events

end StatMech.Cubic.Volume
