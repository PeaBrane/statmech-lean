module

public import StatMech.FK.Gluing.Bound
public import StatMech.FK.Continuity.Boxes

/-!
# Free random-cluster laws on finite sets of vertices

Let `J` be couplings on all pairs of vertices of a set `V`. For a finite set `D` of vertices
`pr D 𝓔` is the probability of `𝓔` in the free law on `D`. The events are properties of finite sets
of pairs of vertices of `V`, so the same event can be used for different sets `D`.

* `pr_mul_le`: positive association.
* `pr_mono_set`: increasing events become more likely if `D` increases.
* `pr_map`: invariance under a map that preserves the couplings.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.FKDomain
open StatMech.Network

variable {V : Type*}

/-! ### Open connections -/

/-- The vertices `x` and `y` are joined by pairs in `ω` with both ends in `S`. -/
def Conn (S : Set V) (ω : Finset (Sym2 V)) : V → V → Prop :=
  Relation.ReflTransGen fun x y ↦ x ∈ S ∧ y ∈ S ∧ s(x, y) ∈ ω

section Conn
variable {S S' : Set V} {ω ω' : Finset (Sym2 V)} {x y z : V}

theorem Conn.symm (h : Conn S ω x y) : Conn S ω y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.2.1, h.1, Sym2.eq_swap ▸ h.2.2⟩ ih

theorem Conn.trans (h : Conn S ω x y) (h' : Conn S ω y z) : Conn S ω x z :=
  Relation.ReflTransGen.trans h h'

theorem Conn.mono (hS : S ⊆ S') (hω : ω ⊆ ω') (h : Conn S ω x y) : Conn S' ω' x y := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨hS h.1, hS h.2.1, hω h.2.2⟩

theorem Conn.mem (h : Conn S ω x y) (hx : x ∈ S) : y ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ h _ => exact h.2.1

theorem Conn.mem_left (h : Conn S ω x y) (hy : y ∈ S) : x ∈ S := h.symm.mem hy

/-- A set that no open pair leaves contains the whole cluster of each of its points. -/
theorem Conn.mem_of_closed {T : Set V} (h : Conn S ω x y) (hx : x ∈ T)
    (hT : ∀ a b, a ∈ T → a ∈ S → b ∈ S → s(a, b) ∈ ω → b ∈ T) : y ∈ T := by
  induction h with
  | refl => exact hx
  | tail _ h ih => exact hT _ _ ih h.1 h.2.1 h.2.2

/-- The cluster of `x` is joined by its own pairs. -/
theorem Conn.self (h : Conn S ω x y) : Conn {z | Conn S ω x z} ω x y := by
  induction h with
  | refl => exact .refl
  | tail h h' ih => exact ih.tail ⟨h, h.tail h', h'.2.2⟩

/-- Either a connection stays in `S'`, or it leaves `S'` in one step from a point that is joined to
`x` in `S'`. -/
theorem Conn.exists_exit (h : Conn S ω x y) (hx : x ∈ S') : Conn (S ∩ S') ω x y ∨
    ∃ a b, Conn (S ∩ S') ω x a ∧ a ∈ S' ∧ b ∈ S ∧ b ∉ S' ∧ s(a, b) ∈ ω := by
  induction h with
  | refl => exact .inl .refl
  | @tail a b h h' ih =>
    obtain ih | ih := ih
    · have ha : a ∈ S' := by
        rcases Relation.ReflTransGen.cases_tail ih with rfl | ⟨_, _, h''⟩
        exacts [hx, h''.2.1.2]
      by_cases hb : b ∈ S'
      · exact .inl (ih.tail ⟨⟨h'.1, ha⟩, ⟨h'.2.1, hb⟩, h'.2.2⟩)
      · exact .inr ⟨a, b, ih, ha, h'.2.1, hb, h'.2.2⟩
    · exact .inr ih

theorem monotone_conn : Monotone fun ω ↦ Conn S ω x y := fun _ _ h h' ↦ h'.mono subset_rfl h

end Conn

/-! ### The law on a finite set -/

/-- A configuration on `D` as a set of pairs of vertices. -/
def toPairs {D : Finset V} (A : Finset D.sym2) : Finset (Sym2 V) :=
  A.map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_toPairs {D : Finset V} {A : Finset D.sym2} {e : Sym2 V} :
    e ∈ toPairs A ↔ ∃ h : e ∈ D.sym2, (⟨e, h⟩ : D.sym2) ∈ A := by
  simp only [toPairs, mem_map, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right,
    exists_eq_right]

theorem toPairs_mono {D : Finset V} : Monotone (toPairs : Finset D.sym2 → _) := fun _ _ h ↦
  map_subset_map.mpr h

theorem ends_val {D : Finset V} (e : D.sym2) :
    s(((boxNet D).src e).val, ((boxNet D).dst e).val) = e.val := ends_eq _

theorem touch_toPairs {D : Finset V} {A : Finset D.sym2} {a b : D} :
    (boxNet D).Touch A a b ↔ s(a.val, b.val) ∈ toPairs A := by
  constructor
  · rintro ⟨e, he, h⟩
    have h' : s(a.val, b.val) = e.val := by
      rw [← ends_val e]
      obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := h
      · rw [h₁, h₂]
      · rw [h₁, h₂, Sym2.eq_swap]
    rw [h']
    exact mem_toPairs.mpr ⟨e.property, he⟩
  · intro h
    obtain ⟨he, hA⟩ := mem_toPairs.mp h
    refine ⟨_, hA, ?_⟩
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := Sym2.eq_iff.mp (ends_val ⟨s(a.val, b.val), he⟩)
    exacts [.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩, .inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩]

/-- The connections of the graph on `D` are the connections by pairs. Here `B` is the set of the
edges of `A` with both ends in `S`. -/
theorem linked_iff {D : Finset V} {A B : Finset D.sym2} {S : Set V}
    (hB : ∀ e, e ∈ B ↔ e ∈ A ∧ ((boxNet D).src e).val ∈ S ∧ ((boxNet D).dst e).val ∈ S) {x y : D} :
    (boxNet D).Linked B x y ↔ Conn S (toPairs A) x y := by
  have ht (a b : D) : (boxNet D).Touch B a b ↔
      a.val ∈ S ∧ b.val ∈ S ∧ s(a.val, b.val) ∈ toPairs A := by
    rw [← touch_toPairs]
    constructor
    · rintro ⟨e, he, h⟩
      obtain ⟨hA, h₁, h₂⟩ := (hB e).mp he
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
      exacts [⟨h₁, h₂, e, hA, .inl ⟨rfl, rfl⟩⟩, ⟨h₂, h₁, e, hA, .inr ⟨rfl, rfl⟩⟩]
    · rintro ⟨h₁, h₂, e, he, h⟩
      refine ⟨e, (hB e).mpr ⟨he, ?_⟩, h⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
      exacts [⟨h₁, h₂⟩, ⟨h₂, h₁⟩]
  constructor
  · intro h
    exact mem_of_linked (S := {z : D | Conn S (toPairs A) x z.val})
      (fun a b hab ha ↦ Relation.ReflTransGen.tail ha ((ht a b).mp hab)) h
      Relation.ReflTransGen.refl
  · intro h
    have key : ∀ z, Conn S (toPairs A) x z → ∃ hz : z ∈ D, (boxNet D).Linked B x ⟨z, hz⟩ := by
      intro z h
      induction h with
      | refl => exact ⟨x.property, rfl⟩
      | @tail a b _ h ih =>
        obtain ⟨ha, ih⟩ := ih
        have hb : b ∈ D := (mk_mem_sym2_iff.mp (mem_toPairs.mp h.2.2).1).2
        exact ⟨hb, ih.trans (Touch.linked ((ht ⟨a, ha⟩ ⟨b, hb⟩).mpr h))⟩
    exact (key y h).2

variable (J : Sym2 V → ℝ≥0) {q : ℝ} (hq : 1 ≤ q)

/-- The probability of an event in the free random-cluster law on `D`. -/
def pr (D : Finset V) (𝓔 : Finset (Sym2 V) → Prop) : ℝ :=
  chance (freeBox J q (zero_lt_one.trans_le hq) D) fun A ↦ 𝓔 (toPairs A)

variable {J hq} {D D' : Finset V} {𝓔 𝓕 : Finset (Sym2 V) → Prop}

theorem pr_nonneg : 0 ≤ pr J hq D 𝓔 := chance_nonneg _ _

theorem pr_le_one : pr J hq D 𝓔 ≤ 1 := chance_le_one _ _

theorem pr_not : pr J hq D (fun ω ↦ ¬ 𝓔 ω) = 1 - pr J hq D 𝓔 := chance_not _ _

theorem act_nonneg (J : Sym2 V → ℝ≥0) (e : Sym2 V) : 0 ≤ Real.exp (J e) - 1 :=
  sub_nonneg.mpr (Real.one_le_exp (J e).coe_nonneg)

/-- The configurations that can occur. -/
theorem pr_mono (h : ∀ ω : Finset (Sym2 V), (∀ e ∈ ω, e ∈ D.sym2 ∧ J e ≠ 0) → 𝓔 ω → 𝓕 ω) :
    pr J hq D 𝓔 ≤ pr J hq D 𝓕 := by
  refine chance_mono_of_mass _ fun A hA ↦ h _ fun e he ↦ ?_
  obtain ⟨h₁, h₂⟩ := mem_toPairs.mp he
  refine ⟨h₁, fun h₀ ↦ act_ne_zero _ hA h₂ ?_⟩
  rw [show J e = 0 from h₀, NNReal.coe_zero, Real.exp_zero, sub_self]

theorem pr_or_le : pr J hq D (fun ω ↦ 𝓔 ω ∨ 𝓕 ω) ≤ pr J hq D 𝓔 + pr J hq D 𝓕 := by
  rw [pr, pr, pr, chance_eq, chance_eq, chance_eq, ← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun A _ ↦ ?_) (Weight.pos _).le
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Weight.nonneg _ A)
  by_cases h₁ : 𝓔 (toPairs A) <;> by_cases h₂ : 𝓕 (toPairs A) <;> simp [h₁, h₂]

theorem pr_exists_le {ι : Type*} (s : Finset ι) (𝓕 : ι → Finset (Sym2 V) → Prop) :
    pr J hq D (fun ω ↦ ∃ i ∈ s, 𝓕 i ω) ≤ ∑ i ∈ s, pr J hq D (𝓕 i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, pr, chance_eq]
    simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    refine (pr_mono fun ω _ h ↦ ?_).trans (pr_or_le.trans (add_le_add_right ih _))
    obtain ⟨j, hj, h⟩ := h
    obtain rfl | hj := mem_insert.mp hj
    exacts [.inl h, .inr ⟨j, hj, h⟩]

/-- **Positive association.** -/
theorem pr_mul_le (h₁ : Monotone 𝓔) (h₂ : Monotone 𝓕) :
    pr J hq D 𝓔 * pr J hq D 𝓕 ≤ pr J hq D fun ω ↦ 𝓔 ω ∧ 𝓕 ω := by
  refine (Weight.expect_fkg _ ((boxNet D).fkMass_fkg (fun e ↦ act_nonneg J e) hq)
    (monotone_indicator fun A B h ↦ h₁ (toPairs_mono h))
    (monotone_indicator fun A B h ↦ h₂ (toPairs_mono h))).trans_eq ?_
  refine congrArg _ (funext fun A ↦ ?_)
  by_cases h₁ : 𝓔 (toPairs A) <;> by_cases h₂ : 𝓕 (toPairs A) <;> simp [h₁, h₂]

/-- The same for decreasing events. -/
theorem pr_not_mul_le (h₁ : Monotone 𝓔) (h₂ : Monotone 𝓕) :
    pr J hq D (fun ω ↦ ¬ 𝓔 ω) * pr J hq D (fun ω ↦ ¬ 𝓕 ω) ≤
      pr J hq D fun ω ↦ ¬ (𝓔 ω ∨ 𝓕 ω) := by
  have h := pr_mul_le (J := J) (hq := hq) (D := D) h₁ h₂
  have h' : pr J hq D (fun ω ↦ 𝓔 ω ∨ 𝓕 ω) + pr J hq D (fun ω ↦ 𝓔 ω ∧ 𝓕 ω) =
      pr J hq D 𝓔 + pr J hq D 𝓕 := by
    rw [pr, pr, pr, pr, chance_eq, chance_eq, chance_eq, chance_eq, ← add_div, ← add_div,
      ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun A _ ↦ ?_
    by_cases h₁ : 𝓔 (toPairs A) <;> by_cases h₂ : 𝓕 (toPairs A) <;> simp [h₁, h₂]
  rw [pr_not, pr_not, pr_not]
  nlinarith

/-! ### Comparison of different sets -/

theorem chance_act_congr {W E : Type*} [Fintype W] [Fintype E] {G : Network W E} {v w : E → ℝ}
    (h : v = w) (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) {q : ℝ} (hq : 0 < q)
    (P : Finset E → Prop) : chance (G.fk v hv q hq) P = chance (G.fk w hw q hq) P := by
  subst h
  rfl

/-- The activities on `D'` without the pairs that are not in the image of `D`. -/
def imageAct (J : Sym2 V → ℝ≥0) (σ : V ↪ V) (D D' : Finset V) (e : D'.sym2) : ℝ :=
  if ∃ e' ∈ D.sym2, Sym2.map σ e' = e.val then Real.exp (J e) - 1 else 0

theorem imageAct_nonneg (σ : V ↪ V) (e : D'.sym2) : 0 ≤ imageAct J σ D D' e := by
  rw [imageAct]
  split_ifs
  exacts [act_nonneg J e, le_rfl]

/-- The law on `D` as a law on `D'`, for a map from `D` to `D'` that preserves the couplings. -/
theorem pr_eq_image (σ : V ↪ V) (hσ : ∀ x ∈ D, σ x ∈ D') (hJ : ∀ x y, J s(σ x, σ y) = J s(x, y)) :
    pr J hq D (fun ω ↦ 𝓔 (ω.map σ.sym2Map)) =
      chance ((boxNet D').fk (imageAct J σ D D') (imageAct_nonneg σ) q (zero_lt_one.trans_le hq))
        fun A ↦ 𝓔 (toPairs A) := by
  have hmem (e : Sym2 V) (he : e ∈ D.sym2) : Sym2.map σ e ∈ D'.sym2 := by
    induction e with
    | _ x y =>
      rw [mk_mem_sym2_iff] at he
      exact mk_mem_sym2_iff.mpr ⟨hσ x he.1, hσ y he.2⟩
  have hJ' (e : Sym2 V) : J (Sym2.map σ e) = J e := by
    induction e with
    | _ x y => exact hJ x y
  let i (e : D.sym2) : D'.sym2 := ⟨Sym2.map σ e.val, hmem e e.property⟩
  have hi : Function.Injective i := fun e e' h ↦
    Subtype.ext (Sym2.map.injective σ.injective (congrArg Subtype.val h))
  have hL : Lumps (boxNet D) (boxNet D') (fun x ↦ ⟨σ x.val, hσ x x.property⟩)
      fun e ↦ some (i e) := by
    refine ⟨fun x y h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h)),
      fun e he ↦ absurd he (by simp), fun e e' he ↦ ?_⟩
    obtain rfl := Option.some.inj he
    have h₁ : s(((boxNet D).src e).val, ((boxNet D).dst e).val) = e.val := ends_eq _
    have h₂ : s(((boxNet D').src (i e)).val, ((boxNet D').dst (i e)).val) = (i e).val := ends_eq _
    have h₃ : (i e).val = s(σ ((boxNet D).src e).val, σ ((boxNet D).dst e).val) := by
      change Sym2.map σ e.val = _
      conv_lhs => rw [← h₁]
      rfl
    obtain ⟨h₄, h₅⟩ | ⟨h₄, h₅⟩ := Sym2.eq_iff.mp (h₃.symm.trans h₂.symm)
    exacts [.inl ⟨Subtype.ext h₄, Subtype.ext h₅⟩, .inr ⟨Subtype.ext h₄, Subtype.ext h₅⟩]
  have hA (A : Finset D.sym2) :
      (toPairs A).map σ.sym2Map = toPairs (lump (fun e ↦ some (i e)) A) := by
    ext e
    simp only [mem_map, mem_toPairs, mem_lump]
    constructor
    · rintro ⟨e', ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hmem e' h₁, ⟨e', h₁⟩, h₂, rfl⟩
    · rintro ⟨h₁, e', h₂, h₃⟩
      exact ⟨e'.val, ⟨e'.property, h₂⟩, congrArg Subtype.val (Option.some.inj h₃)⟩
  have h := hL.chance_eq (fun e : D.sym2 ↦ act_nonneg J e) (zero_lt_one.trans_le hq)
    fun A ↦ 𝓔 (toPairs A)
  simp only [← hA] at h
  refine h.trans (chance_act_congr (funext fun e' ↦ ?_) _ _ _ _)
  rw [imageAct]
  by_cases he : ∃ e ∈ D.sym2, Sym2.map σ e = e'.val
  · rw [ite_eq_left he]
    obtain ⟨e, h₁, h₂⟩ := he
    have h₃ : i ⟨e, h₁⟩ = e' := Subtype.ext h₂
    rw [lumpAct_exp (g := fun e : D.sym2 ↦ (J e : ℝ)) {⟨e, h₁⟩} fun f ↦ ?_, sum_singleton, ← h₂,
      hJ']
    rw [mem_singleton, Option.some.injEq, ← h₃]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ hi h⟩
  · rw [ite_eq_right he, lumpAct_exp (g := fun e : D.sym2 ↦ (J e : ℝ)) ∅ fun f ↦ ?_, sum_empty,
      Real.exp_zero, sub_self]
    exact ⟨fun h ↦ absurd h (notMem_empty f), fun h ↦ absurd ⟨f.val, f.property,
      congrArg Subtype.val (Option.some.inj h)⟩ he⟩

/-- **Invariance** under a map that preserves the couplings. -/
theorem pr_map (σ : V ↪ V) (hJ : ∀ x y, J s(σ x, σ y) = J s(x, y)) :
    pr J hq (D.map σ) 𝓔 = pr J hq D fun ω ↦ 𝓔 (ω.map σ.sym2Map) := by
  rw [pr_eq_image (D' := D.map σ) σ (fun x hx ↦ mem_map_of_mem σ hx) hJ]
  refine chance_act_congr (funext fun e ↦ ?_) _ _ _ _
  refine (ite_eq_left ?_).symm
  obtain ⟨e, he⟩ := e
  induction e with
  | _ x y =>
    obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.mp he
    obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
    exact ⟨s(x, y), mk_mem_sym2_iff.mpr ⟨hx', hy'⟩, rfl⟩

theorem map_refl_sym2 (ω : Finset (Sym2 V)) :
    ω.map (Function.Embedding.refl V).sym2Map = ω := by
  ext e
  simp [Function.Embedding.sym2Map]

/-- The law on `D` as a law on a larger set, with activity zero outside `D`. -/
theorem pr_eq_of_subset (h : D ⊆ D') : pr J hq D 𝓔 =
    chance ((boxNet D').fk (imageAct J (.refl V) D D') (imageAct_nonneg _) q
      (zero_lt_one.trans_le hq)) fun A ↦ 𝓔 (toPairs A) := by
  rw [← pr_eq_image (hq := hq) (.refl V) (fun x hx ↦ h hx) fun _ _ ↦ rfl]
  simp only [map_refl_sym2]

theorem imageAct_le (σ : V ↪ V) : imageAct J σ D D' ≤
    fun e : D'.sym2 ↦ Real.exp (J e) - 1 := fun e ↦ by
  rw [imageAct]
  split_ifs
  exacts [le_rfl, act_nonneg J e]

/-- **Increasing events become more likely if the set increases.** -/
theorem pr_mono_set (h : D ⊆ D') (h𝓔 : Monotone 𝓔) : pr J hq D 𝓔 ≤ pr J hq D' 𝓔 := by
  rw [pr_eq_of_subset h]
  exact chance_fk_mono _ _ (imageAct_le _) hq fun A B h ↦ h𝓔 (toPairs_mono h)

end StatMech.FKDomain
