module

public import StatMech.FK.Separation.Induction
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Wired vertices as the limit of an external field

A large field on the vertices of `T` joins their clusters to the ghost. In the limit the clusters
that meet `T` count as one, as if `T` were wired. Two more isolated vertices of weight one make
the event `D` certain, and the inequality with a field then compares free and wired connections.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace StatMech.Network

variable {V V' E : Type*} {G : Network V E} {G' : Network V' E} {A : Finset E}

/-- A map of the vertices that respects the ends of the edges maps clusters into clusters. -/
theorem linked_map {f : V → V'} (hs : ∀ e, G'.src e = f (G.src e))
    (hd : ∀ e, G'.dst e = f (G.dst e)) {x y : V} (h : G.Linked A x y) :
    G'.Linked A (f x) (f y) :=
  G.eq_of_compatible A (σ := fun x ↦ G'.block A (f x)) (fun e he ↦ by
    have := G'.edge_linked A he
    rw [hs, hd] at this
    exact this) h

variable (G A) in
theorem mem_clusters [Fintype V] {K : Finset V} : K ∈ G.clusters A ↔ ∃ x, G.cluster A x = K := by
  simp [clusters]

/-! ## Two more vertices -/

/-- The graph with two more isolated vertices. -/
def addTwo (G : Network V E) : Network (V ⊕ Bool) E where
  src e := .inl (G.src e)
  dst e := .inl (G.dst e)

variable [Fintype V]

theorem cluster_addTwo_inl (x : V) :
    G.addTwo.cluster A (.inl x) = (G.cluster A x).map .inl := by
  have hG : ∀ y, G.addTwo.Linked A (.inl x) y → Sum.map (G.block A) id y = .inl (G.block A x) :=
    fun y h ↦ (G.addTwo.eq_of_compatible A (σ := Sum.map (G.block A) id)
      (fun e he ↦ congrArg Sum.inl (G.edge_linked A he)) h).symm
  ext y
  rw [mem_cluster, Finset.mem_map]
  constructor
  · intro h
    rcases y with y | b
    · exact ⟨y, mem_cluster.mpr (Sum.inl.inj (hG _ h)).symm, rfl⟩
    · exact absurd (hG _ h) (by simp)
  · rintro ⟨y, hy, rfl⟩
    exact linked_map (fun _ ↦ rfl) (fun _ ↦ rfl) (mem_cluster.mp hy)

theorem cluster_addTwo_inr (b : Bool) : G.addTwo.cluster A (.inr b) = {.inr b} := by
  ext y
  rw [mem_cluster, mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h' := G.addTwo.eq_of_compatible A (σ := Sum.map (G.block A) id)
    (fun e he ↦ congrArg Sum.inl (G.edge_linked A he)) h
  rcases y with y | c
  · exact absurd h' (by simp)
  · exact congrArg Sum.inr (Sum.inr.inj h').symm

theorem clusters_addTwo : G.addTwo.clusters A =
    insert {.inr false} (insert {.inr true} ((G.clusters A).image fun K ↦ K.map .inl)) := by
  ext K
  simp only [mem_insert, mem_image]
  constructor
  · intro hK
    obtain ⟨x | b, rfl⟩ := (mem_clusters _ _).mp hK
    · exact .inr (.inr ⟨_, (G.isCells A).mem x, (cluster_addTwo_inl x).symm⟩)
    · rw [cluster_addTwo_inr]
      cases b
      · exact .inl rfl
      · exact .inr (.inl rfl)
  · rintro (rfl | rfl | ⟨L, hL, rfl⟩)
    · exact cluster_addTwo_inr (G := G) (A := A) false ▸ (G.addTwo.isCells A).mem _
    · exact cluster_addTwo_inr (G := G) (A := A) true ▸ (G.addTwo.isCells A).mem _
    · obtain ⟨x, rfl⟩ := (mem_clusters _ _).mp hL
      exact cluster_addTwo_inl (G := G) (A := A) x ▸ (G.addTwo.isCells A).mem _

theorem prod_addTwo (g : Finset (V ⊕ Bool) → ℝ) : ∏ K ∈ G.addTwo.clusters A, g K =
    g {.inr false} * (g {.inr true} * ∏ K ∈ G.clusters A, g (K.map .inl)) := by
  have hne : ∀ b, ({.inr b} : Finset (V ⊕ Bool)) ∉
      (G.clusters A).image fun K ↦ K.map .inl := by
    intro b hb
    obtain ⟨K, -, hK⟩ := mem_image.mp hb
    have : (.inr b : V ⊕ Bool) ∈ K.map .inl := hK ▸ mem_singleton_self _
    simp at this
  rw [clusters_addTwo, prod_insert, prod_insert (hne true),
    prod_image fun K _ L _ h ↦ Finset.map_injective _ h]
  rw [mem_insert, not_or]
  exact ⟨by simp, hne false⟩

/-! ## Wired vertices -/

/-- The set `K` meets `T`. -/
def Meets (T : Set V) (K : Finset V) : Prop := ∃ x ∈ K, x ∈ T

variable (G) in
omit [Fintype V] in
/-- The network in which all vertices of `T` are identified. They become the vertex `none`. -/
def wireSet (T : Set V) : Network (Option {x // x ∉ T}) E where
  src e := if h : G.src e ∈ T then none else some ⟨G.src e, h⟩
  dst e := if h : G.dst e ∈ T then none else some ⟨G.dst e, h⟩

/-- The clusters of the wired graph are those that do not meet `T`, and one more. -/
theorem count_wireSet (T : Set V) (A : Finset E) :
    (G.wireSet T).count A = #{K ∈ G.clusters A | ¬ Meets T K} + 1 := by
  let π : V → Option {x // x ∉ T} := fun x ↦ if h : x ∈ T then none else some ⟨x, h⟩
  let ι : Finset V → Finset (Option {x // x ∉ T}) := fun K ↦
    univ.filter fun o ↦ ∃ y ∈ K, π y = o ∧ y ∉ T
  have hπ : ∀ {x} (h : x ∉ T), π x = some ⟨x, h⟩ := fun h ↦ dite_eq_right h
  have hπ' : ∀ {x}, x ∈ T → π x = none := fun h ↦ dite_eq_left h
  have hι : ∀ {K x} (h : x ∉ T), some ⟨x, h⟩ ∈ ι K ↔ x ∈ K := by
    intro K x h
    rw [mem_filter]
    constructor
    · rintro ⟨-, y, hy, hxy, hyT⟩
      rw [hπ hyT, Option.some.injEq, Subtype.mk.injEq] at hxy
      exact hxy ▸ hy
    · exact fun hx ↦ ⟨mem_univ _, x, hx, hπ h, h⟩
  have hnone : ∀ K, none ∉ ι K := by
    intro K h
    obtain ⟨y, -, hy, hyT⟩ := (mem_filter.mp h).2
    rw [hπ hyT] at hy
    exact absurd hy (by simp)
  have hmap : ∀ {x y}, G.Linked A x y → (G.wireSet T).Linked A (π x) (π y) := fun h ↦
    linked_map (f := π) (fun _ ↦ rfl) (fun _ ↦ rfl) h
  -- A cluster that does not meet `T` stays a cluster.
  have hfree : ∀ {x} (h : x ∉ T), ¬ Meets T (G.cluster A x) →
      (G.wireSet T).cluster A (some ⟨x, h⟩) = ι (G.cluster A x) := by
    intro x h hx
    have hK : ∀ z, some z ∈ ι (G.cluster A x) ↔ z.val ∈ G.cluster A x := fun z ↦ hι z.property
    have hπK : ∀ z, π z ∈ ι (G.cluster A x) ↔ z ∈ G.cluster A x := by
      intro z
      by_cases hz : z ∈ T
      · rw [hπ' hz]
        exact ⟨fun h ↦ absurd h (hnone _), fun h ↦ absurd ⟨z, h, hz⟩ hx⟩
      · rw [hπ hz, hι hz]
    ext o
    rw [mem_cluster]
    constructor
    · intro ho
      have := (G.wireSet T).eq_of_compatible A (σ := fun o ↦ o ∈ ι (G.cluster A x))
        (fun e he ↦ propext ?_) ho
      · exact this.mp ((hι h).mpr ((G.isCells A).self x))
      · change π _ ∈ _ ↔ π _ ∈ _
        rw [hπK, hπK]
        exact closed_of_mem ((G.isCells A).mem x) e he
    · intro ho
      rcases o with _ | z
      · exact absurd ho (hnone _)
      · have := hmap (mem_cluster.mp ((hK z).mp ho))
        rwa [hπ h, hπ z.property] at this
  have hset : (G.wireSet T).clusters A = insert ((G.wireSet T).cluster A none)
      ({K ∈ G.clusters A | ¬ Meets T K}.image ι) := by
    ext K
    rw [mem_insert, mem_image]
    constructor
    · intro hK
      obtain ⟨o, rfl⟩ := (mem_clusters _ _).mp hK
      rcases o with _ | ⟨x, hx⟩
      · exact .inl rfl
      by_cases hm : Meets T (G.cluster A x)
      · obtain ⟨z, hz, hzT⟩ := hm
        have := hmap (mem_cluster.mp hz)
        rw [hπ hx, hπ' hzT] at this
        exact .inl (cluster_eq this)
      · exact .inr ⟨_, mem_filter.mpr ⟨(G.isCells A).mem x, hm⟩, (hfree hx hm).symm⟩
    · rintro (rfl | ⟨L, hL, rfl⟩)
      · exact ((G.wireSet T).isCells A).mem _
      · obtain ⟨hL, hm⟩ := mem_filter.mp hL
        obtain ⟨x, rfl⟩ := (mem_clusters _ _).mp hL
        have hx : x ∉ T := fun hx ↦ hm ⟨x, (G.isCells A).self x, hx⟩
        rw [← hfree hx hm]
        exact ((G.wireSet T).isCells A).mem _
  rw [← card_clusters, hset, card_insert_of_notMem, card_image_of_injOn]
  · intro K hK L hL h
    have key : ∀ {K L}, ¬ Meets T K → ι K = ι L → K ⊆ L := fun hK h x hx ↦
      have hxT : x ∉ T := fun hxT ↦ hK ⟨x, hx, hxT⟩
      (hι hxT).mp (h ▸ (hι hxT).mpr hx)
    exact (key (mem_filter.mp hK).2 h).antisymm (key (mem_filter.mp hL).2 h.symm)
  · intro h
    obtain ⟨K, -, hK⟩ := mem_image.mp h
    exact hnone K (hK ▸ ((G.wireSet T).isCells A).self none)

end StatMech.Network

namespace StatMech.Separation
open Network

variable {V E : Type*} [Fintype V] {v : E → ℝ} {G : Network V E}

/-- No cluster meets both sets. -/
def Apart (S T : Set V) (C : Finset (Finset V)) : Prop := ∀ K ∈ C, Meets S K → ¬ Meets T K

/-- The weight of a partition in which the clusters that meet `T` count as one. -/
def wiredWeight (q : ℝ) (T : Set V) (C : Finset (Finset V)) : ℝ := q ^ #{K ∈ C | ¬ Meets T K}

omit [Fintype V] in
theorem tendsto_total {C R : Finset E} {F : ℝ → Finset E → ℝ} {f : Finset E → ℝ}
    (h : ∀ X, Tendsto (fun r ↦ F r X) atTop (𝓝 (f X))) :
    Tendsto (fun r ↦ total v C R (F r)) atTop (𝓝 (total v C R f)) :=
  tendsto_finsetSum _ fun _ _ ↦ (h _).const_mul _

/-- The number of vertices of `T` in `K`. -/
def hitCount (T : Set V) (K : Finset V) : ℝ := ∑ x ∈ K, if x ∈ T then 1 else 0

omit [Fintype V] in
theorem hitCount_of_not {T : Set V} {K : Finset V} (h : ¬ Meets T K) : hitCount T K = 0 :=
  sum_eq_zero fun x hx ↦ ite_eq_right fun hxT ↦ h ⟨x, hx, hxT⟩

omit [Fintype V] in
theorem hitCount_pos {T : Set V} {K : Finset V} (h : Meets T K) : 0 < hitCount T K := by
  obtain ⟨x, hx, hxT⟩ := h
  refine sum_pos' (fun y _ ↦ by split_ifs <;> norm_num) ⟨x, hx, ?_⟩
  rw [ite_eq_left hxT]
  exact one_pos

omit [Fintype V] in
theorem tendsto_exp_hit {T : Set V} {K : Finset V} (h : Meets T K) :
    Tendsto (fun r : ℝ ↦ Real.exp (-(r * hitCount T K))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (hitCount_pos h))

omit [Fintype V] in
/-- The factor of a cluster in the partition function, relative to the field. -/
theorem tendsto_fieldFactor (q : ℝ) (T : Set V) (K : Finset V) :
    Tendsto (fun r : ℝ ↦ (q - 1 + Real.exp (r * hitCount T K)) *
      Real.exp (-(r * hitCount T K))) atTop (𝓝 (if Meets T K then 1 else q)) := by
  have e : ∀ r : ℝ, (q - 1 + Real.exp (r * hitCount T K)) * Real.exp (-(r * hitCount T K)) =
      (q - 1) * Real.exp (-(r * hitCount T K)) + 1 := fun r ↦ by
    rw [add_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [e]
  split_ifs with h
  · simpa using ((tendsto_exp_hit h).const_mul (q - 1)).add_const 1
  · simp [hitCount_of_not h]

/-- The data for the comparison: two more vertices of weight one, and the field `r` on `T`. -/
def wireData (q t : ℝ) (S T : Set V) (r : ℝ) : Data (V ⊕ Bool) where
  q := q
  t := t
  n := 1
  ν := Sum.elim (fun _ ↦ 0) fun _ ↦ 1
  P := {.inr false}
  M := {.inr true}
  S := Sum.inl '' S
  H := Sum.elim (fun x ↦ if x ∈ T then r else 0) fun _ ↦ 0
  B := fun _ ↦ 0
  root := none

section WireData
variable {q t : ℝ} {S T : Set V} {r : ℝ} {A : Finset E}

omit [Fintype V] in
theorem hSum_wire (K : Finset V) :
    ∑ x ∈ K.map .inl, (wireData q t S T r).H x = r * hitCount T K := by
  rw [sum_map, hitCount, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  change (if x ∈ T then r else 0) = _
  split_ifs
  exacts [(mul_one r).symm, (mul_zero r).symm]

omit [Fintype V] in
theorem hSum_wire_inr (b : Bool) : ∑ x ∈ {.inr b}, (wireData q t S T r).H x = 0 :=
  sum_singleton _ _

omit [Fintype V] in
theorem hits_wire (K : Finset V) : (wireData q t S T r).hits (K.map .inl) ↔ Meets S K := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, by simpa using hx, hy⟩
  · rintro ⟨x, hx, hxS⟩
    exact ⟨.inl x, mem_map_of_mem _ hx, x, hxS, rfl⟩

omit [Fintype V] in
theorem not_hits_wire_inr (b : Bool) : ¬ (wireData q t S T r).hits {.inr b} := by
  rintro ⟨x, hx, y, -, rfl⟩
  simp at hx

omit [Fintype V] in
theorem large_wire_inr (b : Bool) : (wireData q t S T r).large {.inr b} :=
  (sum_singleton (Sum.elim (fun _ : V ↦ (0 : ℝ)) fun _ : Bool ↦ 1) (.inr b)).ge

omit [Fintype V] in
theorem not_large_wire (K : Finset V) : ¬ (wireData q t S T r).large (K.map .inl) := by
  have : ∑ x ∈ K.map .inl, (wireData q t S T r).ν x = 0 := by
    rw [sum_map]
    exact sum_const_zero
  rw [Data.large, this]
  exact not_le.mpr one_pos

theorem sep_wire : (wireData q t S T r).sep (G.addTwo.clusters A) := by
  refine ⟨{.inr false}, ?_, large_wire_inr _, {.inr true}, ?_, by simp, large_wire_inr _,
    .inl ⟨⟨_, mem_singleton_self _, rfl⟩, _, mem_singleton_self _, rfl⟩⟩
  · rw [clusters_addTwo]
    exact mem_insert_self _ _
  · rw [clusters_addTwo]
    exact mem_insert_of_mem (mem_insert_self _ _)

theorem clear_wire : (wireData q t S T r).clear (G.addTwo.clusters A) := by
  intro K hK hl
  rw [clusters_addTwo] at hK
  simp only [mem_insert, mem_image] at hK
  rcases hK with rfl | rfl | ⟨K, -, rfl⟩
  · exact not_hits_wire_inr _
  · exact not_hits_wire_inr _
  · exact absurd hl (not_large_wire K)

omit [Fintype V] in
theorem valid_wire (hq : 1 ≤ q) (ht : 0 < t) (h₁ : 100 * t ≤ 2 - q)
    (h₂ : 1000 * (q - 1) * t ≤ q * (2 - q)) (hr : 0 ≤ r) : (wireData q t S T r).Valid where
  one_le := hq
  t_pos := ht
  t_le := h₁
  t_le' := h₂
  n_pos := one_pos
  ν_nonneg := by rintro (x | b) <;> simp [wireData]
  H_nonneg := by
    rintro (x | b)
    · change 0 ≤ if x ∈ T then r else 0
      split_ifs
      exacts [hr, le_rfl]
    · exact le_rfl
  B_nonneg _ := le_rfl

theorem sepWeight_wire : (wireData q t S T r).sepWeight (G.addTwo.clusters A) =
    q ^ 2 * q ^ #(G.clusters A) := by
  rw [Data.sepWeight, ite_eq_left sep_wire, ← prod_const, prod_addTwo, prod_const]
  change q * (q * q ^ #(G.clusters A)) = _
  ring

theorem le_pen_wire (hq : 0 ≤ q) :
    q ^ 2 * (if Apart S T (G.clusters A) then q ^ #(G.clusters A) else 0) ≤
      (wireData q t S T r).pen (G.addTwo.clusters A) := by
  have hf : ∀ K, (wireData q t S T r).penFactor K = q * Real.exp (if
      (wireData q t S T r).hits K then -((wireData q t S T r).a * ∑ x ∈ K,
        (wireData q t S T r).H x) else 0) := fun _ ↦ rfl
  have hpen : (wireData q t S T r).pen (G.addTwo.clusters A) =
      ∏ K ∈ G.addTwo.clusters A, (wireData q t S T r).penFactor K :=
    ite_eq_left ⟨sep_wire, clear_wire⟩
  rw [hpen, prod_addTwo]
  split_ifs with h
  · refine le_of_eq ?_
    rw [hf, hf, ite_eq_right (not_hits_wire_inr _), ite_eq_right (not_hits_wire_inr _),
      Real.exp_zero, mul_one, ← prod_const, sq, mul_assoc]
    congr 2
    refine prod_congr rfl fun K hK ↦ ?_
    rw [hf, hSum_wire]
    simp only [hits_wire]
    split_ifs with hS
    · rw [hitCount_of_not (h K hK hS), mul_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    · rw [Real.exp_zero, mul_one]
  · rw [mul_zero]
    simp only [hf]
    positivity

/-- The normalization by the total field on `T`. -/
theorem exp_mul_prod (g : Finset V → ℝ) : Real.exp (-(r * hitCount T univ)) *
    ∏ K ∈ G.clusters A, g K = ∏ K ∈ G.clusters A, g K * Real.exp (-(r * hitCount T K)) := by
  have : hitCount T univ = ∑ K ∈ G.clusters A, hitCount T K :=
    (G.isCells A).sum_eq fun x _ ↦ if x ∈ T then (1 : ℝ) else 0
  rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, ← mul_sum, this, mul_comm]

theorem tendsto_field_wire : Tendsto (fun r ↦ Real.exp (-(r * hitCount T univ)) *
    fieldProd q (wireData q t S T r).H (G.addTwo.clusters A)) atTop
      (𝓝 (q ^ 2 * wiredWeight q T (G.clusters A))) := by
  have e : ∀ r, Real.exp (-(r * hitCount T univ)) *
      fieldProd q (wireData q t S T r).H (G.addTwo.clusters A) = q ^ 2 * ∏ K ∈ G.clusters A,
        (q - 1 + Real.exp (r * hitCount T K)) * Real.exp (-(r * hitCount T K)) := by
    intro r
    rw [fieldProd, prod_addTwo, hSum_wire_inr, hSum_wire_inr, Real.exp_zero, sub_add_cancel,
      ← exp_mul_prod]
    simp only [hSum_wire]
    ring
  simp only [e]
  refine Tendsto.const_mul _ ?_
  have := tendsto_finsetProd (G.clusters A) fun K _ ↦ tendsto_fieldFactor q T K
  rwa [prod_ite, prod_const_one, one_mul, prod_const] at this

theorem tendsto_miss_wire : Tendsto (fun r ↦ Real.exp (-(r * hitCount T univ)) *
    (wireData q t S T r).miss (G.addTwo.clusters A)) atTop
      (𝓝 (q ^ 2 * if Apart S T (G.clusters A) then wiredWeight q T (G.clusters A) else 0)) := by
  have hf : ∀ r K, (wireData q t S T r).missFactor K = if (wireData q t S T r).hits K then q else
      q - 1 + Real.exp (∑ x ∈ K, (wireData q t S T r).H x) := fun _ _ ↦ rfl
  have e : ∀ r, Real.exp (-(r * hitCount T univ)) *
      (wireData q t S T r).miss (G.addTwo.clusters A) = q ^ 2 * ∏ K ∈ G.clusters A,
        (if Meets S K then q else q - 1 + Real.exp (r * hitCount T K)) *
          Real.exp (-(r * hitCount T K)) := by
    intro r
    rw [Data.miss, ite_eq_left clear_wire, prod_addTwo, hf, hf,
      ite_eq_right (not_hits_wire_inr _), ite_eq_right (not_hits_wire_inr _), hSum_wire_inr,
      hSum_wire_inr, Real.exp_zero, sub_add_cancel, ← exp_mul_prod]
    simp only [hf, hSum_wire, hits_wire]
    ring
  simp only [e]
  refine Tendsto.const_mul _ ?_
  have hK : ∀ K, Tendsto (fun r ↦ (if Meets S K then q else
      q - 1 + Real.exp (r * hitCount T K)) * Real.exp (-(r * hitCount T K))) atTop
        (𝓝 (if Meets S K ∧ Meets T K then 0 else if Meets T K then 1 else q)) := by
    intro K
    by_cases hS : Meets S K
    · by_cases hT : Meets T K
      · simpa only [hS, hT, true_and, ite_true, mul_zero] using
          (tendsto_exp_hit hT).const_mul q
      · simp [hS, hT, hitCount_of_not hT]
    · simpa only [hS, false_and, ite_false] using tendsto_fieldFactor q T K
  have := tendsto_finsetProd (G.clusters A) fun K _ ↦ hK K
  refine this.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq ?_
  congr 1
  split_ifs with h
  · rw [prod_congr rfl fun K hK ↦ ite_eq_right fun hST ↦ h K hK hST.1 hST.2, prod_ite,
      prod_const_one, one_mul, prod_const, wiredWeight]
  · unfold Apart at h
    push Not at h
    obtain ⟨K, hK, hS, hT⟩ := h
    exact prod_eq_zero hK (ite_eq_left ⟨hS, hT⟩)

end WireData

/-- Free and wired connections, in terms of partition functions. -/
theorem apart_mul_le {q t : ℝ} (hq : 1 ≤ q) (ht : 0 < t) (h₁ : 100 * t ≤ 2 - q)
    (h₂ : 1000 * (q - 1) * t ≤ q * (2 - q)) (hv : ∀ e, 0 ≤ v e) (C R : Finset E) (S T : Set V) :
    cellSum v G C R (fun C ↦ if Apart S T C then q ^ #C else 0) *
        cellSum v G C R (wiredWeight q T) ^ (t ^ 2) ≤
      cellSum v G C R (fun C ↦ q ^ #C) *
        cellSum v G C R (fun C ↦ if Apart S T C then wiredWeight q T C else 0) ^ (t ^ 2) := by
  have hq₀ : 0 < q := by linarith
  have ht₂ : 0 ≤ t ^ 2 := sq_nonneg t
  set X := cellSum v G C R (fun C ↦ if Apart S T C then q ^ #C else 0)
  set Y := cellSum v G C R (fun C ↦ q ^ #C)
  let Z : ℝ → ℝ := fun r ↦ cellSum v G.addTwo C R (fieldProd q (wireData q t S T r).H)
  let W : ℝ → ℝ := fun r ↦ cellSum v G.addTwo C R (wireData q t S T r).miss
  have hZ : Tendsto (fun r ↦ Real.exp (-(r * hitCount T univ)) * Z r) atTop
      (𝓝 (q ^ 2 * cellSum v G C R (wiredWeight q T))) := by
    simp only [Z, cellSum, ← total_const_mul]
    exact tendsto_total fun X ↦ tendsto_field_wire
  have hW : Tendsto (fun r ↦ Real.exp (-(r * hitCount T univ)) * W r) atTop
      (𝓝 (q ^ 2 * cellSum v G C R fun C ↦ if Apart S T C then wiredWeight q T C else 0)) := by
    simp only [W, cellSum, ← total_const_mul]
    exact tendsto_total fun X ↦ tendsto_miss_wire
  -- The inequality for every field, normalized.
  have key : ∀ r, 0 ≤ r → X * (Real.exp (-(r * hitCount T univ)) * Z r) ^ (t ^ 2) ≤
      Y * (Real.exp (-(r * hitCount T univ)) * W r) ^ (t ^ 2) := by
    intro r hr
    have hd := valid_wire (S := S) (T := T) hq ht h₁ h₂ hr
    have hZ₀ : 0 ≤ Z r := (fieldSum_pos hd hv _).le
    have hW₀ : 0 ≤ W r := total_nonneg hv fun X _ ↦ hd.miss_nonneg _
    have h := hd.pen_mul_le (G := G.addTwo) hv C R
    have hX : q ^ 2 * X ≤ cellSum v G.addTwo C R (wireData q t S T r).pen := by
      rw [← total_const_mul]
      exact total_mono hv fun A _ ↦ le_pen_wire hq₀.le
    have hY : cellSum v G.addTwo C R (wireData q t S T r).sepWeight = q ^ 2 * Y := by
      rw [← total_const_mul]
      exact total_congr fun A _ ↦ sepWeight_wire
    rw [hY] at h
    change _ * Z r ^ (t ^ 2) ≤ _ * W r ^ (t ^ 2) at h
    have h' : X * Z r ^ (t ^ 2) ≤ Y * W r ^ (t ^ 2) := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hq₀ 2)
      calc _ = q ^ 2 * X * Z r ^ (t ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hZ₀ _)
        _ ≤ _ := h
        _ = _ := by ring
    rw [Real.mul_rpow (Real.exp_nonneg _) hZ₀, Real.mul_rpow (Real.exp_nonneg _) hW₀]
    have := mul_le_mul_of_nonneg_left h'
      (Real.rpow_nonneg (Real.exp_nonneg (-(r * hitCount T univ))) (t ^ 2))
    linarith
  have hlim := le_of_tendsto_of_tendsto ((hZ.rpow_const (.inr ht₂)).const_mul X)
    ((hW.rpow_const (.inr ht₂)).const_mul Y) (eventually_atTop.mpr ⟨0, key⟩)
  have n₁ : 0 ≤ cellSum v G C R (wiredWeight q T) :=
    total_nonneg hv fun X _ ↦ pow_nonneg hq₀.le _
  have n₂ : 0 ≤ cellSum v G C R fun C ↦ if Apart S T C then wiredWeight q T C else 0 :=
    total_nonneg hv fun X _ ↦ by
      change 0 ≤ if Apart S T (G.clusters X) then wiredWeight q T (G.clusters X) else 0
      split_ifs
      exacts [pow_nonneg hq₀.le _, le_rfl]
  rw [Real.mul_rpow (by positivity) n₁, Real.mul_rpow (by positivity) n₂] at hlim
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos (pow_pos hq₀ 2) (t ^ 2))
  linarith

end StatMech.Separation
