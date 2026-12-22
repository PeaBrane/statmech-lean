module

public import StatMech.CMR.Annealed
public import StatMech.CMR.Cluster
public import StatMech.CMR.Walsh
public import Mathlib.Data.Fintype.Sum

/-! Cutting a finite network at a vertex set. The two-replica sum over the event that the blue
cluster of a root is exactly this set is the cluster expectation of a `Region`, at every fixed
disorder. The edges outside the set are summed freely. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.CMR.OrderImbalance

/-- A network cut into two sides. The types `I` and `O` index the inner and outer vertices, and
`R`, `C` and `X` index the inner, crossing and outer edges. -/
structure Split {T E : Type*} (G : Network T E) (I O R C X : Type*) where
  vertex : I ⊕ O ≃ T
  edge : (R ⊕ C) ⊕ X ≃ E
  inner : Network I R
  outer : Network O X
  near : C → I
  far : C → O
  inner_src : ∀ r, G.src (edge (.inl (.inl r))) = vertex (.inl (inner.src r))
  inner_dst : ∀ r, G.dst (edge (.inl (.inl r))) = vertex (.inl (inner.dst r))
  outer_src : ∀ x, G.src (edge (.inr x)) = vertex (.inr (outer.src x))
  outer_dst : ∀ x, G.dst (edge (.inr x)) = vertex (.inr (outer.dst x))
  cross : ∀ c, (G.src (edge (.inl (.inr c))) = vertex (.inl (near c)) ∧
      G.dst (edge (.inl (.inr c))) = vertex (.inr (far c))) ∨
    (G.dst (edge (.inl (.inr c))) = vertex (.inl (near c)) ∧
      G.src (edge (.inl (.inr c))) = vertex (.inr (far c)))

namespace Split

variable {T E I O R C X Ω : Type*} {G : Network T E} (S : Split G I O R C X)

/-- The spin configuration with the given inner and outer parts. -/
def glue (a : I → Bool) (u : O → Bool) : T → Bool := Sum.elim a u ∘ S.vertex.symm

@[simp] theorem glue_inl (a : I → Bool) (u : O → Bool) (i : I) :
    S.glue a u (S.vertex (.inl i)) = a i := by simp [glue]

@[simp] theorem glue_inr (a : I → Bool) (u : O → Bool) (o : O) :
    S.glue a u (S.vertex (.inr o)) = u o := by simp [glue]

theorem glue_cross (a : I → Bool) (u : O → Bool) (c : C) :
    (S.glue a u (G.src (S.edge (.inl (.inr c)))) ^^ S.glue a u (G.dst (S.edge (.inl (.inr c))))) =
      (a (S.near c) ^^ u (S.far c)) := by
  rcases S.cross c with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> simp [Bool.xor_comm]

/-- The edge set with the given inner, crossing and outer parts. -/
def bonds (A : Finset R) (B : Finset C) (D : Finset X) : Finset E :=
  ((A.disjSum B).disjSum D).map S.edge.toEmbedding

@[simp] theorem mem_bonds (A : Finset R) (B : Finset C) (D : Finset X) (e : (R ⊕ C) ⊕ X) :
    S.edge e ∈ S.bonds A B D ↔ e ∈ (A.disjSum B).disjSum D := by
  simp [bonds]

/-- The cluster of an inner root in the open edges `A` is exactly the inner side. -/
def Fills (o : I) (A : Finset E) : Prop :=
  ∀ t, G.Linked A (S.vertex (.inl o)) t ↔ ∃ i, S.vertex (.inl i) = t

/-- The root cluster is the inner side exactly when no crossing edge is open and the open inner
edges link all inner vertices to the root. -/
theorem fills_iff (A : Finset R) (B : Finset C) (D : Finset X) (o : I) :
    S.Fills o (S.bonds A B D) ↔ B = ∅ ∧ ∀ i, S.inner.Linked A o i := by
  have hv {x y} : S.vertex x = S.vertex y ↔ x = y := S.vertex.injective.eq_iff
  constructor
  · intro h
    have hB : B = ∅ := by
      refine eq_empty_of_forall_notMem fun c hc ↦ ?_
      have hl := G.edge_linked (S.bonds A B D) (e := S.edge (.inl (.inr c))) (by simp [hc])
      have hn := (h (S.vertex (.inl (S.near c)))).mpr ⟨_, rfl⟩
      have hf : G.Linked (S.bonds A B D) (S.vertex (.inl o)) (S.vertex (.inr (S.far c))) := by
        rcases S.cross c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hl
        · exact hn.trans hl
        · exact hn.trans hl.symm
      obtain ⟨i, hi⟩ := (h _).mp hf
      simp [hv] at hi
    subst hB
    refine ⟨rfl, fun i ↦ ?_⟩
    let g : T → Prop := fun t ↦ ∃ j, S.vertex (.inl j) = t ∧ S.inner.Linked A o j
    have hc : G.Compatible (S.bonds A ∅ D) g := by
      intro e he
      obtain ⟨e, rfl⟩ := S.edge.surjective e
      rw [mem_bonds] at he
      rcases e with (r | c) | x
      · have hr := S.inner.edge_linked A (e := r) (by simpa using he)
        simp only [g, S.inner_src, S.inner_dst, hv, Sum.inl.injEq, exists_eq_left]
        exact propext ⟨fun h ↦ h.trans hr, fun h ↦ h.trans hr.symm⟩
      · simp at he
      · simp [g, S.outer_src, S.outer_dst, hv]
    have hi := G.eq_of_compatible _ hc ((h (S.vertex (.inl i))).mpr ⟨i, rfl⟩)
    have ho : g (S.vertex (.inl o)) := ⟨o, rfl, rfl⟩
    rw [hi] at ho
    obtain ⟨j, hj, hl⟩ := ho
    simpa only [hv, Sum.inl.injEq, hj] using (Sum.inl.inj (hv.mp hj)) ▸ hl
  · rintro ⟨rfl, h⟩ t
    constructor
    · intro ht
      let g : T → Prop := fun t ↦ ∃ j, S.vertex (.inl j) = t
      have hc : G.Compatible (S.bonds A ∅ D) g := by
        intro e he
        obtain ⟨e, rfl⟩ := S.edge.surjective e
        rw [mem_bonds] at he
        rcases e with (r | c) | x
        · simp [g, S.inner_src, S.inner_dst]
        · simp at he
        · simp [g, S.outer_src, S.outer_dst, hv]
      have hi := G.eq_of_compatible _ hc ht
      exact hi.mp ⟨o, rfl⟩
    · rintro ⟨i, rfl⟩
      let g : I → Quotient (G.components (S.bonds A ∅ D)) :=
        fun j ↦ G.block (S.bonds A ∅ D) (S.vertex (.inl j))
      have hc : S.inner.Compatible A g := by
        intro r hr
        have hl := G.edge_linked (S.bonds A ∅ D) (e := S.edge (.inl (.inl r))) (by simp [hr])
        rw [S.inner_src, S.inner_dst] at hl
        exact hl
      exact S.inner.eq_of_compatible A hc (h i)

section Sums

variable [Fintype E] [Fintype R] [Fintype C] [Fintype X]

theorem prod_edge (f : E → ℝ) : ∏ e, f e = (∏ r, f (S.edge (.inl (.inl r)))) *
    (∏ c, f (S.edge (.inl (.inr c)))) * ∏ x, f (S.edge (.inr x)) := by
  rw [← Equiv.prod_comp S.edge, Fintype.prod_sum_type, Fintype.prod_sum_type]

theorem sum_bonds (f : Finset E → ℝ) :
    ∑ A, f A = ∑ A, ∑ B, ∑ D, f (S.bonds A B D) := by
  let e : (Finset R × Finset C) × Finset X ≃ Finset E :=
    ((Finset.sumEquiv.symm.toEquiv.prodCongr (Equiv.refl _)).trans
      Finset.sumEquiv.symm.toEquiv).trans S.edge.finsetCongr
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

omit [Fintype E] [Fintype R] [Fintype C] [Fintype X] in
theorem sum_glue [Fintype T] [Fintype I] [Fintype O] [DecidableEq T] [DecidableEq I]
    [DecidableEq O] [Fintype Ω] (enc : Ω ≃ (O → Bool)) (f : (T → Bool) → ℝ) :
    ∑ σ, f σ = ∑ a, ∑ u, f (S.glue a (enc u)) := by
  have he (a : I → Bool) : ∑ u, f (S.glue a (enc u)) = ∑ u, f (S.glue a u) :=
    Equiv.sum_comp enc fun u ↦ f (S.glue a u)
  simp only [he]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv ((Equiv.sumArrowEquivProdArrow I O Bool).symm.trans
    (S.vertex.arrowCongr (Equiv.refl _))) _ _ fun _ ↦ rfl).symm

end Sums

section Model

variable [Fintype E] [Fintype R] [Fintype C] [Fintype X] (β : ℝ) (η : E → Bool) (o : I)
  (enc : Ω ≃ (O → Bool))

/-- The cut model at fixed couplings `β η`. The states `Ω` enumerate the outer spins. -/
def region : Region I R C Ω where
  G := S.inner
  o := o
  h _ := β
  ρ r := η (S.edge (.inl (.inl r)))
  l := S.near
  k _ := β
  η c := η (S.edge (.inl (.inr c)))
  w u := boltzmann S.outer (fun _ ↦ β) (fun x ↦ η (S.edge (.inr x))) (enc u)
  x c u := enc u (S.far c)

theorem boltzmann_glue (a : I → Bool) (u : Ω) :
    boltzmann G (fun _ ↦ β) η (S.glue a (enc u)) =
      boltzmann S.inner (fun _ ↦ β) (S.region β η o enc).ρ a * (S.region β η o enc).w u *
        ∏ c, edgeWeight β (η (S.edge (.inl (.inr c)))) (a (S.near c) ^^ enc u (S.far c)) := by
  simp only [boltzmann, S.prod_edge, S.inner_src, S.inner_dst, S.outer_src, S.outer_dst,
    glue_inl, glue_inr, glue_cross, region]
  ring

theorem partition_eq [Fintype T] [Fintype I] [Fintype O] [DecidableEq T] [DecidableEq I]
    [DecidableEq O] [Fintype Ω] :
    (S.region β η o enc).partition = partitionSum G β η := by
  simp only [Region.partition, partitionSum, S.sum_glue enc, S.boltzmann_glue β η o enc]
  rfl

variable [DecidableEq E] [DecidableEq R] [DecidableEq C] [DecidableEq X]

omit [DecidableEq C] in
theorem bondMass_glue (a a' : I → Bool) (u u' : O → Bool) (A : Finset R) (D : Finset X) :
    bondMass G (fun _ ↦ β) η (S.glue a u) (S.glue a' u') (S.bonds A ∅ D) =
      bondMass S.inner (fun _ ↦ β) (fun r ↦ η (S.edge (.inl (.inl r)))) a a' A *
        (∏ c, (1 - blue β (η (S.edge (.inl (.inr c)))) (a (S.near c) ^^ u (S.far c))
          (a' (S.near c) ^^ u' (S.far c)))) *
        bondMass S.outer (fun _ ↦ β) (fun x ↦ η (S.edge (.inr x))) u u' D := by
  simp only [bondMass, S.prod_edge, openProb, mem_bonds, S.inner_src, S.inner_dst, S.outer_src,
    S.outer_dst, glue_inl, glue_inr, glue_cross, inl_mem_disjSum, inr_mem_disjSum,
    notMem_empty, ite_false]

open Classical in
omit [DecidableEq C] in
/-- The bond sum over the cluster event leaves the connected inner bonds and closes the cut. -/
theorem bond_sum (a a' : I → Bool) (u u' : O → Bool) :
    (∑ A : Finset E, if S.Fills o A
      then bondMass G (fun _ ↦ β) η (S.glue a u) (S.glue a' u') A else 0) =
      connectedMass S.inner (fun _ ↦ β) (fun r ↦ η (S.edge (.inl (.inl r)))) o a a' *
        ∏ c, (1 - blue β (η (S.edge (.inl (.inr c)))) (a (S.near c) ^^ u (S.far c))
          (a' (S.near c) ^^ u' (S.far c))) := by
  rw [S.sum_bonds, connectedMass, sum_mul]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [sum_eq_single ∅ (fun B _ hB ↦ sum_eq_zero fun D _ ↦ by simp [S.fills_iff, hB])
    (by simp)]
  simp only [S.fills_iff, true_and, S.bondMass_glue]
  split
  · rw [← mul_sum, Walsh.bond_total, mul_one]
  · simp

variable [Fintype T] [Fintype I] [Fintype O] [DecidableEq T] [DecidableEq I] [DecidableEq O]
  [Fintype Ω]

open Classical in
omit [DecidableEq C] in
/-- At fixed disorder the two-replica sum over the event that the blue cluster of the root is
the inner side equals the cluster expectation of the cut model. -/
theorem cluster_sum (f : Bool → Ω → Ω → ℝ) (F : (T → Bool) → (T → Bool) → ℝ)
    (hF : ∀ a a' u u', F (S.glue a (enc u)) (S.glue a' (enc u')) = f (a o ^^ a' o) u u') :
    (∑ σ, ∑ τ, ∑ A : Finset E,
      if S.Fills o A
      then annealedMass G β η σ τ A * F σ τ else 0) = (S.region β η o enc).onCluster f := by
  have h (σ τ : T → Bool) : (∑ A : Finset E,
      if S.Fills o A
      then annealedMass G β η σ τ A * F σ τ else 0) = pairMass G β η σ τ * F σ τ *
        ∑ A : Finset E, if S.Fills o A
          then bondMass G (fun _ ↦ β) η σ τ A else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun A _ ↦ ?_
    split
    · rw [annealedMass]
      ring
    · simp
  simp only [h, S.sum_glue enc, S.bond_sum, hF, pairMass, S.boltzmann_glue β η o enc]
  rw [Region.onCluster, S.partition_eq, sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun a' _ ↦ ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun u' _ ↦ ?_
  simp only [inside, closedPair, prod_mul_distrib, Function.comp_apply]
  simp only [region]
  ring

end Model
end Split
end StatMech.CMR.OrderImbalance
