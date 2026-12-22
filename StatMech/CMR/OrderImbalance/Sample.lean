module

public import StatMech.CMR.OrderImbalance.Split
public import StatMech.CMR.Transfer

/-! The finite data of a root cluster in a network at fixed ±1 disorder. Cutting the network at a
vertex set gives a `ClusterSample`, and cutting it at one vertex gives a `StarSample`. Their
expectations are the two-replica sums of the network. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.CMR.OrderImbalance

section Split

variable {T E : Type*} [DecidableEq T] (G : Network T E) (A : Finset T)

/-- The two sides of a finite vertex set, with subtypes as index types. -/
def subtypeSplit : Split G {t // t ∈ A} {t // t ∉ A} {e // G.src e ∈ A ∧ G.dst e ∈ A}
    {e // ¬(G.src e ∈ A ↔ G.dst e ∈ A)} {e // G.src e ∉ A ∧ G.dst e ∉ A} where
  vertex := Equiv.sumCompl (· ∈ A)
  edge := Equiv.ofBijective (Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val) (by
    constructor
    · rintro ((⟨e, h⟩ | ⟨e, h⟩) | ⟨e, h⟩) ((⟨e', h'⟩ | ⟨e', h'⟩) | ⟨e', h'⟩) he <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at he <;> subst he <;> first | rfl | (exfalso; tauto)
    · intro e
      by_cases h : G.src e ∈ A ∧ G.dst e ∈ A
      · exact ⟨.inl (.inl ⟨e, h⟩), rfl⟩
      by_cases h' : G.src e ∉ A ∧ G.dst e ∉ A
      · exact ⟨.inr ⟨e, h'⟩, rfl⟩
      · exact ⟨.inl (.inr ⟨e, by tauto⟩), rfl⟩)
  inner := ⟨fun r ↦ ⟨G.src r, r.2.1⟩, fun r ↦ ⟨G.dst r, r.2.2⟩⟩
  outer := ⟨fun x ↦ ⟨G.src x, x.2.1⟩, fun x ↦ ⟨G.dst x, x.2.2⟩⟩
  near c := if h : G.src c ∈ A then ⟨G.src c, h⟩ else ⟨G.dst c, by have := c.2; tauto⟩
  far c := if h : G.src c ∈ A then ⟨G.dst c, by have := c.2; tauto⟩ else ⟨G.src c, h⟩
  inner_src _ := rfl
  inner_dst _ := rfl
  outer_src _ := rfl
  outer_dst _ := rfl
  cross c := by
    by_cases h : G.src c ∈ A
    · simp [h]
    · simp [h]

variable {G} in
/-- Change the names of the inner vertices, the inner edges and the crossing edges. -/
def Split.relabel {I O R C X I' R' C' : Type*} (S : Split G I O R C X)
    (i : I ≃ I') (r : R ≃ R') (c : C ≃ C') : Split G I' O R' C' X where
  vertex := (Equiv.sumCongr i.symm (Equiv.refl O)).trans S.vertex
  edge := (Equiv.sumCongr (Equiv.sumCongr r.symm c.symm) (Equiv.refl X)).trans S.edge
  inner := ⟨fun e ↦ i (S.inner.src (r.symm e)), fun e ↦ i (S.inner.dst (r.symm e))⟩
  outer := S.outer
  near e := i (S.near (c.symm e))
  far e := S.far (c.symm e)
  inner_src e := by simp [S.inner_src]
  inner_dst e := by simp [S.inner_dst]
  outer_src e := by simp [S.outer_src]
  outer_dst e := by simp [S.outer_dst]
  cross e := by simpa using S.cross (c.symm e)

variable [Fintype E]

/-- The two sides of a finite vertex set, with initial segments as inner index types. -/
def finSplit : Split G (Fin (Fintype.card {t // t ∈ A})) {t // t ∉ A}
    (Fin (Fintype.card {e // G.src e ∈ A ∧ G.dst e ∈ A}))
    (Fin (Fintype.card {e // ¬(G.src e ∈ A ↔ G.dst e ∈ A)}))
    {e // G.src e ∉ A ∧ G.dst e ∉ A} :=
  (subtypeSplit G A).relabel (Fintype.equivFin _) (Fintype.equivFin _) (Fintype.equivFin _)

/-- The inner index of a vertex of `A`. -/
def rootIndex {o : T} (ho : o ∈ A) : Fin (Fintype.card {t // t ∈ A}) :=
  Fintype.equivFin _ ⟨o, ho⟩

@[simp] theorem finSplit_root {o : T} (ho : o ∈ A) :
    (finSplit G A).vertex (.inl (rootIndex A ho)) = o := by
  simp [finSplit, Split.relabel, rootIndex, subtypeSplit]

@[simp] theorem finSplit_out (t : {t // t ∉ A}) : (finSplit G A).vertex (.inr t) = t := by
  simp [finSplit, Split.relabel, subtypeSplit]

theorem finSplit_fills {o : T} (ho : o ∈ A) (B : Finset E) :
    (finSplit G A).Fills (rootIndex A ho) B ↔ ∀ t, G.Linked B o t ↔ t ∈ A := by
  simp only [Split.Fills, finSplit_root]
  refine forall_congr' fun t ↦ iff_congr Iff.rfl ⟨?_, fun ht ↦ ⟨rootIndex A ht, by simp⟩⟩
  rintro ⟨i, rfl⟩
  simp [finSplit, Split.relabel, subtypeSplit]

end Split

section Sample

variable {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  (G : Network T E) (A : Finset T) (β : ℝ) (η : E → Bool) (y : T)

/-- An enumeration of the spin configurations off `A`. -/
def outerStates : Fin (Fintype.card ({t // t ∉ A} → Bool)) ≃ ({t // t ∉ A} → Bool) :=
  (Fintype.equivFin _).symm

/-- The overlap of a marked vertex, read in an outer configuration. -/
def outerMark (u : Fin (Fintype.card ({t // t ∉ A} → Bool))) : Bool :=
  if h : y ∉ A then outerStates A u ⟨y, h⟩ else false

/-- The product of the overlaps at the root and at a marked vertex. -/
def pairSign (o y : T) (σ τ : T → Bool) : ℝ := spin (σ y ^^ τ y) * spin (σ o ^^ τ o)

/-- The cut of the network at `A`, as finite data for the event that `A` is the root cluster. -/
def clusterSample (hβ : 0 ≤ β) {o : T} (ho : o ∈ A) : ClusterSample where
  vertices := _
  internalEdges := _
  cutEdges := _
  states := _
  region := (finSplit G A).region β η (rootIndex A ho) (outerStates A)
  mark := outerMark A y
  internal _ := hβ
  crossing _ := hβ
  nonneg _ := (boltzmann_pos _ _ _ _).le
  positive := ⟨(outerStates A).symm fun _ ↦ false, boltzmann_pos _ _ _ _⟩

omit [DecidableEq E] in
theorem glue_outer (a : Fin (Fintype.card {t // t ∈ A}) → Bool)
    (u : Fin (Fintype.card ({t // t ∉ A} → Bool))) (hy : y ∉ A) :
    (finSplit G A).glue a (outerStates A u) y = outerMark A y u := by
  have h := (finSplit G A).glue_inr a (outerStates A u) ⟨y, hy⟩
  rw [finSplit_out] at h
  rw [h, outerMark, dite_eq_left hy]

omit [Fintype T] [DecidableEq E] in
theorem glue_root (a : Fin (Fintype.card {t // t ∈ A}) → Bool) (u : {t // t ∉ A} → Bool)
    {o : T} (ho : o ∈ A) : (finSplit G A).glue a u o = a (rootIndex A ho) := by
  have h := (finSplit G A).glue_inl a u (rootIndex A ho)
  rwa [finSplit_root] at h

omit [DecidableEq E] in
theorem pairSign_glue {o : T} (ho : o ∈ A) (hy : y ∉ A)
    (a a' : Fin (Fintype.card {t // t ∈ A}) → Bool)
    (u u' : Fin (Fintype.card ({t // t ∉ A} → Bool))) :
    pairSign o y ((finSplit G A).glue a (outerStates A u))
        ((finSplit G A).glue a' (outerStates A u')) =
      spin (a (rootIndex A ho) ^^ a' (rootIndex A ho)) * spin (outerMark A y u) *
        spin (outerMark A y u') := by
  rw [pairSign, glue_outer G A y a u hy, glue_outer G A y a' u' hy, glue_root G A a _ ho,
    glue_root G A a' _ ho, show spin = Tilt.sign from rfl,
    Tilt.sign_xor (outerMark A y u) (outerMark A y u')]
  ring

open Classical in
/-- The overlap expectation of the sample is the two-replica sum over the event that the blue
cluster of the root is `A`. -/
theorem clusterSample_overlap (hβ : 0 ≤ β) {o : T} (ho : o ∈ A) (hy : y ∉ A) :
    (clusterSample G A β η y hβ ho).overlap = ∑ σ, ∑ τ, ∑ B : Finset E,
      if (∀ t, G.Linked B o t ↔ t ∈ A)
        then annealedMass G β η σ τ B * pairSign o y σ τ else 0 := by
  have h := (finSplit G A).cluster_sum β η (rootIndex A ho) (outerStates A)
    (fun s u u' ↦ spin s * spin (outerMark A y u) * spin (outerMark A y u')) (pairSign o y)
    (pairSign_glue G A y ho hy)
  simp only [finSplit_fills] at h
  exact h.symm

end Sample

section Star

variable {I R C Ω : Type*} [Fintype I] [DecidableEq I] [Subsingleton I] [Fintype R]
  [DecidableEq R] [IsEmpty R] [Fintype C] [Fintype Ω] (M : Region I R C Ω)

omit [DecidableEq I] in
private theorem sum_single [DecidableEq I] (o : I) (f : (I → Bool) → ℝ) :
    ∑ σ, f σ = ∑ s, f fun _ ↦ s := by
  let : Unique I := ⟨⟨o⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact ((Equiv.funUnique I Bool).symm.sum_comp f).symm

omit [DecidableEq R] in
theorem region_partition : M.partition = rootPartition M.k M.η M.w M.x := by
  rw [Region.partition, sum_single M.o]
  simp [boltzmann, rootPartition, rootWeight]

theorem region_overlap (y : Ω → Bool) :
    M.overlap y = singletonOverlap M.k M.η M.w M.x y := by
  have hi (σ τ : I → Bool) : inside M.G M.h M.ρ M.o σ τ = 1 := by
    have hl (A : Finset R) (v : I) : M.G.Linked A M.o v := by
      rw [Subsingleton.elim v M.o]
      rfl
    simp [inside, boltzmann, connectedMass, bondMass, hl]
  rw [Region.overlap, Region.onCluster, region_partition, singletonOverlap, singletonNum,
    sum_single M.o]
  simp only [sum_single M.o, hi, one_mul]
  rfl

end Star

section Sample

variable {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  (G : Network T E) (β : ℝ) (η : E → Bool) (o y : T)

/-- The cut of the network at one vertex, as finite data for the event that this vertex is its
own cluster. -/
def starSample (hβ : 0 ≤ β) : StarSample where
  edges := _
  states := _
  k _ := β
  nonneg _ := hβ
  sign := ((finSplit G {o}).region β η (rootIndex {o} (mem_singleton_self o))
    (outerStates {o})).η
  exterior := ⟨((finSplit G {o}).region β η (rootIndex {o} (mem_singleton_self o))
    (outerStates {o})).w, fun _ ↦ (boltzmann_pos _ _ _ _).le,
      sum_pos (fun _ _ ↦ boltzmann_pos _ _ _ _) ⟨(outerStates {o}).symm fun _ ↦ false,
        mem_univ _⟩⟩
  endpoint := ((finSplit G {o}).region β η (rootIndex {o} (mem_singleton_self o))
    (outerStates {o})).x
  mark := outerMark {o} y

omit [DecidableEq E] in
theorem starSample_strength (hβ : 0 ≤ β) :
    (starSample G β η o y hβ).strength =
      (univ.filter fun e ↦ ¬(G.src e = o ↔ G.dst e = o)).card * β := by
  change ∑ _ : Fin (Fintype.card {e // ¬(G.src e ∈ ({o} : Finset T) ↔ G.dst e ∈ ({o} : Finset T))}),
    β = _
  rw [sum_const, card_univ, Fintype.card_fin, Fintype.card_subtype, nsmul_eq_mul]
  simp only [mem_singleton]

variable (hl : ∀ e, ¬(G.src e = o ∧ G.dst e = o))

include hl

omit [Fintype T] [DecidableEq E] in
private theorem no_inner :
    IsEmpty (Fin (Fintype.card
      {e // G.src e ∈ ({o} : Finset T) ∧ G.dst e ∈ ({o} : Finset T)})) := by
  rw [Fintype.card_eq_zero_iff.mpr ⟨fun e ↦ hl e.1 (by simpa using e.2)⟩]
  infer_instance

omit [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E] hl in
private theorem one_inner :
    Subsingleton (Fin (Fintype.card {t // t ∈ ({o} : Finset T)})) := by
  rw [show Fintype.card {t // t ∈ ({o} : Finset T)} = 1 by simp]
  infer_instance

open Classical in
/-- The singleton overlap of the sample is the two-replica sum over the event that the root is
its own blue cluster. -/
theorem starSample_singleton (hβ : 0 ≤ β) (hy : y ≠ o) :
    (starSample G β η o y hβ).singleton = ∑ σ, ∑ τ, ∑ B : Finset E,
      if (∀ t, G.Linked B o t ↔ t ∈ ({o} : Finset T))
        then annealedMass G β η σ τ B * pairSign o y σ τ else 0 := by
  have := no_inner G o hl
  have := one_inner o
  rw [← clusterSample_overlap G {o} β η y hβ (mem_singleton_self o) (by simpa using hy)]
  exact (region_overlap ((finSplit G {o}).region β η (rootIndex {o} (mem_singleton_self o))
    (outerStates {o})) (outerMark {o} y)).symm

omit [DecidableEq E] in
/-- The unconditioned overlap correlation of the sample is the two-replica Gibbs average. -/
theorem starSample_pair (hβ : 0 ≤ β) (hy : y ≠ o) :
    (starSample G β η o y hβ).pair = ∑ σ, ∑ τ, pairMass G β η σ τ * pairSign o y σ τ := by
  have := no_inner G o hl
  have := one_inner o
  have ho := mem_singleton_self o
  let M := (finSplit G {o}).region β η (rootIndex {o} ho) (outerStates {o})
  have hz : rootPartition M.k M.η M.w M.x = partitionSum G β η := by
    rw [← region_partition]
    exact Split.partition_eq _ _ _ _ _
  have hs := sum_single (rootIndex {o} ho)
  have hb (ρ s) : boltzmann (finSplit G {o}).inner (fun _ ↦ β) ρ s = 1 := by simp [boltzmann]
  change (∑ b : Bool, ∑ σ, ∑ c : Bool, ∑ τ, rootWeight M.k M.η M.w M.x b σ *
    rootWeight M.k M.η M.w M.x c τ * (spin (b ^^ c) *
      spin (outerMark {o} y σ ^^ outerMark {o} y τ))) / rootPartition M.k M.η M.w M.x ^ 2 = _
  simp only [(finSplit G {o}).sum_glue (outerStates {o}), pairMass,
    (finSplit G {o}).boltzmann_glue β η (rootIndex {o} ho) (outerStates {o}),
    pairSign_glue G {o} y ho (by simpa using hy), hs, hz, hb]
  simp only [sum_div]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun a' _ ↦
    sum_congr rfl fun u' _ ↦ ?_
  rw [show spin = Tilt.sign from rfl, Tilt.sign_xor (outerMark {o} y u)]
  simp only [rootWeight, M, Split.region]
  ring

end Sample

end StatMech.CMR.OrderImbalance
