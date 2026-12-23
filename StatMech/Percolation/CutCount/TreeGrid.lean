module

public import StatMech.Percolation.CutCount.TreeCycles

/-!
# Cycles of finite subgraphs of `ℤ^d`

The squared covolume of the integral cycles of a finite connected subgraph of `ℤ^d` is its number of
spanning trees. The dimension of the cycle space is the number of independent cycles, and cycles
with entries `0`, `1` and `-1` span it.
-/

@[expose] public section
noncomputable section
open Finset Matrix
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount
namespace TreeGrid
open TreeMatrix TreeCycles

variable {d : ℕ} {H : (grid d).Subgraph}

/-- The edges of `H`, each in its positive direction. -/
abbrev HEdge (H : (grid d).Subgraph) : Type := {e : Edge d // H.Adj e.1 (e.1 + unit e.2)}

/-- The lower endpoint of an edge. -/
def src (e : HEdge H) : H.verts := ⟨e.1.1, H.edge_vert e.2⟩

/-- The upper endpoint of an edge. -/
def tgt (e : HEdge H) : H.verts := ⟨e.1.1 + unit e.1.2, H.edge_vert e.2.symm⟩

theorem edge_injective {e f : Edge d}
    (h : s(e.1, e.1 + unit e.2) = s(f.1, f.1 + unit f.2)) : e = f := by
  obtain ⟨x, i⟩ := e
  obtain ⟨y, j⟩ := f
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h1
    have := congrFun (add_left_cancel h2) i
    by_cases hij : i = j
    · rw [hij]
    · simp [unit, Ne.symm hij] at this
  · simp only at h1 h2
    have := congrFun h2 i
    rw [h1] at this
    simp only [Pi.add_apply, unit] at this
    split_ifs at this <;> lia

theorem exists_edge {x y : Fin d → ℤ} (h : H.Adj x y) :
    ∃ e : HEdge H, s(e.1.1, e.1.1 + unit e.1.2) = s(x, y) := by
  obtain ⟨i, rfl | rfl⟩ := H.adj_sub h
  · exact ⟨⟨(x, i), h⟩, rfl⟩
  · exact ⟨⟨(y, i), h.symm⟩, Sym2.eq_swap⟩

theorem orients (H : (grid d).Subgraph) : Orients H.coe (src (H := H)) tgt where
  adj e := e.2
  inj e f h := by
    refine Subtype.ext (edge_injective ?_)
    simpa [src, tgt] using congrArg (Sym2.map Subtype.val) h
  surj x y h := by
    obtain ⟨e, he⟩ := exists_edge (H := H) h
    refine ⟨e, Sym2.map.injective Subtype.val_injective ?_⟩
    simpa [src, tgt] using he

theorem finite_edges (hf : H.verts.Finite) : Finite (HEdge H) := by
  have := hf.to_subtype
  refine Finite.of_injective (β := H.verts × Fin d) (fun e ↦ (src e, e.1.2)) fun e f h ↦ ?_
  simp only [Prod.mk.injEq, src, Subtype.mk.injEq] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

theorem card_edges : Nat.card (HEdge H) = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (fun e ↦ ⟨s(e.1.1, e.1.1 + unit e.1.2), e.2⟩) ⟨fun e f h ↦ ?_, ?_⟩)
  · exact Subtype.ext (edge_injective (Subtype.ext_iff.mp h))
  · rintro ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ x y =>
      obtain ⟨e, he⟩ := exists_edge hz
      exact ⟨e, Subtype.ext he⟩

variable {R : Type*} [CommRing R]

/-- A finitely supported function vanishes away from the edges of `H`. -/
def Supported (H : (grid d).Subgraph) (f : Edge d →₀ R) : Prop :=
  ∀ e, f e ≠ 0 → H.Adj e.1 (e.1 + unit e.2)

variable [Fintype (HEdge H)]

theorem Supported.eq_sum {f : Edge d →₀ R} (hf : Supported H f) (g : Edge d) :
    f g = ∑ e : HEdge H, if e.1 = g then f e.1 else 0 := by
  by_cases hg : f g = 0
  · rw [hg, eq_comm]
    refine sum_eq_zero fun e _ ↦ ?_
    split_ifs with h
    · rw [h, hg]
    · rfl
  · rw [sum_eq_single ⟨g, hf g hg⟩ (fun e _ he ↦ ite_eq_right fun h ↦ he (Subtype.ext h)) (by simp)]
    simp

/-- The net flow into a vertex, as a sum over edges. -/
theorem Supported.sum_flow {f : Edge d →₀ R} (hf : Supported H f) (x : Fin d → ℤ) :
    ∑ i, (f (x - unit i, i) - f (x, i)) =
      ∑ e : HEdge H, ((if e.1.1 + unit e.1.2 = x then 1 else 0) - (if e.1.1 = x then 1 else 0)) *
        f e.1 := by
  have h1 : ∑ i, f (x - unit i, i) =
      ∑ e : HEdge H, if e.1.1 + unit e.1.2 = x then f e.1 else 0 := by
    rw [sum_congr rfl fun i _ ↦ hf.eq_sum _, sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [sum_eq_single e.1.2 (fun i _ hi ↦ ite_eq_right fun h ↦ hi (by rw [h])) (by simp)]
    refine if_congr ?_ rfl rfl
    rw [Prod.ext_iff, eq_sub_iff_add_eq]
    simp
  have h2 : ∑ i, f (x, i) = ∑ e : HEdge H, if e.1.1 = x then f e.1 else 0 := by
    rw [sum_congr rfl fun i _ ↦ hf.eq_sum _, sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [sum_eq_single e.1.2 (fun i _ hi ↦ ite_eq_right fun h ↦ hi (by rw [h])) (by simp)]
    refine if_congr ?_ rfl rfl
    rw [Prod.ext_iff]
    simp
  rw [sum_sub_distrib, h1, h2, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ ↦ by simp [sub_mul]

variable [Fintype H.verts]

/-- Cycles of `H` are the vectors in the kernel of the reduced incidence matrix. -/
theorem mem_cycleSpace_iff (r : H.verts) {f : Edge d →₀ ℚ} :
    f ∈ cycleSpace H ↔ Supported H f ∧
      (redInc (src (H := H)) tgt r).map (Int.cast : ℤ → ℚ) *ᵥ (fun e ↦ f e.1) = 0 := by
  refine and_congr_right fun hf ↦ ?_
  have hx (x : H.verts) : ∑ i, (f (x.1 - unit i, i) - f (x.1, i)) =
      ∑ e, (inc (src (H := H)) tgt x e : ℚ) * f e.1 := by
    rw [Supported.sum_flow hf]
    refine sum_congr rfl fun e _ ↦ ?_
    simp [inc, src, tgt, Subtype.ext_iff]
  constructor
  · intro h
    ext v
    exact (hx v.1).symm.trans (h v.1)
  · intro h x
    by_cases hxv : x ∈ H.verts
    swap
    · rw [Supported.sum_flow hf]
      refine sum_eq_zero fun e _ ↦ ?_
      rw [ite_eq_right fun h : e.1.1 + unit e.1.2 = x ↦ hxv (h ▸ (tgt e).2),
        ite_eq_right fun h : e.1.1 = x ↦ hxv (h ▸ (src e).2)]
      simp
    have h0 (v : H.verts) (hv : v ≠ r) : ∑ e, (inc (src (H := H)) tgt v e : ℚ) * f e.1 = 0 :=
      congrFun h ⟨v, hv⟩
    have hr : ∑ e, (inc (src (H := H)) tgt r e : ℚ) * f e.1 = 0 := by
      have h1 : ∑ v, ∑ e, (inc (src (H := H)) tgt v e : ℚ) * f e.1 = 0 := by
        rw [sum_comm]
        refine sum_eq_zero fun e _ ↦ ?_
        have := sum_mul_inc (s := src (H := H)) (t := tgt) 1 e
        rw [← sum_mul, ← Int.cast_sum]
        simp only [Pi.one_apply, one_mul, sub_self] at this
        rw [this, Int.cast_zero, zero_mul]
      rwa [sum_eq_single r (fun v _ hv ↦ h0 v hv) (by simp)] at h1
    rw [hx ⟨x, hxv⟩]
    by_cases hxr : ⟨x, hxv⟩ = r
    · rw [hxr, hr]
    · exact h0 _ hxr

omit [Fintype H.verts] in
open scoped Classical in
/-- A function on the edges of `H`, extended by zero. -/
def extend (z : HEdge H → ℤ) : Edge d →₀ ℤ :=
  Finsupp.onFinset (univ.map (Function.Embedding.subtype fun e ↦ H.Adj e.1 (e.1 + unit e.2)))
    (fun g ↦ if h : H.Adj g.1 (g.1 + unit g.2) then z ⟨g, h⟩ else 0) fun g hg ↦ by
      by_cases h : H.Adj g.1 (g.1 + unit g.2)
      · exact mem_map.mpr ⟨⟨g, h⟩, mem_univ _, rfl⟩
      · simp [h] at hg

omit [Fintype H.verts] in
theorem extend_apply (z : HEdge H → ℤ) (e : HEdge H) : extend z e.1 = z e := by
  rw [extend, Finsupp.onFinset_apply, dite_eq_left e.2]

omit [Fintype H.verts] in
theorem supported_extend (z : HEdge H → ℤ) : Supported H (extend z) := by
  intro g hg
  by_contra h
  rw [extend, Finsupp.onFinset_apply, dite_eq_right h] at hg
  exact hg rfl

omit [Fintype H.verts] [Fintype (HEdge H)] in
theorem supported_toRat {f : Edge d →₀ ℤ} : Supported H (toRat f) ↔ Supported H f :=
  forall_congr' fun e ↦ by simp [toRat]

theorem toRat_mem_cycleSpace_iff (r : H.verts) {f : Edge d →₀ ℤ} :
    toRat f ∈ cycleSpace H ↔ Supported H f ∧
      redInc (src (H := H)) tgt r *ᵥ (fun e ↦ f e.1) = 0 := by
  rw [mem_cycleSpace_iff r, supported_toRat]
  refine and_congr_right fun _ ↦ ?_
  simp only [funext_iff, mulVec, dotProduct, map_apply, Pi.zero_apply, toRat,
    Finsupp.mapRange_apply]
  exact forall_congr' fun v ↦ by exact_mod_cast Iff.rfl

omit [Fintype H.verts] in
/-- The Gram determinant as the determinant of a matrix product over the edges of `H`. -/
theorem gramDet_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → Edge d →₀ ℤ}
    (hv : ∀ i, Supported H (v i)) :
    gramDet v = ((of fun i (e : HEdge H) ↦ v i e.1) * (of fun i (e : HEdge H) ↦ v i e.1)ᵀ).det := by
  rw [gramDet]
  congr 1
  ext i j
  rw [of_apply, Matrix.mul_apply, Finsupp.sum]
  rw [sum_subset (s₂ := univ.map
    (Function.Embedding.subtype fun e : Edge d ↦ H.Adj e.1 (e.1 + unit e.2)))
    (fun g hg ↦ mem_map.mpr ⟨⟨g, hv i g (Finsupp.mem_support_iff.mp hg)⟩, mem_univ _, rfl⟩)
    fun g _ hg ↦ by rw [Finsupp.notMem_support_iff.mp hg, zero_mul], sum_map]
  rfl

/-- The fundamental cycles as vectors on the edges of `ℤ^d`. -/
abbrev fundamental (c : Matrix (HEdge H) (HEdge H) ℤ) (T : Finset (HEdge H)) (e : {e // e ∉ T}) :
    Edge d →₀ ℤ :=
  extend fun f ↦ c f e

section Basis

variable {r : H.verts} {T : Finset (HEdge H)} {c : Matrix (HEdge H) (HEdge H) ℤ}

open scoped Classical in
theorem fundamental_mem (hc : IsFundamental (src (H := H)) tgt r T c) (e : {e // e ∉ T}) :
    toRat (fundamental c T e) ∈ cycleSpace H := by
  refine (toRat_mem_cycleSpace_iff r).mpr ⟨supported_extend _, ?_⟩
  ext v
  simp only [fundamental, extend_apply]
  exact congrArg (fun B : Matrix _ _ ℤ ↦ B v e.1) hc.cycle

open scoped Classical in
theorem linearIndependent_fundamental (hc : IsFundamental (src (H := H)) tgt r T c) :
    LinearIndependent ℚ fun e ↦ toRat (fundamental c T e) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha e
  have h := DFunLike.congr_fun ha e.1.1
  rw [Finsupp.finsetSum_apply, sum_eq_single e] at h
  · simpa [toRat, fundamental, extend_apply, hc.off _ e.2] using h
  · intro f _ hf
    have : e.1 ≠ f.1 := fun h' ↦ hf (Subtype.ext h'.symm)
    simp [toRat, fundamental, extend_apply, hc.off _ e.2, this]
  · simp

open scoped Classical in
theorem span_fundamental (hc : IsFundamental (src (H := H)) tgt r T c) :
    Submodule.span ℚ (Set.range fun e ↦ toRat (fundamental c T e)) = cycleSpace H := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_
  · rintro _ ⟨e, rfl⟩
    exact fundamental_mem hc e
  obtain ⟨hs, hf⟩ := (mem_cycleSpace_iff r).mp hf
  have hz := hc.sum_eq_cast hf
  have : f = ∑ e : {e // e ∉ T}, f e.1.1 • toRat (fundamental c T e) := by
    ext g
    rw [Finsupp.finsetSum_apply]
    by_cases hg : H.Adj g.1 (g.1 + unit g.2)
    · refine (hz ⟨g, hg⟩).trans (sum_congr rfl fun e _ ↦ ?_)
      have := extend_apply (fun f ↦ c f e) ⟨g, hg⟩
      simp only at this
      simp [toRat, fundamental, this, mul_comm]
    · have h0 : f g = 0 := by_contra fun h ↦ hg (hs g h)
      rw [h0, eq_comm]
      refine sum_eq_zero fun e _ ↦ ?_
      have : extend (fun f ↦ c f e) g = 0 := by_contra fun h ↦ hg (supported_extend _ g h)
      simp [toRat, fundamental, this]
  rw [this]
  exact Submodule.sum_mem _ fun e _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self e))

open scoped Classical in
theorem finrank_eq (hc : IsFundamental (src (H := H)) tgt r T c) :
    Module.finrank ℚ (cycleSpace H) = Fintype.card {e // e ∉ T} := by
  rw [← span_fundamental hc, finrank_span_eq_card (linearIndependent_fundamental hc)]

omit [Fintype (HEdge H)] [Fintype H.verts] in
/-- Integral vectors that are independent over `ℚ` have no integral relation on the edges. -/
theorem eq_zero_of_vecMul {ι : Type*} [Fintype ι] {v : ι → Edge d →₀ ℤ}
    (hv : ∀ i, Supported H (v i)) (hi : LinearIndependent ℚ fun i ↦ toRat (v i)) {u : ι → ℤ}
    (hu : u ᵥ* (of fun i (e : HEdge H) ↦ v i e.1) = 0) : u = 0 := by
  have h := Fintype.linearIndependent_iff.mp hi (fun i ↦ (u i : ℚ)) ?_
  · ext i
    exact_mod_cast h i
  ext g
  rw [Finsupp.finsetSum_apply]
  by_cases hg : H.Adj g.1 (g.1 + unit g.2)
  · have := congrFun hu ⟨g, hg⟩
    simp only [vecMul, dotProduct, of_apply, Pi.zero_apply] at this
    simpa [toRat] using congrArg (Int.cast : ℤ → ℚ) this
  · refine sum_eq_zero fun i _ ↦ ?_
    have : v i g = 0 := by_contra fun h ↦ hg (hv i g h)
    simp [toRat, this]

end Basis

/-- The data of a finite connected subgraph: a spanning tree with its fundamental cycles. -/
theorem exists_data [DecidableEq (HEdge H)] (hH : H.Connected) :
    ∃ (r : H.verts) (T : Finset (HEdge H)) (c : Matrix (HEdge H) (HEdge H) ℤ),
      IsFundamental (src (H := H)) tgt r T c ∧ #T + 1 = Fintype.card H.verts := by
  have hG : H.coe.Connected := SimpleGraph.Subgraph.connected_iff'.mp hH
  obtain ⟨r⟩ := hG.nonempty
  obtain ⟨T, hT, hc⟩ := exists_connects (orients H) hG
  obtain ⟨c, h⟩ := exists_isFundamental hT hc r
  exact ⟨r, T, c, h, hc⟩

end TreeGrid

open TreeGrid TreeMatrix TreeCycles

variable {d : ℕ}

/-- The dimension of the space of cycles of a finite connected graph is its number of edges minus
its number of vertices plus one. -/
theorem finrank_cycleSpace {H : (grid d).Subgraph} (hf : H.verts.Finite) (hH : H.Connected) :
    Module.finrank ℚ (cycleSpace H) + H.verts.ncard = H.edgeSet.ncard + 1 := by
  classical
  have := hf.fintype
  have := finite_edges hf
  have := Fintype.ofFinite (HEdge H)
  obtain ⟨r, T, c, hc, hT⟩ := exists_data hH
  have h1 := card_le_univ T
  rw [finrank_eq hc, ← card_edges, Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, ← hT, Fintype.card_subtype_compl, Fintype.card_coe]
  lia

/-- Cycles with entries `0`, `1` and `-1` span the space of cycles of a finite connected graph. -/
theorem span_cycleSpace {H : (grid d).Subgraph} (hf : H.verts.Finite) (hH : H.Connected) :
    Submodule.span ℚ {f | ∃ v : Edge d →₀ ℤ, (∀ e, v e = 0 ∨ v e = 1 ∨ v e = -1) ∧
      toRat v = f ∧ f ∈ cycleSpace H} = cycleSpace H := by
  classical
  have := hf.fintype
  have := finite_edges hf
  have := Fintype.ofFinite (HEdge H)
  obtain ⟨r, T, c, hc, hT⟩ := exists_data hH
  refine le_antisymm (Submodule.span_le.mpr fun f ⟨_, _, _, h⟩ ↦ h) ?_
  nth_rw 1 [← span_fundamental hc]
  refine Submodule.span_mono ?_
  rintro _ ⟨e, rfl⟩
  refine ⟨fundamental c T e, fun g ↦ ?_, rfl, fundamental_mem hc e⟩
  by_cases hg : H.Adj g.1 (g.1 + unit g.2)
  · rw [fundamental, extend_apply _ ⟨g, hg⟩]
    exact hc.entry _ _
  · exact Or.inl (by_contra fun h ↦ hg (supported_extend _ g h))

/-- **Covolume of the integral cycles.** For a finite connected subgraph of `ℤ^d` the least Gram
determinant of an integral basis of its cycles is its number of spanning trees. -/
theorem gram_cycleSpace {H : (grid d).Subgraph} (hf : H.verts.Finite) (hH : H.Connected) :
    gram (cycleSpace H) = treeCount H.coe := by
  classical
  have := hf.fintype
  have := finite_edges hf
  have := Fintype.ofFinite (HEdge H)
  obtain ⟨r, T, c, hc, hT⟩ := exists_data hH
  have hι : Fintype.card (Fin (Module.finrank ℚ (cycleSpace H))) +
      Fintype.card {v // v ≠ r} = Fintype.card (HEdge H) := by
    have h1 := card_le_univ T
    have h2 := card_ne_add_one r
    rw [Fintype.card_fin, finrank_eq hc, Fintype.card_subtype_compl, Fintype.card_coe]
    lia
  let e : Fin (Module.finrank ℚ (cycleSpace H)) ≃ {e // e ∉ T} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, finrank_eq hc])
  have hmem : treeCount H.coe ∈ {k : ℕ | ∃ v : Fin (Module.finrank ℚ (cycleSpace H)) →
      Edge d →₀ ℤ, LinearIndependent ℚ (fun i ↦ toRat (v i)) ∧
        (∀ i, toRat (v i) ∈ cycleSpace H) ∧ (k : ℤ) = gramDet v} := by
    refine ⟨fun i ↦ fundamental c T (e i), (linearIndependent_fundamental hc).comp e e.injective,
      fun i ↦ fundamental_mem hc _, ?_⟩
    rw [gramDet_eq (H := H) fun i ↦ supported_extend _, ← det_fundamental (orients H) hc e hι]
    congr 1
    ext i j
    simp [Matrix.mul_apply, extend_apply]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro k ⟨v, hv, hv', hk⟩
  have hs i := ((toRat_mem_cycleSpace_iff r).mp (hv' i)).1
  have h := treeCount_le_det (orients H) (r := r)
    (A := of fun i (e : HEdge H) ↦ v i e.1) ?_ (fun u hu ↦ eq_zero_of_vecMul hs hv hu) hι
  · rw [← gramDet_eq hs, ← hk] at h
    exact_mod_cast h
  · ext x i
    exact congrFun ((toRat_mem_cycleSpace_iff r).mp (hv' i)).2 x

end StatMech.CutCount
