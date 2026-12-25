module

public import StatMech.FK.Continuity.Boxes
public import StatMech.Percolation.LongRange.Model

/-!
# Cluster weight one is independent percolation

For `q = 1` the edges are independent, and free and wired boundary conditions give the same law. The
probability of an infinite cluster that is defined through finite volumes is then the probability of
an infinite cluster in independent percolation on `ℤ^d`, for every summable kernel.
-/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory
open scoped NNReal
namespace StatMech.Network

attribute [-instance] Fintype.decidablePiFintype

/-! ## Free and wired boundary conditions -/

/-- For `q = 1` the law depends only on the activities. -/
theorem chance_fk_one {V V' E : Type*} [Fintype V] [Fintype V'] [Fintype E] (G : Network V E)
    (G' : Network V' E) {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) (P : Finset E → Prop) :
    chance (G.fk v hv 1 zero_lt_one) P = chance (G'.fk v hv 1 zero_lt_one) P := by
  have h : ∀ A, (G.fk v hv 1 zero_lt_one).mass A = (G'.fk v hv 1 zero_lt_one).mass A := fun A ↦ by
    change bondMass v A * 1 ^ G.count A = bondMass v A * 1 ^ G'.count A
    rw [one_pow, one_pow]
  simp only [chance_eq, h]

theorem wiredTheta_eq_freeTheta {V : Type*} {J : Sym2 V → ℝ≥0}
    (hJ : ∀ x, Summable fun y ↦ (J s(x, y) : ℝ)) (x : V) :
    wiredTheta J 1 zero_lt_one x = freeTheta J 1 zero_lt_one x := by
  refine le_antisymm (ciInf_mono ⟨0, Set.forall_mem_range.mpr fun Λ ↦ chance_nonneg _ _⟩
    fun Λ ↦ ?_) (freeTheta_le_wiredTheta hJ le_rfl x)
  have h := mul_wiredArm_le (c := 1) hJ zero_lt_one Λ.property fun Δ hΛ ↦
    (one_mul _).trans_le (chance_fk_one _ (wiredBoxNet Δ) _ _).le
  rwa [one_mul] at h

/-! ## The law of finitely many bits -/

open Peapods.LongRange

variable {d : ℕ}

/-- The open pairs inside a finite set of vertices. -/
def openIn (Δ : Finset (Vertex d)) (ω : Config d) : Finset Δ.sym2 := {e | ω e.val = true}

theorem mem_openIn {Δ : Finset (Vertex d)} {ω : Config d} {e : Δ.sym2} :
    e ∈ openIn Δ ω ↔ ω e.val = true := by simp [openIn]

/-- The couplings of a kernel at inverse temperature `β`. -/
def kernelCoupling (K : Kernel d) (β : ℝ) (e : Sym2 (Vertex d)) : ℝ≥0 :=
  (β * K.pairWeight e).toNNReal

theorem coe_kernelCoupling (K : Kernel d) {β : ℝ} (hβ : 0 ≤ β) (e : Sym2 (Vertex d)) :
    (kernelCoupling K β e : ℝ) = β * K.pairWeight e :=
  Real.coe_toNNReal _ (mul_nonneg hβ (K.pairWeight_nonneg e))

/-- The open pairs in a finite set have the random-cluster law with `q = 1`. -/
theorem law_openIn (K : Kernel d) {β : ℝ} (hβ : 0 ≤ β) (Δ : Finset (Vertex d))
    (Q : Finset Δ.sym2 → Prop) : (K.law β).real {ω | Q (openIn Δ ω)} =
      chance (freeBox (kernelCoupling K β) 1 zero_lt_one Δ) Q := by
  set μ := OAI.ProductCylinder.finiteLaw Δ.sym2 (K.edgeProb β)
  set Z : ℝ := ∏ e : Δ.sym2, Real.exp (kernelCoupling K β e)
  have hZ : 0 < Z := prod_pos fun e _ ↦ Real.exp_pos _
  let g : (Δ.sym2 → Bool) ≃ Finset Δ.sym2 :=
    { toFun := fun ξ ↦ {e | ξ e = true}
      invFun := fun A e ↦ decide (e ∈ A)
      left_inv := fun ξ ↦ by
        funext e
        simp
      right_inv := fun A ↦ by
        ext e
        simp }
  have hmass : ∀ ξ, μ.real {ξ} =
      (freeBox (kernelCoupling K β) 1 zero_lt_one Δ).mass (g ξ) / Z := by
    intro ξ
    rw [OAI.ProductCylinder.finite_mass]
    change _ = (∏ e ∈ g ξ, (Real.exp (kernelCoupling K β e) - 1)) * 1 ^ _ / Z
    rw [one_pow, mul_one, show g ξ = univ.filter fun e ↦ ξ e = true from rfl, prod_filter,
      ← prod_div_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    have hp : (K.edgeProb β e.val : ℝ) = 1 - Real.exp (-(kernelCoupling K β e.val : ℝ)) := by
      rw [coe_kernelCoupling K hβ]
      change 1 - Real.exp (-(max β 0 * K.pairWeight e.val)) = _
      rw [max_eq_left hβ]
    have he := (Real.exp_pos (kernelCoupling K β e.val)).ne'
    split_ifs
    · rw [hp, Real.exp_neg]
      field_simp
    · rw [hp, Real.exp_neg]
      field_simp
      ring
  have hsum : ∀ Q : Finset Δ.sym2 → Prop, μ.real {ξ | Q (g ξ)} =
      (∑ A, (freeBox (kernelCoupling K β) 1 zero_lt_one Δ).mass A * if Q A then 1 else 0) / Z := by
    intro Q
    have hset : {ξ | Q (g ξ)} = ((univ.filter fun ξ ↦ Q (g ξ) : Finset _) : Set _) := by
      ext ξ
      simp
    rw [hset, ← sum_measureReal_singleton, sum_filter, sum_div, ← g.sum_comp]
    refine sum_congr rfl fun ξ _ ↦ ?_
    rw [hmass]
    split_ifs <;> simp
  have htotal := hsum fun _ ↦ True
  simp only [Set.ofPred_true, probReal_univ, ite_true, mul_one] at htotal
  have hZ' := (eq_div_iff hZ.ne').mp htotal
  rw [one_mul] at hZ'
  rw [chance_eq, ← hZ', ← hsum Q, Measure.real, Measure.real]
  congr 1
  exact OAI.ProductCylinder.cylinder_probability Δ.sym2 (K.edgeProb β) {ξ | Q (g ξ)}

/-! ## Finite paths -/

theorem linked_openIn_mono {Δ Δ' : Finset (Vertex d)} (h : Δ ⊆ Δ') {ω : Config d} {x y : Δ}
    (hl : (boxNet Δ).Linked (openIn Δ ω) x y) :
    (boxNet Δ').Linked (openIn Δ' ω) ⟨x.val, h x.property⟩ ⟨y.val, h y.property⟩ := by
  refine linked_mono _ _ (fun e' he' ↦ ?_) ((lumps_box h).linked_of hl)
  obtain ⟨e, he, heq⟩ := mem_lump.mp he'
  obtain rfl := Option.some.inj heq
  have hω : ω e.val = true := mem_openIn.mp he
  exact mem_openIn.mpr hω

theorem connected_of_linked {Δ : Finset (Vertex d)} {ω : Config d} {x y : Δ}
    (hl : (boxNet Δ).Linked (openIn Δ ω) x y) : Connected ω x.val y.val := by
  have := (boxNet Δ).eq_of_compatible _ (σ := fun v ↦ Connected ω x.val v.val)
    (fun e he ↦ propext ?_) hl
  · exact this.mp .refl
  · change Connected ω x.val ((boxNet Δ).src e).val ↔ Connected ω x.val ((boxNet Δ).dst e).val
    by_cases hne : ((boxNet Δ).src e).val = ((boxNet Δ).dst e).val
    · rw [hne]
    · have hadj : Adj ω ((boxNet Δ).src e).val ((boxNet Δ).dst e).val :=
        ⟨hne, (congrArg ω (ends_eq e.val)).trans (mem_openIn.mp he)⟩
      exact ⟨fun h ↦ h.tail hadj, fun h ↦ h.tail (adj_symm hadj)⟩

theorem exists_linked_of_connected {ω : Config d} {x y : Vertex d} (h : Connected ω x y) :
    ∃ (Δ : Finset (Vertex d)) (hx : x ∈ Δ) (hy : y ∈ Δ),
      (boxNet Δ).Linked (openIn Δ ω) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => exact ⟨{x}, mem_singleton_self x, mem_singleton_self x, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨Δ, hx, hb, hl⟩ := ih
    have hsub : Δ ⊆ insert c Δ := subset_insert c Δ
    refine ⟨insert c Δ, hsub hx, mem_insert_self c Δ, (linked_openIn_mono hsub hl).trans ?_⟩
    let e : (insert c Δ).sym2 := ⟨s(b, c), mk_mem_sym2_iff.mpr ⟨hsub hb, mem_insert_self c Δ⟩⟩
    have he : e ∈ openIn (insert c Δ) ω := mem_openIn.mpr hbc.2
    have hl := (boxNet (insert c Δ)).edge_linked _ he
    rcases Sym2.eq_iff.mp (ends_eq s(b, c)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [show (boxNet (insert c Δ)).src e = ⟨b, hsub hb⟩ from Subtype.ext h₁,
        show (boxNet (insert c Δ)).dst e = ⟨c, mem_insert_self c Δ⟩ from Subtype.ext h₂] at hl
    · rw [show (boxNet (insert c Δ)).src e = ⟨c, mem_insert_self c Δ⟩ from Subtype.ext h₁,
        show (boxNet (insert c Δ)).dst e = ⟨b, hsub hb⟩ from Subtype.ext h₂] at hl
      exact Eq.symm hl

/-! ## The probability of an infinite cluster -/

/-- The cluster of the origin is not contained in `Λ`. -/
def Leaves (Λ : Finset (Vertex d)) : Set (Config d) := {ω | ∃ z ∉ Λ, Connected ω 0 z}

theorem measurableSet_leaves (Λ : Finset (Vertex d)) : MeasurableSet (Leaves Λ) := by
  have : Leaves Λ = ⋃ z : {z // z ∉ Λ}, {ω : Config d | Connected ω 0 z.val} := by
    ext ω
    simp [Leaves]
  rw [this]
  exact MeasurableSet.iUnion fun z ↦ measurableSet_connected 0 z.val

theorem law_leaves (K : Kernel d) {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (Vertex d)) :
    (K.law β).real (Leaves Λ) = ⨆ Δ : {Δ : Finset (Vertex d) // Λ ⊆ Δ},
      freeArm (kernelCoupling K β) 1 zero_lt_one 0 Λ Δ.val := by
  let L : {Δ : Finset (Vertex d) // Λ ⊆ Δ} → Set (Config d) := fun Δ ↦
    {ω | ∃ y z : Δ.val, y.val = 0 ∧ z.val ∉ Λ ∧ (boxNet Δ.val).Linked (openIn Δ.val ω) y z}
  have hL : Leaves Λ = ⋃ Δ, L Δ := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨z, hz, hc⟩
      obtain ⟨Δ, h₀, hzΔ, hl⟩ := exists_linked_of_connected hc
      exact ⟨⟨Δ ∪ Λ, subset_union_right⟩, _, _, rfl, hz, linked_openIn_mono subset_union_left hl⟩
    · rintro ⟨Δ, y, z, hy, hz, hl⟩
      exact ⟨z.val, hz, hy ▸ connected_of_linked hl⟩
  have hmono : ∀ Δ Δ', Δ.val ⊆ Δ'.val → L Δ ⊆ L Δ' := fun Δ Δ' h ω ⟨y, z, hy, hz, hl⟩ ↦
    ⟨⟨y.val, h y.property⟩, ⟨z.val, h z.property⟩, hy, hz, linked_openIn_mono h hl⟩
  have hdir : Directed (· ⊆ ·) L := fun Δ Δ' ↦
    ⟨⟨Δ.val ∪ Δ'.val, Δ.property.trans subset_union_left⟩, hmono _ _ subset_union_left,
      hmono _ _ subset_union_right⟩
  rw [hL, Measure.real, hdir.measure_iUnion, ENNReal.toReal_iSup fun _ ↦ measure_ne_top _ _]
  exact iSup_congr fun Δ ↦ law_openIn K hβ Δ.val fun A ↦
    ∃ y z : Δ.val, y.val = 0 ∧ z.val ∉ Λ ∧ (boxNet Δ.val).Linked A y z

theorem infiniteAt_eq : InfiniteAt (d := d) 0 = ⋂ Λ : {Λ : Finset (Vertex d) // 0 ∈ Λ},
    Leaves Λ.val := by
  ext ω
  rw [Set.mem_iInter]
  constructor
  · intro h Λ
    obtain ⟨z, hz, hzΛ⟩ := h.exists_notMem_finset Λ.val
    exact ⟨z, hzΛ, hz⟩
  · intro h hfin
    obtain ⟨z, hz, hc⟩ := h ⟨hfin.toFinset, hfin.mem_toFinset.mpr .refl⟩
    exact hz (hfin.mem_toFinset.mpr hc)

theorem freeTheta_one (K : Kernel d) {β : ℝ} (hβ : 0 ≤ β) :
    freeTheta (kernelCoupling K β) 1 zero_lt_one 0 = K.theta β := by
  have : Nonempty {Λ : Finset (Vertex d) // 0 ∈ Λ} := ⟨⟨{0}, mem_singleton_self 0⟩⟩
  have hanti : ∀ Λ Λ' : Finset (Vertex d), Λ ⊆ Λ' → Leaves Λ' ⊆ Leaves Λ :=
    fun Λ Λ' h ω ⟨z, hz, hc⟩ ↦ ⟨z, fun hz' ↦ hz (h hz'), hc⟩
  have hdir : Directed (· ⊇ ·) fun Λ : {Λ : Finset (Vertex d) // 0 ∈ Λ} ↦ Leaves Λ.val :=
    fun Λ Λ' ↦ ⟨⟨Λ.val ∪ Λ'.val, mem_union_left _ Λ.property⟩, hanti _ _ subset_union_left,
      hanti _ _ subset_union_right⟩
  have hlim : (K.law β) (⋂ Λ : {Λ : Finset (Vertex d) // 0 ∈ Λ}, Leaves Λ.val) =
      ⨅ Λ : {Λ : Finset (Vertex d) // 0 ∈ Λ}, (K.law β) (Leaves Λ.val) :=
    hdir.measure_iInter (fun Λ ↦ (measurableSet_leaves Λ.val).nullMeasurableSet)
      ⟨⟨{0}, mem_singleton_self 0⟩, measure_ne_top _ _⟩
  rw [Kernel.theta, infiniteAt_eq, Measure.real, hlim,
    ENNReal.toReal_iInf fun _ ↦ measure_ne_top _ _]
  exact iInf_congr fun Λ ↦ (law_leaves K hβ Λ.val).symm

/-- For `q = 1` the definition through finite volumes gives the probability of an infinite cluster
in independent percolation on `ℤ^d`, for every summable kernel. -/
theorem wiredTheta_one (K : Peapods.LongRange.Kernel d) {β : ℝ} (hβ : 0 ≤ β) :
    wiredTheta (fun e ↦ (β * K.pairWeight e).toNNReal) 1 zero_lt_one 0 = K.theta β := by
  refine (wiredTheta_eq_freeTheta (fun x ↦ ?_) 0).trans (freeTheta_one K hβ)
  have h : Summable fun y ↦ β * K.J (x - y) :=
    ((Equiv.subLeft x).summable_iff.mpr K.summable).mul_left β
  exact h.congr fun y ↦ (coe_kernelCoupling K hβ s(x, y)).symm

end StatMech.Network
