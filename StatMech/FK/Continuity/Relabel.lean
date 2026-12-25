module

public import StatMech.FK.Continuity.Boxes

/-!
# Boxes under an injective map

The complete graph on a finite vertex set `U` has one edge for each unordered pair. A box with
couplings `J` is compared with `U` by a map that is injective on the box. The free law on the box
is dominated by the law on `U`, and the law on `U` is dominated by the wired law on the box, if the
couplings agree.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.Network

variable {V U : Type*}

/-! ## Unordered pairs -/

theorem sym2_eq_of_map_eq {ψ : V → U} {Λ : Finset V} (hψ : Set.InjOn ψ Λ) {e f : Sym2 V}
    (he : e ∈ Λ.sym2) (hf : f ∈ Λ.sym2) (h : e.map ψ = f.map ψ) : e = f := by
  induction e using Sym2.ind with
  | _ a b =>
  induction f using Sym2.ind with
  | _ c d =>
  obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.mp he
  obtain ⟨hc, hd⟩ := mk_mem_sym2_iff.mp hf
  rw [Sym2.map_mk, Sym2.map_mk] at h
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [hψ ha hc h₁, hψ hb hd h₂]
  · rw [hψ ha hd h₁, hψ hb hc h₂, Sym2.eq_swap]

/-- The two ends of the image of an edge, in one of the two orders. -/
theorem out_map (ψ : V → U) (e : Sym2 V) :
    (ψ (Quot.out e).1 = (Quot.out (e.map ψ)).1 ∧ ψ (Quot.out e).2 = (Quot.out (e.map ψ)).2) ∨
      (ψ (Quot.out e).1 = (Quot.out (e.map ψ)).2 ∧ ψ (Quot.out e).2 = (Quot.out (e.map ψ)).1) := by
  refine Sym2.eq_iff.mp ?_
  rw [ends_eq]
  conv_rhs => rw [← ends_eq e]
  rfl

/-! ## The complete graph -/

/-- The complete graph on `U`, with one edge for each unordered pair. Loops are allowed. -/
def pairNet (U : Type*) : Network U (Sym2 U) where
  src e := (Quot.out e).1
  dst e := (Quot.out e).2

variable [Fintype U]

omit [Fintype U] in
theorem pairAct_nonneg (K : Sym2 U → ℝ≥0) (e : Sym2 U) : 0 ≤ Real.exp (K e) - 1 :=
  sub_nonneg.mpr (Real.one_le_exp (K e).coe_nonneg)

/-- The random-cluster law on the complete graph with couplings `K`. -/
def pairLaw (K : Sym2 U → ℝ≥0) (q : ℝ) (hq : 0 < q) : Weight (Finset (Sym2 U)) :=
  (pairNet U).fk (fun e ↦ Real.exp (K e) - 1) (pairAct_nonneg K) q hq

variable {J : Sym2 V → ℝ≥0} {K : Sym2 U → ℝ≥0} {q : ℝ} {ψ : V → U} {Λ : Finset V}

/-- The image of the open edges of a box. -/
def boxImage (ψ : V → U) (Λ : Finset V) : Finset Λ.sym2 → Finset (Sym2 U) :=
  lump fun e ↦ some (e.val.map ψ)

omit [Fintype U] in
theorem lumps_pair (hψ : Set.InjOn ψ Λ) : Lumps (boxNet Λ) (pairNet U) (fun x ↦ ψ x.val)
    fun e ↦ some (e.val.map ψ) where
  inj x y h := Subtype.ext (hψ x.property y.property h)
  loop e he := absurd he (by simp)
  ends e e' he := by
    obtain rfl := Option.some.inj he
    exact out_map ψ e.val

/-- The free law on a box is dominated by the law on the complete graph. -/
theorem chance_box_le_pair (hψ : Set.InjOn ψ Λ)
    (hJK : ∀ x ∈ Λ, ∀ y ∈ Λ, J s(x, y) ≤ K s(ψ x, ψ y)) (hq : 1 ≤ q)
    {P : Finset (Sym2 U) → Prop} (hP : Monotone P) :
    chance (freeBox J q (zero_lt_one.trans_le hq) Λ) (fun A ↦ P (boxImage ψ Λ A)) ≤
      chance (pairLaw K q (zero_lt_one.trans_le hq)) P := by
  have hv : ∀ e : Λ.sym2, 0 ≤ Real.exp (J e) - 1 := fun e ↦
    sub_nonneg.mpr (Real.one_le_exp (J e).coe_nonneg)
  refine ((lumps_pair hψ).chance_eq hv _ P).le.trans
    (chance_fk_mono _ (pairAct_nonneg K) (fun e' ↦ ?_) hq hP)
  by_cases he : ∃ e : Λ.sym2, e.val.map ψ = e'
  · obtain ⟨⟨e, he⟩, rfl⟩ := he
    rw [lumpAct_exp {⟨e, he⟩} fun f ↦ ?_, sum_singleton]
    · refine sub_le_sub_right (Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr ?_)) 1
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.mp he
        exact hJK x hx y hy
    · rw [mem_singleton, Option.some.injEq]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext (sym2_eq_of_map_eq hψ f.property he h)⟩
  · rw [lumpAct_exp ∅ fun f ↦ ?_, sum_empty, Real.exp_zero, sub_self]
    · exact pairAct_nonneg K e'
    · exact ⟨fun h ↦ absurd h (notMem_empty f), fun h ↦ absurd ⟨f, Option.some.inj h⟩ he⟩

theorem mem_sym2_univ (e : Sym2 U) : e ∈ (univ : Finset U).sym2 :=
  mem_sym2_iff.mpr fun x _ ↦ mem_univ x

omit [Fintype U] in
/-- A bijection of the vertices maps the complete graph to itself. -/
theorem lumps_symm (σ : U ≃ U) : Lumps (pairNet U) (pairNet U) σ fun e ↦ some (e.map σ) where
  inj := σ.injective
  loop e he := absurd he (by simp)
  ends e e' he := by
    obtain rfl := Option.some.inj he
    exact out_map σ e

/-- A symmetry of the couplings is a symmetry of the law. -/
theorem chance_pair_symm (σ : U ≃ U) (hσ : ∀ a b, K s(σ a, σ b) = K s(a, b)) (hq : 0 < q)
    (P : Finset (Sym2 U) → Prop) :
    chance (pairLaw K q hq) (fun A ↦ P (lump (fun e ↦ some (e.map σ)) A)) =
      chance (pairLaw K q hq) P := by
  have h := (lumps_symm σ).chance_eq (pairAct_nonneg K) hq P
  have hact : lumpAct (fun e ↦ some (e.map σ)) (fun e ↦ Real.exp (K e) - 1) univ =
      fun e ↦ Real.exp (K e) - 1 := by
    funext e'
    have he : (e'.map σ.symm).map σ = e' := by
      rw [Sym2.map_map, show (σ ∘ σ.symm : U → U) = id from funext σ.apply_symm_apply, Sym2.map_id]
      rfl
    rw [lumpAct_exp {e'.map σ.symm} fun f ↦ ?_, sum_singleton]
    · have hK : ∀ e, K (e.map σ) = K e := fun e ↦ by
        induction e using Sym2.ind with
        | _ a b => exact hσ a b
      rw [← hK, he]
    · rw [mem_singleton, Option.some.injEq]
      exact ⟨fun h ↦ h ▸ he, fun h ↦ Sym2.map.injective σ.injective (h.trans he.symm)⟩
  simp only [hact] at h
  exact h

/-- An arm from `a` to the outside of a set `Λ`, in the complete graph and in the wired box. -/
theorem chance_pair_le_wiredArm (K : Sym2 U → ℝ≥0) (hq : 1 ≤ q) {Λ : Finset U} {a : U}
    (ha : a ∈ Λ) : chance (pairLaw K q (zero_lt_one.trans_le hq))
      (fun A ↦ ∃ z ∉ Λ, (pairNet U).Linked A a z) ≤
        wiredArm K q (zero_lt_one.trans_le hq) a Λ := by
  have hq₀ := zero_lt_one.trans_le hq
  refine le_trans ?_ (freeArm_le_wiredArm (fun x ↦ (hasSum_fintype _).summable) hq ha
    (subset_univ Λ))
  have hL : Lumps (pairNet U) (boxNet (univ : Finset U)) (fun x ↦ ⟨x, mem_univ x⟩)
      fun e ↦ some ⟨e, mem_sym2_univ e⟩ :=
    { inj := fun x y h ↦ congrArg Subtype.val h
      loop := fun e he ↦ absurd he (by simp)
      ends := fun e e' he ↦ by
        obtain rfl := Option.some.inj he
        exact .inl ⟨rfl, rfl⟩ }
  have h := hL.chance_eq (pairAct_nonneg K) hq₀ fun A ↦ ∃ y z : (univ : Finset U), y.val = a ∧
    z.val ∉ Λ ∧ (boxNet univ).Linked A y z
  have hact : lumpAct (fun e : Sym2 U ↦ some (⟨e, mem_sym2_univ e⟩ : (univ : Finset U).sym2))
      (fun e ↦ Real.exp (K e) - 1) univ = fun e ↦ Real.exp (K e.val) - 1 := by
    funext e'
    rw [lumpAct_exp {e'.val} fun f ↦ ?_, sum_singleton]
    rw [mem_singleton, Option.some.injEq]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  simp only [hact] at h
  refine le_trans ?_ h.le
  exact chance_mono _ fun A ⟨z, hz, hl⟩ ↦
    ⟨⟨a, mem_univ a⟩, ⟨z, mem_univ z⟩, rfl, hz, hL.linked_of hl⟩

/-! ## The image of a wired box -/

section Image
variable {V' : Type*} {J' : Sym2 V' → ℝ≥0} {ψ : V → V'}

/-- The image of a vertex of the box. -/
def imageVertex (ψ : V → V') (Λ : Finset V) (x : Λ) : (Λ.image ψ : Finset V') :=
  ⟨ψ x.val, mem_image_of_mem ψ x.property⟩

theorem map_mem_sym2 {e : Sym2 V} (he : e ∈ Λ.sym2) : e.map ψ ∈ (Λ.image ψ).sym2 := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.mp he
    exact mk_mem_sym2_iff.mpr ⟨mem_image_of_mem ψ ha, mem_image_of_mem ψ hb⟩

/-- The image of an edge of the wired box. -/
def imageEdge (ψ : V → V') (Λ : Finset V) :
    Λ.sym2 ⊕ Λ → (Λ.image ψ).sym2 ⊕ (Λ.image ψ : Finset V') :=
  Sum.map (fun e ↦ ⟨e.val.map ψ, map_mem_sym2 e.property⟩) (imageVertex ψ Λ)

theorem lumps_image (hψ : Set.InjOn ψ Λ) : Lumps (wiredBoxNet Λ) (wiredBoxNet (Λ.image ψ))
    (Option.map (imageVertex ψ Λ)) fun e ↦ some (imageEdge ψ Λ e) where
  inj := Option.map_injective fun x y h ↦
    Subtype.ext (hψ x.property y.property (congrArg Subtype.val h))
  loop e he := absurd he (by simp)
  ends e e' he := by
    obtain rfl := Option.some.inj he
    rcases e with e | y
    · refine (out_map ψ e.val).imp (fun h ↦ ⟨?_, ?_⟩) fun h ↦ ⟨?_, ?_⟩
      · exact congrArg some (Subtype.ext h.1)
      · exact congrArg some (Subtype.ext h.2)
      · exact congrArg some (Subtype.ext h.1)
      · exact congrArg some (Subtype.ext h.2)
    · exact .inl ⟨rfl, rfl⟩

/-- The wired arm does not change under a map that preserves the couplings inside the box and the
sums of the couplings to the outside. -/
theorem wiredArm_image (hψ : Set.InjOn ψ Λ)
    (h₁ : ∀ x ∈ Λ, ∀ y ∈ Λ, J' s(ψ x, ψ y) = J s(x, y))
    (h₂ : ∀ x ∈ Λ, ∑' z : {z // z ∉ Λ.image ψ}, (J' s(ψ x, z.val) : ℝ) =
      ∑' z : {z // z ∉ Λ}, (J s(x, z.val) : ℝ)) (hq : 0 < q) {x : V} (hx : x ∈ Λ) :
    wiredArm J' q hq (ψ x) (Λ.image ψ) = wiredArm J q hq x Λ := by
  have hL := lumps_image hψ
  let w : V → ℝ := fun y ↦ ∑' z : {z // z ∉ Λ}, (J s(y, z.val) : ℝ)
  let w' : V' → ℝ := fun y ↦ ∑' z : {z // z ∉ Λ.image ψ}, (J' s(y, z.val) : ℝ)
  have hinj : Function.Injective (imageEdge ψ Λ) := by
    refine Sum.map_injective.mpr ⟨fun e f h ↦ Subtype.ext ?_, fun x y h ↦ Subtype.ext ?_⟩
    · exact sym2_eq_of_map_eq hψ e.property f.property (congrArg Subtype.val h)
    · exact hψ x.property y.property (congrArg Subtype.val h)
  have hact : lumpAct (fun e ↦ some (imageEdge ψ Λ e)) (boxAct J w Λ) univ =
      boxAct J' w' (Λ.image ψ) := by
    have he : boxAct J w Λ = fun e ↦ Real.exp (Sum.elim (fun e : Λ.sym2 ↦ (J e.val : ℝ))
        (fun y : Λ ↦ w y.val) e) - 1 := by
      funext e
      rcases e with e | y <;> rfl
    rw [he]
    have hsingle : ∀ e₀ e, e ∈ ({e₀} : Finset (Λ.sym2 ⊕ Λ)) ↔
        some (imageEdge ψ Λ e) = some (imageEdge ψ Λ e₀) := fun e₀ e ↦ by
      rw [mem_singleton, Option.some.injEq, hinj.eq_iff]
    funext e'
    rcases e' with ⟨e', he'⟩ | ⟨y, hy⟩
    · obtain ⟨e, heΛ, rfl⟩ : ∃ e ∈ Λ.sym2, e.map ψ = e' := by
        induction e' using Sym2.ind with
        | _ a b =>
          obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.mp he'
          obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
          exact ⟨s(x, y), mk_mem_sym2_iff.mpr ⟨hx, hy⟩, rfl⟩
      refine (lumpAct_exp {.inl ⟨e, heΛ⟩} fun f ↦ hsingle _ f).trans ?_
      rw [sum_singleton]
      change Real.exp (J e) - 1 = Real.exp (J' (e.map ψ)) - 1
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.mp heΛ
        rw [Sym2.map_mk, h₁ x hx y hy]
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      refine (lumpAct_exp {.inr ⟨x, hx⟩} fun f ↦ hsingle _ f).trans ?_
      rw [sum_singleton]
      change Real.exp (w x) - 1 = Real.exp (w' (ψ x)) - 1
      rw [show w' (ψ x) = w x from h₂ x hx]
  have h := hL.chance_eq (boxAct_nonneg (J := J) (outside_nonneg J Λ)) hq
    (ToOutside (ψ x) (Λ.image ψ))
  simp only [show lumpAct (fun e ↦ some (imageEdge ψ Λ e))
    (boxAct J (fun y ↦ ∑' z : {z // z ∉ Λ}, (J s(y, z.val) : ℝ)) Λ) univ =
      boxAct J' (fun y ↦ ∑' z : {z // z ∉ Λ.image ψ}, (J' s(y, z.val) : ℝ)) (Λ.image ψ)
    from hact] at h
  refine h.symm.trans (congrArg _ (funext fun A ↦ propext ?_))
  have hl := hL.linked_iff (A := A) (x := some ⟨x, hx⟩) (y := none)
  constructor
  · rintro ⟨y, hy, h⟩
    obtain rfl : y = imageVertex ψ Λ ⟨x, hx⟩ := Subtype.ext hy
    exact ⟨⟨x, hx⟩, rfl, hl.mp h⟩
  · rintro ⟨y, hy, h⟩
    obtain rfl : y = ⟨x, hx⟩ := Subtype.ext hy
    exact ⟨_, rfl, hl.mpr h⟩

end Image

end StatMech.Network
