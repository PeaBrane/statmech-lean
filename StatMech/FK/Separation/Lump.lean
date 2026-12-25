module

public import StatMech.FK.Separation
import StatMech.Potts.Cubic.Volume.Compare

/-!
# Loops, parallel edges and wired vertices

Loops and isolated vertices do not change the law of the connections, and parallel edges act as
one edge. If some vertices are identified, then the probabilities of increasing events increase
for `q ≥ 1`.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

section Chance
variable {Ω : Type*} [Fintype Ω] (μ : Weight Ω)

theorem chance_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : chance μ P ≤ chance μ Q := by
  rw [chance_eq, chance_eq]
  refine div_le_div_of_nonneg_right (sum_le_sum fun ω _ ↦ ?_) μ.pos.le
  refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg ω)
  by_cases hP : P ω
  · rw [ite_eq_left hP, ite_eq_left (h ω hP)]
  · rw [ite_eq_right hP]
    split_ifs <;> norm_num

omit [Fintype Ω] in
theorem monotone_indicator [Preorder Ω] {P : Ω → Prop} (h : Monotone P) :
    Monotone fun ω ↦ if P ω then (1 : ℝ) else 0 := by
  intro a b hab
  change (if P a then (1 : ℝ) else 0) ≤ if P b then 1 else 0
  by_cases hP : P a
  · rw [ite_eq_left hP, ite_eq_left (h hab hP)]
  · rw [ite_eq_right hP]
    split_ifs <;> norm_num

end Chance

variable {V V' E E' : Type*} {G : Network V E} {G' : Network V' E'}

/-! ## Loops, parallel edges and isolated vertices -/

/-- The map `φ` sends an edge of `G` to an edge of `G'` with the same ends, in one of the two
orientations. Where it is not defined, the edge is a loop. -/
structure Lumps (G : Network V E) (G' : Network V' E') (ψ : V → V') (φ : E → Option E') :
    Prop where
  inj : Function.Injective ψ
  loop : ∀ e, φ e = none → G.src e = G.dst e
  ends : ∀ e e', φ e = some e' → (ψ (G.src e) = G'.src e' ∧ ψ (G.dst e) = G'.dst e') ∨
    (ψ (G.src e) = G'.dst e' ∧ ψ (G.dst e) = G'.src e')

variable [Fintype E']

/-- An edge of `G'` is open if one of its preimages is. -/
def lump (φ : E → Option E') (A : Finset E) : Finset E' :=
  univ.filter fun e' ↦ ∃ e ∈ A, φ e = some e'

theorem mem_lump {φ : E → Option E'} {A : Finset E} {e' : E'} :
    e' ∈ lump φ A ↔ ∃ e ∈ A, φ e = some e' := by simp [lump]

section Lumps
variable {ψ : V → V'} {φ : E → Option E'} (h : Lumps G G' ψ φ) {A : Finset E}
include h

/-- A coloring that separates the clusters of the image. -/
theorem Lumps.exists_color (A : Finset E) : ∃ σ : V' → G.Cluster A ⊕ {x // ∀ y, ψ y ≠ x},
    G'.Compatible (lump φ A) σ ∧ (∀ x, σ (ψ x) = .inl (G.block A x)) ∧
      ∀ x, σ x.val = .inr x := by
  let σ : V' → G.Cluster A ⊕ {x // ∀ y, ψ y ≠ x} := fun x ↦
    if hx : ∃ y, ψ y = x then .inl (G.block A hx.choose) else .inr ⟨x, not_exists.mp hx⟩
  have h₁ : ∀ x, σ (ψ x) = .inl (G.block A x) := by
    intro x
    have hx : ∃ y, ψ y = ψ x := ⟨x, rfl⟩
    change dite _ _ _ = _
    rw [dite_eq_left hx, h.inj hx.choose_spec]
  refine ⟨σ, fun e' he' ↦ ?_, h₁, fun x ↦ dite_eq_right fun ⟨y, hy⟩ ↦ x.property y hy⟩
  obtain ⟨e, he, hφ⟩ := mem_lump.mp he'
  have hl : G.block A (G.src e) = G.block A (G.dst e) := G.edge_linked A he
  rcases h.ends e e' hφ with ⟨hs, hd⟩ | ⟨hd, hs⟩
  · rw [← hs, ← hd, h₁, h₁, hl]
  · rw [← hs, ← hd, h₁, h₁, hl]

theorem Lumps.linked_of {x y : V} (hl : G.Linked A x y) : G'.Linked (lump φ A) (ψ x) (ψ y) := by
  refine G.eq_of_compatible A (σ := fun x ↦ G'.block (lump φ A) (ψ x)) (fun e he ↦ ?_) hl
  change G'.block (lump φ A) (ψ (G.src e)) = G'.block (lump φ A) (ψ (G.dst e))
  rcases hφ : φ e with _ | e'
  · rw [h.loop e hφ]
  · have he' : G'.block (lump φ A) (G'.src e') = G'.block (lump φ A) (G'.dst e') :=
      G'.edge_linked _ (mem_lump.mpr ⟨e, he, hφ⟩)
    rcases h.ends e e' hφ with ⟨hs, hd⟩ | ⟨hd, hs⟩
    · rw [hs, hd, he']
    · rw [hs, hd, he']

theorem Lumps.linked_iff {x y : V} : G'.Linked (lump φ A) (ψ x) (ψ y) ↔ G.Linked A x y := by
  refine ⟨fun hl ↦ ?_, h.linked_of⟩
  obtain ⟨σ, hσ, h₁, -⟩ := h.exists_color A
  have := G'.eq_of_compatible _ hσ hl
  rw [h₁, h₁] at this
  exact Sum.inl.inj this

/-- Every vertex outside the image is one more cluster. -/
theorem Lumps.count_eq [Fintype V] [Fintype V'] : G'.count (lump φ A) =
    G.count A + Fintype.card {x // ∀ y, ψ y ≠ x} := by
  obtain ⟨σ, hσ, h₁, h₂⟩ := h.exists_color A
  let f : G.Cluster A ⊕ {x // ∀ y, ψ y ≠ x} → G'.Cluster (lump φ A) := Sum.elim
    (Quotient.lift (fun x ↦ G'.block (lump φ A) (ψ x)) fun x y hxy ↦
      h.linked_of (Quotient.sound hxy)) fun x ↦ G'.block (lump φ A) x.val
  let g : G'.Cluster (lump φ A) → G.Cluster A ⊕ {x // ∀ y, ψ y ≠ x} :=
    Quotient.lift σ fun x y hxy ↦ G'.eq_of_compatible _ hσ (Quotient.sound hxy)
  have hgf : ∀ c, g (f c) = c := by
    rintro (c | x)
    · exact Quotient.inductionOn c h₁
    · exact h₂ x
  have hf : Function.Surjective f := by
    intro c
    refine Quotient.inductionOn c fun x ↦ ?_
    by_cases hx : ∃ y, ψ y = x
    · obtain ⟨y, rfl⟩ := hx
      exact ⟨.inl (G.block A y), rfl⟩
    · exact ⟨.inr ⟨x, not_exists.mp hx⟩, rfl⟩
  rw [count, count, ← Fintype.card_sum]
  exact (Fintype.card_of_bijective ⟨Function.LeftInverse.injective hgf, hf⟩).symm

end Lumps

/-- The activity of an edge that replaces the edges of `R` over it. -/
def lumpAct (φ : E → Option E') (v : E → ℝ) (R : Finset E) (e' : E') : ℝ :=
  ∏ e ∈ R with φ e = some e', (1 + v e) - 1

omit [Fintype E'] in
theorem lumpAct_nonneg {φ : E → Option E'} {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) (R : Finset E)
    (e' : E') : 0 ≤ lumpAct φ v R e' :=
  sub_nonneg.mpr (one_le_prod₀ fun e _ ↦ by linarith [hv e])

omit [Fintype E'] in
/-- The combined activity of the edges in `s`, if these are the edges over `e'`. -/
theorem lumpAct_exp [Fintype E] {φ : E → Option E'} {g : E → ℝ} {e' : E'} (s : Finset E)
    (hs : ∀ e, e ∈ s ↔ φ e = some e') :
    lumpAct φ (fun e ↦ Real.exp (g e) - 1) univ e' = Real.exp (∑ e ∈ s, g e) - 1 := by
  have : univ.filter (fun e ↦ φ e = some e') = s := by
    ext e
    rw [mem_filter, hs]
    exact ⟨And.right, fun h ↦ ⟨mem_univ e, h⟩⟩
  rw [lumpAct, this, Real.exp_sum]
  simp only [add_sub_cancel]

/-- The sum over all configurations on `E'`, with the activity of one edge split off. -/
theorem sum_split (w : E' → ℝ) (F : Finset E' → ℝ) (C : Finset E') (e' : E') :
    ∑ A, bondMass w A * F (C ∪ A) =
      ∑ A ∈ (univ.erase e').powerset, bondMass w A * F (C ∪ A) +
        w e' * ∑ A ∈ (univ.erase e').powerset, bondMass w A * F (insert e' C ∪ A) := by
  have he : e' ∉ univ.erase e' := notMem_erase _ _
  rw [← powerset_univ, ← insert_erase (mem_univ e'), sum_powerset_insert he, mul_sum]
  simp only [insert_erase (mem_univ e')]
  congr 1
  refine sum_congr rfl fun A hA ↦ ?_
  have : e' ∉ A := fun h ↦ he (mem_powerset.mp hA h)
  rw [bondMass, prod_insert this, ← bondMass, union_insert, insert_union, mul_assoc]

/-- Parallel edges act as one edge, and loops give a factor. -/
theorem sum_lump (φ : E → Option E') (v : E → ℝ) (F : Finset E' → ℝ) (R : Finset E) :
    ∀ C : Finset E', ∑ A ∈ R.powerset, bondMass v A * F (C ∪ lump φ A) =
      (∏ e ∈ R with φ e = none, (1 + v e)) *
        ∑ A, bondMass (lumpAct φ v R) A * F (C ∪ A) := by
  induction R using Finset.induction_on with
  | empty =>
    intro C
    have h₀ : lump φ ∅ = ∅ := by simp [lump]
    have h₁ : ∀ A : Finset E', A ≠ ∅ → bondMass (lumpAct φ v ∅) A = 0 := by
      intro A hA
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hA
      exact prod_eq_zero he (by simp [lumpAct])
    rw [powerset_empty, sum_singleton, filter_empty, prod_empty, one_mul, h₀,
      sum_eq_single_of_mem ∅ (mem_univ _) fun A _ hA ↦ by rw [h₁ A hA, zero_mul]]
    simp [bondMass]
  | insert e R he ih =>
    intro C
    have hb : ∀ A ∈ R.powerset, bondMass v (insert e A) = v e * bondMass v A := fun A hA ↦
      prod_insert fun h ↦ he (mem_powerset.mp hA h)
    rw [sum_powerset_insert he]
    rcases hφ : φ e with _ | e'
    · have h₁ : ∀ A, lump φ (insert e A) = lump φ A := by
        intro A
        ext e'
        simp [mem_lump, hφ]
      have h₂ : lumpAct φ v (insert e R) = lumpAct φ v R := by
        funext e'
        rw [lumpAct, filter_insert, ite_eq_right (by simp [hφ]), lumpAct]
      rw [h₂, filter_insert, ite_eq_left hφ,
        prod_insert fun h ↦ he (mem_filter.mp h).1, add_mul, one_mul, add_mul, ← ih,
        mul_assoc, ← ih, mul_sum]
      congr 1
      exact sum_congr rfl fun A hA ↦ by rw [hb A hA, h₁, mul_assoc]
    · have h₁ : ∀ A, C ∪ lump φ (insert e A) = insert e' C ∪ lump φ A := by
        intro A
        ext f
        simp only [mem_union, mem_lump, mem_insert, exists_eq_or_imp, hφ, Option.some.injEq]
        rw [eq_comm (a := e')]
        tauto
      have h₂ : ∀ f, f ≠ e' → lumpAct φ v (insert e R) f = lumpAct φ v R f := by
        intro f hf
        rw [lumpAct, filter_insert, ite_eq_right (by simpa [hφ] using hf.symm), lumpAct]
      have h₃ : lumpAct φ v (insert e R) e' = (1 + v e) * (1 + lumpAct φ v R e') - 1 := by
        rw [lumpAct, filter_insert, ite_eq_left hφ,
          prod_insert fun h ↦ he (mem_filter.mp h).1, lumpAct, add_sub_cancel]
      have h₄ : ∀ C : Finset E', ∑ A ∈ (univ.erase e').powerset,
          bondMass (lumpAct φ v (insert e R)) A * F (C ∪ A) =
            ∑ A ∈ (univ.erase e').powerset, bondMass (lumpAct φ v R) A * F (C ∪ A) := by
        intro C
        refine sum_congr rfl fun A hA ↦ ?_
        congr 1
        exact prod_congr rfl fun f hf ↦ h₂ f (mem_erase.mp (mem_powerset.mp hA hf)).1
      have h₅ : ∑ A ∈ R.powerset, bondMass v (insert e A) * F (C ∪ lump φ (insert e A)) =
          v e * ∑ A ∈ R.powerset, bondMass v A * F (insert e' C ∪ lump φ A) := by
        rw [mul_sum]
        exact sum_congr rfl fun A hA ↦ by rw [hb A hA, h₁, mul_assoc]
      rw [h₅, ih, ih, filter_insert, ite_eq_right (by simp [hφ]), sum_split _ F C e',
        sum_split _ F (insert e' C) e', sum_split _ F C e', h₄, h₄, h₃, insert_idem]
      ring

variable [Fintype E] [Fintype V] [Fintype V']

/-- The law of the connections does not change. -/
theorem Lumps.chance_eq {ψ : V → V'} {φ : E → Option E'} (h : Lumps G G' ψ φ) {v : E → ℝ}
    (hv : ∀ e, 0 ≤ v e) {q : ℝ} (hq : 0 < q) (P : Finset E' → Prop) :
    chance (G.fk v hv q hq) (fun A ↦ P (lump φ A)) =
      chance (G'.fk (lumpAct φ v univ) (lumpAct_nonneg hv univ) q hq) P := by
  set m := Fintype.card {x // ∀ y, ψ y ≠ x}
  have hκ : 0 < ∏ e with φ e = none, (1 + v e) := prod_pos fun e _ ↦ by linarith [hv e]
  have key : ∀ f : Finset E' → ℝ, q ^ m * ∑ A, (G.fk v hv q hq).mass A * f (lump φ A) =
      (∏ e with φ e = none, (1 + v e)) *
        ∑ A, (G'.fk (lumpAct φ v univ) (lumpAct_nonneg hv univ) q hq).mass A * f A := by
    intro f
    have := sum_lump φ v (fun A ↦ q ^ G'.count A * f A) univ ∅
    simp only [powerset_univ, empty_union] at this
    rw [mul_sum]
    calc _ = ∑ A, bondMass v A * (q ^ G'.count (lump φ A) * f (lump φ A)) := by
          refine sum_congr rfl fun A _ ↦ ?_
          change q ^ m * (bondMass v A * q ^ G.count A * _) = _
          rw [h.count_eq, pow_add]
          ring
      _ = _ := this
      _ = _ := by
        congr 1
        exact sum_congr rfl fun A _ ↦ (mul_assoc _ _ _).symm
  have h₁ := key fun A ↦ if P A then 1 else 0
  have h₂ := key fun _ ↦ 1
  simp only [mul_one] at h₂
  rw [Network.chance_eq, Network.chance_eq, ← mul_div_mul_left _ _ (pow_pos hq m).ne', h₁, h₂,
    mul_div_mul_left _ _ hκ.ne']

/-! ## Monotonicity -/

theorem chance_fk_mono {v w : E → ℝ} (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hvw : v ≤ w)
    {q : ℝ} (hq : 1 ≤ q) {P : Finset E → Prop} (hP : Monotone P) :
    chance (G.fk v hv q (zero_lt_one.trans_le hq)) P ≤
      chance (G.fk w hw q (zero_lt_one.trans_le hq)) P :=
  G.fk_stochastic_mono hv hvw hq le_rfl (monotone_indicator hP)

/-- Wiring increases the probabilities of increasing events. -/
theorem chance_le_wire {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) {q : ℝ} (hq : 1 ≤ q) (T : Set V)
    {P : Finset E → Prop} (hP : Monotone P) :
    chance (G.fk v hv q (zero_lt_one.trans_le hq)) P ≤
      chance ((G.wireSet T).fk v hv q (zero_lt_one.trans_le hq)) P := by
  refine Weight.expect_holley _ _ (fun A B ↦ ?_) (monotone_indicator hP)
  have hc := Cubic.Volume.count_hom G (G.wireSet T)
    (fun x ↦ if h : x ∈ T then none else some ⟨x, h⟩) (A := A) (B := B) (C := A ∩ B)
    (D := A ∪ B) (fun e he ↦ ⟨(mem_inter.mp he).1,
      (G.wireSet T).edge_linked B (mem_inter.mp he).2⟩)
    fun e he ↦ (mem_union.mp he).elim (fun h ↦ .inr ⟨e, h, rfl, rfl⟩) .inl
  change bondMass v A * q ^ G.count A * (bondMass v B * q ^ (G.wireSet T).count B) ≤
    bondMass v (A ∩ B) * q ^ G.count (A ∩ B) *
      (bondMass v (A ∪ B) * q ^ (G.wireSet T).count (A ∪ B))
  have hb : bondMass v (A ∩ B) * bondMass v (A ∪ B) = bondMass v A * bondMass v B := by
    rw [mul_comm]
    exact prod_union_inter
  calc _ = bondMass v A * bondMass v B * q ^ (G.count A + (G.wireSet T).count B) := by
        rw [pow_add]
        ring
    _ ≤ bondMass v A * bondMass v B * q ^ (G.count (A ∩ B) + (G.wireSet T).count (A ∪ B)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hc)
          (mul_nonneg (prod_nonneg fun e _ ↦ hv e) (prod_nonneg fun e _ ↦ hv e))
    _ = _ := by
        rw [← hb, pow_add]
        ring

omit [Fintype E] in
/-- A vertex is joined to the wired set if and only if its cluster meets this set. -/
theorem linked_wireSet_none {T : Set V} {A : Finset E} {x : V} (hx : x ∉ T) :
    (G.wireSet T).Linked A (some ⟨x, hx⟩) none ↔ Meets T (G.cluster A x) := by
  let π : V → Option {x // x ∉ T} := fun x ↦ if h : x ∈ T then none else some ⟨x, h⟩
  have hπ : ∀ {x} (h : x ∉ T), π x = some ⟨x, h⟩ := fun h ↦ dite_eq_right h
  have hπ' : ∀ {x}, x ∈ T → π x = none := fun h ↦ dite_eq_left h
  constructor
  · intro h
    by_contra hm
    let σ : Option {x // x ∉ T} → Prop := fun o ↦ ∃ y ∈ G.cluster A x, y ∉ T ∧ π y = o
    have hσ : ∀ z, σ (π z) ↔ z ∈ G.cluster A x := by
      intro z
      constructor
      · rintro ⟨y, hy, hyT, hyz⟩
        rw [hπ hyT] at hyz
        by_cases hz : z ∈ T
        · rw [hπ' hz] at hyz
          exact absurd hyz (by simp)
        · rw [hπ hz, Option.some.injEq, Subtype.mk.injEq] at hyz
          exact hyz ▸ hy
      · exact fun hz ↦ ⟨z, hz, fun hzT ↦ hm ⟨z, hz, hzT⟩, rfl⟩
    have := (G.wireSet T).eq_of_compatible A (σ := σ) (fun e he ↦ propext ?_) h
    · obtain ⟨y, -, hyT, hy⟩ := this.mp ⟨x, (G.isCells A).self x, hx, hπ hx⟩
      rw [hπ hyT] at hy
      exact absurd hy (by simp)
    · change σ (π _) ↔ σ (π _)
      rw [hσ, hσ]
      exact closed_of_mem ((G.isCells A).mem x) e he
  · rintro ⟨z, hz, hzT⟩
    have := linked_map (G := G) (G' := G.wireSet T) (f := π) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (mem_cluster.mp hz)
    rwa [hπ hx, hπ' hzT] at this

/-- The second form of Lemma 2.1 of Wu and Yang, for the law with activities. -/
theorem fk_joined_ge {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (S T : Set V) : ((2 - q) / 500) ^ 2 *
        chance ((G.wireSet T).fk v hv q (zero_lt_one.trans_le hq)) (G.Joined S T) ≤
      chance (G.fk v hv q (zero_lt_one.trans_le hq)) (G.Joined S T) := by
  have hp : ∀ e, v e / (1 + v e) ∈ Set.Icc (0 : ℝ) 1 := fun e ↦
    ⟨div_nonneg (hv e) (by linarith [hv e]), (div_le_one (by linarith [hv e])).mpr
      (by linarith)⟩
  rw [← rc_chance_eq_fk _ hv _ hp, ← rc_chance_eq_fk _ hv _ hp]
  exact G.rc_joined_ge hp hq hq₂ S T

end StatMech.Network
