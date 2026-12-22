module

public import StatMech.Finite.Forest.Cactus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Equality in the forest inequality holds only on cactus graphs

`forest_domination` is an equality exactly when the edges with nonzero coupling form a cactus
(`forest_domination_eq_iff`).

By `forestGap_insert`, a vanishing gap stays zero when edges are deleted or contracted, and the
squared correlation of the ends of an edge then does not depend on the signs. If two different
cycles share an edge `e`, deleting and contracting other edges leaves three parallel edges
`e, f, g`. There the squared correlation of the two ends through `f` and `g` does depend on whether
the signs of `f` and `g` agree.
-/

@[expose] public section
noncomputable section
open Classical Finset Real
namespace StatMech.Network

variable {V E : Type*} (G : Network V E) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (K : E → ℝ)

/-! ### Deleting and contracting edges -/

/-- If the gap of `D + e` vanishes, so does the gap of `D`. If moreover `e` has nonzero coupling,
the gap of the contraction vanishes and the squared correlation of the ends of `e` in `D` is the
same for all signs. -/
private theorem forestGap_insert_eq_zero {D : Finset E} {e : E} (he : e ∉ D)
    (hloop : G.src e ≠ G.dst e) (h : G.forestGap K (insert e D) = 0) :
    G.forestGap K D = 0 ∧ (K e ≠ 0 → (G.contract e).forestGap K D = 0 ∧
      ∃ c, ∀ ε, 1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2 = c) := by
  let y := fun b ↦ sinh (K b) ^ 2
  let p := (G.contract e).forestSum y D / G.forestSum y D
  let t := y e * p / (1 + y e * p)
  let ρ := fun ε ↦ (1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2) / p
  let J := (Weight.uniform (E → Bool)).expect fun ε ↦ log (1 - t + t * ρ ε) - t * log (ρ ε)
  obtain ⟨heq, hJ⟩ : G.forestGap K (insert e D) =
      (1 - t) * G.forestGap K D + t * (G.contract e).forestGap K D + 1 / 2 * J ∧ 0 ≤ J :=
    G.forestGap_insert K D e he hloop
  have hy (b : E) : 0 ≤ y b := sq_nonneg _
  have hp : 0 < p := div_pos (zero_lt_one.trans_le ((G.contract e).one_le_forestSum hy D))
    (zero_lt_one.trans_le (G.one_le_forestSum hy D))
  have hyp : 0 ≤ y e * p := mul_nonneg (hy e) hp.le
  have hd : 0 < 1 + y e * p := by linarith
  have ht0 : 0 ≤ t := div_nonneg hyp hd.le
  have ht1 : 0 < 1 - t := sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
  have a₁ := mul_nonneg ht1.le (G.forestGap_nonneg K D)
  have a₂ := mul_nonneg ht0 ((G.contract e).forestGap_nonneg K D)
  rw [h] at heq
  refine ⟨(mul_eq_zero.mp (by linarith)).resolve_left ht1.ne', fun hK ↦ ?_⟩
  have ht : 0 < t := div_pos (mul_pos (sq_pos_iff.mpr (sinh_ne_zero.mpr hK)) hp) hd
  refine ⟨(mul_eq_zero.mp (by linarith)).resolve_left ht.ne', p, fun ε ↦ ?_⟩
  have hρ (ε : E → Bool) : 0 < ρ ε :=
    div_pos (sub_pos.mpr (G.signCorrelation_sq_lt_one K ε D hloop)) hp
  have hterm (ε : E → Bool) : 0 ≤ log (1 - t + t * ρ ε) - t * log (ρ ε) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr one_pos)
      (Set.mem_Ioi.mpr (hρ ε)) ht1.le ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at h
    exact sub_nonneg.mpr h
  have hJ0 : J = 0 := by linarith
  have hsum : ∑ ε : E → Bool, (log (1 - t + t * ρ ε) - t * log (ρ ε)) = 0 := by
    simp only [J, Weight.expect, Weight.uniform, one_smul] at hJ0
    exact (smul_eq_zero.mp hJ0).resolve_left (inv_ne_zero (Weight.total_pos _).ne')
  have h0 := (sum_eq_zero_iff_of_nonneg fun ε _ ↦ hterm ε).mp hsum ε (mem_univ ε)
  have h1 : ρ ε = 1 := by
    by_contra hne
    have h := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr one_pos)
      (Set.mem_Ioi.mpr (hρ ε)) (Ne.symm hne) ht1 ht (sub_add_cancel 1 t)
    simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at h
    linarith
  exact (div_eq_one_iff_eq hp.ne').mp h1

/-- Edges with zero coupling do not change the gap. -/
private theorem forestGap_insert_of_zero {D : Finset E} {e : E} (he : e ∉ D) (h0 : K e = 0) :
    G.forestGap K (insert e D) = G.forestGap K D := by
  by_cases hloop : G.src e = G.dst e
  · exact G.forestGap_insert_of_loop K he hloop
  rw [(G.forestGap_insert K D e he hloop).1]
  simp [h0]

private theorem forestGap_filter (D : Finset E) :
    G.forestGap K (D.filter fun e ↦ K e ≠ 0) = G.forestGap K D := by
  have key (Z D' : Finset E) (hZ : ∀ b ∈ Z, K b = 0) :
      G.forestGap K (Z ∪ D') = G.forestGap K D' := by
    induction Z using Finset.induction_on with
    | empty => rw [empty_union]
    | @insert b Z _ ih =>
      have ih := ih fun c hc ↦ hZ c (mem_insert_of_mem hc)
      rw [insert_union]
      by_cases hb : b ∈ Z ∪ D'
      · rwa [insert_eq_of_mem hb]
      · rwa [G.forestGap_insert_of_zero K hb (hZ b (mem_insert_self b Z))]
  have h := key (D.filter fun e ↦ K e = 0) (D.filter fun e ↦ K e ≠ 0) fun b hb ↦
    (mem_filter.mp hb).2
  rw [← h, filter_union_filter_not_eq]

/-- A vanishing gap stays zero when edges are deleted. -/
private theorem forestGap_eq_zero_of_subset {D D' : Finset E} (hs : D' ⊆ D)
    (h : G.forestGap K D = 0) : G.forestGap K D' = 0 := by
  have key (Z : Finset E) (h : G.forestGap K (Z ∪ D') = 0) : G.forestGap K D' = 0 := by
    induction Z using Finset.induction_on with
    | empty => rwa [empty_union] at h
    | @insert b Z _ ih =>
      rw [insert_union] at h
      by_cases hb : b ∈ Z ∪ D'
      · rw [insert_eq_of_mem hb] at h
        exact ih h
      by_cases hloop : G.src b = G.dst b
      · rw [G.forestGap_insert_of_loop K hb hloop] at h
        exact ih h
      · exact ih (G.forestGap_insert_eq_zero K hb hloop h).1
  exact key (D \ D') (by rwa [sdiff_union_of_subset hs])

/-! ### Three parallel edges -/

omit [Fintype E] [DecidableEq E] in
private theorem signCorrelation_comm (ε : E → Bool) (D : Finset E) (i j : V) :
    G.signCorrelation K ε D i j = G.signCorrelation K ε D j i := by
  simp only [signCorrelation, mul_comm]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem eq_of_linked_empty {x y : V} (h : G.Linked ∅ x y) : x = y :=
  G.eq_of_compatible ∅ (σ := id) (by simp [Compatible]) h

omit [Fintype E] in
/-- Two parallel edges `f, g` joining the ends of `e`: one minus the squared correlation of the
ends is the inverse square of `cosh K_f cosh K_g ± sinh K_f sinh K_g`, with the product of the
signs of `f` and `g`. -/
private theorem one_sub_sq_correlation_pair (ε : E → Bool) {e f g : E} (hfg : f ≠ g)
    (hloop : G.src e ≠ G.dst e)
    (hf : G.src e = G.src f ∧ G.dst f = G.dst e ∨ G.src e = G.dst f ∧ G.src f = G.dst e)
    (hg : G.src e = G.src g ∧ G.dst g = G.dst e ∨ G.src e = G.dst g ∧ G.src g = G.dst e) :
    (1 - G.signCorrelation K ε {f, g} (G.src e) (G.dst e) ^ 2) *
      (cosh (K f) * cosh (K g) +
        Tilt.sign (ε f) * Tilt.sign (ε g) * (sinh (K f) * sinh (K g))) ^ 2 = 1 := by
  have hends (D : Finset E) {b : E}
      (hb : G.src e = G.src b ∧ G.dst b = G.dst e ∨ G.src e = G.dst b ∧ G.src b = G.dst e) :
      G.signCorrelation K ε D (G.src b) (G.dst b) =
        G.signCorrelation K ε D (G.src e) (G.dst e) := by
    rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, ← h₂, signCorrelation_comm]
  -- after contracting `e` both edges are loops
  have hcon (D : Finset E) {b : E} (hbD : b ∉ D)
      (hb : G.src e = G.src b ∧ G.dst b = G.dst e ∨ G.src e = G.dst b ∧ G.src b = G.dst e) :
      (G.contract e).signPartition K ε (insert b D) = (G.contract e).signPartition K ε D *
        (cosh (K b) + Tilt.sign (ε b) * sinh (K b)) := by
    have : (G.contract e).src b = (G.contract e).dst b := by
      rw [contract_src, contract_dst]
      rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [← h₁, h₂, collapse_src, collapse_dst]
      · rw [← h₁, h₂, collapse_src, collapse_dst]
    rw [(G.contract e).signPartition_insert K ε D hbD, this, signCorrelation_self, mul_one]
  have hgf : f ∉ ({g} : Finset E) := by simpa using hfg
  have hne : ¬ G.Linked ∅ (G.src e) (G.dst e) := fun h ↦ hloop (G.eq_of_linked_empty h)
  -- the graph with the single edge `g`
  have z₁ := G.signPartition_insert K ε ∅ (notMem_empty g)
  rw [hends ∅ hg, G.signCorrelation_of_not_linked K ε ∅ hne, signPartition_empty, one_mul,
    mul_zero, add_zero, insert_empty_eq] at z₁
  have c₁ := hcon ∅ (notMem_empty g) hg
  rw [signPartition_empty, one_mul, insert_empty_eq, G.signPartition_contract K ε {g} hloop,
    z₁] at c₁
  -- the graph with both edges
  have z₂ := G.signPartition_insert K ε {g} hgf
  rw [hends {g} hf, z₁] at z₂
  have c₂ := hcon {g} hgf hf
  rw [G.signPartition_contract K ε {f, g} hloop, G.signPartition_contract K ε {g} hloop, z₁,
    c₁] at c₂
  have hs (b : Bool) : Tilt.sign b ^ 2 = 1 := by cases b <;> simp [Tilt.sign]
  have hsf := hs (ε f)
  have hsg := hs (ε g)
  have hZ : G.signPartition K ε {f, g} = cosh (K f) * cosh (K g) +
      Tilt.sign (ε f) * Tilt.sign (ε g) * (sinh (K f) * sinh (K g)) := by
    rw [z₂]
    linear_combination Tilt.sign (ε f) * sinh (K f) * c₁
  rw [← hZ]
  have hm : G.signPartition K ε {f, g} * G.signCorrelation K ε {f, g} (G.src e) (G.dst e) =
      cosh (K f) * (Tilt.sign (ε g) * sinh (K g)) +
        Tilt.sign (ε f) * sinh (K f) * cosh (K g) := by
    linear_combination c₂ - hZ
  have hprod : (1 - G.signCorrelation K ε {f, g} (G.src e) (G.dst e) ^ 2) *
      G.signPartition K ε {f, g} ^ 2 = G.signPartition K ε {f, g} ^ 2 -
        (G.signPartition K ε {f, g} *
          G.signCorrelation K ε {f, g} (G.src e) (G.dst e)) ^ 2 := by ring
  rw [hprod, hm, hZ]
  calc _ = (cosh (K f) ^ 2 - Tilt.sign (ε f) ^ 2 * sinh (K f) ^ 2) *
        (cosh (K g) ^ 2 - Tilt.sign (ε g) ^ 2 * sinh (K g) ^ 2) := by ring
    _ = 1 := by rw [hsf, hsg, one_mul, one_mul, cosh_sq_sub_sinh_sq, cosh_sq_sub_sinh_sq, one_mul]

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem linked_insert_of_loop {b : E} (hb : G.src b = G.dst b) (A : Finset E) (x y : V) :
    G.Linked (insert b A) x y ↔ G.Linked A x y := by
  rw [linked_insert, hb]
  constructor
  · rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact h
    · exact Eq.trans h₁ h₂
    · exact Eq.trans h₁ h₂
  · exact .inl

/-- Three edges `e, f, g` that join the same two clusters of `A` make the gap positive. -/
private theorem forestGap_ne_zero_of_three (A : Finset E) (G : Network V E) {e f g : E}
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) (heA : e ∉ A) (hfA : f ∉ A) (hgA : g ∉ A)
    (hA : ∀ b ∈ A, K b ≠ 0) (he : K e ≠ 0) (hf : K f ≠ 0) (hg : K g ≠ 0)
    (hn : ¬ G.Linked A (G.src e) (G.dst e))
    (lf : G.Linked (insert f A) (G.src e) (G.dst e))
    (lg : G.Linked (insert g A) (G.src e) (G.dst e)) :
    G.forestGap K (insert e (insert f (insert g A))) ≠ 0 := by
  induction A using Finset.induction_on generalizing G with
  | empty =>
    intro h
    have hloop : G.src e ≠ G.dst e := fun h ↦ hn (congrArg (G.block ∅) h)
    have hends {b : E} (l : G.Linked (insert b ∅) (G.src e) (G.dst e)) :
        G.src e = G.src b ∧ G.dst b = G.dst e ∨ G.src e = G.dst b ∧ G.src b = G.dst e := by
      rw [linked_insert] at l
      exact (l.resolve_left hn).imp
        (fun h ↦ ⟨G.eq_of_linked_empty h.1, G.eq_of_linked_empty h.2⟩)
        (fun h ↦ ⟨G.eq_of_linked_empty h.1, G.eq_of_linked_empty h.2⟩)
    rw [insert_empty_eq] at h
    obtain ⟨c, hc⟩ :=
      ((G.forestGap_insert_eq_zero K (by simp [hef, heg]) hloop h).2 he).2
    -- compare equal signs on `f` and `g` with opposite ones
    have h₁ := G.one_sub_sq_correlation_pair K (fun _ ↦ false) hfg hloop (hends lf) (hends lg)
    have h₂ := G.one_sub_sq_correlation_pair K (Function.update (fun _ ↦ false) f true) hfg hloop
      (hends lf) (hends lg)
    rw [hc] at h₁ h₂
    rw [Function.update_self, Function.update_of_ne hfg.symm] at h₂
    simp only [Tilt.sign, Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one] at h₁ h₂
    have hc0 : c ≠ 0 := fun h ↦ by simp [h] at h₁
    have h4 : c * (4 * (cosh (K f) * cosh (K g)) * (sinh (K f) * sinh (K g))) = 0 := by
      linear_combination h₁ - h₂
    exact mul_ne_zero hc0 (mul_ne_zero (mul_ne_zero four_ne_zero
      (mul_ne_zero (cosh_pos _).ne' (cosh_pos _).ne'))
      (mul_ne_zero (sinh_ne_zero.mpr hf) (sinh_ne_zero.mpr hg))) h4
  | @insert b A hb ih =>
    intro h
    rw [mem_insert, not_or] at heA hfA hgA
    have hA' : ∀ c ∈ A, K c ≠ 0 := fun c hc ↦ hA c (mem_insert_of_mem hc)
    have hbD : b ∉ insert e (insert f (insert g A)) := by
      simp only [mem_insert, not_or]
      exact ⟨Ne.symm heA.1, Ne.symm hfA.1, Ne.symm hgA.1, hb⟩
    rw [insert_comm g b, insert_comm f b, insert_comm e b] at h
    rw [insert_comm] at lf lg
    by_cases hloop : G.src b = G.dst b
    · rw [G.linked_insert_of_loop hloop] at hn lf lg
      rw [G.forestGap_insert_of_loop K hbD hloop] at h
      exact ih G heA.2 hfA.2 hgA.2 hA' hn lf lg h
    · rw [← linked_contract] at hn lf lg
      exact ih (G.contract b) heA.2 hfA.2 hgA.2 hA' hn lf lg
        ((G.forestGap_insert_eq_zero K hbD hloop h).2 (hA b (mem_insert_self b A))).1

/-! ### Two cycles through one edge -/

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- A cycle through `e` without `e` is a smallest set linking the ends of `e`. -/
private theorem IsCircuit.linked_erase {G : Network V E} {C : Finset E} (hC : G.IsCircuit C)
    {e : E} (he : e ∈ C) : G.Linked (C.erase e) (G.src e) (G.dst e) ∧
      ∀ f ∈ C.erase e, ¬ G.Linked ((C.erase e).erase f) (G.src e) (G.dst e) := by
  constructor
  · by_contra h
    refine hC.1 ?_
    rw [← insert_erase he]
    exact (G.isForest_insert_iff_not_linked (notMem_erase e C)).mpr ⟨hC.2 e he, h⟩
  · intro f hf
    obtain ⟨hfe, hfC⟩ := mem_erase.mp hf
    rw [erase_right_comm]
    exact hC.2 f hfC e (mem_erase.mpr ⟨Ne.symm hfe, he⟩)

/-- If all couplings in `D` are nonzero and the gap vanishes, `D` is a cactus. -/
private theorem isCactus_of_forestGap {D : Finset E} (hK : ∀ e ∈ D, K e ≠ 0)
    (h : G.forestGap K D = 0) : G.IsCactus D := by
  intro C₁ h₁ C₂ h₂ c₁ c₂ hd
  by_contra hne
  obtain ⟨e, he₁, he₂⟩ := not_disjoint_iff.mp hd
  obtain ⟨lP, mP⟩ := c₁.linked_erase he₁
  obtain ⟨lQ, mQ⟩ := c₂.linked_erase he₂
  have hP : C₁.erase e ⊆ D.erase e := erase_subset_erase e h₁
  have hQ : C₂.erase e ⊆ D.erase e := erase_subset_erase e h₂
  have hPQ : C₁.erase e ≠ C₂.erase e := fun h ↦ hne <| by
    rw [← insert_erase he₁, h, insert_erase he₂]
  generalize C₁.erase e = P at *
  generalize C₂.erase e = Q at *
  -- `f` lies on the first path and not on the second
  obtain ⟨f, hfP, hfQ⟩ : ∃ f ∈ P, f ∉ Q := by
    by_contra! hsub
    obtain ⟨x, hxQ, hxP⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hPQ⟩)
    exact mQ x hxQ (G.linked_mono P (subset_erase.mpr ⟨hsub, hxP⟩) lP)
  have hS : (P ∪ Q).erase f ⊆ D.erase e := (erase_subset f _).trans (union_subset hP hQ)
  -- `A` is a largest set between `P - f` and `P ∪ Q - f` that does not link the ends of `e`
  obtain ⟨A, hA, hmax⟩ := exists_max_image (((P ∪ Q).erase f).powerset.filter fun A ↦
      P.erase f ⊆ A ∧ ¬ G.Linked A (G.src e) (G.dst e)) card
    ⟨P.erase f, mem_filter.mpr ⟨mem_powerset.mpr (erase_subset_erase f subset_union_left),
      subset_rfl, mP f hfP⟩⟩
  obtain ⟨hAS, hPA, hnA⟩ := mem_filter.mp hA
  rw [mem_powerset] at hAS
  obtain ⟨g, hgS, hgA⟩ : ∃ g ∈ (P ∪ Q).erase f, g ∉ A := by
    by_contra! hsub
    exact hnA (G.linked_mono Q
      ((subset_erase.mpr ⟨subset_union_right, hfQ⟩).trans hsub) lQ)
  have lf : G.Linked (insert f A) (G.src e) (G.dst e) :=
    G.linked_mono P (subset_insert_iff.mpr hPA) lP
  have lg : G.Linked (insert g A) (G.src e) (G.dst e) := by
    by_contra hng
    have := hmax (insert g A) <| mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hgS hAS), hPA.trans (subset_insert g A), hng⟩
    rw [card_insert_of_notMem hgA] at this
    exact Nat.not_succ_le_self _ this
  have hfD := mem_erase.mp (hP hfP)
  have hgD := mem_erase.mp (hS hgS)
  have hAD : A ⊆ D := (hAS.trans hS).trans (erase_subset e D)
  have heD : e ∈ D := h₁ he₁
  refine forestGap_ne_zero_of_three K A G hfD.1.symm hgD.1.symm (ne_of_mem_erase hgS).symm
    (fun h ↦ notMem_erase e D (hS (hAS h))) (fun h ↦ notMem_erase f _ (hAS h)) hgA
    (fun b hb ↦ hK b (hAD hb)) (hK e heD) (hK f hfD.2) (hK g hgD.2) hnA lf lg ?_
  exact G.forestGap_eq_zero_of_subset K
    (insert_subset heD (insert_subset hfD.2 (insert_subset hgD.2 hAD))) h

/-! ### The equality case -/

/-- The gap vanishes exactly when the edges with nonzero coupling form a cactus, that is, when no
two different cycles made of such edges share an edge. Loops are allowed: a loop is a cycle that
shares its edge with no other cycle. -/
theorem forestGap_eq_zero_iff (D : Finset E) :
    G.forestGap K D = 0 ↔ G.IsCactus (D.filter fun e ↦ K e ≠ 0) := by
  rw [← forestGap_filter]
  exact ⟨G.isCactus_of_forestGap K fun e he ↦ (mem_filter.mp he).2,
    G.forestGap_eq_zero_of_isCactus K⟩

/-- The equality case of `forest_domination`: the two sides agree exactly when the edges with
nonzero coupling form a cactus. -/
theorem forest_domination_eq_iff :
    1 / 2 * log (G.forestSum (fun e ↦ sinh (K e) ^ 2) univ) =
        (Weight.uniform (E → Bool)).expect (fun ε ↦ log (G.signPartition K ε univ)) ↔
      G.IsCactus (univ.filter fun e ↦ K e ≠ 0) := by
  rw [← forestGap_eq_zero_iff, forestGap, sub_eq_zero, eq_comm]

/-- When every coupling is nonzero, equality forces the whole multigraph to be a cactus. -/
theorem isCactus_of_forestGap_eq_zero (hK : ∀ e, K e ≠ 0) (h : G.forestGap K univ = 0) :
    G.IsCactus univ :=
  G.isCactus_of_forestGap K (fun e _ ↦ hK e) h

end StatMech.Network
