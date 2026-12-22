module

public import StatMech.Finite.Product
public import StatMech.Potts.Coupling
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Occurrence of a rigid open pattern in a finite random-cluster network

Fix a set `S` of vertices and a set `P` of edges inside `S`. Suppose an event forces the edges
of `P` to be open, all other edges inside `S` to be closed, `S` to be connected to a root, and
the open edges from each outside vertex to `S` to lie in a given family. `pattern_le` bounds its
probability by a Potts expectation without any conditioning. This file has the counting facts and
the lower bound, by Jensen's inequality, for the partition sum over the spins on `S` given those
outside. The event itself is treated in `Pattern.lean`.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Shortcut

/-- A sum over subsets is at most the product of the sums over the classes of a labelling. -/
theorem sum_finset_le_prod {E L : Type*} [Fintype E] [Fintype L] [DecidableEq L] (l : E → L)
    (H : Finset E → ℝ) (g : L → Finset E → ℝ) (hg : ∀ i B, 0 ≤ g i B)
    (h : ∀ A, H A ≤ ∏ i, g i (A.filter fun e ↦ l e = i)) :
    ∑ A, H A ≤ ∏ i, ∑ B ∈ (univ.filter fun e ↦ l e = i).powerset, g i B := by
  rw [prod_univ_sum]
  let r : Finset E → L → Finset E := fun A i ↦ A.filter fun e ↦ l e = i
  have hr : Function.Injective r := by
    intro A B hAB
    ext e
    have := congrArg (e ∈ ·) (congrFun hAB (l e))
    simpa [r] using this
  calc ∑ A, H A ≤ ∑ A, ∏ i, g i (r A i) := sum_le_sum fun A _ ↦ h A
    _ = ∑ f ∈ univ.image r, ∏ i, g i (f i) :=
      (sum_image (f := fun f ↦ ∏ i, g i (f i)) hr.injOn).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro f hf
        obtain ⟨A, -, rfl⟩ := mem_image.mp hf
        exact Fintype.mem_piFinset.mpr fun i ↦
          mem_powerset.mpr (filter_subset_filter _ (subset_univ _))
      · exact fun f _ _ ↦ prod_nonneg fun i _ ↦ hg i _

variable {V E C : Type*} [Fintype V] [Fintype C]

/-- Each color is taken by a given vertex for the same number of colorings. -/
theorem uniform_color_count [DecidableEq V] [DecidableEq C] (b : V) (c : C) :
    (Fintype.card C : ℝ) * (∑ f : V → C, if f b = c then (1 : ℝ) else 0) =
      Fintype.card (V → C) := by
  have h := (spareSwap C b).sum_comp
    (fun x : (V → C) × C ↦ if x.1 b = c then (1 : ℝ) else 0)
  simp only [Fintype.sum_prod_type] at h
  change (∑ x : V → C, ∑ y : C, if Function.update x b y b = c
    then (1 : ℝ) else 0) = _ at h
  simp only [Function.update_self] at h
  rw [sum_comm (f := fun x : V → C ↦ fun _ : C ↦ if x b = c then (1 : ℝ) else 0)] at h
  simpa using h.symm

/-- Colorings that agree with `σ` off `S`. -/
def redraw (S : Finset V) (σ : V → C) : Finset (V → C) :=
  Fintype.piFinset fun x ↦ if x ∈ S then univ else {σ x}

theorem mem_redraw {S : Finset V} {σ τ : V → C} : τ ∈ redraw S σ ↔ ∀ x ∉ S, τ x = σ x := by
  simp only [redraw, Fintype.mem_piFinset]
  refine forall_congr' fun x ↦ ?_
  by_cases h : x ∈ S <;> simp [h]

theorem card_redraw (S : Finset V) (σ : V → C) :
    (#(redraw S σ) : ℝ) = (Fintype.card C : ℝ) ^ #S := by
  have h (x : V) : #(if x ∈ S then (univ : Finset C) else {σ x}) =
      if x ∈ S then Fintype.card C else 1 := by
    split <;> simp
  rw [redraw, Fintype.card_piFinset, prod_congr rfl fun x _ ↦ h x, prod_ite]
  simp

/-- When a vertex of `S` is recolored, it matches a different vertex with probability `1 / q`. -/
theorem match_redraw {S : Finset V} (σ : V → C) {a b : V} (ha : a ∈ S) (hab : a ≠ b) :
    (Fintype.card C : ℝ) * (∑ τ ∈ redraw S σ, if τ a = τ b then (1 : ℝ) else 0) =
      #(redraw S σ) := by
  have h : ∑ x ∈ redraw S σ ×ˢ (univ : Finset C),
        (if Function.update x.1 a x.2 a = Function.update x.1 a x.2 b then (1 : ℝ) else 0) =
      ∑ x ∈ redraw S σ ×ˢ (univ : Finset C), if x.1 a = x.1 b then (1 : ℝ) else 0 := by
    refine sum_equiv (spareSwap C a) (fun x ↦ ?_) (fun x _ ↦ rfl)
    change _ ↔ (Function.update x.1 a x.2, x.1 a) ∈ _
    simp only [mem_product, mem_univ, and_true, mem_redraw]
    refine forall₂_congr fun y hy ↦ ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hy).symm]
  simp only [sum_product, Function.update_of_ne hab.symm, Function.update_self] at h
  calc _ = ∑ x ∈ redraw S σ, ∑ _y : C, if x a = x b then (1 : ℝ) else 0 := by
        simp_rw [mul_sum, sum_const, nsmul_eq_mul, card_univ]
    _ = _ := h.symm
    _ = _ := by simp

omit [Fintype V] [Fintype C]
variable (G : Network V E) (S : Finset V)

/-- Activity of an edge given the spins. -/
def rate (t : ℝ) (σ : V → C) (e : E) : ℝ := if σ (G.src e) = σ (G.dst e) then t else 0

variable {t : ℝ} {σ : V → C}

theorem rate_nonneg (ht : 0 ≤ t) (e : E) : 0 ≤ rate G t σ e := by
  unfold rate; split <;> simp [ht]

theorem rate_le (ht : 0 ≤ t) (e : E) : rate G t σ e ≤ t := by
  unfold rate; split <;> simp [ht]

theorem joint_eq (A : Finset E) : G.joint (fun _ ↦ t) σ A = ∏ e ∈ A, rate G t σ e := by
  simp only [Network.joint, Network.Compatible, Network.bondMass, rate, prod_ite_zero]

variable [Fintype E]

/-- Edges with both ends in `S`. -/
def inside : Finset E := univ.filter fun e ↦ G.src e ∈ S ∧ G.dst e ∈ S

/-- Edges with no end in `S`. -/
def outside : Finset E := univ.filter fun e ↦ G.src e ∉ S ∧ G.dst e ∉ S

/-- Edges between an outside vertex and `S`. -/
def star (w : V) : Finset E := univ.filter fun e ↦
  w ∉ S ∧ (G.src e = w ∧ G.dst e ∈ S ∨ G.dst e = w ∧ G.src e ∈ S)

/-- Classify an edge from `S` to the outside by its outside end, and keep the others apart. -/
def label (e : E) : V ⊕ E :=
  if G.src e ∈ S then if G.dst e ∈ S then .inr e else .inl (G.dst e)
  else if G.dst e ∈ S then .inl (G.src e) else .inr e

theorem label_eq_inl {e : E} {w : V} : label G S e = .inl w ↔ e ∈ star G S w := by
  unfold label star
  by_cases h1 : G.src e ∈ S <;> by_cases h2 : G.dst e ∈ S <;>
    simp only [h1, h2, ite_true, ite_false, mem_filter, mem_univ, true_and, Sum.inl.injEq,
      reduceCtorEq, false_iff, and_true, and_false, or_false, false_or, not_and]
  · rintro hw (rfl | rfl)
    · exact hw h1
    · exact hw h2
  · exact ⟨fun h ↦ ⟨h ▸ h2, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun h ↦ ⟨h ▸ h1, h⟩, fun h ↦ h.2⟩

theorem label_eq_inr {e f : E} :
    label G S e = .inr f ↔ e = f ∧ (e ∈ inside G S ∨ e ∈ outside G S) := by
  unfold label inside outside
  by_cases h1 : G.src e ∈ S <;> by_cases h2 : G.dst e ∈ S <;> simp [h1, h2]

variable [Fintype V] in
/-- Every edge is inside, outside, or in the star of exactly one outside vertex. -/
theorem card_touching :
    #(univ.filter fun e ↦ e ∉ outside G S) = #(inside G S) + ∑ w, #(star G S w) := by
  have hd : (univ.filter fun e ↦ e ∉ outside G S) =
      inside G S ∪ univ.biUnion fun w ↦ star G S w := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion, ← label_eq_inl]
    unfold label inside outside
    by_cases h1 : G.src e ∈ S <;> by_cases h2 : G.dst e ∈ S <;> simp [h1, h2]
  rw [hd, card_union_of_disjoint, card_biUnion]
  · intro w _ w' _ hw
    refine disjoint_left.mpr fun e he he' ↦ hw ?_
    exact Sum.inl.inj (((label_eq_inl G S).mpr he).symm.trans ((label_eq_inl G S).mpr he'))
  · refine disjoint_left.mpr fun e he he' ↦ ?_
    obtain ⟨w, -, hw⟩ := mem_biUnion.mp he'
    have h1 := (label_eq_inr G S (e := e) (f := e)).mpr ⟨rfl, .inl he⟩
    rw [(label_eq_inl G S).mpr hw] at h1
    cases h1

/-- The part of the spin weight that does not see `S`. -/
def far (t : ℝ) (σ : V → C) : ℝ := ∏ e ∈ outside G S, (rate G t σ e + 1)

theorem far_nonneg (ht : 0 ≤ t) : 0 ≤ far G S t σ :=
  prod_nonneg fun e _ ↦ add_nonneg (rate_nonneg G ht e) zero_le_one

variable [Fintype V]

theorem far_redraw [Fintype C] {τ : V → C} (h : τ ∈ redraw S σ) : far G S t τ = far G S t σ := by
  refine prod_congr rfl fun e he ↦ ?_
  obtain ⟨-, h1, h2⟩ := mem_filter.mp he
  rw [mem_redraw] at h
  rw [rate, rate, h _ h1, h _ h2]

/-- Jensen's inequality for the partition sum over the spins on `S`, given those outside. -/
theorem jensen_redraw [Fintype C] [Nonempty C] {β : ℝ} (hloop : ∀ e, G.src e ≠ G.dst e)
    (σ : V → C) :
    (Fintype.card C : ℝ) ^ #S *
        Real.exp (β / Fintype.card C * (#(inside G S) + ∑ w, (#(star G S w) : ℝ))) *
        far G S (Real.exp β - 1) σ ≤
      ∑ τ ∈ redraw S σ, G.spinMass (fun _ ↦ Real.exp β - 1) τ := by
  set T := univ.filter fun e ↦ e ∉ outside G S with hT
  set q : ℝ := (Fintype.card C : ℝ) with hq
  have hq0 : q ≠ 0 := by positivity
  let X : (V → C) → ℝ := fun τ ↦ ∑ e ∈ T, if τ (G.src e) = τ (G.dst e) then (1 : ℝ) else 0
  have hmass (τ : V → C) (hτ : τ ∈ redraw S σ) :
      G.spinMass (fun _ ↦ Real.exp β - 1) τ =
        far G S (Real.exp β - 1) σ * Real.exp (β * X τ) := by
    have hsplit : G.spinMass (fun _ ↦ Real.exp β - 1) τ =
        far G S (Real.exp β - 1) τ * ∏ e ∈ T, (rate G (Real.exp β - 1) τ e + 1) := by
      have := prod_filter_mul_prod_filter_not (univ : Finset E) (fun e ↦ e ∈ outside G S)
        (fun e ↦ rate G (Real.exp β - 1) τ e + 1)
      rw [filter_mem_eq_inter, univ_inter] at this
      exact this.symm
    rw [hsplit, far_redraw G S hτ]
    congr 1
    simp only [X]
    rw [mul_sum, Real.exp_sum]
    refine prod_congr rfl fun e _ ↦ ?_
    unfold rate
    split <;> simp
  have hmean : q * ∑ τ ∈ redraw S σ, X τ = #T * #(redraw S σ) := by
    simp only [X]
    rw [sum_comm, mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he ↦ ?_
    have he : ¬(G.src e ∉ S ∧ G.dst e ∉ S) := by simpa [hT, outside] using he
    by_cases h1 : G.src e ∈ S
    · exact match_redraw σ h1 (hloop e)
    · have h2 : G.dst e ∈ S := by_contra fun h2 ↦ he ⟨h1, h2⟩
      simpa only [eq_comm] using match_redraw σ h2 (hloop e).symm
  have hcard : (#T : ℝ) = #(inside G S) + ∑ w, (#(star G S w) : ℝ) := by
    rw [hT, card_touching]; push_cast; rfl
  rw [← hcard, sum_congr rfl hmass, ← mul_sum, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun e _ ↦ ?_)
  · set m := β / q * #T with hm
    calc q ^ #S * Real.exp m
        = ∑ τ ∈ redraw S σ, Real.exp m * (β * X τ - m + 1) := by
          rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const,
            nsmul_eq_mul, nsmul_eq_mul, mul_one, ← card_redraw S σ, mul_comm]
          congr 1
          have : β * ∑ τ ∈ redraw S σ, X τ = #(redraw S σ) * m := by
            rw [hm, eq_div_of_mul_eq hq0 ((mul_comm _ _).trans hmean)]
            field_simp
          rw [this]; ring
      _ ≤ _ := by
          refine sum_le_sum fun τ _ ↦ ?_
          calc _ ≤ Real.exp m * Real.exp (β * X τ - m) :=
                mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
            _ = _ := by rw [← Real.exp_add]; ring_nf
  · unfold rate
    split
    · simpa using (Real.exp_pos β).le
    · simp

end StatMech.Cubic.Shortcut
