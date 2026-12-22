module

public import StatMech.Finite.Forest

/-!
# Equality on cactus graphs

A multigraph is a cactus when two cycles that share an edge are equal, that is, when every block is
an edge or a cycle. On a cactus the two sides of `forest_domination` agree.

The reason is that in the edge step the ends of the new edge are joined by at most one path `P`.
Their correlation is then `∏ b ∈ P, ±tanh (K b)`, and one minus its square is exactly the forest
probability that the ends are not linked. So the Jensen defect vanishes.
-/

@[expose] public section
noncomputable section
open Classical Finset Real
namespace StatMech.Network

variable {V E : Type*} (G : Network V E) [DecidableEq V] [DecidableEq E]

/-- A cycle of the multigraph: a minimal set of edges that is not a forest. -/
def IsCircuit (C : Finset E) : Prop := ¬ G.IsForest C ∧ ∀ e ∈ C, G.IsForest (C.erase e)

/-- No two different cycles made of edges in `D` share an edge. -/
def IsCactus (D : Finset E) : Prop :=
  ∀ C₁ ⊆ D, ∀ C₂ ⊆ D, G.IsCircuit C₁ → G.IsCircuit C₂ → ¬ Disjoint C₁ C₂ → C₁ = C₂

omit [DecidableEq V] in
theorem IsForest.isCactus {G : Network V E} {D : Finset E} (h : G.IsForest D) : G.IsCactus D :=
  fun _ h₁ _ _ c₁ _ _ ↦ absurd (h.subset h₁) c₁.1

/-- The ends of each edge of `D` are joined by at most one path avoiding it: the sets that link
them are closed under intersection. -/
private def UniquePaths (D : Finset E) : Prop :=
  ∀ e ∈ D, ∀ A ⊆ D.erase e, ∀ B ⊆ D.erase e, G.Linked A (G.src e) (G.dst e) →
    G.Linked B (G.src e) (G.dst e) → G.Linked (A ∩ B) (G.src e) (G.dst e)

omit [DecidableEq V] in
/-- A smallest set linking the ends of `e` closes up with `e` to a cycle. -/
private theorem exists_circuit {A : Finset E} {e : E} (he : e ∉ A)
    (hl : G.Linked A (G.src e) (G.dst e)) :
    ∃ P ⊆ A, G.Linked P (G.src e) (G.dst e) ∧ G.IsCircuit (insert e P) := by
  obtain ⟨P, hP, hmin⟩ := exists_min_image
    (A.powerset.filter fun P ↦ G.Linked P (G.src e) (G.dst e)) card
    ⟨A, mem_filter.mpr ⟨mem_powerset_self A, hl⟩⟩
  rw [mem_filter, mem_powerset] at hP
  have heP : e ∉ P := fun h ↦ he (hP.1 h)
  have hn (f : E) (hf : f ∈ P) : ¬ G.Linked (P.erase f) (G.src e) (G.dst e) := fun h ↦
    (card_erase_lt_of_mem hf).not_ge <| hmin _ <| mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset f P).trans hP.1), h⟩
  have hF : G.IsForest P := fun f hf h ↦ hn f hf <|
    G.eq_of_compatible P (σ := G.block (P.erase f)) (fun b hb ↦ by
      by_cases hbf : b = f
      · rw [hbf]
        exact h
      · exact G.edge_linked _ (mem_erase.mpr ⟨hbf, hb⟩)) hP.2
  refine ⟨P, hP.1, hP.2, fun h ↦ ((G.isForest_insert_iff_not_linked heP).mp h).2 hP.2, ?_⟩
  intro f hf
  rcases mem_insert.mp hf with rfl | hf
  · rwa [erase_insert heP]
  rw [erase_insert_of_ne fun h : e = f ↦ heP (h ▸ hf)]
  exact (G.isForest_insert_iff_not_linked fun h ↦ heP (mem_of_mem_erase h)).mpr
    ⟨hF.subset (erase_subset f P), hn f hf⟩

omit [DecidableEq V] in
private theorem IsCactus.uniquePaths {G : Network V E} {D : Finset E} (h : G.IsCactus D) :
    G.UniquePaths D := by
  intro e he A hA B hB la lb
  have hA' : e ∉ A := fun h ↦ notMem_erase e D (hA h)
  have hB' : e ∉ B := fun h ↦ notMem_erase e D (hB h)
  obtain ⟨P, hPA, hP, cP⟩ := G.exists_circuit hA' la
  obtain ⟨Q, hQB, -, cQ⟩ := G.exists_circuit hB' lb
  have hsub {X : Finset E} (hX : X ⊆ D.erase e) : insert e X ⊆ D :=
    insert_subset he (hX.trans (erase_subset e D))
  have heq : insert e P = insert e Q :=
    h _ (hsub (hPA.trans hA)) _ (hsub (hQB.trans hB)) cP cQ
      (not_disjoint_iff.mpr ⟨e, mem_insert_self _ _, mem_insert_self _ _⟩)
  have hPQ : P = Q := by
    have := congrArg (fun X ↦ X.erase e) heq
    simpa only [erase_insert fun h ↦ hA' (hPA h), erase_insert fun h ↦ hB' (hQB h)] using this
  exact G.linked_mono P (subset_inter hPA (hPQ ▸ hQB)) hP

omit [DecidableEq V] in
private theorem UniquePaths.subset {G : Network V E} {D D' : Finset E} (h : G.UniquePaths D)
    (hs : D' ⊆ D) : G.UniquePaths D' := fun e he A hA B hB ↦
  h e (hs he) A (hA.trans (erase_subset_erase e hs)) B (hB.trans (erase_subset_erase e hs))

private theorem UniquePaths.contract {G : Network V E} {D : Finset E} {f : E}
    (h : G.UniquePaths (insert f D)) (hf : f ∉ D) : (G.contract f).UniquePaths D := by
  intro e he A hA B hB la lb
  have hef : f ≠ e := fun h ↦ hf (h ▸ he)
  have hsub {X : Finset E} (hX : X ⊆ D.erase e) : insert f X ⊆ (insert f D).erase e := by
    rw [erase_insert_of_ne hef]
    exact insert_subset_insert f hX
  rw [contract_src, contract_dst, linked_contract] at *
  rw [insert_inter_distrib]
  exact h e (mem_insert_of_mem he) _ (hsub hA) _ (hsub hB) la lb

section Spins

variable [Fintype V] (K : E → ℝ) (ε : E → Bool)

/-- If the ends of `e` are linked exactly by the sets containing the path `P`, their correlation is
the product of the signed `tanh` couplings along `P`. -/
theorem signCorrelation_of_unique_path (P : Finset E) (G : Network V E) (D : Finset E) (e : E)
    (hPD : P ⊆ D) (h : ∀ A ⊆ D, G.Linked A (G.src e) (G.dst e) ↔ P ⊆ A) :
    G.signCorrelation K ε D (G.src e) (G.dst e) = ∏ b ∈ P, Tilt.sign (ε b) * tanh (K b) := by
  induction P using Finset.induction_on generalizing G D e with
  | empty =>
    have : G.src e = G.dst e :=
      G.eq_of_compatible ∅ (σ := id) (by simp [Compatible])
        ((h ∅ (empty_subset D)).mpr (empty_subset _))
    rw [prod_empty, this, signCorrelation_self]
  | @insert f P hfP ih =>
    have hfD : f ∈ D := hPD (mem_insert_self f P)
    have hfD' : f ∉ D.erase f := notMem_erase f D
    have hloop : G.src e ≠ G.dst e := fun heq ↦
      notMem_empty f <| (h ∅ (empty_subset D)).mp (congrArg (G.block ∅) heq)
        (mem_insert_self f P)
    -- without `f` the ends of `e` are no longer linked, and `f` is a bridge
    have hne : ¬ G.Linked (D.erase f) (G.src e) (G.dst e) := fun hl ↦
      hfD' ((h _ (erase_subset f D)).mp hl (mem_insert_self f P))
    have hnf : ¬ G.Linked (D.erase f) (G.src f) (G.dst f) := fun hl ↦ by
      refine hne (G.eq_of_compatible D (σ := G.block (D.erase f)) (fun b hb ↦ ?_)
        ((h D subset_rfl).mpr hPD))
      by_cases hbf : b = f
      · rw [hbf]
        exact hl
      · exact G.edge_linked _ (mem_erase.mpr ⟨hbf, hb⟩)
    have hlink : ∀ A ⊆ D.erase f, (G.contract e).Linked A
        ((G.contract e).src f) ((G.contract e).dst f) ↔ P ⊆ A := by
      intro A hA
      have hAD : A ⊆ D := hA.trans (erase_subset f D)
      have hfA : f ∉ A := fun hf ↦ hfD' (hA hf)
      rw [contract_src, contract_dst, linked_contract]
      constructor
      · intro hl
        have key : G.Linked (insert f A) (G.src e) (G.dst e) := by
          have hf := G.edge_linked (insert f A) (mem_insert_self f A)
          have mono : ∀ {u v}, G.Linked A u v → G.Linked (insert f A) u v :=
            fun h ↦ G.linked_mono _ (subset_insert f A) h
          rw [linked_insert] at hl
          rcases hl with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact absurd (G.linked_mono _ hA h') hnf
          · exact Eq.trans (Eq.symm (mono h₁)) (Eq.trans hf (Eq.symm (mono h₂)))
          · exact Eq.trans (mono h₂) (Eq.trans (Eq.symm hf) (mono h₁))
        exact (insert_subset_insert_iff hfP).mp
          ((h _ (insert_subset hfD hAD)).mp key)
      · intro hPA
        have he := G.edge_linked (insert e A) (mem_insert_self e A)
        have mono : ∀ {u v}, G.Linked P u v → G.Linked (insert e A) u v :=
          fun h ↦ G.linked_mono _ (hPA.trans (subset_insert e A)) h
        have hl := (h _ hPD).mpr subset_rfl
        rw [linked_insert] at hl
        rcases hl with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact absurd ((h P ((subset_insert f P).trans hPD)).mp h' (mem_insert_self f P)) hfP
        · exact Eq.trans (Eq.symm (mono h₁)) (Eq.trans he (Eq.symm (mono h₂)))
        · exact Eq.trans (mono h₂) (Eq.trans (Eq.symm he) (mono h₁))
    have hPD' : P ⊆ D.erase f := fun b hb ↦
      mem_erase.mpr ⟨fun hbf ↦ hfP (hbf ▸ hb), hPD (mem_insert_of_mem hb)⟩
    -- compare the two ways of adding `f` and contracting `e`
    have h1 := G.signPartition_contract K ε D hloop
    have h2 := (G.contract e).signPartition_insert K ε (D.erase f) hfD'
    have h3 := G.signPartition_insert K ε (D.erase f) hfD'
    have h4 := G.signPartition_contract K ε (D.erase f) hloop
    rw [insert_erase hfD] at h2 h3
    rw [G.signCorrelation_of_not_linked K ε _ hnf, mul_zero, add_zero] at h3
    rw [G.signCorrelation_of_not_linked K ε _ hne, add_zero, mul_one] at h4
    rw [ih (G.contract e) (D.erase f) f hPD' hlink, h4, h1, h3, mul_assoc] at h2
    have h5 := mul_left_cancel₀ (G.signPartition_pos K ε (D.erase f)).ne' h2
    rw [prod_insert hfP, tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination h5

end Spins

section Forests

variable {R : Type*} [CommSemiring R] (y : E → R)

omit [DecidableEq V] in
/-- The forests of a graph with a bridge `f` are those without it, with or without `f` added. -/
private theorem sum_forests_bridge {M : Type*} [AddCommMonoid M] (g : Finset E → M)
    {D : Finset E} {f : E} (hf : f ∈ D) (h : ¬ G.Linked (D.erase f) (G.src f) (G.dst f)) :
    ∑ F ∈ G.forests D, g F = ∑ F ∈ G.forests (D.erase f), (g F + g (insert f F)) := by
  unfold forests
  conv_lhs => rw [← insert_erase hf]
  rw [sum_filter, sum_powerset_insert (notMem_erase f D), sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun F hF ↦ ?_
  rw [mem_powerset] at hF
  have hfF : f ∉ F := fun h' ↦ notMem_erase f D (hF h')
  have : G.IsForest (insert f F) ↔ G.IsForest F := by
    rw [G.isForest_insert_iff_not_linked hfF, and_iff_left]
    exact fun hl ↦ h (G.linked_mono _ hF hl)
  simp only [this]
  split_ifs
  · rfl
  · exact add_zero 0

omit [DecidableEq V] in
/-- Bridges are used independently of everything else, each with weight `y b` against `1`. -/
private theorem forestSum_bridges (Q D : Finset E) (hQ : Q ⊆ D)
    (h : ∀ b ∈ Q, ¬ G.Linked (D.erase b) (G.src b) (G.dst b)) :
    (∑ F ∈ G.forests D with Q ⊆ F, ∏ b ∈ F, y b) * ∏ b ∈ Q, (1 + y b) =
      (∏ b ∈ Q, y b) * G.forestSum y D := by
  induction Q using Finset.induction_on generalizing D with
  | empty => simp [forestSum]
  | @insert f Q hfQ ih =>
    have hfD : f ∈ D := hQ (mem_insert_self f Q)
    have hf := h f (mem_insert_self f Q)
    have hnotin : ∀ F ∈ G.forests (D.erase f), f ∉ F := fun F hF h' ↦
      notMem_erase f D (((G.mem_forests).mp hF).1 h')
    have hall : G.forestSum y D = (1 + y f) * G.forestSum y (D.erase f) := by
      rw [forestSum, G.sum_forests_bridge _ hfD hf, forestSum, mul_sum]
      refine sum_congr rfl fun F hF ↦ ?_
      rw [prod_insert (hnotin F hF), add_mul, one_mul]
    have hsome : ∑ F ∈ G.forests D with insert f Q ⊆ F, ∏ b ∈ F, y b =
        y f * ∑ F ∈ G.forests (D.erase f) with Q ⊆ F, ∏ b ∈ F, y b := by
      rw [sum_filter, G.sum_forests_bridge _ hfD hf, sum_filter, mul_sum]
      refine sum_congr rfl fun F hF ↦ ?_
      rw [ite_eq_right fun h' ↦ hnotin F hF (h' (mem_insert_self f Q)), zero_add,
        prod_insert (hnotin F hF), mul_ite, mul_zero]
      simp only [insert_subset_insert_iff hfQ]
    have hQ' : Q ⊆ D.erase f := fun b hb ↦
      mem_erase.mpr ⟨fun hbf ↦ hfQ (hbf ▸ hb), hQ (mem_insert_of_mem hb)⟩
    have h' := ih (D.erase f) hQ' fun b hb hl ↦ h b (mem_insert_of_mem hb)
      (G.linked_mono _ (erase_subset_erase b (erase_subset f D)) hl)
    rw [hsome, hall, prod_insert hfQ, prod_insert hfQ]
    calc _ = y f * (1 + y f) * ((∑ F ∈ G.forests (D.erase f) with Q ⊆ F, ∏ b ∈ F, y b) *
          ∏ b ∈ Q, (1 + y b)) := by ring
      _ = _ := by rw [h']; ring

end Forests

variable [Fintype V] (K : E → ℝ)

/-- When the ends of `e` are joined by at most one path, `1 - m²` does not depend on the signs: it
is the forest probability that the ends are not linked. -/
private theorem one_sub_sq_correlation (D : Finset E) (e : E) (he : e ∉ D)
    (hloop : G.src e ≠ G.dst e)
    (h : ∀ A ⊆ D, ∀ B ⊆ D, G.Linked A (G.src e) (G.dst e) → G.Linked B (G.src e) (G.dst e) →
      G.Linked (A ∩ B) (G.src e) (G.dst e)) (ε : E → Bool) :
    1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2 =
      (G.contract e).forestSum (fun b ↦ sinh (K b) ^ 2) D /
        G.forestSum (fun b ↦ sinh (K b) ^ 2) D := by
  set y := fun b ↦ sinh (K b) ^ 2 with hy
  have h0 : 0 < G.forestSum y D :=
    zero_lt_one.trans_le (G.one_le_forestSum (fun b ↦ sq_nonneg _) D)
  have hcon : (G.contract e).forests D =
      (G.forests D).filter fun F ↦ ¬ G.Linked F (G.src e) (G.dst e) := by
    ext F
    simp only [mem_filter, mem_forests, and_assoc]
    refine and_congr_right fun hF ↦ ?_
    have heF : e ∉ F := fun h' ↦ he (hF h')
    rw [← G.isForest_insert_iff heF hloop, G.isForest_insert_iff_not_linked heF]
  by_cases hl : G.Linked D (G.src e) (G.dst e)
  swap
  · have : (G.contract e).forests D = G.forests D := by
      rw [hcon, filter_true_of_mem]
      exact fun F hF h' ↦ hl (G.linked_mono _ ((G.mem_forests).mp hF).1 h')
    rw [G.signCorrelation_of_not_linked K ε D hl, forestSum, this, ← forestSum,
      div_self h0.ne']
    ring
  -- `P` is the smallest set linking the ends of `e`
  obtain ⟨P, hP, hmin⟩ := exists_min_image
    (D.powerset.filter fun P ↦ G.Linked P (G.src e) (G.dst e)) card
    ⟨D, mem_filter.mpr ⟨mem_powerset_self D, hl⟩⟩
  rw [mem_filter, mem_powerset] at hP
  have hiff : ∀ A ⊆ D, G.Linked A (G.src e) (G.dst e) ↔ P ⊆ A := by
    refine fun A hA ↦ ⟨fun la ↦ ?_, fun hPA ↦ G.linked_mono _ hPA hP.2⟩
    have hle := hmin (P ∩ A) <| mem_filter.mpr
      ⟨mem_powerset.mpr (inter_subset_left.trans hP.1), h P hP.1 A hA hP.2 la⟩
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left hle)
  have hbridge : ∀ b ∈ P, ¬ G.Linked (D.erase b) (G.src b) (G.dst b) := by
    intro b hb hlb
    refine notMem_erase b D ((hiff _ (erase_subset b D)).mp ?_ hb)
    refine G.eq_of_compatible D (σ := G.block (D.erase b)) (fun c hc ↦ ?_) hl
    by_cases hcb : c = b
    · rw [hcb]
      exact hlb
    · exact G.edge_linked _ (mem_erase.mpr ⟨hcb, hc⟩)
  have hm : G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2 =
      (∏ b ∈ P, y b) / ∏ b ∈ P, (1 + y b) := by
    rw [signCorrelation_of_unique_path K ε P G D e hP.1 hiff, ← prod_pow, ← prod_div_distrib]
    refine prod_congr rfl fun b _ ↦ ?_
    have hs : Tilt.sign (ε b) ^ 2 = 1 := by cases ε b <;> simp [Tilt.sign]
    rw [mul_pow, hs, one_mul, tanh_eq_sinh_div_cosh, div_pow, cosh_sq']
  have hsum : G.forestSum y D =
      (∑ F ∈ G.forests D with P ⊆ F, ∏ b ∈ F, y b) + (G.contract e).forestSum y D := by
    have : (G.contract e).forests D = (G.forests D).filter fun F ↦ ¬ P ⊆ F := by
      rw [hcon]
      exact filter_congr fun F hF ↦ not_congr (hiff F ((G.mem_forests).mp hF).1)
    unfold forestSum
    rw [this, sum_filter_add_sum_filter_not]
  have hpos : 0 < ∏ b ∈ P, (1 + y b) :=
    prod_pos fun b _ ↦ add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hb := G.forestSum_bridges y P D hP.1 hbridge
  rw [hm, eq_div_iff h0.ne', sub_mul, one_mul, div_mul_eq_mul_div, ← hb,
    mul_div_cancel_right₀ _ hpos.ne', hsum, add_sub_cancel_left]

variable [Fintype E]

private theorem forestGap_of_uniquePaths (D : Finset E) (h : G.UniquePaths D) :
    G.forestGap K D = 0 := by
  induction D using Finset.induction_on generalizing G with
  | empty => rw [forestGap_empty]
  | @insert e D he ih =>
    have hD := h.subset (subset_insert e D)
    by_cases hloop : G.src e = G.dst e
    · rw [G.forestGap_insert_of_loop K he hloop]
      exact ih G hD
    have hm (ε : E → Bool) :=
      G.one_sub_sq_correlation K D e he hloop (fun A hA B hB ↦ by
        refine h e (mem_insert_self e D) A ?_ B ?_ <;> rwa [erase_insert he]) ε
    have hρ (ε : E → Bool) : (1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2) /
        ((G.contract e).forestSum (fun b ↦ sinh (K b) ^ 2) D /
          G.forestSum (fun b ↦ sinh (K b) ^ 2) D) = 1 := by
      rw [← hm ε]
      exact div_self (sub_pos.mpr (G.signCorrelation_sq_lt_one K ε D hloop)).ne'
    rw [(G.forestGap_insert K D e he hloop).1, ih G hD, ih (G.contract e) (h.contract he)]
    simp only [hρ, mul_one, sub_add_cancel, log_one, mul_zero, sub_self, Weight.expect_const,
      add_zero]

/-- On a cactus the gap vanishes. -/
theorem forestGap_eq_zero_of_isCactus {D : Finset E} (h : G.IsCactus D) : G.forestGap K D = 0 :=
  G.forestGap_of_uniquePaths K D h.uniquePaths

/-- On a cactus, `forest_domination` is an equality. -/
theorem forest_domination_eq_of_isCactus (h : G.IsCactus univ) :
    1 / 2 * log (G.forestSum (fun e ↦ sinh (K e) ^ 2) univ) =
      (Weight.uniform (E → Bool)).expect fun ε ↦ log (G.signPartition K ε univ) :=
  (sub_eq_zero.mp (G.forestGap_eq_zero_of_isCactus K h)).symm

end StatMech.Network
