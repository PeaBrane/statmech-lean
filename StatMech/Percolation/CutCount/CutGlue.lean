module

public import StatMech.Percolation.CutCount.CutTrees

/-!
# From a spanning tree inequality to weighted sums over sets in disjoint tiles

If every finite connected vertex set `B` has at least `exp (κ b(B))` spanning trees, then sets can
be cut out of disjoint tiles one after the other. Each tile gives one factor `W` on the left and one
factor `|t|` on the right.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph Real
namespace StatMech.CutCount.CutGlue
open CutTrees

variable {V : Type*} {G : SimpleGraph V} {A B D t : Set V}

/-- The edges of `G` with both ends in `B`. -/
def inner (G : SimpleGraph V) (B : Set V) : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ B}

/-- The number of independent cycles of the subgraph on a connected set `B`. -/
def cycles (G : SimpleGraph V) (B : Set V) : ℝ := (inner G B).ncard + 1 - B.ncard

theorem finite_inner (G : SimpleGraph V) (hB : B.Finite) : (inner G B).Finite := by
  classical
  refine (hB.toFinset.sym2.finite_toSet).subset fun e he ↦ ?_
  rw [mem_coe, mem_sym2_iff]
  exact fun v hv ↦ hB.mem_toFinset.mpr (he.2 v hv)

/-- Cutting `A` out of `D` removes `|∂A| - 1` independent cycles. -/
theorem cycles_split (hD : D.Finite) (hAD : A ⊆ D) (hA : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ D) :
    cycles G D = cycles G A + cycles G (D \ A) + ((boundary G A).ncard - 1) := by
  have he : inner G D = inner G A ∪ inner G (D \ A) ∪ boundary G A := by
    ext e
    induction e with | _ x y
    simp only [inner, boundary, Set.mem_union, Set.mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff,
      forall_eq_or_imp, forall_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨h, hx, hy⟩
      by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · exact Or.inl (Or.inl ⟨h, hxA, hyA⟩)
      · exact Or.inr ⟨x, hxA, y, hyA, h, rfl⟩
      · exact Or.inr ⟨y, hyA, x, hxA, h.symm, Sym2.eq_swap⟩
      · exact Or.inl (Or.inr ⟨h, ⟨hx, hxA⟩, hy, hyA⟩)
    · rintro ((⟨h, hx, hy⟩ | ⟨h, hx, hy⟩) | ⟨a, ha, b, hb, h, he⟩)
      · exact ⟨h, hAD hx, hAD hy⟩
      · exact ⟨h, hx.1, hy.1⟩
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h, hAD ha, hA _ ha _ h⟩
        · exact ⟨h.symm, hA _ ha _ h, hAD ha⟩
  have hf := finite_inner G hD
  rw [he] at hf
  have h1 : Disjoint (inner G A) (inner G (D \ A)) := by
    rw [Set.disjoint_left]
    intro e
    induction e with | _ x y
    exact fun h h' ↦ (h'.2 x (by simp)).2 (h.2 x (by simp))
  have h2 : Disjoint (inner G A ∪ inner G (D \ A)) (boundary G A) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨x, hx, y, hy, -, rfl⟩
    rcases h with h | h
    · exact hy (h.2 y (by simp))
    · exact (h.2 x (by simp)).2 hx
  have h3 := Set.ncard_union_eq h2 (hf.subset Set.subset_union_left)
    (hf.subset Set.subset_union_right)
  rw [Set.ncard_union_eq h1 (finite_inner G (hD.subset hAD))
    (finite_inner G (hD.subset Set.sdiff_subset)), ← he] at h3
  have h4 : (D \ A).ncard + A.ncard = D.ncard := Set.ncard_sdiff_add_ncard_of_subset hAD hD
  rw [cycles, cycles, cycles, h3, ← h4]
  push_cast
  ring

/-- A set `D` in a connected set `S` is connected if every exit from `D` starts in a connected
subset of `D`. -/
theorem connected_of_exit {S D K : Set V} (hKD : K ⊆ D) (hDS : D ⊆ S)
    (hK : (G.induce K).Connected) (hS : (G.induce S).Preconnected)
    (h : ∀ x ∈ D, ∀ y ∈ S, G.Adj x y → y ∉ D → x ∈ K) : (G.induce D).Connected := by
  obtain ⟨⟨z, hz⟩⟩ := hK.nonempty
  have hr {x : V} (hx : x ∈ K) : (G.induce D).Reachable ⟨x, hKD hx⟩ ⟨z, hKD hz⟩ :=
    (hK.preconnected ⟨x, hx⟩ ⟨z, hz⟩).map (induceHomOfLE G hKD).toHom
  have key : ∀ {a b : S} (_ : (G.induce S).Walk a b), (b : V) = z → ∀ ha : (a : V) ∈ D,
      (G.induce D).Reachable ⟨a, ha⟩ ⟨z, hKD hz⟩ := by
    intro a b w
    induction w with
    | nil => exact fun hb ha ↦ by simp_rw [hb]; rfl
    | @cons a c b hac w ih =>
      intro hb ha
      by_cases hc : (c : V) ∈ D
      · have hadj : (G.induce D).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hac
        exact hadj.reachable.trans (ih hb hc)
      · exact hr (h a ha c c.2 hac hc)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨z, hKD hz⟩, fun x ↦ ?_⟩
  obtain ⟨w⟩ := hS ⟨x, hDS x.2⟩ ⟨z, hDS (hKD hz)⟩
  exact (key w rfl x.2).symm

/-- A tile: a vertex set `t` with a point `p`, some edges `E` and for each edge `f` some connected
sets `A ⊆ t` with `f` on the boundary, away from `p`, with all neighbors in `t` and connected
complement in `t`. The weights `exp (-κ (|∂A| - 1))` add up to at least `W`. -/
def IsTile (G : SimpleGraph V) (κ W : ℝ) (t : Set V) : Prop :=
  ∃ p ∈ t, ∃ (E : Finset (Sym2 V)) (𝒜 : Sym2 V → Finset (Set V)),
    (∀ f ∈ E, ∀ v ∈ f, v ∈ t) ∧
    (∀ f ∈ E, ∀ A ∈ 𝒜 f, f ∈ boundary G A ∧ A ⊆ t ∧ p ∉ A ∧ (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ t) ∧
      (G.induce A).Connected ∧ (G.induce (t \ A)).Connected) ∧
    W ≤ ∑ f ∈ E, ∑ A ∈ 𝒜 f, exp (-(κ * ((boundary G A).ncard - 1)))

/-- **Cutting sets out of disjoint tiles.** -/
theorem exp_mul_pow_le {κ W : ℝ} (hW : 0 ≤ W) {N : ℕ}
    (hG : ∀ B : Set V, B.Finite → (G.induce B).Connected →
      exp (κ * cycles G B) ≤ (trees G B).ncard)
    {ι : Type*} (t : ι → Set V) (U : Finset ι) (ht : ∀ u ∈ U, IsTile G κ W (t u))
    (hN : ∀ u ∈ U, (t u).ncard ≤ N) (hd : (U : Set ι).PairwiseDisjoint t)
    (D : Set V) (hD : D.Finite) (hc : (G.induce D).Connected) (hU : ∀ u ∈ U, t u ⊆ D) :
    exp (κ * cycles G D) * W ^ #U ≤ (trees G D).ncard * (N : ℝ) ^ #U := by
  classical
  induction U using Finset.induction_on generalizing D with
  | empty => simpa using hG D hD hc
  | @insert u U hu ih =>
    obtain ⟨p, hp, E, 𝒜, hE, h𝒜, hW'⟩ := ht u (mem_insert_self _ _)
    have htD := hU u (mem_insert_self _ _)
    have hd' : (U : Set ι).PairwiseDisjoint t := hd.subset (by simp)
    have hstep (f) (hf : f ∈ E) (A) (hA : A ∈ 𝒜 f) :
        exp (κ * cycles G (D \ A)) * W ^ #U ≤ (trees G (D \ A)).ncard * (N : ℝ) ^ #U := by
      obtain ⟨-, hAt, -, hn, -, hc'⟩ := h𝒜 f hf A hA
      refine ih (fun v hv ↦ ht v (mem_insert_of_mem hv)) (fun v hv ↦ hN v (mem_insert_of_mem hv))
        hd' _ (hD.subset Set.sdiff_subset) ?_ fun v hv ↦ ?_
      · refine connected_of_exit (Set.sdiff_subset_sdiff_left htD) Set.sdiff_subset hc'
          hc.preconnected fun x hx y hy hxy hyA ↦ ?_
        have hy' : y ∈ A := by
          by_contra h
          exact hyA ⟨hy, h⟩
        exact ⟨hn y hy' x hxy.symm, hx.2⟩
      · have hvu : u ≠ v := by
          rintro rfl
          exact hu hv
        have h := hd (mem_coe.mpr (mem_insert_self _ _)) (mem_coe.mpr (mem_insert_of_mem hv)) hvu
        exact fun x hx ↦ ⟨hU v (mem_insert_of_mem hv) hx,
          fun hxA ↦ Set.disjoint_left.mp h (hAt hxA) hx⟩
    have hterm (f) (hf : f ∈ E) (A) (hA : A ∈ 𝒜 f) :
        exp (κ * cycles G D) * W ^ #U * exp (-(κ * ((boundary G A).ncard - 1))) ≤
          (N : ℝ) ^ #U * ((trees G A).ncard * (trees G (D \ A)).ncard : ℕ) := by
      obtain ⟨-, hAt, -, hn, hc', -⟩ := h𝒜 f hf A hA
      have hAD := hAt.trans htD
      have h1 := hG A (hD.subset hAD) hc'
      rw [cycles_split hD hAD fun x hx y hxy ↦ htD (hn x hx y hxy)]
      calc _ = exp (κ * cycles G A) * (exp (κ * cycles G (D \ A)) * W ^ #U) := by
            rw [mul_right_comm, ← exp_add, ← mul_assoc, ← exp_add]
            congr 2
            ring
        _ ≤ (trees G A).ncard * ((trees G (D \ A)).ncard * (N : ℝ) ^ #U) :=
            mul_le_mul h1 (hstep f hf A hA) (by positivity) (by positivity)
        _ = _ := by push_cast; ring
    have hsplit (f) (hf : f ∈ E) :
        ∑ A ∈ 𝒜 f, (trees G A).ncard * (trees G (D \ A)).ncard ≤
          {T ∈ trees G D | f ∈ T.edgeSet}.ncard := by
      refine sum_split_le hD (htD hp) _ fun A hA ↦ ?_
      obtain ⟨⟨x, hx, y, hy, hxy, he⟩, hAt, hpA, hn, -, -⟩ := h𝒜 f hf A hA
      exact ⟨hAt.trans htD, hpA, x, hx, y, ⟨htD (hn x hx y hxy), hy⟩, hxy, he⟩
    have hthrough := sum_through_le (G := G) hD htD hE
    rw [card_insert_of_notMem hu, pow_succ, pow_succ, ← mul_assoc]
    calc exp (κ * cycles G D) * W ^ #U * W
        ≤ exp (κ * cycles G D) * W ^ #U *
            ∑ f ∈ E, ∑ A ∈ 𝒜 f, exp (-(κ * ((boundary G A).ncard - 1))) := by gcongr
      _ = ∑ f ∈ E, ∑ A ∈ 𝒜 f,
            exp (κ * cycles G D) * W ^ #U * exp (-(κ * ((boundary G A).ncard - 1))) := by
          simp_rw [mul_sum]
      _ ≤ ∑ f ∈ E, ∑ A ∈ 𝒜 f,
            (N : ℝ) ^ #U * ((trees G A).ncard * (trees G (D \ A)).ncard : ℕ) :=
          sum_le_sum fun f hf ↦ sum_le_sum fun A hA ↦ hterm f hf A hA
      _ = (N : ℝ) ^ #U *
            (∑ f ∈ E, ∑ A ∈ 𝒜 f, (trees G A).ncard * (trees G (D \ A)).ncard : ℕ) := by
          push_cast
          simp_rw [mul_sum]
      _ ≤ (N : ℝ) ^ #U * ((trees G D).ncard * N : ℕ) := by
          gcongr
          exact (sum_le_sum hsplit).trans
            (hthrough.trans (Nat.mul_le_mul_left _ (hN u (mem_insert_self _ _))))
      _ = _ := by push_cast; ring

end StatMech.CutCount.CutGlue
