module

public import StatMech.Ising.Chain.Defs
public import StatMech.Percolation.CriticalDensity.ThresholdRenorm

/-!
# Random-cluster measures and independent blocks

The free random-cluster measure with cluster weight `2` on an interval of `M N` points dominates the
following law: independent samples of the free measure in the `M` blocks of `N` points, and all
other pairs open independently with probability `1 - exp (-K d)`.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.RandomCurrent.Mixing (isingFK event activity activity_nonneg)
open StatMech.Excess
namespace StatMech.IsingChain

/-- The free random-cluster measure with cluster weight `2` on an interval with `N` points. -/
def chainFK (K : ℕ → ℝ≥0) (N : ℕ) : Weight (Finset (IntervalEdge N)) :=
  isingFK (interval N) (fun e ↦ (rate K N e : ℝ)) fun _ ↦ NNReal.coe_nonneg _

namespace JoiningDomination

/-! ### Counting components -/

section Count
variable {V E U F : Type*} [Fintype V] [Fintype U] [DecidableEq E]

/-- Let `(φ, ψ)` be a map of networks from `H` to `G`. Adding the image of `A` to `B` removes at
most as many components of `G` as adding `A` to the preimage of `B` in `A` removes in `H`. -/
theorem count_map_le (H : Network U F) (G : Network V E) (φ : U → V) (ψ : F → E)
    (hs : ∀ f, G.src (ψ f) = φ (H.src f)) (hd : ∀ f, G.dst (ψ f) = φ (H.dst f))
    (A : Finset F) (B : Finset E) :
    H.count A + G.count B ≤ H.count (A.filter fun f ↦ ψ f ∈ B) + G.count (B ∪ A.image ψ) := by
  let S := {σ : U → Fin 2 // H.Compatible A σ}
  let T := {τ : V → Fin 2 // G.Compatible B τ}
  let S' := {σ : U → Fin 2 // H.Compatible (A.filter fun f ↦ ψ f ∈ B) σ}
  let T' := {τ : V → Fin 2 // G.Compatible (B ∪ A.image ψ) τ}
  let diff : S × T → S' := fun p ↦ ⟨fun u ↦ p.1.val u - p.2.val (φ u), fun f hf ↦ by
    obtain ⟨ha, hb⟩ := mem_filter.mp hf
    have h := p.2.property _ hb
    rw [hs, hd] at h
    exact congrArg₂ (· - ·) (p.1.property f ha) h⟩
  have same (p r : S × T) (h : diff p = diff r) (u : U) :
      p.1.val u - r.1.val u = p.2.val (φ u) - r.2.val (φ u) :=
    sub_eq_sub_iff_sub_eq_sub.mp (congrFun (congrArg Subtype.val h) u)
  let : Nonempty (S × T) := ⟨⟨⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩, ⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩⟩⟩
  let rep := Function.invFun diff
  let encode : S × T → S' × T' := fun p ↦
    ⟨diff p, ⟨fun v ↦ p.2.val v - (rep (diff p)).2.val v, fun e he ↦ by
      rcases mem_union.mp he with hb | ha
      · exact congrArg₂ (· - ·) (p.2.property e hb) ((rep (diff p)).2.property e hb)
      · obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
        have hrep := same p (rep (diff p)) (Function.invFun_eq ⟨p, rfl⟩).symm
        dsimp only
        rw [hs, hd, ← hrep, ← hrep]
        exact congrArg₂ (· - ·) (p.1.property f hf) ((rep (diff p)).1.property f hf)⟩⟩
  have hinj : Function.Injective encode := by
    intro p r h
    have hdiff : diff p = diff r := congrArg Prod.fst h
    have h₂ : p.2.val = r.2.val := by
      funext v
      have ht : p.2.val v - (rep (diff p)).2.val v = r.2.val v - (rep (diff r)).2.val v :=
        congrFun (congrArg (fun s ↦ s.2.val) h) v
      rw [hdiff] at ht
      exact sub_left_inj.mp ht
    have h₁ : p.1.val = r.1.val := by
      funext u
      have := same p r hdiff u
      rw [h₂, sub_self] at this
      exact sub_eq_zero.mp this
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  have h := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_prod, S, T, S', T', Network.count_compatible, Fintype.card_fin,
    ← pow_add, Nat.pow_le_pow_iff_right (show 1 < 2 by decide)] using h

/-- Each added edge removes at most one component. -/
theorem count_le_union (G : Network V E) (B D : Finset E) :
    G.count B ≤ G.count (B ∪ D) + D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D he ih =>
    rw [card_insert_of_notMem he, union_insert]
    have := count_le_insert G (B ∪ D) e
    omega

end Count

/-! ### Blocks of an interval -/

variable {K : ℕ → ℝ≥0} {N M : ℕ}

theorem block_le (j : Fin M) : (j : ℕ) * N + N ≤ M * N := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right N j.isLt

/-- The pair `f` of the block `j`. -/
def put (N M : ℕ) (j : Fin M) (f : IntervalEdge N) : IntervalEdge (M * N) :=
  shiftEdge (j * N) (block_le j) f

/-- The pair lies in one block. -/
def Inner (N M : ℕ) (e : IntervalEdge (M * N)) : Prop := (e.1.1 : ℕ) / N = (e.1.2 : ℕ) / N

/-- The configuration in the block `j`. -/
def part (N M : ℕ) (j : Fin M) (A : Finset (IntervalEdge (M * N))) : Finset (IntervalEdge N) :=
  univ.filter fun f ↦ put N M j f ∈ A

theorem mem_part {j : Fin M} {A : Finset (IntervalEdge (M * N))} {f : IntervalEdge N} :
    f ∈ part N M j A ↔ put N M j f ∈ A := by simp [part]

/-- The block that contains the left end of a pair. -/
def blockIndex (N M : ℕ) (e : IntervalEdge (M * N)) : Fin M :=
  ⟨(e.1.1 : ℕ) / N, Nat.div_lt_of_lt_mul (e.1.1.isLt.trans_eq (Nat.mul_comm M N))⟩

theorem put_div (j : Fin M) (f : IntervalEdge N) :
    ((put N M j f).1.1 : ℕ) / N = j ∧ ((put N M j f).1.2 : ℕ) / N = j := by
  have h (x : Fin N) : ((x : ℕ) + j * N) / N = j := by
    rw [Nat.add_mul_div_right _ _ x.pos, Nat.div_eq_of_lt x.isLt, zero_add]
  exact ⟨h _, h _⟩

theorem inner_put (j : Fin M) (f : IntervalEdge N) : Inner N M (put N M j f) :=
  (put_div j f).1.trans (put_div j f).2.symm

theorem blockIndex_put (j : Fin M) (f : IntervalEdge N) : blockIndex N M (put N M j f) = j :=
  Fin.ext (put_div j f).1

theorem put_injective (j : Fin M) : (put N M j).Injective := shiftEdge_injective _ _

/-- Every pair inside a block is the copy of a pair of the first block. -/
theorem exists_put {e : IntervalEdge (M * N)} (he : Inner N M e) :
    ∃ f, put N M (blockIndex N M e) f = e := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by
    have := e.1.1.isLt
    simp [h] at this
  have h1 := Nat.div_add_mod' (e.1.1 : ℕ) N
  have h2 := Nat.div_add_mod' (e.1.2 : ℕ) N
  have hlt : (e.1.1 : ℕ) < e.1.2 := e.2
  have he : (e.1.1 : ℕ) / N = (e.1.2 : ℕ) / N := he
  rw [← he] at h2
  refine ⟨⟨(⟨e.1.1 % N, Nat.mod_lt _ hN⟩, ⟨e.1.2 % N, Nat.mod_lt _ hN⟩), ?_⟩, ?_⟩
  · simp only [Fin.lt_def]
    omega
  · refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp only [put, shiftEdge, shift, blockIndex]
      omega
    · simp only [put, shiftEdge, shift, blockIndex]
      omega

theorem image_part (j : Fin M) (A : Finset (IntervalEdge (M * N))) :
    (part N M j A).image (put N M j) =
      (A.filter (Inner N M)).filter fun e ↦ blockIndex N M e = j := by
  ext e
  simp only [mem_image, mem_filter, mem_part]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨hf, inner_put j f⟩, blockIndex_put j f⟩
  · rintro ⟨⟨hA, hi⟩, rfl⟩
    obtain ⟨f, hf⟩ := exists_put hi
    exact ⟨f, by rwa [hf], hf⟩

/-- A product over the pairs inside blocks, block by block. -/
theorem prod_part (A : Finset (IntervalEdge (M * N))) (g : IntervalEdge (M * N) → ℝ) :
    ∏ j, ∏ f ∈ part N M j A, g (put N M j f) = ∏ e ∈ A.filter (Inner N M), g e := by
  rw [← prod_fiberwise (A.filter (Inner N M)) (blockIndex N M)]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← image_part, prod_image (put_injective j).injOn]

/-! ### The lattice condition -/

/-- The mass of `A` when the blocks carry independent samples of the free measure and all other
pairs are open independently. -/
def blockMass (K : ℕ → ℝ≥0) (N M : ℕ) (A : Finset (IntervalEdge (M * N))) : ℝ :=
  (∏ j, (chainFK K N).prob (part N M j A)) *
    ∏ e with ¬ Inner N M e, if e ∈ A then 1 - Real.exp (-rate K (M * N) e)
      else Real.exp (-rate K (M * N) e)

theorem blockMass_nonneg (A : Finset (IntervalEdge (M * N))) : 0 ≤ blockMass K N M A := by
  refine mul_nonneg (prod_nonneg fun j _ ↦ Weight.prob_nonneg _ _) (prod_nonneg fun e _ ↦ ?_)
  split_ifs
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _)))
  · exact (Real.exp_pos _).le

/-- The activity of a pair in `blockMass`. -/
def lowActivity (K : ℕ → ℝ≥0) (N M : ℕ) (e : IntervalEdge (M * N)) : ℝ :=
  if Inner N M e then activity (fun e ↦ (rate K (M * N) e : ℝ)) e
    else Real.exp (rate K (M * N) e) - 1

theorem blockMass_eq (K : ℕ → ℝ≥0) (N M : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ A, blockMass K N M A =
    c * ((∏ e ∈ A, lowActivity K N M e) * 2 ^ ∑ j, (interval N).count (part N M j A)) := by
  refine ⟨(∏ _j : Fin M, (chainFK K N).total⁻¹) *
    ∏ e with ¬ Inner N M e, Real.exp (-rate K (M * N) e),
    mul_nonneg (prod_nonneg fun _ _ ↦ inv_nonneg.mpr (chainFK K N).total_pos.le)
      (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le), fun A ↦ ?_⟩
  have h1 : ∏ j, (chainFK K N).prob (part N M j A) = (∏ _j : Fin M, (chainFK K N).total⁻¹) *
      ((∏ e ∈ A.filter (Inner N M), lowActivity K N M e) *
        2 ^ ∑ j, (interval N).count (part N M j A)) := by
    rw [← prod_part, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    unfold Weight.prob
    congr 1
    change Network.bondMass _ _ * _ = _
    congr 1
    refine prod_congr rfl fun f _ ↦ ?_
    rw [lowActivity, ite_eq_left (inner_put j f)]
    simp only [activity, rate, put, separation_shiftEdge]
  have h2 : (∏ e with ¬ Inner N M e, if e ∈ A then 1 - Real.exp (-rate K (M * N) e)
      else Real.exp (-rate K (M * N) e)) = (∏ e with ¬ Inner N M e,
        Real.exp (-rate K (M * N) e)) * ∏ e ∈ A.filter fun e ↦ ¬ Inner N M e,
          lowActivity K N M e := by
    have h3 : A.filter (fun e ↦ ¬ Inner N M e) =
        (univ.filter fun e ↦ ¬ Inner N M e).filter fun e ↦ e ∈ A := by
      ext e
      simp [and_comm]
    rw [h3, prod_filter (fun e ↦ e ∈ A), ← prod_mul_distrib]
    refine prod_congr rfl fun e he ↦ ?_
    rw [lowActivity, ite_eq_right (mem_filter.mp he).2]
    split_ifs
    · rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · rw [mul_one]
  rw [blockMass, h1, h2, ← prod_filter_mul_prod_filter_not A (Inner N M)]
  ring

/-- Adding `A` to `B` removes at most as many components as inside the blocks, plus one for each
new pair between blocks. -/
theorem sum_count_le (A B : Finset (IntervalEdge (M * N))) :
    ∑ j, (interval N).count (part N M j A) + (interval (M * N)).count B ≤
      ∑ j, (interval N).count (part N M j (A ∩ B)) + (interval (M * N)).count (A ∪ B) +
        ((A \ B).filter fun e ↦ ¬ Inner N M e).card := by
  have key (s : Finset (Fin M)) :
      ∑ j ∈ s, (interval N).count (part N M j A) + (interval (M * N)).count B ≤
        ∑ j ∈ s, (interval N).count (part N M j (A ∩ B)) +
          (interval (M * N)).count (B ∪ s.biUnion fun j ↦ (part N M j A).image (put N M j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      set B' := B ∪ s.biUnion fun j ↦ (part N M j A).image (put N M j) with hB'
      have h := count_map_le (interval N) (interval (M * N)) (shift (j * N) (block_le j))
        (put N M j) (fun _ ↦ rfl) (fun _ ↦ rfl) (part N M j A) B'
      have h1 : (part N M j A).filter (fun f ↦ put N M j f ∈ B') = part N M j (A ∩ B) := by
        ext f
        simp only [mem_filter, mem_part, hB', mem_union, mem_inter, mem_biUnion, mem_image]
        refine and_congr_right fun _ ↦ ⟨?_, Or.inl⟩
        rintro (h | ⟨i, hi, f', -, hf'⟩)
        · exact h
        · have := congrArg (blockIndex N M) hf'
          rw [blockIndex_put, blockIndex_put] at this
          exact absurd (this ▸ hi) hj
      have h2 : B ∪ (insert j s).biUnion (fun j ↦ (part N M j A).image (put N M j)) =
          B' ∪ (part N M j A).image (put N M j) := by
        rw [biUnion_insert, hB', union_assoc, union_comm (image _ _)]
      rw [sum_insert hj, sum_insert hj, h2]
      rw [h1] at h
      omega
  refine (key univ).trans ?_
  rw [add_assoc]
  refine Nat.add_le_add_left ?_ _
  have h := count_le_union (interval (M * N))
    (B ∪ univ.biUnion fun j ↦ (part N M j A).image (put N M j))
    ((A \ B).filter fun e ↦ ¬ Inner N M e)
  refine h.trans (Nat.add_le_add_right (le_of_eq ?_) _)
  congr 1
  ext e
  simp only [image_part, mem_union, mem_biUnion, mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ((h | ⟨_, ⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩)
    exacts [.inr h, .inl h, .inl h]
  · rintro (h | h)
    · by_cases hB : e ∈ B
      · exact .inl (.inl hB)
      by_cases hi : Inner N M e
      · exact .inl (.inr ⟨_, ⟨h, hi⟩, rfl⟩)
      · exact .inr ⟨⟨h, hB⟩, hi⟩
    · exact .inl (.inl h)

theorem lowActivity_nonneg (e : IntervalEdge (M * N)) : 0 ≤ lowActivity K N M e := by
  unfold lowActivity
  split_ifs
  · exact activity_nonneg (fun _ ↦ NNReal.coe_nonneg _) e
  · exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (NNReal.coe_nonneg _))

/-- The activity of a pair between blocks is at most half that of the random-cluster measure. -/
theorem lowActivity_mul_le (e : IntervalEdge (M * N)) :
    lowActivity K N M e * (if ¬ Inner N M e then 2 else 1) ≤
      activity (fun e ↦ (rate K (M * N) e : ℝ)) e := by
  unfold lowActivity
  by_cases h : Inner N M e
  · simp [h]
  · simp only [h, ite_false, not_false_eq_true, ite_true, activity, two_mul, Real.exp_add]
    nlinarith [sq_nonneg (Real.exp (rate K (M * N) e) - 1)]

/-- Holley's lattice condition between independent blocks and the random-cluster measure. -/
theorem blockMass_holley (A B : Finset (IntervalEdge (M * N))) :
    blockMass K N M A * (chainFK K (M * N)).mass B ≤
      blockMass K N M (A ∩ B) * (chainFK K (M * N)).mass (A ∪ B) := by
  obtain ⟨c, hc, h⟩ := blockMass_eq K N M
  set u := lowActivity K N M with hu
  set v := activity fun e ↦ (rate K (M * N) e : ℝ) with hv
  have hu0 (e) : 0 ≤ u e := lowActivity_nonneg e
  have hv0 (e) : 0 ≤ v e := activity_nonneg (fun _ ↦ NNReal.coe_nonneg _) e
  have hmass (D) : (chainFK K (M * N)).mass D =
      (∏ e ∈ D, v e) * 2 ^ (interval (M * N)).count D := rfl
  rw [h, h, hmass, hmass]
  set n := ((A \ B).filter fun e ↦ ¬ Inner N M e).card with hn
  have h1 : ∏ e ∈ A, u e = (∏ e ∈ A ∩ B, u e) * ∏ e ∈ A \ B, u e := by
    rw [mul_comm (∏ e ∈ A ∩ B, u e), ← sdiff_inter_self_left A B, prod_sdiff inter_subset_left]
  have h2 : ∏ e ∈ A ∪ B, v e = (∏ e ∈ B, v e) * ∏ e ∈ A \ B, v e := by
    rw [mul_comm (∏ e ∈ B, v e), ← prod_union sdiff_disjoint, sdiff_union_self_eq_union]
  have h3 : (∏ e ∈ A \ B, u e) * 2 ^ n ≤ ∏ e ∈ A \ B, v e := by
    rw [hn, ← prod_const, prod_filter, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun e _ ↦ mul_nonneg (hu0 e) ?_) fun e _ ↦ lowActivity_mul_le e
    split_ifs <;> norm_num
  have h4 : (2 : ℝ) ^ (∑ j, (interval N).count (part N M j A) + (interval (M * N)).count B) ≤
      2 ^ (∑ j, (interval N).count (part N M j (A ∩ B)) + (interval (M * N)).count (A ∪ B) + n) :=
    pow_le_pow_right₀ one_le_two (sum_count_le A B)
  rw [h1, h2]
  have hU : 0 ≤ (∏ e ∈ A ∩ B, u e) * ∏ e ∈ A \ B, u e :=
    mul_nonneg (prod_nonneg fun e _ ↦ hu0 e) (prod_nonneg fun e _ ↦ hu0 e)
  have hV : 0 ≤ ∏ e ∈ B, v e := prod_nonneg fun e _ ↦ hv0 e
  have hU' : 0 ≤ ∏ e ∈ A ∩ B, u e := prod_nonneg fun e _ ↦ hu0 e
  set a := ∏ e ∈ A ∩ B, u e
  set b := ∏ e ∈ A \ B, u e
  set b' := ∏ e ∈ A \ B, v e
  set d := ∏ e ∈ B, v e
  calc _ = c * (a * b * d) * 2 ^ (∑ j, (interval N).count (part N M j A) +
          (interval (M * N)).count B) := by rw [pow_add]; ring
    _ ≤ c * (a * b * d) * 2 ^ (∑ j, (interval N).count (part N M j (A ∩ B)) +
          (interval (M * N)).count (A ∪ B) + n) :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg hc (mul_nonneg hU hV))
    _ = c * a * d * 2 ^ (∑ j, (interval N).count (part N M j (A ∩ B)) +
          (interval (M * N)).count (A ∪ B)) * (b * 2 ^ n) := by rw [pow_add _ _ n]; ring
    _ ≤ c * a * d * 2 ^ (∑ j, (interval N).count (part N M j (A ∩ B)) +
          (interval (M * N)).count (A ∪ B)) * b' :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- **Domination by independent blocks.** An increasing event has at least the probability that it
has under the law with masses `blockMass`. -/
theorem sum_blockMass_le (h1 : ∑ A, blockMass K N M A = 1)
    {P : Finset (IntervalEdge (M * N)) → Prop} (hP : Monotone P) :
    ∑ A with P A, blockMass K N M A ≤ event (chainFK K (M * N)) P := by
  let μ : Weight (Finset (IntervalEdge (M * N))) :=
    ⟨blockMass K N M, blockMass_nonneg, h1 ▸ one_pos⟩
  have h := Weight.expect_holley μ (chainFK K (M * N)) blockMass_holley (monotone_event hP)
  refine le_trans (le_of_eq ?_) h
  have ht : μ.total = 1 := h1
  rw [Weight.expect, ht, inv_one, one_smul, sum_filter]
  refine sum_congr rfl fun A _ ↦ ?_
  split_ifs <;> simp [μ]

end JoiningDomination
end StatMech.IsingChain
