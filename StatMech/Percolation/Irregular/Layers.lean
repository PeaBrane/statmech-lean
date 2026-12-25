module

public import StatMech.Percolation.Irregular.Blocks
public import StatMech.Percolation.Irregular.Divide

/-!
# Layers of long edges

The edge between `i < l` has rate `K (l - i)`, and `K d ≥ (4 / 3) β / d ^ 2` for `d ≥ L`. For a
chain of blocks with lengths `len b` we split the rate of each edge into independent parts: one part
`β / len b ^ 2` for each `b` with `L ≤ d < len b`, and the rest. The edges of the layer `b` with
both ends in `F ∩ I b`, for the block `I b` of the chain, are hidden. The clusters without them are
the pieces.

* `merge`: the network with layers has the clusters of the interval.
* `sum_between_le`, `le_sum_between`: the mean number of hidden edges between two sets of pieces is
  `β` times the product of their proportions in the blocks, up to the pairs at distance less than
  `L`.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Chain
open Hidden (prob mem_openBonds hide join pieces piece visible linked_join)
open Joining (between star half load mem_between star_subset star_inter_subset)

/-! ### Pairs of points -/

section Pairs
variable {N : ℕ} (X Y : Finset (Fin N))

/-- The edges between `X` and `Y`. -/
def pairs : Finset (IntervalEdge N) :=
  {e | (e.1.1 ∈ X ∧ e.1.2 ∈ Y) ∨ (e.1.1 ∈ Y ∧ e.1.2 ∈ X)}

theorem card_pairs_le : #(pairs X Y) ≤ #X * #Y := by
  rw [← card_product]
  refine card_le_card_of_injOn
    (fun e ↦ if e.1.1 ∈ X ∧ e.1.2 ∈ Y then (e.1.1, e.1.2) else (e.1.2, e.1.1))
    (fun e he ↦ ?_) fun e _ e' _ h ↦ ?_
  · have he := (mem_filter.mp he).2
    simp only [coe_product, Set.mem_prod, mem_coe]
    split_ifs with h
    · exact h
    · exact (he.resolve_left h).symm
  · have h₁ := e.2
    have h₂ := e'.2
    refine Subtype.ext (Prod.ext ?_ ?_) <;> dsimp only at h <;> split_ifs at h <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨h₃, h₄⟩ := h <;>
      first | exact h₃ | exact h₄ | (rw [h₃, h₄] at h₁; exact absurd h₁ h₂.asymm)

/-- Few pairs of points are close. -/
theorem card_mul_le (h : Disjoint X Y) (L : ℕ) :
    #X * #Y ≤ #((pairs X Y).filter fun e ↦ L ≤ separation e) + #X * (2 * L) := by
  let close : Finset (Fin N × Fin N) := {p ∈ X ×ˢ Y | (p.1 : ℕ) < p.2 + L ∧ (p.2 : ℕ) < p.1 + L}
  have h₁ : #close ≤ #X * (2 * L) := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := X)
      (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1) (2 * L) (fun x _ ↦ ?_) |>.trans_eq
        (mul_comm _ _)
    calc _ ≤ #(Ico ((x : ℕ) - L) (x + L)) := by
          refine card_le_card_of_injOn (fun p ↦ (p.2 : ℕ)) (fun p hp ↦ ?_) fun p hp p' hp' he ↦ ?_
          · obtain ⟨hp, hx⟩ := mem_filter.mp hp
            have := (mem_filter.mp hp).2
            rw [hx] at this
            simp only [coe_Ico, Set.mem_Ico]
            omega
          · exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) (Fin.ext he)
      _ ≤ 2 * L := by
          rw [Nat.card_Ico]
          omega
  have h₂ : #((X ×ˢ Y) \ close) ≤ #((pairs X Y).filter fun e ↦ L ≤ separation e) := by
    have hne {p : Fin N × Fin N} (hp : p ∈ (X ×ˢ Y) \ close) : p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 ≠ p.2 ∧
        ((p.2 : ℕ) + L ≤ p.1 ∨ (p.1 : ℕ) + L ≤ p.2) := by
      obtain ⟨hp, hc⟩ := mem_sdiff.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      refine ⟨hx, hy, fun he ↦ disjoint_left.mp h hx (he ▸ hy), ?_⟩
      have hh : ¬((p.1 : ℕ) < p.2 + L ∧ (p.2 : ℕ) < p.1 + L) :=
        fun hh ↦ hc (mem_filter.mpr ⟨hp, hh⟩)
      omega
    refine card_le_card_of_surjOn
      (fun e ↦ if e.1.1 ∈ X ∧ e.1.2 ∈ Y then (e.1.1, e.1.2) else (e.1.2, e.1.1)) ?_
    rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy, hxy, hd⟩ := hne (mem_coe.mp hp)
    dsimp only at hx hy hxy hd
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · refine ⟨⟨(x, y), hlt⟩, ?_, ite_eq_left ⟨hx, hy⟩⟩
      have hlt' : (x : ℕ) < y := hlt
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, .inl ⟨hx, hy⟩⟩, ?_⟩)
      change L ≤ (y : ℕ) - x
      omega
    · have hlt' : (y : ℕ) < x := hlt
      refine ⟨⟨(y, x), hlt⟩, ?_, ite_eq_right fun hh ↦ disjoint_left.mp h hh.1 hy⟩
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, .inr ⟨hy, hx⟩⟩, ?_⟩)
      change L ≤ (x : ℕ) - y
      omega
  have h₃ : #((X ×ˢ Y) \ close) + #close = #(X ×ˢ Y) :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [card_product] at h₃
  omega

end Pairs

/-! ### The layers -/

variable {N Γ : ℕ}

/-- The rate of an edge in the layer `b`. -/
def part (β : ℝ≥0) (L : ℕ) (n : Fin Γ → ℕ) (b : Fin Γ) (d : ℕ) : ℝ≥0 :=
  if L ≤ d ∧ d < n b then β / (n b : ℝ≥0) ^ 2 else 0

/-- The rates of the layers and of the rest. -/
def layerRate (K : ℕ → ℝ≥0) (β : ℝ≥0) (L : ℕ) (n : Fin Γ → ℕ) :
    Option (Fin Γ) × IntervalEdge N → ℝ≥0
  | (some b, e) => part β L n b (separation e)
  | (none, e) => K (separation e) - ∑ b, part β L n b (separation e)

/-- An edge of the interval is open if it is open in some layer or in the rest. -/
def merge (ω : Option (Fin Γ) × IntervalEdge N → Bool) (e : IntervalEdge N) : Bool :=
  decide (∃ i, ω (i, e) = true)

theorem bitMean_merge {K : ℕ → ℝ≥0} {β : ℝ≥0} {L : ℕ} {n : Fin Γ → ℕ}
    (hK : ∀ d, ∑ b, part β L n b d ≤ K d) (f : (IntervalEdge N → Bool) → ℝ) :
    bitMean (fun p ↦ (layerRate K β L n p : ℝ)) (fun ω ↦ f (merge ω)) =
      bitMean (fun e ↦ (rate K N e : ℝ)) f := by
  refine (Hidden.bitMean_union (fun p ↦ (layerRate K β L n p : ℝ)) f).trans ?_
  congr 1
  funext e
  rw [← NNReal.coe_sum, Fintype.sum_option]
  exact congrArg _ (tsub_add_cancel_of_le (hK _))

/-- The rates of the layers are at most `(4 / 3) β / d ^ 2`. -/
theorem sum_part_le {β : ℝ≥0} {L m : ℕ} (hL : 0 < L) (hm : 0 < m) {d : ℕ} (hd : L ≤ d) :
    ((∑ b : Fin Γ, part β L (fun b ↦ len m Γ b) b d : ℝ≥0) : ℝ) ≤ 4 / 3 * β / (d : ℝ) ^ 2 := by
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr (hL.trans_le hd)
  have hlen (b : ℕ) : (0 : ℝ) < len m Γ b := Nat.cast_pos.mpr (by unfold len; positivity)
  have hβ : (0 : ℝ) ≤ β := β.2
  have hstep {b : ℕ} (hb : b < Γ) : (len m Γ b : ℝ) = 2 * len m Γ (b + 1) := by
    rw [len_eq hb, len_succ hb]
    push_cast
    ring
  have h₁ (k : ℕ) (hk : k < Γ) :
      ∑ b ∈ range (k + 1), β / (len m Γ b : ℝ) ^ 2 ≤ 4 / 3 * β / (len m Γ k : ℝ) ^ 2 := by
    induction k with
    | zero =>
      rw [sum_range_one]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    | succ k ih =>
      rw [sum_range_succ]
      have := ih (by omega)
      rw [hstep (show k < Γ by omega)] at this
      have h := hlen (k + 1)
      calc _ ≤ 4 / 3 * β / (2 * (len m Γ (k + 1) : ℝ)) ^ 2 + β / (len m Γ (k + 1) : ℝ) ^ 2 :=
            add_le_add_left this _
        _ = _ := by
            field_simp
            ring
  have h₂ (k : ℕ) (hk : k ≤ Γ) : ∑ b ∈ range k,
      (if d < len m Γ b then β / (len m Γ b : ℝ) ^ 2 else 0) ≤ 4 / 3 * β / (d : ℝ) ^ 2 := by
    induction k with
    | zero =>
      rw [range_zero, sum_empty]
      positivity
    | succ k ih =>
      by_cases hlt : d < len m Γ k
      · refine (sum_le_sum fun b _ ↦ ?_).trans ((h₁ k (by omega)).trans ?_)
        · split_ifs
          exacts [le_rfl, by positivity]
        · have : (d : ℝ) ≤ len m Γ k := Nat.cast_le.mpr hlt.le
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hd₀.le this 2)
      · rw [sum_range_succ, ite_eq_right hlt, add_zero]
        exact ih (by omega)
  refine le_trans (le_of_eq ?_) (h₂ Γ le_rfl)
  rw [NNReal.coe_sum, ← Fin.sum_univ_eq_sum_range
    (fun b ↦ if d < len m Γ b then (β : ℝ) / (len m Γ b : ℝ) ^ 2 else 0)]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [part, hd, true_and]
  split_ifs <;> simp

/-- The interval with one copy of its edges for each layer and one for the rest. -/
def layered (N Γ : ℕ) : Network (Fin N) (Option (Fin Γ) × IntervalEdge N) :=
  ⟨fun p ↦ p.2.1.1, fun p ↦ p.2.1.2⟩

theorem linked_merge (ω : Option (Fin Γ) × IntervalEdge N → Bool) (x y : Fin N) :
    (layered N Γ).Linked (openBonds ω) x y ↔ (interval N).Linked (openBonds (merge ω)) x y := by
  constructor
  · refine (layered N Γ).eq_of_compatible _ (σ := (interval N).block (openBonds (merge ω)))
      fun p hp ↦ ?_
    exact (interval N).edge_linked _ (e := p.2)
      (mem_openBonds.mpr (decide_eq_true ⟨p.1, mem_openBonds.mp hp⟩))
  · refine (interval N).eq_of_compatible _ (σ := (layered N Γ).block (openBonds ω)) fun e he ↦ ?_
    have he : merge ω e = true := mem_openBonds.mp he
    obtain ⟨i, hi⟩ := of_decide_eq_true he
    exact (layered N Γ).edge_linked _ (e := (i, e)) (mem_openBonds.mpr hi)

/-! ### Hidden edges -/

/-- The hidden edges: they are in a layer `b ∈ s` and have both ends in `F` and in the block. -/
def hidden (F : Finset (Fin N)) (L : ℕ) (o n : Fin Γ → ℕ) (s : Finset (Fin Γ)) :
    Finset (Option (Fin Γ) × IntervalEdge N) :=
  {p | ∃ b ∈ s, p.1 = some b ∧ L ≤ separation p.2 ∧
    p.2.1.1 ∈ F ∩ seg N (o b) (n b) ∧ p.2.1.2 ∈ F ∩ seg N (o b) (n b)}

variable {K : ℕ → ℝ≥0} {β : ℝ≥0} {L : ℕ} {n h o : Fin Γ → ℕ} {F : Finset (Fin N)}
  {s : Finset (Fin Γ)}

/-- The points of `F` in the block `b` that lie in the pieces of `S`. -/
def inside {W : Type*} (φ : Fin N → W) (F : Finset (Fin N)) (S : Finset W) (o n : ℕ) :
    Finset (Fin N) := (F ∩ ({x | φ x ∈ S} : Finset (Fin N))) ∩ seg N o n

/-- The number of points of `F` in the block that lie in the piece `π`. -/
def weightIn {W : Type*} (φ : Fin N → W) (F : Finset (Fin N)) (o n : ℕ) (π : W) : ℝ :=
  cnt (F ∩ ({x | φ x = π} : Finset (Fin N))) o n

theorem mem_inside {W : Type*} {φ : Fin N → W} {S : Finset W} {o n : ℕ} {x : Fin N} :
    x ∈ inside φ F S o n ↔ (x ∈ F ∧ φ x ∈ S) ∧ x ∈ seg N o n := by
  simp only [inside, mem_inter, mem_filter, mem_univ, true_and]

theorem inside_eq {W : Type*} [Fintype W] {φ : Fin N → W} {S : Finset W} {A : Finset (Fin N)}
    (h : ∀ x, φ x ∈ S ↔ x ∈ A) (o n : ℕ) :
    inside φ F S o n = (F ∩ A) ∩ seg N o n ∧ inside φ F Sᶜ o n = (F \ A) ∩ seg N o n := by
  constructor <;> ext x
  · rw [mem_inside, h, mem_inter, mem_inter]
  · rw [mem_inside, mem_compl, h, mem_inter, mem_sdiff]

theorem sum_cnt {W : Type*} (φ : Fin N → W) (S : Finset W) (o n : ℕ) :
    ∑ π ∈ S, weightIn φ F o n π = #(inside φ F S o n) := by
  simp only [weightIn, cnt]
  rw [← Nat.cast_sum]
  congr 1
  rw [card_eq_sum_card_fiberwise (s := inside φ F S o n) (f := φ) (t := S)
    fun x hx ↦ (mem_filter.mp (mem_inter.mp (mem_inter.mp hx).1).2).2]
  refine sum_congr rfl fun π hπ ↦ congrArg card ?_
  ext x
  simp only [inside, mem_inter, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨⟨h₁, h₂ ▸ hπ⟩, h₃⟩, h₂⟩
  · rintro ⟨⟨⟨h₁, -⟩, h₃⟩, h₂⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩

variable (ω : Option (Fin Γ) × IntervalEdge N → Bool)

/-- The mean number of hidden edges between two sets of pieces. -/
theorem sum_between {T : Finset (Option (Fin Γ) × IntervalEdge N)} (hT : T = hidden F L o n s)
    (S S' : Finset ((layered N Γ).Cluster (visible T ω))) :
    ∑ e ∈ between (pieces (layered N Γ) T ω) S S',
        (layerRate K β L n (e : Option (Fin Γ) × IntervalEdge N) : ℝ) =
      ∑ b ∈ s, β / (n b : ℝ) ^ 2 * #((pairs (inside (piece (layered N Γ) T ω) F S (o b) (n b))
        (inside (piece (layered N Γ) T ω) F S' (o b) (n b))).filter fun e ↦ L ≤ separation e) := by
  have h₁ (b : Fin Γ) : β / (n b : ℝ) ^ 2 *
      #((pairs (inside (piece (layered N Γ) T ω) F S (o b) (n b))
        (inside (piece (layered N Γ) T ω) F S' (o b) (n b))).filter fun e ↦ L ≤ separation e) =
      ∑ _e ∈ (pairs (inside (piece (layered N Γ) T ω) F S (o b) (n b))
        (inside (piece (layered N Γ) T ω) F S' (o b) (n b))).filter fun e ↦ L ≤ separation e,
        (β / (n b : ℝ) ^ 2 : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have hmem {b : Fin Γ} {S : Finset ((layered N Γ).Cluster (visible T ω))} {x : Fin N} :
      x ∈ inside (piece (layered N Γ) T ω) F S (o b) (n b) ↔
        x ∈ F ∩ seg N (o b) (n b) ∧ piece (layered N Γ) T ω x ∈ S := by
    simp only [inside, mem_inter, mem_filter, mem_univ, true_and]
    tauto
  simp only [h₁]
  rw [sum_sigma']
  symm
  have hin (p : (_ : Fin Γ) × IntervalEdge N) (hp : p ∈ s.sigma fun b ↦
      (pairs (inside (piece (layered N Γ) T ω) F S (o b) (n b))
        (inside (piece (layered N Γ) T ω) F S' (o b) (n b))).filter fun e ↦ L ≤ separation e) :
      (some p.1, p.2) ∈ T := by
    obtain ⟨hb, he⟩ := mem_sigma.mp hp
    obtain ⟨he, hL⟩ := mem_filter.mp he
    rw [hT]
    refine mem_filter.mpr ⟨mem_univ _, p.1, hb, rfl, hL, ?_⟩
    rcases (mem_filter.mp he).2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨(hmem.mp h₁).1, (hmem.mp h₂).1⟩
    · exact ⟨(hmem.mp h₁).1, (hmem.mp h₂).1⟩
  refine sum_bij (fun p hp ↦ ⟨(some p.1, p.2), hin p hp⟩) (fun p hp ↦ ?_) (fun p hp p' hp' he ↦ ?_)
    (fun e he ↦ ?_) fun p hp ↦ ?_
  · obtain ⟨-, he⟩ := mem_sigma.mp hp
    refine mem_between _ |>.mpr ?_
    rcases (mem_filter.mp (mem_filter.mp he).1).2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨(hmem.mp h₁).2, (hmem.mp h₂).2⟩
    · exact .inr ⟨(hmem.mp h₁).2, (hmem.mp h₂).2⟩
  · have he := congrArg Subtype.val he
    simp only [Prod.mk.injEq, Option.some.injEq] at he
    exact Sigma.ext he.1 (heq_of_eq he.2)
  · obtain ⟨⟨i, e⟩, heT⟩ := e
    have heT' := heT
    rw [hT] at heT'
    obtain ⟨b, hb, hi, hL, h₁, h₂⟩ := (mem_filter.mp heT').2
    dsimp only at hi hL h₁ h₂
    subst hi
    refine ⟨⟨b, e⟩, mem_sigma.mpr ⟨hb, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hL⟩⟩, rfl⟩
    rcases (mem_between _).mp he with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact .inl ⟨hmem.mpr ⟨h₁, h₃⟩, hmem.mpr ⟨h₂, h₄⟩⟩
    · exact .inr ⟨hmem.mpr ⟨h₁, h₃⟩, hmem.mpr ⟨h₂, h₄⟩⟩
  · obtain ⟨-, he⟩ := mem_sigma.mp hp
    obtain ⟨he, hL⟩ := mem_filter.mp he
    have hlt : separation p.2 < n p.1 := by
      have h₃ := p.2.2
      have h₄ : p.2.1.1 ∈ seg N (o p.1) (n p.1) ∧ p.2.1.2 ∈ seg N (o p.1) (n p.1) := by
        rcases (mem_filter.mp he).2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          exact ⟨(mem_inter.mp (hmem.mp h₁).1).2, (mem_inter.mp (hmem.mp h₂).1).2⟩
      have h₅ := mem_seg.mp h₄.1
      have h₆ := mem_seg.mp h₄.2
      unfold separation
      omega
    simp [layerRate, part, hL, hlt]

/-! ### One chain -/

/-- The conditional probability of an event, given the bits outside `T`. -/
def given {E : Type*} [Fintype E] (u : E → ℝ≥0) (T : Finset E) (P : (E → Bool) → Prop)
    (ω : E → Bool) : ℝ := hide u T (fun ω ↦ if P ω then 1 else 0) ω

theorem given_eq {E : Type*} [Fintype E] (u : E → ℝ≥0) (T : Finset E) (P : (E → Bool) → Prop)
    (ω : E → Bool) : given u T P ω = prob (fun e : T ↦ u e) fun ξ ↦ P (join T ξ ω) :=
  Hidden.hide_eq T _ ω

/-- The weights of the pieces in the two halves of the blocks. -/
def share {W : Type*} (φ : Fin N → W) (F : Finset (Fin N)) (o h : Fin Γ → ℕ) (b : Fin Γ) (c : Bool)
    (π : W) : ℝ :=
  weightIn φ F (o b + if c then h b else 0) (h b) π / h b

theorem half_share {W : Type*} (φ : Fin N → W) (b : Fin Γ) (π : W) :
    half (share φ F o h) b π =
      weightIn φ F (o b) (h b + h b) π / (h b + h b : ℕ) := by
  rw [half, share, share, weightIn, weightIn, weightIn, cnt_add, ← add_div, div_div]
  simp only [Bool.false_eq_true, ite_false, ite_true, add_zero]
  push_cast
  ring

theorem sum_half_share {W : Type*} (φ : Fin N → W) (b : Fin Γ) (S : Finset W) :
    ∑ π ∈ S, half (share φ F o h) b π =
      #(inside φ F S (o b) (h b + h b)) / (h b + h b : ℕ) := by
  rw [← sum_cnt, sum_div]
  exact sum_congr rfl fun π _ ↦ half_share φ b π

theorem card_inside_le {W : Type*} (φ : Fin N → W) (S : Finset W) (o n : ℕ) :
    #(inside φ F S o n) ≤ n := (card_le_card inter_subset_right).trans (card_seg_le o n)

section Bounds
variable {T : Finset (Option (Fin Γ) × IntervalEdge N)}
  (hT : T = hidden F L o (fun b ↦ h b + h b) s) (hh : ∀ b, 0 < h b)
include hT hh

theorem sum_between_le (S S' : Finset ((layered N Γ).Cluster (visible T ω))) :
    ∑ e ∈ between (pieces (layered N Γ) T ω) S S',
        (layerRate K β L (fun b ↦ h b + h b) (e : Option (Fin Γ) × IntervalEdge N) : ℝ) ≤
      ∑ b ∈ s, β * ((∑ π ∈ S, half (share (piece (layered N Γ) T ω) F o h) b π) *
        ∑ π ∈ S', half (share (piece (layered N Γ) T ω) F o h) b π) := by
  rw [sum_between ω hT]
  refine sum_le_sum fun b _ ↦ ?_
  have hn : (0 : ℝ) < (h b + h b : ℕ) := Nat.cast_pos.mpr (Nat.add_pos_left (hh b) _)
  rw [sum_half_share, sum_half_share, div_mul_div_comm, ← sq, mul_div_assoc', div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ β.2) (sq_nonneg _)
  exact_mod_cast (card_filter_le _ _).trans (card_pairs_le _ _)

theorem le_sum_between {ε : ℝ} (hε : ∀ b ∈ s, 2 * L ≤ ε * (h b + h b : ℕ))
    (S S' : Finset ((layered N Γ).Cluster (visible T ω))) (hS : Disjoint S S') :
    ∑ b ∈ s, β * ((∑ π ∈ S, half (share (piece (layered N Γ) T ω) F o h) b π) *
        (∑ π ∈ S', half (share (piece (layered N Γ) T ω) F o h) b π) - ε) ≤
      ∑ e ∈ between (pieces (layered N Γ) T ω) S S',
        (layerRate K β L (fun b ↦ h b + h b) (e : Option (Fin Γ) × IntervalEdge N) : ℝ) := by
  rw [sum_between ω hT]
  refine sum_le_sum fun b hb ↦ ?_
  have hn : (0 : ℝ) < (h b + h b : ℕ) := Nat.cast_pos.mpr (Nat.add_pos_left (hh b) _)
  rw [sum_half_share, sum_half_share, div_mul_div_comm, ← sq, mul_comm_div]
  refine mul_le_mul_of_nonneg_left ?_ β.2
  rw [sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos hn), add_mul,
    div_mul_cancel₀ _ (sq_pos_of_pos hn).ne']
  set φ := piece (layered N Γ) T ω
  have h₁ := card_mul_le (inside φ F S (o b) (h b + h b)) (inside φ F S' (o b) (h b + h b))
    (disjoint_left.mpr fun x hx hx' ↦ disjoint_left.mp hS
      (mem_inside.mp hx).1.2 (mem_inside.mp hx').1.2) L
  have h₂ : (#(inside φ F S (o b) (h b + h b)) : ℝ) ≤ (h b + h b : ℕ) :=
    Nat.cast_le.mpr (card_inside_le φ S _ _)
  have h₃ : (#(inside φ F S (o b) (h b + h b)) : ℝ) * (2 * L) ≤ ε * (h b + h b : ℕ) ^ 2 := by
    calc _ ≤ ((h b + h b : ℕ) : ℝ) * (ε * (h b + h b : ℕ)) :=
          mul_le_mul h₂ (hε b hb) (by positivity) hn.le
      _ = _ := by ring
  have h₄ : (#(inside φ F S (o b) (h b + h b)) : ℝ) * #(inside φ F S' (o b) (h b + h b)) ≤
      #((pairs (inside φ F S (o b) (h b + h b)) (inside φ F S' (o b) (h b + h b))).filter
        fun e ↦ L ≤ separation e) + #(inside φ F S (o b) (h b + h b)) * (2 * L) := by
    exact_mod_cast h₁
  linarith

end Bounds

/-- **A set that divides all blocks of a chain**, for the layers of an interval. Suppose that, given
the edges that are not hidden, each half of a block is good with probability more than one half.
Then the conditional probability that a union of clusters divides all blocks is exponentially
small. -/
theorem given_divides_le {τ t ϑ : ℝ} (hh : ∀ b, 0 < h b) (hτ : 0 < τ) (ht : 25 * τ = t)
    (htϑ : t ≤ ϑ)
    (hreg : ∀ b ∈ s, ∀ c : Bool,
      99 / 100 * (ϑ * h b) ≤ cnt F (o b + if c then h b else 0) (h b) ∧
        cnt F (o b + if c then h b else 0) (h b) ≤ 101 / 100 * (ϑ * h b))
    (hL : ∀ b ∈ s, 2 * L ≤ τ ^ 2 / 8 * (h b + h b : ℕ))
    (hβ : 64 * Joining.cutoff τ ^ 2 ≤ β)
    (hβ' : 128 * Joining.cutoff τ * Real.exp (Joining.cutoff τ) ≤ β * τ)
    (hgood : ∀ b ∈ s, ∀ c : Bool,
      given (layerRate K β L fun b ↦ h b + h b) (hidden F L o (fun b ↦ h b + h b) s)
        (fun ω ↦ ¬∃ x, (1 - Joining.defect τ) * cnt F (o b + if c then h b else 0) (h b) ≤
          cnt (F ∩ ({y | (layered N Γ).Linked (openBonds ω) x y} : Finset (Fin N)))
            (o b + if c then h b else 0) (h b)) ω < 1 / 2) :
    given (layerRate K β L fun b ↦ h b + h b) (hidden F L o (fun b ↦ h b + h b) s)
      (fun ω ↦ ∃ S : Finset (Fin N),
        (∀ x y, (layered N Γ).Linked (openBonds ω) x y → (x ∈ S ↔ y ∈ S)) ∧
          ∀ b ∈ s, Divides F S ϑ (o b) (h b + h b)) ω ≤
      Real.exp (-(τ ^ 2 / 16 * β * #s)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = hidden F L o (fun b ↦ h b + h b) s := ⟨_, rfl⟩
  rw [← hT] at hgood ⊢
  set φ := piece (layered N Γ) T ω with hφ
  set H := pieces (layered N Γ) T ω with hH
  have hg (b : Fin Γ) (c : Bool) (π) : 0 ≤ share φ F o h b c π :=
    div_nonneg (cnt_nonneg _ _ _) (Nat.cast_nonneg _)
  have hh' (b : Fin Γ) : (0 : ℝ) < h b := Nat.cast_pos.mpr (hh b)
  have htot (b : Fin Γ) (c : Bool) :
      ∑ π, share φ F o h b c π = cnt F (o b + if c then h b else 0) (h b) / h b := by
    simp only [share]
    rw [← sum_div, sum_cnt, inside]
    simp only [mem_univ, filter_true, inter_univ]
    rfl
  have hinside (b : Fin Γ) (S : Finset ((layered N Γ).Cluster (visible T ω))) :
      ∑ π ∈ S, half (share φ F o h) b π ≤ 1 := by
    rw [sum_half_share]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_inside_le _ _ _ _)) (Nat.cast_nonneg _)
  have hhalf (b : Fin Γ) (π) := Joining.half_nonneg hg b π
  have hrate (e : T) : (0 : ℝ) ≤ layerRate K β L (fun b ↦ h b + h b)
    (e : Option (Fin Γ) × IntervalEdge N) := NNReal.coe_nonneg _
  rw [given_eq]
  refine le_trans (Hidden.prob_mono fun ξ ⟨S, hS, hdiv⟩ ↦ ?_)
    (Joining.prob_divide_le H (s := s) (g := share φ F o h) hg hτ ht htϑ (fun b hb c ↦ ?_)
      (fun b _ c ↦ ?_) (fun π ↦ ?_) (fun π π' hne ↦ ?_)
      (fun S S' hd ↦ le_sum_between ω hT hh hL S S' hd) hβ hβ' fun b hb c ↦ ?_)
  · rw [htot, le_div_iff₀ (hh' b), div_le_iff₀ (hh' b), mul_assoc, mul_assoc]
    exact hreg b hb c
  · rw [htot]
    exact div_le_one_of_le₀ (cnt_le _ _ _) (Nat.cast_nonneg _)
  · refine (sum_le_sum_of_subset_of_nonneg (star_subset H π) fun e _ _ ↦ hrate e).trans
      ((sum_between_le ω hT hh _ _).trans ?_)
    rw [load, mul_sum]
    refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ β.2
    rw [sum_singleton]
    exact mul_le_of_le_one_right (hhalf b π) (hinside b _)
  · refine (sum_le_sum_of_subset_of_nonneg (star_inter_subset H hne) fun e _ _ ↦ hrate e).trans
      ((sum_between_le ω hT hh _ _).trans ?_)
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ β.2
    simp only [sum_singleton]
    rw [load, load, sum_mul_sum]
    refine sum_le_sum fun b hb ↦ single_le_sum
      (f := fun b' ↦ half (share φ F o h) b π * half (share φ F o h) b' π')
      (fun b' _ ↦ mul_nonneg (hhalf b π) (hhalf b' π')) hb
  · have h₁ := hgood b hb c
    rw [given_eq, Hidden.prob_not] at h₁
    refine lt_of_lt_of_le (lt_of_eq_of_lt (by norm_num) (sub_lt_comm.mp h₁))
      (Hidden.prob_mono fun ξ ⟨x, hx⟩ ↦ ⟨φ x, ?_⟩)
    rw [htot, Weighted.mass]
    simp only [share]
    rw [← sum_div, sum_cnt, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (hx.trans_eq ?_) (Nat.cast_nonneg _)
    rw [cnt, inside]
    congr 3
    ext y
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    rw [linked_join]
  · -- A union of clusters is a union of pieces.
    have hpiece {x y : Fin N} (hxy : φ x = φ y) : x ∈ S ↔ y ∈ S :=
      hS x y ((linked_join _ T ξ ω x y).mpr (congrArg _ hxy))
    let S' : Finset ((layered N Γ).Cluster (visible T ω)) := S.image φ
    have hmem (x : Fin N) : φ x ∈ S' ↔ x ∈ S := by
      rw [mem_image]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ (hpiece hxy).mp hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    refine ⟨S', fun π π' hl ↦ ?_, fun b hb ↦ ?_⟩
    · induction π using Quotient.inductionOn with
      | _ x =>
      induction π' using Quotient.inductionOn with
      | _ y =>
        exact (hmem x).trans ((hS x y ((linked_join _ T ξ ω x y).mpr hl)).trans (hmem y).symm)
    · have hn : (0 : ℝ) < (h b + h b : ℕ) := Nat.cast_pos.mpr (Nat.add_pos_left (hh b) _)
      obtain ⟨h₁, h₂⟩ := hdiv b hb
      rw [sum_half_share, sum_half_share, le_div_iff₀ hn, le_div_iff₀ hn]
      obtain ⟨e₁, e₂⟩ := inside_eq (F := F) hmem (o b) (h b + h b)
      rw [e₁, e₂]
      exact ⟨h₁, h₂⟩

end Chain
end StatMech.Excess
