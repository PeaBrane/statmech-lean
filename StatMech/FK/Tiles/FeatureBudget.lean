module

public import StatMech.FK.Tiles.Inputs

/-!
# From two charge budgets to the feature costs

The numerical inputs are the strict arm estimate and the rectangle and charged cylinder
comparisons (3.4), (3.6), (3.8) of *Square-lattice FK interfaces and nested loops for
`1 ≤ q < 4`*. We use the one-sided error convention (3.5).

* `Diagram.ChargePartition` places two fixed lists on the actual distant points.
* `Diagram.FeatureBudget.eventually_bounds` gives (I5) and the individual lower bounds in
  `LeafInputs` for any signed copies, with one constant uniform in the torus and placement.

The comparison estimates for the local experiments and the placement of the lists on a
particular lattice diagram remain inputs.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Real
namespace StatMech.Tiles.Diagram

variable {lam c₀ A₀ A δ : ℝ} {M : ℕ} [NeZero M] {D : Diagram M}

/-- A finite probability law for the number of straddling arcs or surrounding nests. -/
structure CountLaw where
  counts : Finset ℕ
  mass : ℕ → ℝ
  nonneg : ∀ k ∈ counts, 0 ≤ mass k
  total : ∑ k ∈ counts, mass k = 1

/-- Expectation of the local weight raised to the count. -/
def CountLaw.moment (ν : CountLaw) (w : ℝ) : ℝ := ∑ k ∈ ν.counts, ν.mass k * w ^ k

private theorem CountLaw.moment_pos (ν : CountLaw) {w : ℝ} (hw : 0 < w) : 0 < ν.moment w := by
  have h : ∃ k ∈ ν.counts, 0 < ν.mass k := by
    by_contra! h
    have := sum_nonpos h
    rw [ν.total] at this
    exact (not_le.mpr zero_lt_one) this
  obtain ⟨k, hk, hp⟩ := h
  exact sum_pos' (fun j hj ↦ mul_nonneg (ν.nonneg j hj) (pow_nonneg hw.le _))
    ⟨k, hk, mul_pos hp (pow_pos hw _)⟩

private theorem CountLaw.one_le_moment (ν : CountLaw) {w : ℝ} (hw : 1 ≤ w) :
    1 ≤ ν.moment w := by
  rw [← ν.total]
  exact sum_le_sum fun j hj ↦ le_mul_of_one_le_right (ν.nonneg j hj) (one_le_pow₀ hw)

/-- A fixed list in (3.8). Repeated charges are counted with multiplicity. -/
structure ChargeList (lam : ℝ) where
  entries : Multiset ℝ
  total : entries.sum = 1
  admissible : ∀ a ∈ entries, 0 < a ∧ a < 1 ∧ (1 + a) * lam < π / 2

/-- The two lists partition the distant points, with the lattice convention `charge = λ a`. -/
structure ChargePartition (D : Diagram M) (a b : ChargeList lam) where
  left : Finset (Tile M)
  right : Finset (Tile M)
  disjoint : Disjoint left right
  cover : left ∪ right = univ.filter D.Point
  left_eq : left.val.map D.charge = a.entries.map (lam * ·)
  right_eq : right.val.map D.charge = b.entries.map (lam * ·)

variable {a b : ChargeList lam}

/-- The point count in the geometry can be bounded before choosing the mesh. -/
theorem ChargePartition.card (h : D.ChargePartition a b) :
    #{v | D.Point v} = a.entries.card + b.entries.card := by
  have hl := congrArg Multiset.card h.left_eq
  have hr := congrArg Multiset.card h.right_eq
  simp only [Multiset.card_map, card_val] at hl hr
  rw [← h.cover, card_union_of_disjoint h.disjoint, hl, hr]

omit [NeZero M] in
private theorem charge_mem {s : Finset (Tile M)}
    (hs : s.val.map D.charge = a.entries.map (lam * ·)) {v} (hv : v ∈ s) :
    ∃ x ∈ a.entries, lam * x = D.charge v := by
  apply Multiset.mem_map.mp
  rw [← hs]
  exact Multiset.mem_map_of_mem _ hv

/-- Every original point has an admissible charge, even if its value occurs on both lists. -/
theorem ChargePartition.entry (h : D.ChargePartition a b) (v : Tile M) (hv : D.Point v) :
    ∃ x, D.charge v = lam * x ∧ 0 < x ∧ x < 1 ∧ (1 + x) * lam < π / 2 := by
  have hm : v ∈ h.left ∪ h.right := h.cover.symm ▸ mem_filter.mpr ⟨mem_univ _, hv⟩
  rcases mem_union.mp hm with hl | hr
  · obtain ⟨x, hx, he⟩ := charge_mem h.left_eq hl
    exact ⟨x, he.symm, a.admissible x hx⟩
  · obtain ⟨x, hx, he⟩ := charge_mem h.right_eq hr
    exact ⟨x, he.symm, b.admissible x hx⟩

/-- The charge positivity in the geometry holds for any placement of the two lists. -/
theorem ChargePartition.charge_pos (h : D.ChargePartition a b) (h₀ : 0 < lam)
    (v : Tile M) (hv : D.Point v) : 0 < D.charge v := by
  obtain ⟨x, he, hx, _⟩ := h.entry v hv
  rw [he]
  exact mul_pos h₀ hx

/-- Reference experiments at each mesh. `P` is the log of the actual arm probability, `flat`
counts straddling arcs, `bulk` counts surrounding nests, and `C₀,C₁` are convex corner costs. -/
structure FeatureCosts where
  P : ℕ → ℝ
  flat : ℕ → CountLaw
  bulk : ℕ → CountLaw
  C₀ : ℕ → ℝ
  C₁ : ℕ → ℝ

namespace FeatureCosts

variable (B : FeatureCosts)

/-- The flat-change cost `D_*`. -/
def Q (lam : ℝ) (n : ℕ) : ℝ := log ((B.flat n).moment (2 * cos lam))

/-- At the signed charge `x = ± λ a` this is `F_±(a;n)` in (3.2). -/
def F (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (B.bulk n).moment (cos (lam + x) / cos lam)

/-- Signed point cost for the leaf and baseline. -/
def G (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ := log (B.F lam n x)

/-- The sum of the log ratios for a single charged cylinder. -/
def ratios (n : ℕ) (a : ChargeList lam) : ℝ :=
  (a.entries.map fun x ↦ log (B.F lam n (-(lam * x)) / B.F lam n (lam * x))).sum

theorem Q_nonneg (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (n : ℕ) : 0 ≤ B.Q lam n := by
  have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
  rw [cos_pi_div_three] at hc
  exact log_nonneg ((B.flat n).one_le_moment (by linarith))

/-- Both moments are positive in the strict charge range, with opposite log signs. -/
theorem F_bounds (h₀ : 0 < lam) (n : ℕ) {x : ℝ}
    (hx : 0 < x ∧ x < 1 ∧ (1 + x) * lam < π / 2) :
    0 < B.F lam n (lam * x) ∧ B.F lam n (lam * x) ≤ 1 ∧ 1 ≤ B.F lam n (-(lam * x)) := by
  have hpos := mul_pos h₀ hx.1
  have hlt := mul_lt_of_lt_one_right h₀ hx.2.1
  have ht : lam + lam * x < π / 2 := by linarith [hx.2.2]
  have hc := cos_pos_of_mem_Ioo (x := lam) ⟨by linarith [pi_pos], by linarith⟩
  have hp : 0 < cos (lam + lam * x) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht⟩
  have hw := div_pos hp hc
  refine ⟨(B.bulk n).moment_pos hw, ?_, (B.bulk n).one_le_moment ?_⟩
  · have hu : cos (lam + lam * x) / cos lam ≤ 1 :=
      (div_le_one hc).mpr (cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos])
        (by linarith))
    rw [← (B.bulk n).total]
    exact sum_le_sum fun j hj ↦
      mul_le_of_le_one_right ((B.bulk n).nonneg j hj) (pow_le_one₀ hw.le hu)
  · exact (one_le_div hc).mpr (cos_le_cos_of_nonneg_of_le_pi (by linarith)
      (by linarith [pi_pos]) (by linarith))

end FeatureCosts

/-- On every signed copy the absolute cosine used in `LeafInputs.point` gives exactly the
reference point cost. This comparison is restricted to charges actually placed. -/
theorem ChargePartition.point_cost (h : D.ChargePartition a b) (h₀ : 0 < lam) (B : FeatureCosts)
    (n : ℕ) {y : ℝ} (copy : ∃ v, D.Point v ∧ (y = D.charge v ∨ y = -D.charge v)) :
    log ((B.bulk n).moment (|cos (lam + y)| / cos lam)) = B.G lam n y := by
  obtain ⟨v, hv, e⟩ := copy
  obtain ⟨x, he, hx, hl, ht⟩ := h.entry v hv
  have hp := mul_pos h₀ hx
  have hu := mul_lt_of_lt_one_right h₀ hl
  have hc : 0 < cos (lam + y) := by
    apply cos_pos_of_mem_Ioo
    rcases e with e | e <;> constructor <;> linarith [pi_pos]
  rw [abs_of_pos hc]
  rfl

/-- Local numerical comparisons. Each charged cylinder has its own fixed list, so its error
constant and threshold may depend on that list. The exponent `A₀` is fixed before the loss. -/
structure FeatureBudget (lam c₀ A₀ : ℝ) (B : FeatureCosts) : Prop where
  strict : ∃ K : ℝ, ∀ᶠ n in atTop, B.P n ≤ -c₀ * log n + K
  power : ∃ K : ℝ, ∀ᶠ n in atTop, |B.P n| ≤ A₀ * log n + K
  corners : ∀ᶠ n in atTop, 0 ≤ B.C₀ n ∧ 0 ≤ B.C₁ n
  rectangle : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop,
    2 * B.P n + 2 * B.Q lam n + 4 * (B.C₀ n + B.C₁ n) ≤ ε * log n + K
  cylinder : ∀ a : ChargeList lam, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop,
    B.P n + B.ratios n a ≤ ε * log n + K

/-- Exactly the three scalar estimates of (I5) and the two individual lower bounds. A leaf
may omit a point, repeat it or reverse its charge. -/
structure FeatureBounds (D : Diagram M) (lam c₀ A δ K : ℝ) (n : ℕ) (P Q : ℝ)
    (G : ℝ → ℝ) : Prop where
  arm : P ≤ -c₀ * log n + K
  marks : 2 * P + 2 * Q ≤ δ * log n + K
  points : 2 * P + ∑ v with D.Point v, (G (-D.charge v) - G (D.charge v)) ≤ δ * log n + K
  mark_ge : ∀ E : Diagram M, ∀ f, E.Mark f → -(A * log n + K) ≤ E.markCost lam P Q f
  point_ge : ∀ E : Diagram M,
    (∀ w, E.Point w → ∃ v, D.Point v ∧ (E.charge w = D.charge v ∨ E.charge w = -D.charge v)) →
    ∀ w, E.Point w → -(A * log n + K) ≤ G (E.charge w)

variable {B : FeatureCosts} {n : ℕ} {G : ℝ → ℝ}

omit [NeZero M] in
private theorem sum_ratios (h₀ : 0 < lam) {s : Finset (Tile M)}
    (hs : s.val.map D.charge = a.entries.map (lam * ·)) :
    ∑ v ∈ s, (B.G lam n (-D.charge v) - B.G lam n (D.charge v)) = B.ratios n a := by
  let g := fun x ↦ B.G lam n (-x) - B.G lam n x
  change (s.val.map (g ∘ D.charge)).sum = _
  rw [← Multiset.map_map, hs, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx ↦ ?_)
  obtain ⟨hp, _, hm⟩ := B.F_bounds h₀ n (a.admissible x hx)
  exact (log_div (zero_lt_one.trans_le hm).ne' hp.ne').symm

omit [NeZero M] in
private theorem one_list (h₀ : 0 < lam) {s : Finset (Tile M)}
    (hs : s.val.map D.charge = a.entries.map (lam * ·))
    (hg : ∀ v ∈ s, G (D.charge v) = B.G lam n (D.charge v) ∧
      G (-D.charge v) = B.G lam n (-D.charge v))
    {ε C H K : ℝ} (hn : 0 ≤ log n) (he : ε ≤ A - A₀) (hk : H + C ≤ K)
    (hp : |B.P n| ≤ A₀ * log n + H) (hc : B.P n + B.ratios n a ≤ ε * log n + C) :
    B.P n + ∑ v ∈ s, (G (-D.charge v) - G (D.charge v)) ≤ ε * log n + C ∧
    ∀ v ∈ s, -(A * log n + K) ≤ G (D.charge v) ∧ G (D.charge v) ≤ G (-D.charge v) := by
  let g := fun v ↦ G (-D.charge v) - G (D.charge v)
  have eq : ∑ v ∈ s, g v = B.ratios n a := by
    rw [← sum_ratios h₀ hs]
    exact sum_congr rfl fun v hv ↦ congrArg₂ (· - ·) (hg v hv).2 (hg v hv).1
  have signs : ∀ v ∈ s, G (D.charge v) ≤ 0 ∧ 0 ≤ G (-D.charge v) := by
    intro v hv
    obtain ⟨x, hx, e⟩ := charge_mem hs hv
    obtain ⟨hpos, hu, hl⟩ := B.F_bounds h₀ n (a.admissible x hx)
    rw [(hg v hv).1, (hg v hv).2, ← e]
    exact ⟨log_nonpos hpos.le hu, log_nonneg hl⟩
  rw [← eq] at hc
  refine ⟨hc, fun v hv ↦ ⟨?_, (signs v hv).1.trans (signs v hv).2⟩⟩
  have hg₀ : ∀ v ∈ s, 0 ≤ g v := fun w hw ↦ sub_nonneg.mpr ((signs w hw).1.trans (signs w hw).2)
  have hsum : G (-D.charge v) - G (D.charge v) ≤ ∑ w ∈ s, g w := single_le_sum hg₀ hv
  linarith only [hsum, (signs v hv).2, mul_le_mul_of_nonneg_right he hn, hk, hc, (abs_le.mp hp).1]

/-- **The five feature estimates for the actual diagram and its signed copies.**
Choose `A` above the arm exponent first, then allow any positive loss `δ`. For fixed lists
one threshold and one constant work on every torus, for every placement and every larger
constant. The canonical choice `G = B.G lam n` satisfies the final premise by reflexivity. -/
theorem FeatureBudget.eventually_bounds (h : FeatureBudget lam c₀ A₀ B)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hA : A₀ < A) (hδ : 0 < δ)
    (a b : ChargeList lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ K' ≥ K, ∀ (M : ℕ) [NeZero M] (D : Diagram M),
      D.ChargePartition a b → ∀ G : ℝ → ℝ,
      (∀ v, D.Point v → G (D.charge v) = B.G lam n (D.charge v) ∧
        G (-D.charge v) = B.G lam n (-D.charge v)) →
      D.FeatureBounds lam c₀ A δ K' n (B.P n) (B.Q lam n) G := by
  let ε := min (δ / 2) (A - A₀)
  have hε : 0 < ε := lt_min (half_pos hδ) (sub_pos.mpr hA)
  obtain ⟨S, hS⟩ := h.strict
  obtain ⟨H, hH⟩ := h.power
  obtain ⟨T, hT⟩ := h.rectangle δ hδ
  obtain ⟨L, hL⟩ := h.cylinder a ε hε
  obtain ⟨R, hR⟩ := h.cylinder b ε hε
  refine ⟨max 0 (max S (max T (max (L + R) (max H (max (H + L) (H + R)))))), le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hS, hH, h.corners, hT, hL, hR] with
    n hn hs hp hc ht hl hr K' hk M _ D p G hg
  simp only [max_le_iff] at hk
  obtain ⟨-, ks, kt, klr, kh, kl, kr⟩ := hk
  have hlog : 0 ≤ log n := log_nonneg (Nat.one_le_cast.mpr hn)
  have hm : ∀ v ∈ p.left ∪ p.right, D.Point v := by
    rw [p.cover]
    exact fun _ hv ↦ (mem_filter.mp hv).2
  have he : ε ≤ A - A₀ := min_le_right _ _
  obtain ⟨l, gl⟩ := one_list h₀ p.left_eq
    (fun v hv ↦ hg v (hm v (mem_union_left _ hv))) hlog he kl hp hl
  obtain ⟨r, gr⟩ := one_list h₀ p.right_eq
    (fun v hv ↦ hg v (hm v (mem_union_right _ hv))) hlog he kr hp hr
  refine ⟨hs.trans (by gcongr), ?_, ?_, ?_, ?_⟩
  · linarith only [hc.1, hc.2, ht, kt]
  · rw [← p.cover, sum_union p.disjoint]
    have hsmall : ε ≤ δ / 2 := min_le_left _ _
    linarith only [l, r, klr, mul_le_mul_of_nonneg_right hsmall hlog]
  · intro E f _
    have hpow := mul_le_mul_of_nonneg_right hA.le hlog
    have hz : -(A * log n + K') ≤ 0 := by linarith only [hpow, kh, hp, abs_nonneg (B.P n)]
    unfold markCost
    split_ifs
    · linarith only [hpow, kh, (abs_le.mp hp).1]
    · exact hz
    · exact hz.trans (B.Q_nonneg h₀ h₁ n)
  · intro E copy w hw
    obtain ⟨v, hv, e⟩ := copy w hw
    have hv' : v ∈ p.left ∪ p.right := by rw [p.cover]; exact mem_filter.mpr ⟨mem_univ _, hv⟩
    obtain ⟨lower, flip⟩ := (mem_union.mp hv').elim (gl v) (gr v)
    rcases e with e | e
    · exact e.symm ▸ lower
    · exact e.symm ▸ lower.trans flip

end StatMech.Tiles.Diagram
