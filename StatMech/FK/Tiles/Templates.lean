module

public import StatMech.FK.Tiles.Median
public import StatMech.FK.Tiles.Inputs

/-!
# From preliminary cuts and local extractions to a bounded scheme

The preliminary axis folds in the finite reflection templates lemma have a different job
from the median extractions. They make a large expected number of copies favorable. This file
combines their actual joins with the local median rule, choosing a single truncation depth
before the mesh. The conclusion has the leaf and exponent bounds in (I7).
-/

@[expose] public section
noncomputable section
open Real
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M]

/-- A preliminary tree of axis cuts, indexed by height, root and mean total rate of
favorable copies. At its leaves there are at most b such copies, ready for d extractions
along any branch. -/
inductive Template (r b d : ℕ) (live : ℕ → Comb M → ℕ → ℝ → Prop) :
    ℕ → Comb M → ℝ → Prop
  | ready {N k u} (hk : k ≤ b) (st : live d N k u) : Template r b d live 0 N u
  | split {N A B : Comb M} {s t : ℕ} {v w : ℝ} (axis : Bool) (k : ZMod M)
      (hN : N.Perm (A.join axis k B))
      (hk : ∀ p ∈ N ++ A ++ B, p.2.Clear r axis k ∧ ‖p.1‖ ≤ 1)
      (hA : ∀ p ∈ A, ∀ q ∈ A, p.2.Agree r axis k q.2)
      (hB : ∀ p ∈ B, ∀ q ∈ B, p.2.Agree r axis k q.2)
      (hl : Template r b d live s (A.join axis k (A.reflect axis k)) v)
      (hr : Template r b d live t ((B.reflect axis k).join axis k B) w) :
      Template r b d live (max s t + 1) N ((v + w) / 2)

variable {Ext : Comb M → ℝ → Comb M → Comb M → Prop} {r b d n s : ℕ} {C u : ℝ}
  {live : ℕ → Comb M → ℕ → ℝ → Prop} {ok : Comb M → Prop} {N : Comb M}

omit [NeZero M] in
/-- The truncation error is independent of the height and shape of the preliminary tree. -/
theorem Template.scheme (q : Template r b d live s N u) (h : Median n C Ext live ok)
    (hC : 0 ≤ C) :
    ∃ e L, Scheme r Ext N e L ∧ (0 < s → 1 < L.length) ∧ L.length ≤ 2 ^ (s + d) ∧
      e ≤ b * C + (2 * b * residual b d - u) * log n ∧ ∀ p ∈ L, ok p.2 := by
  induction q with
  | @ready N k u hk st =>
    obtain ⟨e, L, hs, hl, he, ho⟩ := h.scheme (r := r) hC st hk
    refine ⟨e, L, hs, by simp, by simpa using hl, he.trans ?_, ho⟩
    have hkb : (k : ℝ) ≤ b := by exact_mod_cast hk
    have hr : 0 ≤ residual b d := le_min zero_le_one (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_right hkb hC)
      (mul_le_mul_of_nonneg_right
        (sub_le_sub (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkb zero_le_two) hr) le_rfl) (log_natCast_nonneg n))
  | @split N A B s t v w axis k hN hk hA hB _ _ ih₁ ih₂ =>
    obtain ⟨e₁, L₁, hs₁, _, hl₁, he₁, ho₁⟩ := ih₁
    obtain ⟨e₂, L₂, hs₂, _, hl₂, he₂, ho₂⟩ := ih₂
    refine ⟨_, _, .cut axis k hN hk hA hB hs₁ hs₂, ?_, ?_, by linarith, ?_⟩
    · rw [List.length_map, List.length_append]
      have := hs₁.length_pos
      have := hs₂.length_pos
      omega
    · rw [List.length_map, List.length_append, Nat.add_right_comm (max s t) 1 d,
        pow_succ, Nat.mul_two]
      exact Nat.add_le_add
        (hl₁.trans (Nat.pow_le_pow_right (by omega) (by omega)))
        (hl₂.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (List.mem_append.mp hq).elim (ho₁ q) (ho₂ q)

/-- Choose a common median depth from the maximum count and the exponent budget alone. -/
theorem exists_depth (b : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ d, 2 * b * residual b d ≤ c₀ / 4 := by
  obtain ⟨d, hd⟩ := exists_nat_gt (8 * (b : ℝ) ^ 2 / c₀)
  refine ⟨d, (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_⟩
  field_simp
  linarith [(div_lt_iff₀ hc₀).mp hd]

/-- The two weighted counts from the preliminary folds suffice for the rate condition. -/
theorem rate_lower {ρ x y c₀ : ℝ} (hρ : |ρ| ≤ 1)
    (hx : 1 - c₀ / 8 ≤ x) (hy : 1 - c₀ / 8 ≤ y) :
    2 - c₀ / 4 ≤ (1 + ρ) * x + (1 - ρ) * y := by
  obtain ⟨hp, hm⟩ := abs_le.mp hρ
  linarith [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1 + ρ),
    mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 1 - ρ)]

omit [NeZero M] in
/-- (I7) with mesh-independent budgets from the local rule and preliminary tree.
The analytic leaf estimates are needed only where the local extraction procedure stops. -/
theorem Template.extraction {c₀ K : ℝ} {J : ℕ}
    (q : Template r b d live s N u) (hs : 0 < s) (hJ : 2 ^ (s + d) ≤ J)
    (hu : 2 - c₀ / 4 ≤ u) (hd : 2 * b * residual b d ≤ c₀ / 4)
    (h : Median n C Ext live ok) (hC : 0 ≤ C)
    (hK : b * C ≤ K) :
    ∃ e L, Scheme r Ext N e L ∧ 1 < L.length ∧ L.length ≤ J ∧
      e ≤ -(2 - c₀ / 2) * log n + K ∧ ∀ q ∈ L, ok q.2 := by
  obtain ⟨e, L, ht, hl, hl', he, ho⟩ := q.scheme h hC
  refine ⟨e, L, ht, hl hs, hl'.trans hJ, he.trans ?_, ho⟩
  linarith [mul_le_mul_of_nonneg_right
    (show 2 * b * residual b d - u ≤ -(2 - c₀ / 2) by linarith) (log_natCast_nonneg n)]

end StatMech.Tiles.Diagram
