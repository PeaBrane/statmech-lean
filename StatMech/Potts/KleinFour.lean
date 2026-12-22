module

public import StatMech.Potts.CharacterLimit

/-!
# Mixed four-state spin pairs

The difference of a pure and a mixed four-point function counts exactly the
two split cross-pair partitions. In particular, configurations on which all
four marks are joined cancel. This is the colour step of the pair-difference
estimate in §2 of Hexagon 2612.02812v1.
-/
@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace StatMech
namespace Network

variable {V E : Type*} (G : Network V E)

private theorem twice_zero : ∀ a : Klein, a + a = 0 := by decide

private theorem zero_sum_iff (a b : Klein) : a + b = 0 ↔ a = b := by
  revert a b
  decide

theorem neutral_klein_four (A : Finset E) (x y z w : V) {a b : Klein}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    G.Neutral A ![x,y,z,w] ![a,a,b,b] ↔
      (G.Linked A x y ∧ G.Linked A z w) ∨
        (a = b ∧ ((G.Linked A x z ∧ G.Linked A y w) ∨
          (G.Linked A x w ∧ G.Linked A y z))) := by
  simp only [Neutral, fiberCharge, sum_filter, Fin.sum_univ_succ, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, sum_empty, add_zero,
    Linked]
  constructor
  · intro h
    simp only [zero_sum_iff] at h
    have hx := h (G.block A x)
    have hz := h (G.block A z)
    have hy := h (G.block A y)
    grind
  rintro (⟨h₁,h₂⟩ | ⟨rfl, (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)⟩) j
  · by_cases u : G.block A x = j <;> by_cases v : G.block A z = j <;>
      simp [← h₁, ← h₂, u, v, twice_zero]
  all_goals
    by_cases u : G.block A x = j <;> by_cases v : G.block A y = j <;>
      simp [← h₁, ← h₂, u, v, twice_zero]

/-- Two different pairs pick out the coarsenings of the indicated pairing. -/
theorem potts4_mixed [Fintype V] [Fintype E] (v : E → ℝ) (hv : ∀ e, 0 ≤ v e)
    (x y z w : V) {a b : Klein} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (G.potts v hv Klein).expect (spinWord kleinSign ![x,y,z,w] ![a,a,b,b]) =
    (G.fk v hv 4 (by norm_num)).expect (fun A ↦
      if G.Linked A x y ∧ G.Linked A z w then (1 : ℂ) else 0) := by
  rw [G.multipoint v hv kleinSign_primitive]
  simp [G.neutral_klein_four _ _ _ _ _ ha hb, hab, Klein, Fintype.card_prod, ZMod.card]

def splitCross (x y z w : V) (A : Finset E) : Prop :=
  ¬ G.Linked A x y ∧
    ((G.Linked A x z ∧ G.Linked A y w) ∨ (G.Linked A x w ∧ G.Linked A y z))

variable [Fintype V] [Fintype E] (v : E → ℝ) (hv : ∀ e, 0 ≤ v e)

theorem potts4_pair_difference (x y z w : V) {a b : Klein}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (G.potts v hv Klein).expect (spinWord kleinSign ![x,y,z,w] ![a,a,a,a]) -
      (G.potts v hv Klein).expect (spinWord kleinSign ![x,y,z,w] ![a,a,b,b]) =
    ↑((G.fk v hv 4 (by norm_num)).expect (fun A ↦
      if G.splitCross x y z w A then (1 : ℝ) else 0)) := by
  rw [G.potts4_mixed v hv x y z w ha hb hab, G.multipoint v hv kleinSign_primitive,
    ← Weight.expect_indicator, sub_eq_iff_eq_add, ← Weight.expect_add]
  have hcard : (Fintype.card Klein : ℝ) = 4 := by
    simp [Klein, Fintype.card_prod, ZMod.card]
  simp only [hcard]
  apply congrArg
  funext A
  rw [propext (G.neutral_klein_four A x y z w ha ha)]
  simp only [splitCross, Linked]
  grind

end Network

namespace SquareWord

/-- Split cross-pair probability in a free box at critical activity two. -/
def cross (k r : ℕ) (x y z w : ℂ) : ℝ :=
  let M := boxMesh (Fintype.card Klein) k r
  (M.net.fk M.v M.nonneg 4 (by norm_num)).expect (fun A ↦
    if M.net.splitCross (M.site x) (M.site y) (M.site z) (M.site w) A then 1 else 0)

theorem cross_nonneg (k r : ℕ) (x y z w : ℂ) : 0 ≤ cross k r x y z w := by
  let M := boxMesh (Fintype.card Klein) k r
  let μ := M.net.fk M.v M.nonneg 4 (by norm_num)
  refine le_trans (μ.expect_const (0 : ℝ)).ge ?_
  exact μ.expect_mono fun _ ↦ by split <;> simp

/-- The free-volume limit of the split event is fixed by the two spin words,
even though the split event itself is not increasing. -/
theorem cross_limit (k : ℕ) (x y z w : ℂ) {a b : Klein}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Tendsto (fun r ↦ cross k r x y z w) atTop
      (𝓝 (plane kleinSign k ![a,a,a,a] ![x,y,z,w] -
        plane kleinSign k ![a,a,b,b] ![x,y,z,w]).re) := by
  have ht := (tendsto_plane kleinSign_primitive k ![a,a,a,a] ![x,y,z,w]).sub
    (tendsto_plane kleinSign_primitive k ![a,a,b,b] ![x,y,z,w])
  refine ((Complex.continuous_re.tendsto _).comp ht).congr' (Eventually.of_forall fun r ↦ ?_)
  let M := boxMesh (Fintype.card Klein) k r
  have hs : M.site ∘ ![x,y,z,w] = ![M.site x,M.site y,M.site z,M.site w] := by
    funext i
    fin_cases i <;> rfl
  have h : moment kleinSign k r ![a,a,a,a] ![x,y,z,w] -
      moment kleinSign k r ![a,a,b,b] ![x,y,z,w] = (cross k r x y z w : ℂ) := by
    unfold moment
    dsimp only
    rw [hs]
    exact M.net.potts4_pair_difference M.v M.nonneg (M.site x) (M.site y) (M.site z) (M.site w)
      ha hb hab
  simp only [Function.comp_apply, h, Complex.ofReal_re]

theorem mixed_le_pure (k : ℕ) (x y z w : ℂ) {a b : Klein}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (plane kleinSign k ![a,a,b,b] ![x,y,z,w]).re ≤
      (plane kleinSign k ![a,a,a,a] ![x,y,z,w]).re := by
  exact sub_nonneg.mp (ge_of_tendsto (cross_limit k x y z w ha hb hab)
    (Eventually.of_forall fun r ↦ cross_nonneg k r x y z w))

/-- Every permutation of X, Y, Z, extended by fixing the trivial character,
preserves the full-plane mixed moments. -/
theorem permute_klein {n : ℕ} (k : ℕ) (s : Fin n → Klein) (x : Fin n → ℂ)
    (e : Equiv.Perm Klein) (he : e 0 = 0) :
    plane kleinSign k (e ∘ s) x = plane kleinSign k s x := by
  have add (a b : Klein) : e (a + b) = e a + e b := by
    by_cases ha : a = 0
    · simp [ha, he]
    by_cases hb : b = 0
    · simp [hb, he]
    by_cases hab : a = b
    · simp [hab, Network.twice_zero, he]
    have hsum : ∀ u v w : Klein, u ≠ 0 → v ≠ 0 → u ≠ v →
        w ≠ 0 → w ≠ u → w ≠ v → w = u + v := by decide
    have hn : a + b ≠ 0 := mt (Network.zero_sum_iff _ _).mp hab
    apply hsum
    · exact he ▸ e.injective.ne ha
    · exact he ▸ e.injective.ne hb
    · exact e.injective.ne hab
    · exact he ▸ e.injective.ne hn
    · exact e.injective.ne (by simpa using hb)
    · exact e.injective.ne (by simpa using ha)
  exact relabel kleinSign_primitive k s x (⟨e, add⟩ : Klein ≃+ Klein)

/-- The lower half of the pair-difference estimate survives any common
real field scaling for which both four-point functions converge. -/
theorem scaled_mixed_le_pure {a b : Klein} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (k : ℕ → ℕ) (x y z w : ℕ → ℂ) (u : ℕ → ℝ) {P Q : ℂ}
    (hp : Tendsto (fun j ↦ u j ^ 4 • plane kleinSign (k j) ![a,a,a,a]
      ![x j,y j,z j,w j]) atTop (𝓝 P))
    (hq : Tendsto (fun j ↦ u j ^ 4 • plane kleinSign (k j) ![a,a,b,b]
      ![x j,y j,z j,w j]) atTop (𝓝 Q)) :
    Q.re ≤ P.re := by
  apply le_of_tendsto_of_tendsto' ((Complex.continuous_re.tendsto _).comp hq)
    ((Complex.continuous_re.tendsto _).comp hp)
  intro j
  simp only [Function.comp_apply, Complex.smul_re, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mixed_le_pure _ _ _ _ _ ha hb hab) (by positivity)

end SquareWord
end StatMech
