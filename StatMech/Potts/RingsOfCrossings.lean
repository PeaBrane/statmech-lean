module

public import StatMech.Potts.RingRatios
public import StatMech.Potts.RingsOfCrossings.Transport

/-!
# Uniform rings from free box crossings

Each side of the shell from level `n` to level `n + ⌊n/4⌋` contains a strip of width
`w = ⌊n/20⌋` and length `46 w`, together with a margin of width `w` on all sides. The free
crossing bound at aspect ratio 46 applies to each strip. Closing the bonds outside the shell
instead of outside the rectangle only helps, and the four crossings are positively associated.
Together they stop every closed dual path across the shell.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox
namespace RingsOfCrossings
open Reveal DualFlood Increasing

variable {m n r h w : ℕ} {t : ℤ}

/-- A bond of the square of radius `r` that keeps outside the square of radius `n`, on one of
its four sides, belongs to the band. -/
private theorem mem_band (hn : n ≤ m) (hr : r ≤ m) (hh : r < h) {e : Edge m}
    (hp : e.val.1.val ∈ box r) (hq : e.val.2.val ∈ box r)
    (far : (n ≤ e.val.1.val.2 ∧ n ≤ e.val.2.val.2) ∨
      (e.val.1.val.2 ≤ -n ∧ e.val.2.val.2 ≤ -n) ∨
      (n ≤ e.val.1.val.1 ∧ n ≤ e.val.2.val.1) ∨ (e.val.1.val.1 ≤ -n ∧ e.val.2.val.1 ≤ -n)) :
    e ∈ bandEdges (dualNet m) (faceLayer m) n h := by
  have he : Forward e.val.1.val e.val.2.val := e.property
  unfold Forward at he
  simp only [box, mem_product, mem_Icc] at hp hq
  have low : ¬faceLayer m (faceAt m e.val.1.val) ≤ n ∨ ¬faceLayer m (faceAt m (across e)) ≤ n := by
    rw [faceLayer_faceAt_le_iff hn, faceLayer_faceAt_le_iff hn]
    simp only [cells, across, mem_product, mem_Ico]
    split <;> dsimp only <;> omega
  have high : faceLayer m (faceAt m e.val.1.val) ≤ r ∨ faceLayer m (faceAt m (across e)) ≤ r := by
    rw [faceLayer_faceAt_le_iff hr, faceLayer_faceAt_le_iff hr]
    simp only [cells, across, mem_product, mem_Ico]
    split <;> dsimp only <;> omega
  exact mem_filter.mpr ⟨mem_univ _, low.imp lt_of_not_ge lt_of_not_ge,
    high.imp (·.trans_lt hh) (·.trans_lt hh)⟩

/-- The two horizontal strips, above and below the inner square. -/
private theorem flat_side (hn : 400 ≤ n) (hm : 2 * n ≤ m) (hw : w = n / 20)
    (ht : t = n + w ∨ t = -(n + 2 * w)) :
    crossing 46 w ≤ event (shutLaw (bandEdges (dualNet m) (faceLayer m) n (shellRadius n))ᶜ)
      (Strip m Prod.fst Prod.snd (-(23 * w)) (((46 : ℕ) : ℤ) * w + -(23 * w)) t (w + t)) := by
  have hr : n + n / 4 - 1 < shellRadius n := by unfold shellRadius; omega
  have inside (p : ℤ × ℤ) (hp : p ∈ rect (-w) (((46 : ℕ) + 1) * w) (-w) (2 * w)) :
      (p.1 + -(23 * w), p.2 + t) ∈ box (n + n / 4 - 1) := by
    rw [mem_rect] at hp
    push_cast at hp
    simp only [box, mem_product, mem_Icc]
    omega
  refine crossing_le_strip (φ := fun p ↦ (p.1 + -(23 * w), p.2 + t)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun p q h ↦ ?_) (fun p hp ↦ box_mono (by omega) (inside p hp))
    fun e p hp q hq _ h₁ h₂ ↦ ?_
  · unfold Forward at h ⊢
    dsimp only
    omega
  refine mem_band (by omega) (by omega) hr (h₁ ▸ inside p hp) (h₂ ▸ inside q hq) ?_
  rw [mem_rect] at hp hq
  rw [h₁, h₂]
  dsimp only
  omega

/-- The two vertical strips, right and left of the inner square. -/
private theorem upright_side (hn : 400 ≤ n) (hm : 2 * n ≤ m) (hw : w = n / 20)
    (ht : t = n + w ∨ t = -(n + 2 * w)) :
    crossing 46 w ≤ event (shutLaw (bandEdges (dualNet m) (faceLayer m) n (shellRadius n))ᶜ)
      (Strip m Prod.snd Prod.fst (-(23 * w)) (((46 : ℕ) : ℤ) * w + -(23 * w)) t (w + t)) := by
  have hr : n + n / 4 - 1 < shellRadius n := by unfold shellRadius; omega
  have inside (p : ℤ × ℤ) (hp : p ∈ rect (-w) (((46 : ℕ) + 1) * w) (-w) (2 * w)) :
      (p.2 + t, p.1 + -(23 * w)) ∈ box (n + n / 4 - 1) := by
    rw [mem_rect] at hp
    push_cast at hp
    simp only [box, mem_product, mem_Icc]
    omega
  refine crossing_le_strip (φ := fun p ↦ (p.2 + t, p.1 + -(23 * w))) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun p q h ↦ ?_) (fun p hp ↦ box_mono (by omega) (inside p hp))
    fun e p hp q hq _ h₁ h₂ ↦ ?_
  · unfold Forward at h ⊢
    dsimp only
    omega
  refine mem_band (by omega) (by omega) hr (h₁ ▸ inside p hp) (h₂ ▸ inside q hq) ?_
  rw [mem_rect] at hp hq
  rw [h₁, h₂]
  dsimp only
  omega

/-- The bound for one shell, with the fourth power of the crossing constant. -/
theorem freeRings_of_crossing {c : ℝ} (hc : 0 < c) (h : ∀ w : ℕ, 1 ≤ w → c ≤ crossing 46 w)
    (m : ℕ) : FreeRings (c * c * (c * c)) 400 m := by
  intro n hn hm
  obtain ⟨w, hw⟩ : ∃ w, w = n / 20 := ⟨_, rfl⟩
  have hc' := h w (by omega)
  let F := (bandEdges (dualNet m) (faceLayer m) n (shellRadius n))ᶜ
  let H (t : ℤ) := Strip m Prod.fst Prod.snd (-(23 * w)) (((46 : ℕ) : ℤ) * w + -(23 * w)) t (w + t)
  let V (t : ℤ) := Strip m Prod.snd Prod.fst (-(23 * w)) (((46 : ℕ) : ℤ) * w + -(23 * w)) t (w + t)
  have hH (t : ℤ) : Monotone (H t) := strip_mono _ _ _ _ _ _ _
  have hV (t : ℤ) : Monotone (V t) := strip_mono _ _ _ _ _ _ _
  have two {P Q : Finset (Edge m) → Prop} (hP : Monotone P) (hQ : Monotone Q) {a : ℝ}
      (ha : 0 ≤ a) (h₁ : a ≤ event (shutLaw F) P) (h₂ : a ≤ event (shutLaw F) Q) :
      a * a ≤ event (shutLaw F) fun A ↦ P A ∧ Q A :=
    (mul_le_mul h₁ h₂ ha (ha.trans h₁)).trans (shutLaw_mul_le F hP hQ)
  have flat := two (hH (n + w)) (hH (-(n + 2 * w))) hc.le
    (hc'.trans (flat_side hn hm hw (.inl rfl))) (hc'.trans (flat_side hn hm hw (.inr rfl)))
  have upright := two (hV (n + w)) (hV (-(n + 2 * w))) hc.le
    (hc'.trans (upright_side hn hm hw (.inl rfl))) (hc'.trans (upright_side hn hm hw (.inr rfl)))
  have both := two (fun _ _ hab hh ↦ ⟨hH _ hab hh.1, hH _ hab hh.2⟩)
    (fun _ _ hab hh ↦ ⟨hV _ hab hh.1, hV _ hab hh.2⟩) (mul_pos hc hc).le flat upright
  refine both.trans ((shutLaw F).expect_mono fun A ↦ ?_)
  by_cases hA : (H (n + w) A ∧ H (-(n + 2 * w)) A) ∧ V (n + w) A ∧ V (-(n + 2 * w)) A
  · have hb : bandEvent (dualNet m) (faceLayer m) n (shellRadius n) A := by
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hA
      refine bandEvent_of_strips (k := n + 2 * w + 1) (by omega)
        (by unfold shellRadius; omega) (by omega) (h₁.weaken ?_ ?_ ?_ ?_) (h₂.weaken ?_ ?_ ?_ ?_)
        (h₃.weaken ?_ ?_ ?_ ?_) (h₄.weaken ?_ ?_ ?_ ?_) <;> push_cast <;> omega
    rw [ite_eq_left hA, ite_eq_left hb]
  rw [ite_eq_right hA]
  split <;> norm_num

end RingsOfCrossings

/-- The published free box-crossing bound gives open circuits in every shell from level `n` to
level `n + ⌊n/4⌋`, with one positive probability for all `n ≥ 400` and all boxes. -/
theorem uniformRings_of_crossings (h : FreeCrossings) : UniformRings := by
  obtain ⟨c, hc, hw⟩ := h 46
  exact ⟨400, c * c * (c * c), by positivity,
    .of_forall (RingsOfCrossings.freeRings_of_crossing hc hw)⟩

end StatMech.ThreeState.SquareBox
