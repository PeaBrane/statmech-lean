module

public import StatMech.FK.Tiles.ScreenBound
import StatMech.Potts.Cubic.Volume.Decay

/-!
# Screening by closing a bounded set of bonds

Closing one free bond in a family of FK configurations costs at most a factor
of one plus the activity. The screening test may use a different network from
the one defining the mass.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Occupation

variable {E V : Type} [DecidableEq E] {v q : ℝ}

private theorem close_one {w : Finset E → ℝ} (hw : ∀ A, 0 ≤ w A) (hv : 0 ≤ v)
    (cost : ∀ A e, e ∉ A → w (insert e A) ≤ v * w A)
    (H : Finset (Finset E)) (e : E) (free : ∀ A ∈ H, A.erase e ∈ H) :
    ∑ A ∈ H, w A ≤ (1 + v) * ∑ A ∈ H with e ∉ A, w A := by
  rw [← sum_filter_not_add_sum_filter H (fun A ↦ e ∈ A) w, add_mul, one_mul, mul_sum]
  refine add_le_add le_rfl (sum_le_sum_of_injOn (fun A ↦ A.erase e) ?_ ?_ ?_
    (fun A _ _ ↦ mul_nonneg hv (hw A)))
  · exact (erase_injOn' e).mono fun A hA ↦ (mem_filter.mp hA).2
  · intro X hX
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    exact mem_filter.mpr ⟨free A (mem_filter.mp hA).1, notMem_erase e A⟩
  · intro A hA
    simpa only [insert_erase (mem_filter.mp hA).2] using cost (A.erase e) e (notMem_erase e A)

variable [Fintype V] [Fintype E] {I O B : Finset E} {good : Finset E → Prop}

/-- Closing a deterministic blocker costs at most `(1 + v) ^ #B` at the all-open corner.
The unnormalized bound includes zero activity and arbitrary real cluster weight at least one. -/
theorem screenBound_of_blocker (G : Network V E) (hv : 0 ≤ v) (hq : 1 ≤ q)
    (free : Disjoint B (I ∪ O))
    (block : ∀ A ∈ cell I O univ univ, Disjoint A B → good A) :
    ScreenBound (G.fkMass (fun _ ↦ v) q) I O good ((1 + v) ^ #B) := by
  let w := G.fkMass (fun _ ↦ v) q
  let H := cell I O univ univ
  have hw : ∀ A, 0 ≤ w A := G.fkMass_nonneg _ (fun _ ↦ hv) (zero_le_one.trans hq)
  have cost : ∀ A e, e ∉ A → w (insert e A) ≤ v * w A := by
    have hd : ‹DecidableEq E› = fun x y ↦ Classical.propDecidable (x = y) := Subsingleton.elim _ _
    subst hd
    exact Cubic.Volume.fk_sparse G hv hq
  have step : ∑ A ∈ H, w A ≤ (1 + v) ^ #B * ∑ A ∈ H with Disjoint A B, w A := by
    clear block
    induction B using Finset.induction_on with
    | empty => simp
    | insert e B he ih =>
      obtain ⟨he', hB⟩ := disjoint_insert_left.mp free
      refine (ih hB).trans ?_
      rw [card_insert_of_notMem he, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have filters : H.filter (fun A ↦ Disjoint A (insert e B)) =
          (H.filter fun A ↦ Disjoint A B).filter fun A ↦ e ∉ A := by
        ext A
        simp only [mem_filter, disjoint_insert_right, and_assoc, and_comm, and_left_comm]
      rw [filters]
      apply close_one hw hv cost
      intro A hA
      obtain ⟨ha, hd⟩ := mem_filter.mp hA
      refine mem_filter.mpr ⟨?_, disjoint_of_subset_left (erase_subset _ _) hd⟩
      simp only [H, cell, mem_filter, mem_univ, true_and, univ_inter, inter_eq_right] at ha ⊢
      exact ⟨subset_erase.mpr ⟨ha.1, fun h ↦ he' (mem_union_left _ h)⟩,
        subset_erase.mpr ⟨ha.2, fun h ↦ he' (mem_union_right _ h)⟩⟩
  refine step.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun A _ _ ↦ hw A)
  intro A hA
  obtain ⟨ha, hd⟩ := mem_filter.mp hA
  exact mem_filter.mpr ⟨ha, block A ha hd⟩

/-- At activity at most two, a blocker of at most `k` free bonds gives a uniform
screening constant `3 ^ k`, independent of the network and the two prescribed blocks. -/
theorem screenBound_of_blocker_card (G : Network V E) {k : ℕ}
    (hv : 0 ≤ v) (hv' : v ≤ 2) (hq : 1 ≤ q)
    (free : Disjoint B (I ∪ O)) (hk : #B ≤ k)
    (block : ∀ A ∈ cell I O univ univ, Disjoint A B → good A) :
    ScreenBound (G.fkMass (fun _ ↦ v) q) I O good (3 ^ k) := by
  refine (screenBound_of_blocker G hv hq free block).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun A _ ↦
    G.fkMass_nonneg _ (fun _ ↦ hv) (zero_le_one.trans hq) A)
  exact (pow_le_pow_left₀ (by positivity) (show 1 + v ≤ 3 by linarith) _).trans
    (pow_le_pow_right₀ (by norm_num) hk)

end StatMech.Tiles.Occupation
