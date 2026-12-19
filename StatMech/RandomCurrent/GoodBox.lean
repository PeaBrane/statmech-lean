module

public import StatMech.RandomCurrent.BoxContinuity
public import StatMech.RandomCurrent.PinBox

/-! A cube with small total probability of distinct clusters reaching the ghost.
Each displacement inside the small cube determines at most one placement of the
cube covering any specified edge. This replaces the segment average by a search
over all placements of a fixed observation window. -/
@[expose] public section
noncomputable section
open Finset Filter
namespace StatMech.RandomCurrent.Box

variable {n k : ℕ}

/-- The edge slots based in a translated cube. All three directions are retained,
including those that leave the small cube. -/
def cubeSlots (v : Fin 3 → ℕ) (hv : ∀ i, v i + k ≤ n) : Finset (Edge n ⊕ Vertex n) :=
  univ.biUnion fun x : Vertex k ↦ univ.image fun i : Fin 3 ↦ Sum.inl (i, translate v hv x)

theorem cubeSlots_subset (v : Fin 3 → ℕ) (hv : ∀ i, v i + k ≤ n) :
    cubeSlots v hv ⊆ interior n := by
  intro e he
  obtain ⟨x, _, hx⟩ := mem_biUnion.mp he
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact inl_mem_interior _

theorem cubeSlots_overlap {ι : Type*} (T : Finset ι) (v : ι → Fin 3 → ℕ)
    (hinj : Function.Injective v) (hv : ∀ z i, v z i + k ≤ n) (e : Edge n ⊕ Vertex n) :
    (T.filter fun z ↦ e ∈ cubeSlots (v z) (hv z)).card ≤ k ^ 3 := by
  classical
  let B (x : Vertex k) := T.filter fun z ↦ ∃ i, Sum.inl (i, translate (v z) (hv z) x) = e
  have hh : (T.filter fun z ↦ e ∈ cubeSlots (v z) (hv z)) ⊆ univ.biUnion B := by
    intro z hz
    obtain ⟨hT, he⟩ := mem_filter.mp hz
    obtain ⟨x, hx, he⟩ := mem_biUnion.mp he
    obtain ⟨i, _, hi⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hT, i, hi⟩⟩
  refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _x : Vertex k, 1 := by
      refine sum_le_sum fun x _ ↦ card_le_one.mpr ?_
      intro z hz w hw
      obtain ⟨i, hi⟩ := (mem_filter.mp hz).2
      obtain ⟨j, hj⟩ := (mem_filter.mp hw).2
      have h := congrArg Prod.snd (Sum.inl.inj (hi.trans hj.symm))
      apply hinj
      funext l
      exact Nat.add_right_cancel (congrArg Fin.val (congrFun h l))
    _ = k ^ 3 := by simp

private theorem starts_card_le (hn : 2 ≤ n) :
    (starts n).card ≤ 16 * Fintype.card (Vertex (n / 2)) := by
  rw [starts_card_eq, card_vertex]
  have h : n ≤ 4 * (n / 2) := by omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)).trans_eq ?_
  ring

theorem eventually_good_box {β ε : ℝ} (hβ : 0 < β) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, k ≤ n ∧
      ∃ (v : Fin 3 → ℕ) (hv : ∀ i, v i + k ≤ n) (W : Finset (Edge n ⊕ Vertex n)),
        W ⊆ interior n ∧
        (∑ e ∈ W, splitProb (fullGraph n) (fullCoupling n β) (interior n) none
          ((fullGraph n).src e) ((fullGraph n).dst e)) < ε ∧
        ∀ (x : Vertex k) (i : Fin 3), Sum.inl (i, translate v hv x) ∈ W := by
  have small := (split_average_tendsto hβ).const_mul (16 * (k : ℝ) ^ 3)
  rw [mul_zero] at small
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2 * k),
    small.eventually (gt_mem_nhds hε)] with n hn hk hs
  have hpos : (0 : ℝ) < (starts n).card := Nat.cast_pos.mpr (card_pos.mpr (starts_nonempty hn))
  change 16 * (k : ℝ) ^ 3 * (splitSum β n / (starts n).card) < ε at hs
  rw [← mul_div_assoc, div_lt_iff₀ hpos] at hs
  have hc : ((starts n).card : ℝ) ≤ 16 * Fintype.card (Vertex (n / 2)) := by
    exact_mod_cast starts_card_le hn
  let v (z : Vertex (n / 2)) (i : Fin 3) := (z i).val
  have hv (z : Vertex (n / 2)) (i) : v z i + k ≤ n := by
    have := (z i).isLt
    unfold v
    omega
  have hinj : Function.Injective v := fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)
  let W (z) := cubeSlots (v z) (hv z)
  let p (e : Edge n ⊕ Vertex n) := splitProb (fullGraph n) (fullCoupling n β) (interior n)
    none ((fullGraph n).src e) ((fullGraph n).dst e)
  have hsum : (∑ z, ∑ e ∈ W z, p e) ≤ (k ^ 3 : ℕ) * splitSum β n :=
    Bulk.sum_windows_le univ (interior n) W p
      (fun _ _ ↦ splitProb_nonneg _ (fullCoupling_nonneg hβ.le) _ _ _ _)
      (fun z _ ↦ cubeSlots_subset _ _) (fun e _ ↦ cubeSlots_overlap _ v hinj hv e)
  have hex : ∃ z, (∑ e ∈ W z, p e) < ε := by
    by_contra! h
    have hlo : (∑ _ : Vertex (n / 2), ε) ≤ (k ^ 3 : ℕ) * splitSum β n :=
      (sum_le_sum fun z _ ↦ h z).trans hsum
    rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_pow] at hlo
    have hlt := hs.trans_le (mul_le_mul_of_nonneg_left hc hε.le)
    linarith
  obtain ⟨z, hz⟩ := hex
  exact ⟨by omega, v z, hv z, W z, cubeSlots_subset _ _, hz,
    fun x i ↦ mem_biUnion.mpr ⟨x, mem_univ _, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩⟩

end StatMech.RandomCurrent.Box
