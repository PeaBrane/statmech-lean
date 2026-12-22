module

public import StatMech.Finite.Conductance
public import StatMech.Finite.Forest.Basic

/-!
# The arboreal gas is less connected than the electrical network with the same weights

The arboreal gas on a finite set `D` of edges is the random forest `F ⊆ D` with probability
proportional to `∏ e ∈ F, y e`. Two distinct vertices lie in the same tree with probability at most
`1 / (1 + R)`, where `R` is their effective resistance when the edges have conductances `y`.

The proof writes a potential difference along the path of a forest that links `u` to `v`, and moves
one edge of that path out of the forest. What remains is a forest in which `u` and `v` are not
linked. The probability that such a forest links `u` to `x`, with the two trees of `u` and `v`
having a given union, is the harmonic potential on that union. So the exact cost of linking `u` to
`v` is the effective conductance inside the two trees, and Rayleigh monotonicity gives the bound.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped ENNReal
namespace StatMech.Network

variable {V E : Type*} (G : Network V E) (y : E → ℝ)

/-- The probability that `u` and `v` lie in the same tree of the arboreal gas: a forest `F` made
of edges in `D` has probability proportional to `∏ e ∈ F, y e`. -/
def forestLinkProb (D : Finset E) (u v : V) : ℝ :=
  (∑ F ∈ G.forests D with G.Linked F u v, ∏ e ∈ F, y e) / G.forestSum y D

/-- The edges of `D` with both ends in the union of the clusters of `u` and `v` in `F`. -/
def edgesWithin (D F : Finset E) (u v : V) : Finset E :=
  D.filter fun e ↦ (G.Linked F u (G.src e) ∨ G.Linked F v (G.src e)) ∧
    (G.Linked F u (G.dst e) ∨ G.Linked F v (G.dst e))

/-- The sign with which `e` is crossed from `u` to `v` when `F` links its ends to `u` and `v`:
`1` if `u` reaches the first end and `v` the second one, `-1` if the other way round. -/
def crossing (F : Finset E) (u v : V) (e : E) : ℝ :=
  (if G.Linked F u (G.src e) ∧ G.Linked F v (G.dst e) then 1 else 0) -
    if G.Linked F u (G.dst e) ∧ G.Linked F v (G.src e) then 1 else 0

variable {G y}

/-- In a forest that links `u` and `v`, a potential difference is the sum of the differences along
the path from `u` to `v`. An edge lies on that path when removing it separates `u` from `v`. -/
theorem IsForest.sub_eq_sum_crossing {F : Finset E} (hF : G.IsForest F) {u v : V}
    (h : G.Linked F u v) (f : V → ℝ) :
    f u - f v = ∑ e ∈ F, G.crossing (F.erase e) u v e * (f (G.src e) - f (G.dst e)) := by
  let ρ : V → ℝ := fun x ↦
    ∑ e ∈ F, G.crossing (F.erase e) u x e * (f (G.src e) - f (G.dst e))
  have hu : ρ u = 0 := sum_eq_zero fun e _ ↦ by simp [crossing, and_comm]
  have hσ : G.Compatible F fun x ↦ if G.Linked F u x then ρ x + f x else 0 := by
    intro e₀ he₀
    have hl := G.edge_linked F he₀
    refine if_ctx_congr ⟨fun h ↦ Eq.trans h hl, fun h ↦ Eq.trans h (Eq.symm hl)⟩ (fun hb ↦ ?_)
      fun _ ↦ rfl
    have hρ : ρ (G.dst e₀) - ρ (G.src e₀) = f (G.src e₀) - f (G.dst e₀) := by
      simp only [ρ, ← sum_sub_distrib, ← sub_mul]
      rw [sum_eq_single_of_mem e₀ he₀ fun e he hne ↦ ?_]
      · have hn := hF e₀ he₀
        have hu' : G.Linked (insert e₀ (F.erase e₀)) u (G.dst e₀) := by rwa [insert_erase he₀]
        rw [linked_insert] at hu'
        have : G.crossing (F.erase e₀) u (G.dst e₀) e₀ -
            G.crossing (F.erase e₀) u (G.src e₀) e₀ = 1 := by
          unfold crossing
          unfold Linked at *
          grind
        rw [this, one_mul]
      · have hl' := G.edge_linked (F.erase e) (mem_erase.mpr ⟨hne.symm, he₀⟩)
        have : G.crossing (F.erase e) u (G.dst e₀) e = G.crossing (F.erase e) u (G.src e₀) e := by
          unfold crossing
          unfold Linked at *
          grind
        rw [this, sub_self, zero_mul]
    linarith
  have := G.eq_of_compatible F hσ h
  simp only [h, ite_true, hu, show G.Linked F u u from rfl] at this
  change f u - f v = ρ v
  linarith

/-- A crossed edge joins the cluster of `u` to the cluster of `v`: adding it keeps a forest, links
`u` to `v`, and leaves the union of the two clusters unchanged. -/
private theorem insert_of_crossing {F : Finset E} {u v : V} {e : E} (he : e ∉ F)
    (h : G.crossing F u v e ≠ 0) :
    ((G.IsForest (insert e F) ∧ G.Linked (insert e F) u v) ↔ G.IsForest F ∧ ¬ G.Linked F u v) ∧
      ∀ x, (G.Linked (insert e F) u x ∨ G.Linked (insert e F) v x) ↔
        G.Linked F u x ∨ G.Linked F v x := by
  rw [isForest_insert_iff_not_linked G he]
  simp only [linked_insert]
  unfold crossing at h
  unfold Linked at *
  constructor
  · grind
  · intro x
    grind

private theorem crossing_eq_zero_of_mem {F : Finset E} {u v : V} {e : E} (he : e ∈ F)
    (h : ¬ G.Linked F u v) : G.crossing F u v e = 0 := by
  have := G.edge_linked F he
  unfold crossing
  unfold Linked at *
  grind

/-- Move one edge of the path from `u` to `v` out of the forest. `A` holds forests linking `u` to
`v` and `B` forests that do not, matched by the insertion of a crossed edge. -/
private theorem sum_move_edge (D : Finset E) {u v : V} {A B : Finset (Finset E)}
    (hA : ∀ F ∈ A, F ⊆ D ∧ G.IsForest F ∧ G.Linked F u v)
    (hB : ∀ F ∈ B, ¬ G.Linked F u v)
    (hAB : ∀ F, ∀ e ∈ D, e ∉ F → G.crossing F u v e ≠ 0 → (insert e F ∈ A ↔ F ∈ B))
    (f : V → ℝ) :
    (∑ F ∈ A, ∏ e ∈ F, y e) * (f u - f v) =
      ∑ F ∈ B, (∏ e ∈ F, y e) *
        ∑ e ∈ D, y e * (G.crossing F u v e * (f (G.src e) - f (G.dst e))) := by
  have h₁ : (∑ F ∈ A, ∏ e ∈ F, y e) * (f u - f v) = ∑ p ∈ A.sigma fun F ↦ F,
      (∏ e ∈ p.1, y e) *
        (G.crossing (p.1.erase p.2) u v p.2 * (f (G.src p.2) - f (G.dst p.2))) := by
    rw [sum_mul, sum_sigma]
    refine sum_congr rfl fun F hF ↦ ?_
    rw [(hA F hF).2.1.sub_eq_sum_crossing (hA F hF).2.2 f, mul_sum]
  have h₂ : (∑ F ∈ B, (∏ e ∈ F, y e) *
      ∑ e ∈ D, y e * (G.crossing F u v e * (f (G.src e) - f (G.dst e)))) =
      ∑ p ∈ B.sigma fun _ ↦ D, (∏ e ∈ p.1, y e) *
        (y p.2 * (G.crossing p.1 u v p.2 * (f (G.src p.2) - f (G.dst p.2)))) := by
    rw [sum_sigma]
    exact sum_congr rfl fun F _ ↦ mul_sum ..
  rw [h₁, h₂]
  refine sum_bij_ne_zero (fun p _ _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨F, e⟩ hp h
    obtain ⟨hF, he⟩ := mem_sigma.mp hp
    refine mem_sigma.mpr ⟨?_, (hA F hF).1 he⟩
    refine (hAB _ e ((hA F hF).1 he) (notMem_erase e F) fun h₀ ↦ h ?_).mp ?_
    · simp only [h₀, zero_mul, mul_zero]
    · rwa [insert_erase he]
  · rintro ⟨F, e⟩ hp h ⟨F', e'⟩ hp' h' heq
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    obtain ⟨hF, rfl⟩ := heq
    have := congrArg (insert e) hF
    rw [insert_erase (mem_sigma.mp hp).2, insert_erase (mem_sigma.mp hp').2] at this
    obtain rfl : F = F' := this
    rfl
  · rintro ⟨F, e⟩ hp h
    obtain ⟨hF, he⟩ := mem_sigma.mp hp
    have hJ : G.crossing F u v e ≠ 0 := fun h₀ ↦ h (by simp only [h₀, zero_mul, mul_zero])
    have heF : e ∉ F := fun he' ↦ hJ (crossing_eq_zero_of_mem he' (hB F hF))
    refine ⟨⟨insert e F, e⟩, mem_sigma.mpr ⟨(hAB F e he heF hJ).mpr hF, mem_insert_self e F⟩,
      ?_, ?_⟩
    · simp only [erase_insert heF, prod_insert heF]
      exact fun h₀ ↦ h (by rw [← h₀]; ring)
    · simp only [erase_insert heF]
  · rintro ⟨F, e⟩ hp h
    simp only
    rw [← mul_prod_erase F y (mem_sigma.mp hp).2]
    ring

/-- Within the union of the two clusters the crossing sign is the drop of the indicator of the
cluster of `u`. Outside it vanishes. -/
private theorem sum_crossing (D : Finset E) {F : Finset E} {u v : V} (h : ¬ G.Linked F u v)
    (f : V → ℝ) :
    ∑ e ∈ D, y e * (G.crossing F u v e * (f (G.src e) - f (G.dst e))) =
      ∑ e ∈ G.edgesWithin D F u v, y e *
        (((if G.Linked F u (G.src e) then 1 else 0) - if G.Linked F u (G.dst e) then 1 else 0) *
          (f (G.src e) - f (G.dst e))) := by
  rw [edgesWithin, sum_filter]
  refine sum_congr rfl fun e _ ↦ ?_
  split_ifs with hS ha hb hb
  all_goals
    congr 2
    unfold crossing
    unfold Linked at *
    grind

/-- Kirchhoff's potential. If all forests in `B` have the same two clusters in union, the forests
in `A` weigh as much as those in `B` times the conductance inside that union. -/
private theorem sum_eq_mul_conductance (hy : ∀ e, 0 ≤ y e) (D D₀ : Finset E) {u v : V}
    (huv : u ≠ v) {A B : Finset (Finset E)}
    (hA : ∀ F ∈ A, F ⊆ D ∧ G.IsForest F ∧ G.Linked F u v)
    (hB : ∀ F ∈ B, ¬ G.Linked F u v) (hD : ∀ F ∈ B, G.edgesWithin D F u v = D₀)
    (hAB : ∀ F, ∀ e ∈ D, e ∉ F → G.crossing F u v e ≠ 0 → (insert e F ∈ A ↔ F ∈ B)) :
    ∑ F ∈ A, ∏ e ∈ F, y e = (∑ F ∈ B, ∏ e ∈ F, y e) * G.conductance y D₀ u v := by
  let w : Finset E → ℝ := fun F ↦ ∏ e ∈ F, y e
  let W : ℝ := ∑ F ∈ B, w F
  let H : V → ℝ := fun x ↦ ∑ F ∈ B, w F * if G.Linked F u x then 1 else 0
  have hw : ∀ F, 0 ≤ w F := fun F ↦ prod_nonneg fun e _ ↦ hy e
  have hZ : ∀ f : V → ℝ, f u = 1 → f v = 0 → ∑ F ∈ A, w F =
      ∑ e ∈ D₀, y e * ((H (G.src e) - H (G.dst e)) * (f (G.src e) - f (G.dst e))) := by
    intro f hu hv
    have := sum_move_edge (y := y) D hA hB hAB f
    rw [hu, hv, sub_zero, mul_one] at this
    refine this.trans ?_
    rw [sum_congr rfl fun F hF ↦ by rw [sum_crossing D (hB F hF) f, hD F hF, mul_sum], sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [H, ← sum_sub_distrib, ← mul_sub, sum_mul, mul_sum]
    exact sum_congr rfl fun F _ ↦ by simp only [w]; ring
  have hHu : H u = W := sum_congr rfl fun F _ ↦ by simp [Linked]
  have hHv : H v = 0 := sum_eq_zero fun F hF ↦ by simp [hB F hF]
  have hW₀ : 0 ≤ W := sum_nonneg fun F _ ↦ hw F
  change ∑ F ∈ A, w F = W * _
  rcases hW₀.eq_or_lt with hW | hW
  · have hw₀ := (sum_eq_zero_iff_of_nonneg fun F _ ↦ hw F).mp hW.symm
    have hH : ∀ x, H x = 0 := fun x ↦ sum_eq_zero fun F hF ↦ by rw [hw₀ F hF, zero_mul]
    rw [← hW, zero_mul, hZ (fun x ↦ if x = u then 1 else 0) (by simp) (by simp [huv.symm])]
    simp [hH]
  let h : V → ℝ := fun x ↦ W⁻¹ * H x
  have hu : h u = 1 := by simp only [h, hHu]; exact inv_mul_cancel₀ hW.ne'
  have hv : h v = 0 := by simp only [h, hHv, mul_zero]
  have hbil : ∀ f : V → ℝ, f u = 1 → f v = 0 →
      ∑ e ∈ D₀, y e * ((h (G.src e) - h (G.dst e)) * (f (G.src e) - f (G.dst e))) =
        W⁻¹ * ∑ F ∈ A, w F := by
    intro f hfu hfv
    rw [hZ f hfu hfv, mul_sum]
    exact sum_congr rfl fun e _ ↦ by simp only [h]; ring
  have henergy : G.energy y D₀ h = W⁻¹ * ∑ F ∈ A, w F := by
    rw [← hbil h hu hv]
    exact sum_congr rfl fun e _ ↦ by ring
  rw [conductance_eq_energy hy D₀ huv hu hv fun f hfu hfv ↦ (hbil f hfu hfv).trans henergy.symm,
    henergy, mul_inv_cancel_left₀ hW.ne']

/-- The cluster identity on classes of forests: `P` selects forests linking `u` and `v`, and `Q`
the forests that become such by inserting one edge. -/
private theorem sum_linked_eq_aux (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V} (huv : u ≠ v)
    (P Q : Finset E → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ F e, e ∉ F → (P (insert e F) ↔ Q F)) :
    ∑ F ∈ G.forests D with G.Linked F u v ∧ P F, ∏ e ∈ F, y e =
      ∑ F ∈ G.forests D with ¬ G.Linked F u v ∧ Q F,
        (∏ e ∈ F, y e) * G.conductance y (G.edgesWithin D F u v) u v := by
  let S : Finset E → Set V := fun F ↦ {x | G.Linked F u x ∨ G.Linked F v x}
  have hS : ∀ F ∈ G.forests D, S F ∈ (G.forests D).image S := fun F ↦ mem_image_of_mem S
  rw [← sum_fiberwise_of_maps_to (g := S) (t := (G.forests D).image S)
      fun F hF ↦ hS F (mem_filter.mp hF).1,
    ← sum_fiberwise_of_maps_to (g := S) (t := (G.forests D).image S)
      fun F hF ↦ hS F (mem_filter.mp hF).1]
  refine sum_congr rfl fun S₀ _ ↦ ?_
  let D₀ := D.filter fun e ↦ G.src e ∈ S₀ ∧ G.dst e ∈ S₀
  have hD : ∀ F, S F = S₀ → G.edgesWithin D F u v = D₀ := by
    rintro F rfl
    ext e
    simp only [edgesWithin, D₀, mem_filter]
    rfl
  rw [sum_eq_mul_conductance hy D D₀ huv
    (B := ((G.forests D).filter fun F ↦ ¬ G.Linked F u v ∧ Q F).filter fun F ↦ S F = S₀)]
  · rw [sum_mul]
    exact sum_congr rfl fun F hF ↦ by rw [hD F (mem_filter.mp hF).2]
  · intro F hF
    simp only [mem_filter, mem_forests] at hF
    exact ⟨hF.1.1.1, hF.1.1.2, hF.1.2.1⟩
  · intro F hF
    simp only [mem_filter] at hF
    exact hF.1.2.1
  · exact fun F hF ↦ hD F (mem_filter.mp hF).2
  · intro F e heD he hJ
    obtain ⟨h₁, h₂⟩ := insert_of_crossing he hJ
    have hSS : S (insert e F) = S F := Set.ext h₂
    simp only [mem_filter, mem_forests, insert_subset_iff, heD, true_and, hSS, hPQ F e he]
    tauto

/-- Cluster identity at a fixed number of edges. A forest with `k + 1` edges in which `u` and `v`
are linked is counted by the forests with `k` edges in which they are not, each weighted by the
effective conductance inside the two trees of `u` and `v`. -/
theorem sum_linked_card_eq (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V} (huv : u ≠ v) (k : ℕ) :
    ∑ F ∈ G.forests D with G.Linked F u v ∧ #F = k + 1, ∏ e ∈ F, y e =
      ∑ F ∈ G.forests D with ¬ G.Linked F u v ∧ #F = k,
        (∏ e ∈ F, y e) * G.conductance y (G.edgesWithin D F u v) u v :=
  sum_linked_eq_aux hy D huv (fun F ↦ #F = k + 1) (fun F ↦ #F = k) fun F e he ↦ by
    rw [card_insert_of_notMem he, Nat.add_right_cancel_iff]

/-- Cluster identity: the weight of the forests linking `u` and `v` is the weight of the other
forests, each multiplied by the effective conductance inside the two trees of `u` and `v`. -/
theorem sum_linked_eq (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V} (huv : u ≠ v) :
    ∑ F ∈ G.forests D with G.Linked F u v, ∏ e ∈ F, y e =
      ∑ F ∈ G.forests D with ¬ G.Linked F u v,
        (∏ e ∈ F, y e) * G.conductance y (G.edgesWithin D F u v) u v := by
  simpa only [and_true] using
    sum_linked_eq_aux hy D huv (fun _ ↦ True) (fun _ ↦ True) fun _ _ _ ↦ Iff.rfl

/-- The odds that `u` and `v` lie in the same tree are at most the effective conductance. -/
theorem sum_linked_le (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V} (huv : u ≠ v) :
    ∑ F ∈ G.forests D with G.Linked F u v, ∏ e ∈ F, y e ≤
      G.conductance y D u v * ∑ F ∈ G.forests D with ¬ G.Linked F u v, ∏ e ∈ F, y e := by
  rw [sum_linked_eq hy D huv, mul_sum]
  refine sum_le_sum fun F _ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (conductance_mono hy (filter_subset _ D) huv)
    (prod_nonneg fun e _ ↦ hy e)

private theorem forestSum_eq_add (D : Finset E) (u v : V) :
    G.forestSum y D = ∑ F ∈ G.forests D with G.Linked F u v, ∏ e ∈ F, y e +
      ∑ F ∈ G.forests D with ¬ G.Linked F u v, ∏ e ∈ F, y e :=
  (sum_filter_add_sum_filter_not ..).symm

private theorem not_linked_empty {u v : V} (huv : u ≠ v) : ¬ G.Linked ∅ u v :=
  fun h ↦ huv (G.eq_of_compatible ∅ (σ := id) (by simp [Compatible]) h)

private theorem sum_not_linked_pos (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V} (huv : u ≠ v) :
    0 < ∑ F ∈ G.forests D with ¬ G.Linked F u v, ∏ e ∈ F, y e := by
  refine sum_pos' (fun F _ ↦ prod_nonneg fun e _ ↦ hy e) ⟨∅, ?_, by simp⟩
  simp [not_linked_empty huv]

/-- The same bound in terms of the effective conductance `C`, namely `C / (1 + C)`. -/
theorem forestLinkProb_le_conductance (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V}
    (huv : u ≠ v) :
    G.forestLinkProb y D u v ≤ G.conductance y D u v / (1 + G.conductance y D u v) := by
  have hC := conductance_nonneg (G := G) hy D u v
  have hM := sum_not_linked_pos (G := G) hy D huv
  have hN : 0 ≤ ∑ F ∈ G.forests D with G.Linked F u v, ∏ e ∈ F, y e :=
    sum_nonneg fun F _ ↦ prod_nonneg fun e _ ↦ hy e
  rw [forestLinkProb, forestSum_eq_add D u v, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith [sum_linked_le (G := G) hy D huv]

/-- Main result. In the arboreal gas on any finite set of edges, with parallel edges and loops
allowed and any weights `y ≥ 0`, two distinct vertices lie in the same tree with probability at
most `1 / (1 + R)`, where `R` in `(0, ∞]` is the effective resistance between them when the edges
have conductances `y`. -/
theorem forestLinkProb_le (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V} (huv : u ≠ v) :
    ENNReal.ofReal (G.forestLinkProb y D u v) ≤ (1 + G.resistance y D u v)⁻¹ := by
  have h := forestLinkProb_le_conductance (G := G) hy D huv
  rcases (conductance_nonneg (G := G) hy D u v).eq_or_lt with hC | hC
  · rw [← hC, zero_div] at h
    rw [ENNReal.ofReal_of_nonpos h]
    exact zero_le
  · refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [resistance, ← ENNReal.ofReal_inv_of_pos hC, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hC.le),
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    field_simp
    ring

/-- For the empty forest the two clusters are `{u}` and `{v}`, so only the edges between `u` and
`v` count. -/
private theorem conductance_edgesWithin_empty (D : Finset E) {u v : V} (huv : u ≠ v) :
    G.conductance y (G.edgesWithin D ∅ u v) u v =
      ∑ e ∈ D with s(G.src e, G.dst e) = s(u, v), y e := by
  have key : ∀ a b, G.Linked ∅ a b ↔ a = b := fun a b ↦
    ⟨fun h ↦ G.eq_of_compatible ∅ (σ := id) (by simp [Compatible]) h, fun h ↦ h ▸ rfl⟩
  refine conductance_eq_of_forall _ huv fun f hu hv ↦ ?_
  rw [energy, edgesWithin, sum_filter, sum_filter]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [key, Sym2.eq_iff]
  split_ifs with h₁ h₂ h₂
  · rcases h₂ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h', hu, hv]
  · have : G.src e = G.dst e := by grind
    simp [this]
  · grind
  · rfl

private theorem sum_direct_le_conductance_edgesWithin (hy : ∀ e, 0 ≤ y e) (D F : Finset E)
    {u v : V} (huv : u ≠ v) :
    ∑ e ∈ D with s(G.src e, G.dst e) = s(u, v), y e ≤
      G.conductance y (G.edgesWithin D F u v) u v := by
  rw [← conductance_edgesWithin_empty D huv]
  refine conductance_mono hy (fun e he ↦ ?_) huv
  simp only [edgesWithin, mem_filter] at he ⊢
  have mono : ∀ {a b}, G.Linked ∅ a b → G.Linked F a b := G.linked_mono ∅ (empty_subset F)
  exact ⟨he.1, he.2.1.imp mono mono, he.2.2.imp mono mono⟩

/-- Equality holds exactly when every path of edges of positive weight from `u` to `v` is a single
edge, that is, when `u` and `v` are not linked once the edges between them are removed. -/
theorem forestLinkProb_eq_iff (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V} (huv : u ≠ v) :
    G.forestLinkProb y D u v = G.conductance y D u v / (1 + G.conductance y D u v) ↔
      ¬ G.Linked (D.filter fun e ↦ 0 < y e ∧ s(G.src e, G.dst e) ≠ s(u, v)) u v := by
  have hC := conductance_nonneg (G := G) hy D u v
  have hM := sum_not_linked_pos (G := G) hy D huv
  have hN : 0 ≤ ∑ F ∈ G.forests D with G.Linked F u v, ∏ e ∈ F, y e :=
    sum_nonneg fun F _ ↦ prod_nonneg fun e _ ↦ hy e
  have hle : ∀ F, G.conductance y (G.edgesWithin D F u v) u v ≤ G.conductance y D u v :=
    fun F ↦ conductance_mono hy (filter_subset _ D) huv
  have hfilter : (D.filter fun e ↦ 0 < y e ∧ s(G.src e, G.dst e) ≠ s(u, v)) =
      (D.filter fun e ↦ s(G.src e, G.dst e) ≠ s(u, v)).filter fun e ↦ 0 < y e := by
    simp only [filter_filter, and_comm]
  have hsplit := conductance_eq_add (G := G) hy D huv
  rw [hfilter, ← conductance_eq_zero_iff hy _ huv, forestLinkProb, forestSum_eq_add D u v,
    div_eq_div_iff (by linarith) (by linarith)]
  constructor
  · intro h
    have h₀ : ∑ F ∈ G.forests D with ¬ G.Linked F u v, (∏ e ∈ F, y e) *
        (G.conductance y D u v - G.conductance y (G.edgesWithin D F u v) u v) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_linked_eq hy D huv, ← sum_mul]
      linarith
    have h₁ := (sum_eq_zero_iff_of_nonneg fun F _ ↦
      mul_nonneg (prod_nonneg fun e _ ↦ hy e) (sub_nonneg.mpr (hle F))).mp h₀ ∅
        (by simp [not_linked_empty huv])
    rw [prod_empty, one_mul, conductance_edgesWithin_empty D huv] at h₁
    linarith
  · intro h
    rw [h, add_zero] at hsplit
    have h₁ : ∑ F ∈ G.forests D with G.Linked F u v, ∏ e ∈ F, y e =
        (∑ F ∈ G.forests D with ¬ G.Linked F u v, ∏ e ∈ F, y e) * G.conductance y D u v := by
      rw [sum_linked_eq hy D huv, sum_mul]
      refine sum_congr rfl fun F _ ↦ ?_
      rw [(hle F).antisymm (hsplit.trans_le (sum_direct_le_conductance_edgesWithin hy D F huv))]
    rw [h₁]
    ring

end StatMech.Network
