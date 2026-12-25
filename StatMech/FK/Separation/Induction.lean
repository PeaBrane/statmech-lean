module

public import StatMech.FK.Separation.Unrooted

/-!
# The induction

An edge at the cluster of the root is deleted and contracted. If no undecided edge leaves this
cluster, then it is removed, and the unrooted inequality on fewer vertices is used. The unrooted
inequality follows from the rooted ones on the same vertices.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Separation
open Network

variable {V E : Type*} [Fintype V] {v : E → ℝ} {G : Network V E} {d : Data V}

/-- The cluster `K` of the root is removed: the set `S` and the fields are restricted. -/
def Data.drop (d : Data V) (K : Finset V) : Data V :=
  { d with
    S := {x | x ∈ d.S ∧ x ∉ K}
    H := fun x ↦ if x ∈ K then 0 else d.H x
    B := fun x ↦ if x ∈ K then 0 else d.B x
    root := none }

omit [Fintype V] in
theorem Data.Valid.drop (h : d.Valid) (K : Finset V) : (d.drop K).Valid where
  one_le := h.one_le
  t_pos := h.t_pos
  t_le := h.t_le
  t_le' := h.t_le'
  n_pos := h.n_pos
  ν_nonneg := h.ν_nonneg
  H_nonneg x := by
    change 0 ≤ if x ∈ K then 0 else d.H x
    split_ifs
    exacts [le_rfl, h.H_nonneg x]
  B_nonneg x := by
    change 0 ≤ if x ∈ K then 0 else d.B x
    split_ifs
    exacts [le_rfl, h.B_nonneg x]

omit [Fintype V] in
/-- Two products that differ in the factor of one cell. -/
theorem prod_drop {C : Finset (Finset V)} {K : Finset V} (hK : K ∈ C) {f g : Finset V → ℝ} {r : ℝ}
    (h : ∀ L ∈ C, L ≠ K → f L = g L) (h₀ : f K = r * g K) :
    ∏ L ∈ C, f L = r * ∏ L ∈ C, g L := by
  rw [← mul_prod_erase C f hK, ← mul_prod_erase C g hK, h₀,
    prod_congr rfl fun L hL ↦ h L (mem_erase.mp hL).2 (mem_erase.mp hL).1, mul_assoc]

section Drop
variable {C : Finset (Finset V)} {c : V → Finset V} (hc : IsCells C c) {K : Finset V}

omit [Fintype V] in
theorem hSum_drop_self : (d.drop K).hSum K = 0 :=
  sum_eq_zero fun x hx ↦ by
    change (if x ∈ K then 0 else d.H x) = 0
    exact ite_eq_left hx

omit [Fintype V] in
theorem bSum_drop_self : (d.drop K).bSum K = 0 :=
  sum_eq_zero fun x hx ↦ by
    change (if x ∈ K then 0 else d.B x) = 0
    exact ite_eq_left hx

omit [Fintype V] in
theorem not_hits_drop : ¬ (d.drop K).hits K := fun ⟨_, hx, hx'⟩ ↦ hx'.2 hx

omit [Fintype V] in
theorem not_rooted_drop (L : Finset V) : ¬ (d.drop K).rooted L := not_rooted_none rfl L

include hc

variable (hK : K ∈ C)
include hK

omit [Fintype V] in
theorem notMem_drop {L : Finset V} (hL : L ∈ C) (hne : L ≠ K) {x : V} (hx : x ∈ L) : x ∉ K :=
  Finset.disjoint_left.mp (hc.disjoint hL hK hne) hx

omit [Fintype V] in
theorem hSum_drop {L : Finset V} (hL : L ∈ C) (hne : L ≠ K) : (d.drop K).hSum L = d.hSum L :=
  sum_congr rfl fun _ hx ↦ ite_eq_right (notMem_drop hc hK hL hne hx)

omit [Fintype V] in
theorem bSum_drop {L : Finset V} (hL : L ∈ C) (hne : L ≠ K) : (d.drop K).bSum L = d.bSum L :=
  sum_congr rfl fun _ hx ↦ ite_eq_right (notMem_drop hc hK hL hne hx)

omit [Fintype V] in
theorem hits_drop {L : Finset V} (hL : L ∈ C) (hne : L ≠ K) :
    (d.drop K).hits L ↔ d.hits L :=
  ⟨fun ⟨x, hx, hx'⟩ ↦ ⟨x, hx, hx'.1⟩,
    fun ⟨x, hx, hx'⟩ ↦ ⟨x, hx, hx', notMem_drop hc hK hL hne hx⟩⟩

variable {s : V} (hs : d.root = some s) (hsK : s ∈ K)

section Rooted
include hs hsK

omit [Fintype V] in
theorem not_rooted_of_ne {L : Finset V} (hL : L ∈ C) (hne : L ≠ K) : ¬ d.rooted L := fun hr ↦
  notMem_drop hc hK hL hne ((rooted_iff hs L).mp hr) hsK

omit [Fintype V] in
theorem plus_drop : d.plus C = Real.exp (d.hSum K + d.bSum K) * (d.drop K).plus C := by
  refine prod_drop hK (fun L hL hne ↦ ?_) ?_
  · unfold Data.plusFactor
    rw [ite_eq_right (not_rooted_of_ne hc hK hs hsK hL hne), ite_eq_right (not_rooted_drop L),
      hSum_drop hc hK hL hne, bSum_drop hc hK hL hne]
    rfl
  · unfold Data.plusFactor
    rw [ite_eq_left ((rooted_iff hs K).mpr hsK), ite_eq_right (not_rooted_drop K),
      hSum_drop_self, bSum_drop_self, add_zero, Real.exp_zero]
    change d.q * _ = _ * (d.q - 1 + 1)
    ring

omit [Fintype V] in
theorem minus_drop : d.minus C = Real.exp (-d.bSum K) * (d.drop K).minus C := by
  refine prod_drop hK (fun L hL hne ↦ ?_) ?_
  · unfold Data.minusFactor
    rw [ite_eq_right (not_rooted_of_ne hc hK hs hsK hL hne), ite_eq_right (not_rooted_drop L),
      hSum_drop hc hK hL hne, bSum_drop hc hK hL hne]
    rfl
  · unfold Data.minusFactor
    rw [ite_eq_left ((rooted_iff hs K).mpr hsK), ite_eq_right (not_rooted_drop K),
      hSum_drop_self, bSum_drop_self, neg_zero, Real.exp_zero]
    change d.q * _ = _ * (1 + (d.q - 2) + 1)
    ring

omit [Fintype V] in
theorem freeFactor_drop (r : ℝ) {L : Finset V} (hL : L ∈ C) (hne : L ≠ K) :
    d.freeFactor r L = (d.drop K).freeFactor r L := by
  unfold Data.freeFactor
  rw [ite_eq_right (not_rooted_of_ne hc hK hs hsK hL hne), ite_eq_right (not_rooted_drop L),
    bSum_drop hc hK hL hne]
  rfl

omit [Fintype V] hc hK in
theorem freeFactor_drop_self (r : ℝ) :
    d.freeFactor r K = Real.exp (r * d.bSum K) * (d.drop K).freeFactor r K := by
  unfold Data.freeFactor
  rw [ite_eq_left ((rooted_iff hs K).mpr hsK), ite_eq_right (not_rooted_drop K),
    bSum_drop_self, mul_zero, Real.exp_zero]
  change d.q * _ = _ * (d.q - 1 + 1)
  ring

variable (hl : ¬ d.large K)
include hl

omit [Fintype V] in
theorem minusT_drop :
    d.minusT C = Real.exp (-(d.t * d.bSum K)) * (d.drop K).minusT C := by
  unfold Data.minusT
  change _ = _ * (if d.sep C then _ else _)
  split_ifs
  · refine prod_drop hK (fun L hL hne ↦ ?_) ?_
    · unfold Data.smallFactor
      rw [ite_eq_right (not_rooted_of_ne hc hK hs hsK hL hne), ite_eq_right (not_rooted_drop L),
        freeFactor_drop hc hK hs hsK _ hL hne]
      rfl
    · unfold Data.smallFactor
      rw [ite_eq_right hl, freeFactor_drop_self hs hsK, neg_mul]
      congr 1
      exact (ite_eq_right hl).symm
  · rw [mul_zero]

omit [Fintype V] in
theorem plusT_drop : d.plusT C = Real.exp (d.t * d.bSum K) * (d.drop K).plusT C := by
  unfold Data.plusT
  rw [Real.mul_iSup_of_nonneg (Real.exp_nonneg _)]
  change _ = ⨆ X : {X : Finset V // X ∈ C ∧ d.witness C X}, _ * (d.drop K).plusValue C X
  congr 1
  funext ⟨X, hX, hw⟩
  have hne : X ≠ K := fun he ↦ hl (he ▸ hw.1)
  change d.plusValue C X = _ * (d.drop K).plusValue C X
  unfold Data.plusValue
  rw [ite_eq_right (not_rooted_of_ne hc hK hs hsK hX hne), ite_eq_right (not_rooted_drop X),
    prod_drop (mem_erase.mpr ⟨hne.symm, hK⟩)
      (fun L hL hne ↦ freeFactor_drop hc hK hs hsK _ (mem_erase.mp hL).2 hne)
      (freeFactor_drop_self hs hsK _)]
  change d.q * (_ * _) = _ * (d.q * _)
  exact mul_left_comm _ _ _

end Rooted

omit [Fintype V] in
theorem clear_drop (hl : ¬ d.large K) : (d.drop K).clear C ↔ d.clear C := by
  refine forall₂_congr fun L hL ↦ imp_congr_right fun hL' ↦ not_congr (hits_drop hc hK hL ?_)
  exact fun he ↦ hl (he ▸ hL')

variable (hsS : s ∈ d.S) (hl : ¬ d.large K)
include hsK hsS hl

omit [Fintype V] in
theorem miss_drop : d.miss C = (d.drop K).miss C := by
  unfold Data.miss
  simp only [clear_drop hc hK hl]
  split_ifs
  · refine (prod_drop (r := 1) hK (fun L hL hne ↦ ?_) ?_).trans (one_mul _)
    · unfold Data.missFactor
      simp only [hits_drop hc hK hL hne, hSum_drop hc hK hL hne]
      rfl
    · unfold Data.missFactor
      rw [ite_eq_left ⟨s, hsK, hsS⟩, ite_eq_right not_hits_drop, hSum_drop_self, Real.exp_zero]
      change d.q = 1 * (d.q - 1 + 1)
      ring
  · rfl

omit [Fintype V] in
theorem pen_drop : d.pen C = Real.exp (-(d.a * d.hSum K)) * (d.drop K).pen C := by
  unfold Data.pen
  simp only [clear_drop hc hK hl]
  change _ = _ * (if d.sep C ∧ d.clear C then _ else _)
  split_ifs
  · refine prod_drop hK (fun L hL hne ↦ ?_) ?_
    · unfold Data.penFactor
      simp only [hits_drop hc hK hL hne, hSum_drop hc hK hL hne]
      rfl
    · unfold Data.penFactor
      rw [ite_eq_left ⟨s, hsK, hsS⟩, ite_eq_right not_hits_drop, Real.exp_zero, mul_one]
      exact mul_comm _ _
  · rw [mul_zero]

end Drop

/-- Two sums with proportional summands. -/
theorem cellSum_eq_mul {C R : Finset E} {F F' : Finset (Finset V) → ℝ} {r : ℝ}
    (h : ∀ A ⊆ R, F (G.clusters (C ∪ A)) = r * F' (G.clusters (C ∪ A))) :
    cellSum v G C R F = r * cellSum v G C R F' := by
  rw [cellSum, cellSum, ← total_const_mul]
  refine sum_congr rfl fun A hA ↦ ?_
  change _ * F _ = _ * (r * F' _)
  rw [h A (mem_powerset.mp hA)]

/-- The inequality with a root whose cluster cannot grow follows from the one without it. -/
theorem holds_of_drop (h : d.Valid) (hv : ∀ e, 0 ≤ v e) {s : V} (hs : d.root = some s)
    (hsS : s ∈ d.S) {C R : Finset E} (hR : G.Closed (G.cluster C s) R)
    (ih : (d.drop (G.cluster C s)).Holds v G C R) : d.Holds v G C R := by
  set K := G.cluster C s with hKdef
  have hsK : s ∈ K := (G.isCells C).self s
  have hKA : ∀ A ⊆ R, K ∈ G.clusters (C ∪ A) := by
    intro A hA
    have hcl : G.Closed K (C ∪ A) := fun e he ↦ (mem_union.mp he).elim
      (closed_of_mem ((G.isCells C).mem s) e) fun he ↦ hR e (hA he)
    have : G.cluster (C ∪ A) s = K := by
      refine (cluster_subset hcl hsK).antisymm fun x hx ↦ ?_
      exact mem_cluster.mpr (G.linked_mono _ subset_union_left (mem_cluster.mp hx))
    exact this ▸ (G.isCells _).mem s
  have hc := fun X ↦ G.isCells X
  have T₀ : 0 ≤ cellSum v G C R d.plusT := total_nonneg hv fun X _ ↦ h.plusT_nonneg _
  have N₀ : 0 ≤ cellSum v G C R d.minusT := total_nonneg hv fun X _ ↦ h.minusT_nonneg _
  have m₀ : 0 ≤ cellSum v G C R d.minus := total_nonneg hv fun X _ ↦ (h.minus_pos _).le
  have M₀ : 0 ≤ cellSum v G C R d.miss := total_nonneg hv fun X _ ↦ h.miss_nonneg _
  by_cases hl : d.large K
  · -- The cluster of the root is large and meets `S`.
    have hpen : cellSum v G C R d.pen = 0 := by
      refine sum_eq_zero fun A hA ↦ ?_
      have : ¬ d.clear (G.clusters (C ∪ A)) := fun hcl ↦
        hcl K (hKA A (mem_powerset.mp hA)) hl ⟨s, hsK, hsS⟩
      change _ * d.pen _ = 0
      rw [Data.pen, ite_eq_right fun h ↦ this h.2, mul_zero]
    unfold Data.Holds
    rw [hpen, zero_mul]
    positivity
  have h' := h.drop K
  have T₁ : 0 ≤ cellSum v G C R (d.drop K).plusT := total_nonneg hv fun X _ ↦ h'.plusT_nonneg _
  have N₁ : 0 ≤ cellSum v G C R (d.drop K).minusT :=
    total_nonneg hv fun X _ ↦ h'.minusT_nonneg _
  have m₁ : 0 ≤ cellSum v G C R (d.drop K).minus :=
    total_nonneg hv fun X _ ↦ (h'.minus_pos _).le
  have p₁ : 0 ≤ cellSum v G C R (d.drop K).plus :=
    total_nonneg hv fun X _ ↦ (h'.plus_pos _).le
  have hmiss : cellSum v G C R d.miss = cellSum v G C R (d.drop K).miss :=
    (cellSum_eq_mul (r := 1) fun A hA ↦
      (miss_drop (hc _) (hKA A hA) hsK hsS hl).trans (one_mul _).symm).trans (one_mul _)
  have ih' : cellSum v G C R (d.drop K).pen * cellSum v G C R (d.drop K).plus ^ d.a ≤
      cellSum v G C R (d.drop K).plusT ^ (3 / 5 : ℝ) *
        cellSum v G C R (d.drop K).minusT ^ (2 / 5 : ℝ) *
        cellSum v G C R (d.drop K).minus ^ d.b * cellSum v G C R (d.drop K).miss ^ (d.t ^ 2) := ih
  unfold Data.Holds
  rw [cellSum_eq_mul fun A hA ↦ pen_drop (hc _) (hKA A hA) hsK hsS hl,
    cellSum_eq_mul fun A hA ↦ plus_drop (hc _) (hKA A hA) hs hsK,
    cellSum_eq_mul fun A hA ↦ plusT_drop (hc _) (hKA A hA) hs hsK hl,
    cellSum_eq_mul fun A hA ↦ minusT_drop (hc _) (hKA A hA) hs hsK hl,
    cellSum_eq_mul fun A hA ↦ minus_drop (hc _) (hKA A hA) hs hsK,
    hmiss,
    Real.mul_rpow (Real.exp_nonneg _) p₁, Real.mul_rpow (Real.exp_nonneg _) T₁,
    Real.mul_rpow (Real.exp_nonneg _) N₁, Real.mul_rpow (Real.exp_nonneg _) m₁,
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul]
  have e : Real.exp (-(d.a * d.hSum K)) * Real.exp ((d.hSum K + d.bSum K) * d.a) =
      Real.exp (d.t * d.bSum K * (3 / 5)) * Real.exp (-(d.t * d.bSum K) * (2 / 5)) *
        Real.exp (-d.bSum K * d.b) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold Data.a Data.b
    ring
  have hmul := mul_le_mul_of_nonneg_left ih' (by positivity : 0 ≤
    Real.exp (-(d.a * d.hSum K)) * Real.exp ((d.hSum K + d.bSum K) * d.a))
  calc _ = Real.exp (-(d.a * d.hSum K)) * Real.exp ((d.hSum K + d.bSum K) * d.a) *
        (cellSum v G C R (d.drop K).pen * cellSum v G C R (d.drop K).plus ^ d.a) := by ring
    _ ≤ _ := hmul
    _ = _ := by
      rw [e]
      ring

/-- The set `S` and the two fields are supported in `W`. -/
structure Data.Within (d : Data V) (W : Finset V) : Prop where
  S_sub : ∀ x ∈ d.S, x ∈ W
  H_zero : ∀ x ∉ W, d.H x = 0
  B_zero : ∀ x ∉ W, d.B x = 0

/-- The rooted inequality for a set `W`, given the unrooted one for smaller sets. -/
theorem holds_rooted (hv : ∀ e, 0 ≤ v e) {W : Finset V}
    (ih : ∀ W' : Finset V, #W' < #W → ∀ d : Data V, d.Valid → d.Within W' → d.root = none →
      ∀ C R : Finset E, G.Closed W' C → G.Closed W' R → d.Holds v G C R)
    (k : ℕ) : ∀ R : Finset E, #R = k → ∀ (C : Finset E) (d : Data V) (s : V), d.Valid →
      d.Within W → d.root = some s → s ∈ d.S → G.Closed W C → G.Closed W R →
        d.Holds v G C R := by
  induction k with
  | zero =>
    intro R hR C d s h hW hs hsS hC _
    rw [card_eq_zero] at hR
    subst hR
    refine holds_of_drop h hv hs hsS (fun e he ↦ absurd he (notMem_empty e)) ?_
    exact holds_drop_aux hv ih h hW hsS hC (fun e he ↦ absurd he (notMem_empty e))
      fun e he ↦ absurd he (notMem_empty e)
  | succ k ihk =>
    intro R hR C d s h hW hs hsS hC hRW
    by_cases hcl : G.Closed (G.cluster C s) R
    · exact holds_of_drop h hv hs hsS hcl (holds_drop_aux hv ih h hW hsS hC hRW hcl)
    -- An edge at the cluster of the root, with its other end `y`.
    have hsW := hW.S_sub s hsS
    have hsub := cluster_subset hC hsW
    obtain ⟨e, heR, he⟩ : ∃ e ∈ R, ¬ (G.src e ∈ G.cluster C s ↔ G.dst e ∈ G.cluster C s) := by
      by_contra hne
      exact hcl fun e he ↦ by_contra fun h ↦ hne ⟨e, he, h⟩
    obtain ⟨y, hyW, hy⟩ : ∃ y ∈ W, (G.Linked C s (G.src e) ∧ y = G.dst e) ∨
        (G.Linked C s (G.dst e) ∧ y = G.src e) := by
      by_cases h₁ : G.src e ∈ G.cluster C s
      · exact ⟨_, (hRW e heR).mp (hsub h₁), .inl ⟨mem_cluster.mp h₁, rfl⟩⟩
      · have h₂ : G.dst e ∈ G.cluster C s := by
          by_contra h₂
          exact he ⟨fun h ↦ absurd h h₁, fun h ↦ absurd h h₂⟩
        exact ⟨_, (hRW e heR).mpr (hsub h₂), .inr ⟨mem_cluster.mp h₂, rfl⟩⟩
    have hcard : #(R.erase e) = k := by rw [card_erase_of_mem heR, hR, Nat.add_sub_cancel]
    have hRe : G.Closed W (R.erase e) := fun f hf ↦ hRW f (mem_erase.mp hf).2
    rw [← insert_erase heR]
    refine holds_insert h hv hs hsS (notMem_erase e R) hy (fun x hx ↦ ?_) ?_
    · refine ihk _ hcard C (d.shift y x) s (h.shift y hx) ⟨hW.S_sub, hW.H_zero, fun z hz ↦ ?_⟩
        hs hsS hC hRe
      change d.B z + (if z = y then x else 0) = 0
      rw [hW.B_zero z hz, ite_eq_right fun he : z = y ↦ hz (he ▸ hyW), add_zero]
    · refine ihk _ hcard (insert e C) d s h hW hs hsS (fun f hf ↦ ?_) hRe
      rcases mem_insert.mp hf with rfl | hf
      exacts [hRW _ heR, hC _ hf]
where
  holds_drop_aux (hv : ∀ e, 0 ≤ v e) {W : Finset V}
    (ih : ∀ W' : Finset V, #W' < #W → ∀ d : Data V, d.Valid → d.Within W' → d.root = none →
      ∀ C R : Finset E, G.Closed W' C → G.Closed W' R → d.Holds v G C R)
    {R C : Finset E} {d : Data V} {s : V} (h : d.Valid) (hW : d.Within W)
    (hsS : s ∈ d.S) (hC : G.Closed W C) (hRW : G.Closed W R)
    (hR : G.Closed (G.cluster C s) R) : (d.drop (G.cluster C s)).Holds v G C R := by
    set K := G.cluster C s
    have hsK : s ∈ K := (G.isCells C).self s
    have hsdiff : ∀ {A : Finset E}, G.Closed W A → G.Closed K A → G.Closed (W \ K) A :=
      fun h₁ h₂ e he ↦ by rw [mem_sdiff, mem_sdiff, h₁ e he, h₂ e he]
    refine ih (W \ K) (card_lt_card ⟨sdiff_subset, fun hsub ↦ ?_⟩) _ (h.drop K) ⟨?_, ?_, ?_⟩ rfl
      C R (hsdiff hC (closed_of_mem ((G.isCells C).mem s))) (hsdiff hRW hR)
    · exact (mem_sdiff.mp (hsub (hW.S_sub s hsS))).2 hsK
    · exact fun x hx ↦ mem_sdiff.mpr ⟨hW.S_sub x hx.1, hx.2⟩
    all_goals
      intro x hx
      change (if x ∈ K then 0 else _) = 0
      split_ifs with hxK
      · rfl
    · exact hW.H_zero x fun hxW ↦ hx (mem_sdiff.mpr ⟨hxW, hxK⟩)
    · exact hW.B_zero x fun hxW ↦ hx (mem_sdiff.mpr ⟨hxW, hxK⟩)

/-- The unrooted inequality for all sets `W`. -/
theorem holds_unrooted (hv : ∀ e, 0 ≤ v e) (m : ℕ) : ∀ W : Finset V, #W = m → ∀ d : Data V,
    d.Valid → d.Within W → d.root = none → ∀ C R : Finset E, G.Closed W C → G.Closed W R →
      d.Holds v G C R := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro W hWm d h hW hroot C R hC hR
    have ih' : ∀ W' : Finset V, #W' < #W → ∀ d : Data V, d.Valid → d.Within W' →
        d.root = none → ∀ C R : Finset E, G.Closed W' C → G.Closed W' R → d.Holds v G C R :=
      fun W' hlt ↦ ih _ (hWm ▸ hlt) W' rfl
    refine holds_of_roots h hroot hv (fun s hs ↦ ?_) fun i hi r hr ↦ ?_
    · refine holds_rooted hv ih' _ R rfl C _ s ?_ ⟨hW.S_sub, hW.H_zero, fun _ _ ↦ rfl⟩ rfl hs
        hC hR
      exact { one_le := h.one_le, t_pos := h.t_pos, t_le := h.t_le, t_le' := h.t_le'
              n_pos := h.n_pos, ν_nonneg := h.ν_nonneg, H_nonneg := h.H_nonneg
              B_nonneg := fun _ ↦ le_rfl }
    · have hiW : i ∈ W := by
        by_contra hne
        exact hi.ne' (hW.B_zero i hne)
      refine holds_rooted hv ih' _ R rfl C _ i ?_ ⟨?_, fun x hx ↦ ?_, fun _ _ ↦ rfl⟩ rfl
        (Set.mem_singleton i) hC hR
      · exact { one_le := h.one_le, t_pos := h.t_pos, t_le := h.t_le, t_le' := h.t_le'
                n_pos := h.n_pos, ν_nonneg := h.ν_nonneg
                H_nonneg := fun x ↦ mul_nonneg hr (h.B_nonneg x)
                B_nonneg := fun _ ↦ le_rfl }
      · rintro x rfl
        exact hiW
      · change r * d.B x = 0
        rw [hW.B_zero x hx, mul_zero]

/-- The inequality between the six partition functions, without a root. -/
theorem Data.Valid.holds (h : d.Valid) (hroot : d.root = none) (hv : ∀ e, 0 ≤ v e)
    (C R : Finset E) : d.Holds v G C R :=
  holds_unrooted hv _ univ rfl d h ⟨fun x _ ↦ mem_univ x, fun x hx ↦ absurd (mem_univ x) hx,
    fun x hx ↦ absurd (mem_univ x) hx⟩ hroot C R (fun e _ ↦ by simp) fun e _ ↦ by simp

/-- The inequality at `B = 0`: the penalty is paid by the sum without large clusters at `S`. -/
theorem Data.Valid.pen_mul_le (h : d.Valid) (hv : ∀ e, 0 ≤ v e)
    (C R : Finset E) :
    cellSum v G C R d.pen * cellSum v G C R (fieldProd d.q d.H) ^ (d.t ^ 2) ≤
      cellSum v G C R d.sepWeight * cellSum v G C R d.miss ^ (d.t ^ 2) := by
  refine Separation.pen_mul_le (S := d.S) h hv h.H_nonneg fun s hs ↦ ?_
  refine holds_rooted hv (W := univ) (fun W' _ ↦ holds_unrooted hv _ W' rfl) _ R rfl C _ s ?_
    ⟨fun x _ ↦ mem_univ x, fun x hx ↦ absurd (mem_univ x) hx, fun _ _ ↦ rfl⟩ rfl hs
    (fun e _ ↦ by simp) fun e _ ↦ by simp
  exact { one_le := h.one_le, t_pos := h.t_pos, t_le := h.t_le, t_le' := h.t_le'
          n_pos := h.n_pos, ν_nonneg := h.ν_nonneg, H_nonneg := h.H_nonneg
          B_nonneg := fun _ ↦ le_rfl }

end StatMech.Separation
