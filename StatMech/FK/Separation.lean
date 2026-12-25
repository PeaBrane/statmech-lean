module

public import StatMech.FK.Separation.Wire
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The separation inequality for random-cluster measures with cluster weight below two

Give every vertex of a finite graph a weight, and call an open cluster large if its total weight
is at least `n > 0`. Let `D` be the event that two distinct large clusters meet the sets `P` and
`M`, and `V` the event that no large cluster meets `S`. For `1 ≤ q < 2` the random-cluster law
satisfies `ℙ(D ∩ V) ≤ ℙ(D) ℙ(V) ^ t²` with `t = (2 - q) / 500`. This is Theorem 1.2 of W. Wu and
S. Yang, *Continuity of the phase transition for the random-cluster model with 1 < q < 2*
(arXiv:2612.37386), and the proof is theirs: an induction over deletion and contraction at a root,
with two external fields.

The theorem and its proof are due to Wu and Yang. The remark that the same proof works for all
`t` in `rc_separation_of_exponent` is ours. The formal proof differs from theirs in the following
points. The case `q = 1` is included. The ghost vertex and the colors are summed out, so all six
partition functions are sums over edge sets of products over clusters. Contracted edges stay in
the graph and are always open.
The comparison of free and wired connections (their Lemma 2.1) is derived from the inequality with
an external field and not from the final theorem.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

/-- The probability of an event. -/
def chance {Ω : Type*} [Fintype Ω] (μ : Weight Ω) (P : Ω → Prop) : ℝ :=
  μ.expect fun ω ↦ if P ω then (1 : ℝ) else 0

section Chance
variable {Ω : Type*} [Fintype Ω] (μ : Weight Ω) (P : Ω → Prop)

theorem chance_eq : chance μ P =
    (∑ ω, μ.mass ω * if P ω then 1 else 0) / ∑ ω, μ.mass ω := by
  rw [chance, Weight.expect, smul_eq_mul, inv_mul_eq_div]
  rfl

theorem chance_not : chance μ (fun ω ↦ ¬ P ω) = 1 - chance μ P := by
  rw [chance_eq, chance_eq, eq_sub_iff_add_eq, ← add_div, ← sum_add_distrib]
  refine (div_eq_one_iff_eq μ.pos.ne').mpr (sum_congr rfl fun ω _ ↦ ?_)
  by_cases h : P ω <;> simp [h]

theorem chance_nonneg : 0 ≤ chance μ P := by
  rw [chance_eq]
  refine div_nonneg (sum_nonneg fun ω _ ↦ mul_nonneg (μ.nonneg ω) ?_) μ.pos.le
  split_ifs <;> norm_num

theorem chance_le_one : chance μ P ≤ 1 := by
  linarith [chance_not μ P, chance_nonneg μ fun ω ↦ ¬ P ω]

end Chance

section Finite

variable {V E : Type*} (G : Network V E) [Fintype V]

/-- The cluster of `x` is large: its vertices have total weight at least `n`. -/
def Large (ν : V → ℝ) (n : ℝ) (A : Finset E) (x : V) : Prop :=
  n ≤ ∑ y with G.Linked A x y, ν y

/-- There are distinct large clusters, one that meets `P` and one that meets `M`. -/
def TwoLarge (ν : V → ℝ) (n : ℝ) (P M : Set V) (A : Finset E) : Prop :=
  ∃ x ∈ P, ∃ y ∈ M, G.Large ν n A x ∧ G.Large ν n A y ∧ ¬ G.Linked A x y

/-- Every cluster that meets `S` is small. -/
def NoLarge (ν : V → ℝ) (n : ℝ) (S : Set V) (A : Finset E) : Prop :=
  ∀ x ∈ S, ¬ G.Large ν n A x

omit [Fintype V] in
/-- Some open path joins `S` and `T`. -/
def Joined (S T : Set V) (A : Finset E) : Prop := ∃ x ∈ S, ∃ y ∈ T, G.Linked A x y

variable [Fintype E]

/-- The random-cluster law with edge parameters `p e` in `[0, 1]` and cluster weight `q`. -/
def rc (p : E → ℝ) (hp : ∀ e, p e ∈ Set.Icc 0 1) (q : ℝ) (hq : 0 < q) : Weight (Finset E) where
  mass A := (∏ e ∈ A, p e) * (∏ e ∈ Aᶜ, (1 - p e)) * q ^ G.count A
  nonneg A := mul_nonneg (mul_nonneg (prod_nonneg fun e _ ↦ (hp e).1)
    (prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp e).2)) (pow_nonneg hq.le _)
  pos := by
    refine sum_pos' (fun A _ ↦ mul_nonneg (mul_nonneg (prod_nonneg fun e _ ↦ (hp e).1)
      (prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp e).2)) (pow_nonneg hq.le _))
      ⟨univ.filter fun e ↦ 0 < p e, mem_univ _, mul_pos (mul_pos (prod_pos fun e he ↦ ?_)
        (prod_pos fun e he ↦ ?_)) (pow_pos hq _)⟩
    · exact (mem_filter.mp he).2
    · have : ¬ 0 < p e := fun h ↦ mem_compl.mp he (mem_filter.mpr ⟨mem_univ e, h⟩)
      linarith

/-- For parameters below one the law is the one with activities `p / (1 - p)`. -/
theorem rc_chance_eq_fk {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) {q : ℝ} (hq : 0 < q)
    (hp : ∀ e, v e / (1 + v e) ∈ Set.Icc (0 : ℝ) 1) (P : Finset E → Prop) :
    chance (G.rc (fun e ↦ v e / (1 + v e)) hp q hq) P = chance (G.fk v hv q hq) P := by
  have hpos : ∀ e, 0 < 1 + v e := fun e ↦ by linarith [hv e]
  have hκ : 0 < ∏ e, (1 + v e)⁻¹ := prod_pos fun e _ ↦ inv_pos.mpr (hpos e)
  have hm : ∀ A, (G.rc (fun e ↦ v e / (1 + v e)) hp q hq).mass A =
      (∏ e, (1 + v e)⁻¹) * (G.fk v hv q hq).mass A := by
    intro A
    change (∏ e ∈ A, v e / (1 + v e)) * (∏ e ∈ Aᶜ, (1 - v e / (1 + v e))) * q ^ G.count A =
      _ * (bondMass v A * q ^ G.count A)
    have h₁ : ∏ e ∈ Aᶜ, (1 - v e / (1 + v e)) = ∏ e ∈ Aᶜ, (1 + v e)⁻¹ :=
      prod_congr rfl fun e _ ↦ by
        have := (hpos e).ne'
        field_simp
        ring
    rw [h₁, ← prod_mul_prod_compl A, bondMass]
    simp only [div_eq_mul_inv, prod_mul_distrib]
    ring
  rw [chance_eq, chance_eq]
  simp only [hm, mul_assoc]
  rw [← mul_sum, ← mul_sum, mul_div_mul_left _ _ hκ.ne']

/-! ## The law as a sum over the edges with parameter below one -/

/-- The activity of an edge. -/
def activity (p : E → ℝ) (e : E) : ℝ := p e / (1 - p e)

/-- The edges that are always open. -/
def sure (p : E → ℝ) : Finset E := univ.filter fun e ↦ p e = 1

/-- The other edges. -/
def unsure (p : E → ℝ) : Finset E := univ.filter fun e ↦ p e ≠ 1

theorem sum_rc {p : E → ℝ} (hp : ∀ e, p e ∈ Set.Icc 0 1) {q : ℝ} (hq : 0 < q)
    (f : Finset E → ℝ) : ∑ A, (G.rc p hp q hq).mass A * f A = (∏ e ∈ unsure p, (1 - p e)) *
      total (activity p) (sure p) (unsure p) fun X ↦ q ^ G.count X * f X := by
  have hdis : ∀ {A}, A ⊆ unsure p → Disjoint (sure p) A := fun hA ↦
    Finset.disjoint_left.mpr fun e he he' ↦ (mem_filter.mp (hA he')).2 (mem_filter.mp he).2
  have hsum : ∑ A, (G.rc p hp q hq).mass A * f A =
      ∑ A ∈ (unsure p).powerset, (G.rc p hp q hq).mass (sure p ∪ A) * f (sure p ∪ A) := by
    rw [← sum_image (g := fun A ↦ sure p ∪ A)
      (f := fun A ↦ (G.rc p hp q hq).mass A * f A) fun A hA B hB h ↦ ?_]
    · refine (sum_subset (subset_univ _) fun A _ hA ↦ ?_).symm
      obtain ⟨e, he, heA⟩ : ∃ e ∈ sure p, e ∉ A := by
        by_contra hne
        have hsub : sure p ⊆ A := fun e he ↦ by_contra fun h ↦ hne ⟨e, he, h⟩
        refine hA (mem_image.mpr ⟨A \ sure p, mem_powerset.mpr fun e he ↦ ?_,
          union_sdiff_of_subset hsub⟩)
        exact mem_filter.mpr ⟨mem_univ e, fun h ↦
          (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ e, h⟩)⟩
      have : ∏ e ∈ Aᶜ, (1 - p e) = 0 := prod_eq_zero (mem_compl.mpr heA)
        (sub_eq_zero.mpr (mem_filter.mp he).2.symm)
      change (∏ e ∈ A, p e) * (∏ e ∈ Aᶜ, (1 - p e)) * q ^ G.count A * f A = 0
      rw [this, mul_zero, zero_mul, zero_mul]
    · have h' := congrArg (· \ sure p) h
      simpa only [union_sdiff_cancel_left (hdis (mem_powerset.mp hA)),
        union_sdiff_cancel_left (hdis (mem_powerset.mp hB))] using h'
  rw [hsum, total, mul_sum]
  refine sum_congr rfl fun A hA ↦ ?_
  have hA := mem_powerset.mp hA
  have h₁ : ∏ e ∈ sure p ∪ A, p e = ∏ e ∈ A, p e := by
    have hs : ∏ e ∈ sure p, p e = 1 := prod_eq_one fun e he ↦ (mem_filter.mp he).2
    rw [prod_union (hdis hA), hs, one_mul]
  have h₂ : (sure p ∪ A)ᶜ = unsure p \ A := by
    ext e
    simp [sure, unsure]
  have h₃ : bondMass (activity p) A * ∏ e ∈ A, (1 - p e) = ∏ e ∈ A, p e := by
    rw [bondMass, ← prod_mul_distrib]
    exact prod_congr rfl fun e he ↦
      div_mul_cancel₀ _ (sub_ne_zero.mpr (mem_filter.mp (hA he)).2.symm)
  change (∏ e ∈ sure p ∪ A, p e) * (∏ e ∈ (sure p ∪ A)ᶜ, (1 - p e)) * q ^ G.count (sure p ∪ A) *
    f (sure p ∪ A) = _
  rw [h₁, h₂, ← prod_sdiff hA, ← h₃]
  ring

/-- The weight of a configuration on the event `P`. -/
def eventMass (q : ℝ) (P : Finset E → Prop) (A : Finset E) : ℝ :=
  if P A then q ^ G.count A else 0

omit [Fintype E] in
theorem eventMass_nonneg {q : ℝ} (hq : 0 ≤ q) (P : Finset E → Prop) (A : Finset E) :
    0 ≤ G.eventMass q P A := by
  unfold eventMass
  split_ifs
  exacts [pow_nonneg hq _, le_rfl]

variable {G} in
omit [Fintype E] in
theorem eventMass_eq {q : ℝ} {P : Finset E → Prop} {A : Finset E} {Q : Prop} [Decidable Q]
    (h : P A ↔ Q) :
    G.eventMass q P A = if Q then q ^ G.count A else 0 := by
  unfold eventMass
  by_cases hQ : Q
  · rw [ite_eq_left hQ, ite_eq_left (h.mpr hQ)]
  · rw [ite_eq_right hQ, ite_eq_right (mt h.mp hQ)]

/-- Probabilities as ratios of sums over the edges with parameter below one. -/
theorem rc_chance {p : E → ℝ} (hp : ∀ e, p e ∈ Set.Icc 0 1) {q : ℝ} (hq : 0 < q)
    (P : Finset E → Prop) : chance (G.rc p hp q hq) P =
      total (activity p) (sure p) (unsure p) (G.eventMass q P) /
        total (activity p) (sure p) (unsure p) fun X ↦ q ^ G.count X := by
  have hκ : 0 < ∏ e ∈ unsure p, (1 - p e) := prod_pos fun e he ↦
    sub_pos.mpr ((hp e).2.lt_of_ne (mem_filter.mp he).2)
  have h₁ := G.sum_rc hp hq fun X ↦ if P X then 1 else 0
  have h₂ := G.sum_rc hp hq fun _ ↦ 1
  simp only [mul_ite, mul_one, mul_zero] at h₁ h₂
  rw [chance_eq]
  simp only [mul_ite, mul_one, mul_zero]
  rw [h₁, h₂, mul_div_mul_left _ _ hκ.ne']
  rfl

omit [Fintype E] in
theorem activity_nonneg {p : E → ℝ} (hp : ∀ e, p e ∈ Set.Icc 0 1) (e : E) : 0 ≤ activity p e :=
  div_nonneg (hp e).1 (sub_nonneg.mpr (hp e).2)

/-! ## Events in terms of the partition into clusters -/

section Events
open Separation
variable {G} {d : Data V} {A : Finset E}

omit [Fintype E] in
theorem twoLarge_iff : G.TwoLarge d.ν d.n d.P d.M A ↔ d.sep (G.clusters A) := by
  have hc := G.isCells A
  have hne : ∀ {x y}, ¬ G.Linked A x y ↔ G.cluster A y ≠ G.cluster A x := fun {x y} ↦
    not_congr ⟨fun h ↦ (cluster_eq h).symm, fun h ↦ mem_cluster.mp (h ▸ hc.self y)⟩
  constructor
  · rintro ⟨x, hx, y, hy, hxl, hyl, hxy⟩
    exact ⟨_, hc.mem x, hxl, _, hc.mem y, hne.mp hxy, hyl,
      .inl ⟨⟨x, hc.self x, hx⟩, y, hc.self y, hy⟩⟩
  · rintro ⟨K, hK, hKl, L, hL, hKL, hLl, ⟨⟨x, hx, hxP⟩, y, hy, hyM⟩ | ⟨⟨x, hx, hxM⟩, y, hy, hyP⟩⟩
    · obtain rfl := hc.uniq K hK x hx
      obtain rfl := hc.uniq L hL y hy
      exact ⟨x, hxP, y, hyM, hKl, hLl, hne.mpr hKL⟩
    · obtain rfl := hc.uniq K hK x hx
      obtain rfl := hc.uniq L hL y hy
      exact ⟨y, hyP, x, hxM, hLl, hKl, hne.mpr hKL.symm⟩

omit [Fintype E] in
theorem noLarge_iff : G.NoLarge d.ν d.n d.S A ↔ d.clear (G.clusters A) := by
  have hc := G.isCells A
  constructor
  · rintro h K hK hl ⟨x, hx, hxS⟩
    obtain rfl := hc.uniq K hK x hx
    exact h x hxS hl
  · exact fun h x hx hl ↦ h _ (hc.mem x) hl ⟨x, hc.self x, hx⟩

omit [Fintype E] in
theorem not_joined_iff {S T : Set V} : ¬ G.Joined S T A ↔ Apart S T (G.clusters A) := by
  have hc := G.isCells A
  constructor
  · rintro h K hK ⟨x, hx, hxS⟩ ⟨y, hy, hyT⟩
    obtain rfl := hc.uniq K hK x hx
    exact h ⟨x, hxS, y, hyT, mem_cluster.mp hy⟩
  · rintro h ⟨x, hx, y, hy, hxy⟩
    exact h _ (hc.mem x) ⟨x, hc.self x, hx⟩ ⟨y, mem_cluster.mpr hxy, hy⟩

end Events

/-! ## The inequalities -/

variable {p : E → ℝ} (hp : ∀ e, p e ∈ Set.Icc 0 1) {q : ℝ}

/-- The exponent of Wu and Yang is in the range. -/
theorem exponent_mem (hq₂ : q < 2) : 0 < (2 - q) / 500 ∧
    100 * ((2 - q) / 500) ≤ 2 - q ∧ 1000 * (q - 1) * ((2 - q) / 500) ≤ q * (2 - q) :=
  ⟨by linarith, by linarith, by nlinarith⟩

/-- The separation inequality with a range of exponents. For `q ≤ 10 / 9` one can take
`t = (2 - q) / 100`, and in general `t = (2 - q) / max 100 (1000 * (q - 1) / q)`. -/
theorem rc_separation_of_exponent (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) (h₁ : 100 * t ≤ 2 - q)
    (h₂ : 1000 * (q - 1) * t ≤ q * (2 - q)) {ν : V → ℝ} (hν : ∀ x, 0 ≤ ν x) {n : ℝ} (hn : 0 < n)
    (P M S : Set V) :
    chance (G.rc p hp q (zero_lt_one.trans_le hq))
        (fun A ↦ G.TwoLarge ν n P M A ∧ G.NoLarge ν n S A) ≤
      chance (G.rc p hp q (zero_lt_one.trans_le hq)) (G.TwoLarge ν n P M) *
        chance (G.rc p hp q (zero_lt_one.trans_le hq)) (G.NoLarge ν n S) ^ (t ^ 2) := by
  let d : Separation.Data V := ⟨q, t, n, ν, P, M, S, fun _ ↦ 0, fun _ ↦ 0, none⟩
  have hd : d.Valid := ⟨hq, ht, h₁, h₂, hn, hν, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hv := activity_nonneg hp
  have key := hd.pen_mul_le (G := G) hv (sure p) (unsure p)
  have hH : ∀ K : Finset V, ∑ x ∈ K, d.H x = 0 := fun _ ↦ sum_const_zero
  have e₁ : ∀ A, d.pen (G.clusters A) =
      G.eventMass q (fun A ↦ G.TwoLarge ν n P M A ∧ G.NoLarge ν n S A) A := by
    intro A
    have hf : ∀ K, d.penFactor K = q := fun K ↦ by
      change q * Real.exp (if d.hits K then -(d.a * ∑ x ∈ K, d.H x) else 0) = q
      rw [hH, mul_zero, neg_zero, ite_self, Real.exp_zero, mul_one]
    rw [Separation.Data.pen, prod_congr rfl fun K _ ↦ hf K, prod_const, card_clusters]
    exact (eventMass_eq (G := G) (P := fun A ↦ G.TwoLarge ν n P M A ∧ G.NoLarge ν n S A)
      (and_congr (twoLarge_iff (d := d)) (noLarge_iff (d := d)))).symm
  have e₂ : ∀ A, d.miss (G.clusters A) = G.eventMass q (G.NoLarge ν n S) A := by
    intro A
    have hf : ∀ K, d.missFactor K = q := fun K ↦ by
      change (if d.hits K then q else q - 1 + Real.exp (∑ x ∈ K, d.H x)) = q
      rw [hH, Real.exp_zero, sub_add_cancel, ite_self]
    rw [Separation.Data.miss, prod_congr rfl fun K _ ↦ hf K, prod_const, card_clusters]
    exact (eventMass_eq noLarge_iff).symm
  have e₃ : ∀ A, d.sepWeight (G.clusters A) = G.eventMass q (G.TwoLarge ν n P M) A := by
    intro A
    rw [Separation.Data.sepWeight, card_clusters]
    exact (eventMass_eq twoLarge_iff).symm
  have e₄ : ∀ A, Separation.fieldProd d.q d.H (G.clusters A) = q ^ G.count A := by
    intro A
    have hf : ∀ K : Finset V, d.q - 1 + Real.exp (∑ x ∈ K, d.H x) = q := fun K ↦ by
      rw [hH, Real.exp_zero]
      exact sub_add_cancel q 1
    rw [Separation.fieldProd, prod_congr rfl fun K _ ↦ hf K, prod_const, card_clusters]
  simp only [Separation.cellSum, e₁, e₂, e₃, e₄] at key
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hZ : 0 < total (activity p) (sure p) (unsure p) fun X ↦ q ^ G.count X :=
    total_pos hv fun _ _ ↦ pow_pos hq₀ _
  have hN : 0 ≤ total (activity p) (sure p) (unsure p) (G.eventMass q (G.NoLarge ν n S)) :=
    total_nonneg hv fun X _ ↦ G.eventMass_nonneg hq₀.le _ X
  have hZt := Real.rpow_pos_of_pos hZ (t ^ 2)
  rw [rc_chance, rc_chance, rc_chance, Real.div_rpow hN hZ.le, div_mul_div_comm,
    div_le_div_iff₀ hZ (mul_pos hZ hZt)]
  have := mul_le_mul_of_nonneg_right key hZ.le
  change _ * _ ^ (t ^ 2) * _ ≤ _ * _ ^ (t ^ 2) * _ at this
  linarith

/-- The separation inequality of Wu and Yang, with their constant. -/
theorem rc_separation (hq : 1 ≤ q) (hq₂ : q < 2) {ν : V → ℝ} (hν : ∀ x, 0 ≤ ν x) {n : ℝ}
    (hn : 0 < n) (P M S : Set V) :
    chance (G.rc p hp q (zero_lt_one.trans_le hq))
        (fun A ↦ G.TwoLarge ν n P M A ∧ G.NoLarge ν n S A) ≤
      chance (G.rc p hp q (zero_lt_one.trans_le hq)) (G.TwoLarge ν n P M) *
        chance (G.rc p hp q (zero_lt_one.trans_le hq)) (G.NoLarge ν n S) ^
          (((2 - q) / 500) ^ 2) := by
  obtain ⟨ht, h₁, h₂⟩ := exponent_mem hq₂
  exact G.rc_separation_of_exponent hp hq ht h₁ h₂ hν hn P M S

/-- If `S` and `T` are often separated in the free law, then also in the law wired on `T`. -/
theorem rc_apart_le_of_exponent (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) (h₁ : 100 * t ≤ 2 - q)
    (h₂ : 1000 * (q - 1) * t ≤ q * (2 - q)) (S T : Set V) :
    chance (G.rc p hp q (zero_lt_one.trans_le hq)) (fun A ↦ ¬ G.Joined S T A) ≤
      chance ((G.wireSet T).rc p hp q (zero_lt_one.trans_le hq)) (fun A ↦ ¬ G.Joined S T A) ^
        (t ^ 2) := by
  have hv := activity_nonneg hp
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have key := Separation.apart_mul_le (G := G) hq ht h₁ h₂ hv (sure p) (unsure p) S T
  have e₁ : ∀ X, (if Separation.Apart S T (G.clusters X) then q ^ G.count X else 0) =
      G.eventMass q (fun A ↦ ¬ G.Joined S T A) X := fun X ↦ (eventMass_eq not_joined_iff).symm
  simp only [Separation.cellSum, card_clusters, e₁] at key
  set N := total (activity p) (sure p) (unsure p) fun X ↦
    if Separation.Apart S T (G.clusters X) then Separation.wiredWeight q T (G.clusters X) else 0
  set W := total (activity p) (sure p) (unsure p) fun X ↦
    Separation.wiredWeight q T (G.clusters X)
  have hZ : 0 < total (activity p) (sure p) (unsure p) fun X ↦ q ^ G.count X :=
    total_pos hv fun _ _ ↦ pow_pos hq₀ _
  have hW : 0 < W := total_pos hv fun _ _ ↦ pow_pos hq₀ _
  have hN : 0 ≤ N := total_nonneg hv fun X _ ↦ by
    split_ifs
    exacts [(pow_pos hq₀ _).le, le_rfl]
  -- The wired law, with the additional cluster divided out.
  have w₁ : total (activity p) (sure p) (unsure p)
      ((G.wireSet T).eventMass q fun A ↦ ¬ G.Joined S T A) = q * N := by
    rw [← total_const_mul]
    refine total_congr fun X _ ↦ ?_
    rw [eventMass_eq (not_joined_iff (G := G)), count_wireSet, pow_succ', mul_ite, mul_zero]
    rfl
  have w₂ : total (activity p) (sure p) (unsure p) (fun X ↦ q ^ (G.wireSet T).count X) = q * W := by
    rw [← total_const_mul]
    exact total_congr fun X _ ↦ by rw [count_wireSet, pow_succ', Separation.wiredWeight]
  rw [rc_chance, rc_chance, w₁, w₂, mul_div_mul_left _ _ hq₀.ne', Real.div_rpow hN hW.le,
    div_le_div_iff₀ hZ (Real.rpow_pos_of_pos hW _)]
  linarith

/-- Lemma 2.1 of Wu and Yang. -/
theorem rc_apart_le (hq : 1 ≤ q) (hq₂ : q < 2) (S T : Set V) :
    chance (G.rc p hp q (zero_lt_one.trans_le hq)) (fun A ↦ ¬ G.Joined S T A) ≤
      chance ((G.wireSet T).rc p hp q (zero_lt_one.trans_le hq)) (fun A ↦ ¬ G.Joined S T A) ^
        (((2 - q) / 500) ^ 2) := by
  obtain ⟨ht, h₁, h₂⟩ := exponent_mem hq₂
  exact G.rc_apart_le_of_exponent hp hq ht h₁ h₂ S T

/-- Wiring `T` increases the probability that `S` and `T` are joined at most by a constant
factor. -/
theorem rc_joined_ge_of_exponent (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) (h₁ : 100 * t ≤ 2 - q)
    (h₂ : 1000 * (q - 1) * t ≤ q * (2 - q)) (S T : Set V) :
    t ^ 2 * chance ((G.wireSet T).rc p hp q (zero_lt_one.trans_le hq)) (G.Joined S T) ≤
      chance (G.rc p hp q (zero_lt_one.trans_le hq)) (G.Joined S T) := by
  have key := G.rc_apart_le_of_exponent hp hq ht h₁ h₂ S T
  rw [chance_not, chance_not] at key
  set x := chance ((G.wireSet T).rc p hp q (zero_lt_one.trans_le hq)) (G.Joined S T)
  have hx : x ≤ 1 := chance_le_one _ _
  have h := rpow_one_add_le_one_add_mul_self (s := -x) (p := t ^ 2) (by linarith)
    (sq_nonneg t) (by nlinarith)
  rw [← sub_eq_add_neg] at h
  linarith

/-- The second form of Lemma 2.1 of Wu and Yang. -/
theorem rc_joined_ge (hq : 1 ≤ q) (hq₂ : q < 2) (S T : Set V) :
    ((2 - q) / 500) ^ 2 * chance ((G.wireSet T).rc p hp q (zero_lt_one.trans_le hq))
        (G.Joined S T) ≤
      chance (G.rc p hp q (zero_lt_one.trans_le hq)) (G.Joined S T) := by
  obtain ⟨ht, h₁, h₂⟩ := exponent_mem hq₂
  exact G.rc_joined_ge_of_exponent hp hq ht h₁ h₂ S T

end Finite

end StatMech.Network
