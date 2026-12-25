module

public import StatMech.FK.Continuity.Translates
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From one scale to the next

Suppose that a large cluster meets a translate of a set `K` with probability at least `1 - δ`. By
the separation inequality, the probability that two distinct large clusters meet two translates at
distance `2 ^ j` is then at most `(5 / 2) ^ j` times the probability for translates at distance one.
A second-moment estimate bounds the probability that the largest cluster at `K` has between `7 ^ j`
and `7 ^ (j + 1)` vertices. In dimension three and higher these bounds are summable, so the
probability of a large cluster falls below `1 - δ / 2` at a scale that does not depend on the size of
the torus. This is Section 4 of W. Wu and S. Yang (arXiv:2612.37386), on the torus.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
namespace StatMech.Network

attribute [-instance] Fintype.decidablePiFintype

/-! ## The separation inequality for three sets -/

theorem chance_or_le {Ω : Type*} [Fintype Ω] (μ : Weight Ω) (P Q : Ω → Prop) :
    chance μ (fun ω ↦ P ω ∨ Q ω) ≤ chance μ P + chance μ Q := by
  rw [chance, chance, chance, ← Weight.expect_add]
  refine μ.expect_mono fun ω ↦ ?_
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ]

section Generic
variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E) {v : E → ℝ} {q : ℝ}

/-- Either no large cluster meets `S`, or a large cluster at `S` is distinct from one of the two. -/
theorem chance_twoLarge_le (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (hq₂ : q < 2) {n : ℕ} (hn : 0 < n)
    (P M S : Set V) :
    chance (G.fk v hv q (zero_lt_one.trans_le hq)) (G.TwoLarge (fun _ ↦ 1) n P M) ≤
      chance (G.fk v hv q (zero_lt_one.trans_le hq)) (G.TwoLarge (fun _ ↦ 1) n P M) *
          (1 - chance (G.fk v hv q (zero_lt_one.trans_le hq)) (G.SomeLarge n S)) ^
            (((2 - q) / 500) ^ 2) +
        (chance (G.fk v hv q (zero_lt_one.trans_le hq)) (G.TwoLarge (fun _ ↦ 1) n P S) +
          chance (G.fk v hv q (zero_lt_one.trans_le hq)) (G.TwoLarge (fun _ ↦ 1) n S M)) := by
  set μ := G.fk v hv q (zero_lt_one.trans_le hq)
  have hp : ∀ e, v e / (1 + v e) ∈ Set.Icc (0 : ℝ) 1 := fun e ↦
    ⟨div_nonneg (hv e) (by linarith [hv e]), (div_le_one (by linarith [hv e])).mpr
      (by linarith)⟩
  have hsep := G.rc_separation hp hq hq₂ (ν := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (Nat.cast_pos.mpr hn : (0 : ℝ) < n) P M S
  rw [rc_chance_eq_fk _ hv _ hp, rc_chance_eq_fk _ hv _ hp, rc_chance_eq_fk _ hv _ hp] at hsep
  have hno : chance μ (G.NoLarge (fun _ ↦ 1) n S) = 1 - chance μ (G.SomeLarge n S) := by
    rw [← chance_not]
    exact congrArg _ (funext fun A ↦ propext noLarge_iff_not)
  rw [hno] at hsep
  refine le_trans (chance_mono μ (Q := fun A ↦ (G.TwoLarge (fun _ ↦ 1) n P M A ∧
    G.NoLarge (fun _ ↦ 1) n S A) ∨ G.TwoLarge (fun _ ↦ 1) n P S A ∨
      G.TwoLarge (fun _ ↦ 1) n S M A) fun A hA ↦ ?_) ?_
  · by_cases hS : G.NoLarge (fun _ ↦ 1) n S A
    · exact .inl ⟨hA, hS⟩
    · obtain ⟨z, hz, hzl⟩ := not_not.mp (mt noLarge_iff_not.mpr hS)
      obtain ⟨x, hx, y, hy, hxl, hyl, hxy⟩ := hA
      by_cases hxz : G.Linked A x z
      · exact .inr (.inr ⟨z, hz, y, hy, hzl, hyl, fun h ↦ hxy (hxz.trans h)⟩)
      · exact .inr (.inl ⟨x, hx, z, hz, hxl, hzl, hxz⟩)
  · refine (chance_or_le μ _ _).trans (add_le_add hsep (chance_or_le μ _ _))

end Generic

/-! ## Numbers -/

theorem sum_Ico_telescope (p : ℕ → ℝ) {j k : ℕ} (h : j ≤ k) :
    ∑ i ∈ Ico j k, (p i - p (i + 1)) = p j - p k := by
  induction k, h using Nat.le_induction with
  | base => rw [Ico_self, sum_empty, sub_self]
  | succ k h ih =>
    rw [sum_Ico_succ_top h, ih]
    ring

/-- A decreasing sequence with small increments at the indices where it is large is below
`1 - δ / 2` at a given index, if it falls below `1 - δ` at some index. -/
theorem le_of_increments {p : ℕ → ℝ} (hp : Antitone p) {δ D s : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s)
    (hs₁ : s < 1) {j₀ k₀ : ℕ} (hj₀ : D * (s ^ j₀ / (1 - s)) ≤ δ / 2) (hδ : 0 ≤ δ)
    (hk₀ : p k₀ < 1 - δ)
    (h : ∀ j < k₀, 1 - δ ≤ p j → p j - p (j + 1) ≤ D * s ^ j) : p j₀ ≤ 1 - δ / 2 := by
  by_cases hjk : k₀ ≤ j₀
  · linarith [hp hjk]
  push Not at hjk
  have hex : ∃ k, j₀ ≤ k ∧ p k < 1 - δ := ⟨k₀, hjk.le, hk₀⟩
  set k := Nat.find hex
  obtain ⟨hk, hpk⟩ := Nat.find_spec hex
  have hkk : k ≤ k₀ := Nat.find_min' hex ⟨hjk.le, hk₀⟩
  have htel : ∑ j ∈ Ico j₀ k, (p j - p (j + 1)) = p j₀ - p k := sum_Ico_telescope p hk
  have hsum : ∑ j ∈ Ico j₀ k, (p j - p (j + 1)) ≤ D * (s ^ j₀ / (1 - s)) := by
    calc _ ≤ ∑ j ∈ Ico j₀ k, D * s ^ j := by
          refine sum_le_sum fun j hj ↦ ?_
          obtain ⟨h₁, h₂⟩ := mem_Ico.mp hj
          refine h j (h₂.trans_le hkk) (not_lt.mp fun hlt ↦ ?_)
          exact Nat.find_min hex h₂ ⟨h₁, hlt⟩
      _ = D * ∑ j ∈ Ico j₀ k, s ^ j := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hs hs₁) hD
  linarith

theorem sq_expect_le {Ω : Type*} [Fintype Ω] (μ : Weight Ω) (f : Ω → ℝ) :
    μ.expect f ^ 2 ≤ μ.expect fun ω ↦ f ω ^ 2 := by
  set m := μ.expect f
  have h : μ.expect (fun ω ↦ (2 * m) • f ω + -m ^ 2) ≤ μ.expect fun ω ↦ f ω ^ 2 :=
    μ.expect_mono fun ω ↦ by
      rw [smul_eq_mul]
      nlinarith [sq_nonneg (f ω - m)]
  rw [Weight.expect_add, Weight.expect_smul, Weight.expect_const, smul_eq_mul] at h
  linarith

/-! ## The torus -/

variable {d : ℕ} {J : Sym2 (Fin d → ℤ) → ℝ≥0} {F : Finset (Fin d → ℤ)} {q : ℝ} {N : ℕ} [NeZero N]
  {K : Finset (Fin d → ℤ)}

/-- The probability on the torus that a cluster with at least `n` vertices meets the projection of
`K`. -/
def largeProb (J : Sym2 (Fin d → ℤ) → ℝ≥0) (F : Finset (Fin d → ℤ)) (q : ℝ) (hq : 0 < q) (N : ℕ)
    [NeZero N] (K : Finset (Fin d → ℤ)) (n : ℕ) : ℝ :=
  chance (pairLaw (wrap J F N) q hq)
    ((pairNet _).SomeLarge n (tile N K 0 : Finset (Fin d → ZMod N)))

/-- The probability that two distinct large clusters meet the translates `K + x` and `K + y`. -/
def pairProb (J : Sym2 (Fin d → ℤ) → ℝ≥0) (F : Finset (Fin d → ℤ)) (q : ℝ) (hq : 0 < q) (N : ℕ)
    [NeZero N] (K : Finset (Fin d → ℤ)) (n : ℕ) (x y : Fin d → ℤ) : ℝ :=
  chance (pairLaw (wrap J F N) q hq) ((pairNet _).TwoLarge (fun _ ↦ 1) n
    (tile N K x : Finset (Fin d → ZMod N)) (tile N K y : Finset (Fin d → ZMod N)))

theorem someLarge_anti {V E : Type*} [Fintype V] {G : Network V E} {S : Set V} {n m : ℕ}
    (h : n ≤ m) {A : Finset E} (hA : G.SomeLarge m S A) : G.SomeLarge n S A := by
  obtain ⟨x, hx, hl⟩ := hA
  exact ⟨x, hx, large_iff.mpr (h.trans (large_iff.mp hl))⟩

theorem largeProb_anti (hq : 0 < q) : Antitone (largeProb J F q hq N K) := fun _ _ h ↦
  chance_mono _ fun _ ↦ someLarge_anti h

theorem FiniteRange.chance_someLarge (hF : FiniteRange J F) (hq : 0 < q) (n : ℕ)
    (x : Fin d → ℤ) : chance (pairLaw (wrap J F N) q hq)
      ((pairNet _).SomeLarge n (tile N K x : Finset (Fin d → ZMod N))) =
        largeProb J F q hq N K n := by
  have h := tile_add N K 0 x
  rw [zero_add] at h
  rw [h]
  exact chance_someLarge_symm (fun a b ↦ hF.wrap_add a b _) hq n _

/-- (4.2) in the preprint: the bound for translates at distance one is propagated to distance
`2 ^ j`. -/
theorem pairProb_le (hF : FiniteRange J F) (hq : 1 ≤ q) (hq₂ : q < 2) {n : ℕ} (hn : 0 < n)
    (hδ : (1 - largeProb J F q (zero_lt_one.trans_le hq) N K n) ^ (((2 - q) / 500) ^ 2) ≤ 1 / 5)
    {m : ℝ} (hm : ∀ x y : Fin d → ℤ, (∀ i, |x i - y i| ≤ 1) →
      pairProb J F q (zero_lt_one.trans_le hq) N K n x y ≤ m) (j : ℕ) :
    ∀ x y : Fin d → ℤ, (∀ i, |x i - y i| ≤ 2 ^ j) →
      pairProb J F q (zero_lt_one.trans_le hq) N K n x y ≤ (5 / 2) ^ j * m := by
  have hq₀ := zero_lt_one.trans_le hq
  induction j with
  | zero =>
    intro x y h
    rw [pow_zero, one_mul]
    exact hm x y h
  | succ j ih =>
    intro x y h
    let z : Fin d → ℤ := fun i ↦ (x i + y i) / 2
    have hxz : ∀ i, |x i - z i| ≤ 2 ^ j := fun i ↦ by
      have := h i
      rw [pow_succ] at this
      change |x i - (x i + y i) / 2| ≤ 2 ^ j
      rw [abs_le] at this ⊢
      omega
    have hzy : ∀ i, |z i - y i| ≤ 2 ^ j := fun i ↦ by
      have := h i
      rw [pow_succ] at this
      change |(x i + y i) / 2 - y i| ≤ 2 ^ j
      rw [abs_le] at this ⊢
      omega
    have key := (pairNet (Fin d → ZMod N)).chance_twoLarge_le (pairAct_nonneg (wrap J F N)) hq hq₂ hn
      (tile N K x : Finset _) (tile N K y : Finset _) (tile N K z : Finset _)
    have hz := hF.chance_someLarge (K := K) (N := N) hq₀ n z
    have hD : 0 ≤ pairProb J F q hq₀ N K n x y := chance_nonneg _ _
    have key : pairProb J F q hq₀ N K n x y ≤ pairProb J F q hq₀ N K n x y *
        (1 - largeProb J F q hq₀ N K n) ^ (((2 - q) / 500) ^ 2) +
          (pairProb J F q hq₀ N K n x z + pairProb J F q hq₀ N K n z y) := by
      rw [← hz]
      exact key
    have h₁ := ih x z hxz
    have h₂ := ih z y hzy
    have h₃ := mul_le_mul_of_nonneg_left hδ hD
    rw [pow_succ]
    linarith

/-- The cube of side `2 ^ j`. -/
def scaleCube (d j : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Ico 0 (2 ^ j)

theorem card_scaleCube (d j : ℕ) : #(scaleCube d j) = (2 ^ j) ^ d := by
  rw [scaleCube, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Ico]
  congr 1

/-- The largest cluster at `K + x` has at least `7 ^ j` and less than `7 ^ (j + 1)` vertices. -/
def AtScale (N : ℕ) [NeZero N] (K : Finset (Fin d → ℤ)) (j : ℕ) (x : Fin d → ℤ)
    (A : Finset (Sym2 (Fin d → ZMod N))) : Prop :=
  (pairNet _).SomeLarge (7 ^ j) (tile N K x : Finset (Fin d → ZMod N)) A ∧
    ¬ (pairNet _).SomeLarge (7 ^ (j + 1)) (tile N K x : Finset (Fin d → ZMod N)) A

theorem FiniteRange.chance_atScale (hF : FiniteRange J F) (hq : 0 < q) (j : ℕ) (x : Fin d → ℤ) :
    chance (pairLaw (wrap J F N) q hq) (AtScale N K j x) =
      largeProb J F q hq N K (7 ^ j) - largeProb J F q hq N K (7 ^ (j + 1)) := by
  rw [← hF.chance_someLarge hq (7 ^ j) x, ← hF.chance_someLarge hq (7 ^ (j + 1)) x,
    eq_sub_iff_add_eq, chance, chance, chance, ← Weight.expect_add]
  refine congrArg _ (funext fun A ↦ ?_)
  have h := someLarge_anti (G := pairNet _) (S := (tile N K x : Finset (Fin d → ZMod N)))
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j) : 7 ^ j ≤ 7 ^ (j + 1)) (A := A)
  by_cases h₁ : (pairNet _).SomeLarge (7 ^ (j + 1)) (tile N K x : Finset (Fin d → ZMod N)) A
  · simp [AtScale, h₁, h h₁]
  · by_cases h₂ : (pairNet _).SomeLarge (7 ^ j) (tile N K x : Finset (Fin d → ZMod N)) A <;>
      simp [AtScale, h₁, h₂]

/-- The number of translates at a given scale. The first of two such translates either has a
cluster in common with the second, or there are two distinct large clusters. -/
theorem sq_count_le {j : ℕ} (hN : 2 ^ j ≤ N) (A : Finset (Sym2 (Fin d → ZMod N))) :
    (∑ x ∈ scaleCube d j, if AtScale N K j x A then (1 : ℝ) else 0) ^ 2 ≤
      7 ^ (j + 1) * #K * ∑ x ∈ scaleCube d j, (if AtScale N K j x A then (1 : ℝ) else 0) +
        ∑ x ∈ scaleCube d j, ∑ y ∈ scaleCube d j,
          if (pairNet _).TwoLarge (fun _ ↦ 1) (7 ^ j : ℕ) (tile N K x : Finset (Fin d → ZMod N))
            (tile N K y : Finset (Fin d → ZMod N)) A then (1 : ℝ) else 0 := by
  rw [sq, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  have hD : 0 ≤ ∑ y ∈ scaleCube d j, if (pairNet _).TwoLarge (fun _ ↦ 1) (7 ^ j : ℕ)
      (tile N K x : Finset (Fin d → ZMod N)) (tile N K y : Finset (Fin d → ZMod N)) A
        then (1 : ℝ) else 0 := sum_nonneg fun y _ ↦ by split_ifs <;> norm_num
  by_cases hx : AtScale N K j x A
  swap
  · rw [ite_eq_right hx, zero_mul, mul_zero, zero_add]
    exact hD
  rw [ite_eq_left hx, one_mul, mul_one, sum_boole, sum_boole]
  obtain ⟨⟨u, hu, hul⟩, hx⟩ := hx
  set X := (pairNet (Fin d → ZMod N)).cluster A u
  have hX : #X ≤ 7 ^ (j + 1) := by
    by_contra hlt
    exact hx ⟨u, hu, large_iff.mpr (not_le.mp hlt).le⟩
  -- The translates that meet the cluster `X`.
  have hmeet : #{y ∈ scaleCube d j | ∃ w ∈ tile N K y, w ∈ X} ≤ #X * #K := by
    have hinj : Set.InjOn (proj N) (({y ∈ scaleCube d j | ∃ w ∈ tile N K y, w ∈ X} :
        Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
      intro y hy z hz h
      have hy := Fintype.mem_piFinset.mp (mem_filter.mp (mem_coe.mp hy)).1
      have hz := Fintype.mem_piFinset.mp (mem_filter.mp (mem_coe.mp hz)).1
      refine proj_inj h fun i ↦ ?_
      have h₁ := mem_Ico.mp (hy i)
      have h₂ := mem_Ico.mp (hz i)
      have h₃ : (2 : ℤ) ^ j ≤ N := by exact_mod_cast hN
      rw [abs_lt]
      omega
    rw [← card_image_of_injOn hinj]
    refine le_trans (card_le_card fun a ha ↦ ?_) (card_image₂_le (fun w k ↦ w - proj N k) X K)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    obtain ⟨w, hw, hwX⟩ := (mem_filter.mp hy).2
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
    exact mem_image₂.mpr ⟨_, hwX, k, hk, by rw [proj_add, add_sub_cancel_left]⟩
  have hsub : ({y ∈ scaleCube d j | AtScale N K j y A} : Finset (Fin d → ℤ)) ⊆
      {y ∈ scaleCube d j | ∃ w ∈ tile N K y, w ∈ X} ∪ {y ∈ scaleCube d j |
        (pairNet _).TwoLarge (fun _ ↦ 1) (7 ^ j : ℕ) (tile N K x : Finset (Fin d → ZMod N))
          (tile N K y : Finset (Fin d → ZMod N)) A} := by
    intro y hy
    obtain ⟨hyQ, ⟨w, hw, hwl⟩, -⟩ := mem_filter.mp hy
    by_cases hwX : w ∈ X
    · exact mem_union_left _ (mem_filter.mpr ⟨hyQ, w, mem_coe.mp hw, hwX⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hyQ, u, hu, w, hw, hul, hwl,
        fun h ↦ hwX (mem_cluster.mpr h)⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h' : #X * #K ≤ 7 ^ (j + 1) * #K := Nat.mul_le_mul_right _ hX
  have h'' := h.trans (Nat.add_le_add_right (hmeet.trans h') _)
  exact_mod_cast h''

/-- (4.3) in the preprint: the probability that the largest cluster at `K` is at scale `j`. -/
theorem sq_increment_le (hd : 3 ≤ d) (hF : FiniteRange J F) (hq : 1 ≤ q) (hq₂ : q < 2) {j : ℕ}
    (hN : 2 ^ j ≤ N) (hδ : (1 - largeProb J F q (zero_lt_one.trans_le hq) N K (7 ^ j)) ^
      (((2 - q) / 500) ^ 2) ≤ 1 / 5) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ x y : Fin d → ℤ, (∀ i, |x i - y i| ≤ 1) →
      pairProb J F q (zero_lt_one.trans_le hq) N K (7 ^ j) x y ≤ C / √(7 ^ j : ℕ)) :
    (largeProb J F q (zero_lt_one.trans_le hq) N K (7 ^ j) -
      largeProb J F q (zero_lt_one.trans_le hq) N K (7 ^ (j + 1))) ^ 2 ≤
        (7 * #K + C) * (19 / 20) ^ j := by
  have hq₀ := zero_lt_one.trans_le hq
  set μ := pairLaw (wrap J F N) q hq₀
  set a := largeProb J F q hq₀ N K (7 ^ j) - largeProb J F q hq₀ N K (7 ^ (j + 1))
  have ha₀ : 0 ≤ a := sub_nonneg.mpr (largeProb_anti hq₀
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))
  have ha₁ : a ≤ 1 := by
    have h₁ : largeProb J F q hq₀ N K (7 ^ j) ≤ 1 := chance_le_one _ _
    have h₂ : 0 ≤ largeProb J F q hq₀ N K (7 ^ (j + 1)) := chance_nonneg _ _
    linarith
  set Q : ℝ := ((#(scaleCube d j) : ℕ) : ℝ)
  have hQ8 : (8 : ℝ) ^ j ≤ Q := by
    have : 8 ^ j ≤ #(scaleCube d j) := by
      rw [card_scaleCube, ← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by norm_num) hd).trans' (by norm_num)) j
    calc (8 : ℝ) ^ j = ((8 ^ j : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ Q := Nat.cast_le.mpr this
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) hQ8
  let f : Finset (Sym2 (Fin d → ZMod N)) → ℝ := fun A ↦
    ∑ x ∈ scaleCube d j, if AtScale N K j x A then (1 : ℝ) else 0
  have hf : μ.expect f = Q * a := by
    change μ.expect (fun A ↦ ∑ x ∈ scaleCube d j, _) = _
    have hx : ∀ x, μ.expect (fun A ↦ if AtScale N K j x A then (1 : ℝ) else 0) = a := fun x ↦
      hF.chance_atScale hq₀ j x
    rw [expect_sum, sum_congr rfl fun x _ ↦ hx x, sum_const, nsmul_eq_mul]
  set ε : ℝ := (5 / 2) ^ j * (C / √(7 ^ j : ℕ))
  have hpair : ∀ x ∈ scaleCube d j, ∀ y ∈ scaleCube d j,
      pairProb J F q hq₀ N K (7 ^ j) x y ≤ ε := by
    intro x hx y hy
    refine pairProb_le hF hq hq₂ (pow_pos (by norm_num) j) hδ hm j x y fun i ↦ ?_
    have h₁ := mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
    have h₂ := mem_Ico.mp (Fintype.mem_piFinset.mp hy i)
    rw [abs_le]
    omega
  have key : (Q * a) ^ 2 ≤ 7 ^ (j + 1) * #K * (Q * a) + Q * (Q * ε) := by
    rw [← hf]
    refine (sq_expect_le μ f).trans ((μ.expect_mono fun A ↦ sq_count_le hN A).trans ?_)
    have hs : μ.expect (fun A ↦ (7 ^ (j + 1) * #K : ℝ) • f A) = 7 ^ (j + 1) * #K * μ.expect f :=
      μ.expect_smul _ f
    rw [Weight.expect_add]
    refine add_le_add hs.le ?_
    rw [expect_sum]
    calc _ ≤ ∑ _x ∈ scaleCube d j, Q * ε := by
          refine sum_le_sum fun x hx ↦ ?_
          rw [expect_sum]
          calc _ ≤ ∑ _y ∈ scaleCube d j, ε := sum_le_sum fun y hy ↦ hpair x hx y hy
            _ = Q * ε := by rw [sum_const, nsmul_eq_mul]
      _ = Q * (Q * ε) := by rw [sum_const, nsmul_eq_mul]
  have hK : (0 : ℝ) ≤ #K := Nat.cast_nonneg _
  have h₁ : a ^ 2 ≤ 7 * #K * (7 / 8) ^ j + ε := by
    have h7 : (7 : ℝ) ^ (j + 1) * #K * (Q * a) ≤ 7 * #K * (7 / 8) ^ j * Q ^ 2 := by
      have h8 : (7 : ℝ) ^ j = (7 / 8) ^ j * 8 ^ j := by rw [← mul_pow]; norm_num
      calc (7 : ℝ) ^ (j + 1) * #K * (Q * a) ≤ 7 ^ (j + 1) * #K * (Q * 1) := by gcongr
        _ = 7 * #K * (7 / 8) ^ j * (8 ^ j * Q) := by rw [pow_succ, h8]; ring
        _ ≤ 7 * #K * (7 / 8) ^ j * (Q * Q) := by gcongr
        _ = _ := by ring
    have hQ2 : 0 < Q ^ 2 := pow_pos hQ 2
    refine le_of_mul_le_mul_right ?_ hQ2
    nlinarith
  have h₂ : ε ≤ C * (19 / 20) ^ j := by
    have hroot : (50 / 19 : ℝ) ^ j ≤ √(7 ^ j : ℕ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul, mul_comm, pow_mul]
      push_cast
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have h50 : (0 : ℝ) < (50 / 19) ^ j := by positivity
    calc ε ≤ (5 / 2) ^ j * (C / (50 / 19) ^ j) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left hC h50 hroot
      _ = C * ((5 / 2) / (50 / 19)) ^ j := by
          rw [div_pow (5 / 2 : ℝ) (50 / 19)]
          ring
      _ = _ := by norm_num
  have h₃ : (7 / 8 : ℝ) ^ j ≤ (19 / 20) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  calc a ^ 2 ≤ 7 * #K * (7 / 8) ^ j + ε := h₁
    _ ≤ 7 * #K * (19 / 20) ^ j + C * (19 / 20) ^ j := by gcongr
    _ = _ := by ring

/-- **A uniform scale.** If the clusters are finite at the inverse temperature `β`, then the
probability of a cluster with `7 ^ j₀` vertices at `K` is at most `1 - δ / 2` on large tori. Here `δ`
depends only on `q`, and `j₀` does not depend on `β ≥ β₁`. -/
theorem exists_scale (hd : 3 ≤ d) (hF : FiniteRange J F)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (hq₂ : q < 2) : ∃ δ : ℝ, 0 < δ ∧ ∀ {β₁ : ℝ≥0}, 0 < β₁ → ∀ K : Finset (Fin d → ℤ), ∃ j₀ : ℕ,
      ∀ β, β₁ ≤ β → (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ _ : NeZero N,
        largeProb (β • J) F q (zero_lt_one.trans_le hq) N K (7 ^ k) ≤ ε) →
      ∀ᶠ N : ℕ in atTop, ∀ _ : NeZero N,
        largeProb (β • J) F q (zero_lt_one.trans_le hq) N K (7 ^ j₀) ≤ 1 - δ / 2 := by
  have hq₀ := zero_lt_one.trans_le hq
  set κ := ((2 - q) / 500) ^ 2
  have hκ : 0 < κ := pow_pos (by linarith) 2
  set δ : ℝ := (1 / 5) ^ κ⁻¹
  have hδ₀ : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
  have hδ₁ : δ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hκ)
  have hδκ : δ ^ κ = 1 / 5 := Real.rpow_inv_rpow (by norm_num) hκ.ne'
  refine ⟨δ, hδ₀, fun {β₁} hβ₁ K ↦ ?_⟩
  -- The constant for translates at distance one.
  let K' : Finset (Fin d → ℤ) := (K ×ˢ Fintype.piFinset fun _ ↦ Icc (-1 : ℤ) 1).image
    fun p ↦ p.1 + p.2
  obtain ⟨C, hC, hpair⟩ := exists_twoLarge_le hF hconn hq hβ₁ K'
  set D := √(7 * #K + C)
  set s := √(19 / 20 : ℝ)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 19 / 20 := Real.sq_sqrt (by norm_num)
  have hs₁ : s < 1 := by nlinarith
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = 7 * #K + C := Real.sq_sqrt (by positivity)
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one
    (show 0 < δ / 2 * (1 - s) / (D + 1) from div_pos (mul_pos (by linarith) (by linarith))
      (by linarith)) hs₁
  have hj₀ : D * (s ^ j₀ / (1 - s)) ≤ δ / 2 := by
    have h₁ : 0 < 1 - s := by linarith
    rw [lt_div_iff₀ (by linarith)] at hj₀
    rw [← mul_div_assoc, div_le_iff₀ h₁]
    nlinarith [pow_nonneg hs₀ j₀]
  refine ⟨j₀, fun β hβ hdec ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hdec ((1 - δ) / 2) (by linarith)
  filter_upwards [hk₀, eventually_ge_atTop (2 ^ k₀)] with N hN hN' _
  refine le_of_increments (p := fun j ↦ largeProb (β • J) F q hq₀ N K (7 ^ j)) (k₀ := k₀)
    (fun i j h ↦ largeProb_anti hq₀ (Nat.pow_le_pow_right (by norm_num) h)) hD hs₀ hs₁ hj₀ hδ₀.le
    (by linarith [hN inferInstance]) fun j hj hp ↦ ?_
  have hp₁ : largeProb (β • J) F q hq₀ N K (7 ^ j) ≤ 1 := chance_le_one _ _
  have hinc := sq_increment_le hd (hF.smul β) hq hq₂ (K := K)
    ((Nat.pow_le_pow_right (by norm_num) hj.le).trans hN') ?_ hC fun x y hxy ↦ ?_
  · have h₁ : (D * s ^ j) ^ 2 = (7 * #K + C) * (19 / 20) ^ j := by
      rw [mul_pow, hD2, ← pow_mul, mul_comm j, pow_mul, hs2]
    rw [← h₁] at hinc
    exact le_of_sq_le_sq hinc (mul_nonneg hD (pow_nonneg hs₀ j))
  · rw [← hδκ]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hκ.le
  · refine le_trans (chance_mono _ fun A ⟨a, ha, b, hb, h⟩ ↦ ?_)
      (hpair β hβ N (7 ^ j) (pow_pos (by norm_num) j) x)
    refine ⟨a, ?_, b, ?_, h⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp (mem_coe.mp ha)
      refine mem_coe.mpr (mem_image.mpr ⟨k + 0, mem_image.mpr ⟨(k, 0), mem_product.mpr ⟨hk,
        Fintype.mem_piFinset.mpr fun i ↦ mem_Icc.mpr ⟨by simp, by simp⟩⟩, rfl⟩, by rw [add_zero]⟩)
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp (mem_coe.mp hb)
      refine mem_coe.mpr (mem_image.mpr ⟨k + (y - x), mem_image.mpr ⟨(k, y - x),
        mem_product.mpr ⟨hk, Fintype.mem_piFinset.mpr fun i ↦ mem_Icc.mpr ?_⟩, rfl⟩, ?_⟩)
      · have := abs_le.mp (hxy i)
        change -1 ≤ y i - x i ∧ y i - x i ≤ 1
        omega
      · rw [add_assoc, sub_add_cancel]

end StatMech.Network
