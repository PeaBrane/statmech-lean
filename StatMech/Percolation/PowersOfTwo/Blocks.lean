module

public import StatMech.Percolation.CriticalDensity.InterfaceBasic
public import StatMech.Percolation.CriticalDensity.ThresholdBlocks
public import StatMech.Percolation.PowersOfTwo.TwoClusters

/-!
# Blocks and their losses

A block is an interval of `2^S` points. It is made of copies of a first block of `2^s` points, and
in each copy some marked points are chosen. A marked point is rich if its cluster in a small window
has at least `n` points. The loss of a block is the least number of rich marked points that a
cluster of the block leaves out. This file has the definitions, the invariance under translations
and the independence of different blocks.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
open StatMech.Network (openBonds)
namespace StatMech.Excess

/-- The cluster of `x` inside `{x - R, …, x + R}` has at least `n` points. In the paper this is
`χ(x) = 1`, with `R = L / 4` and `n = n₁`. -/
def Rich (R n : ℕ) (x : ℤ) : Set (Config 1) :=
  {ω | n ≤ size (interval (2 * R + 1)) (openBonds (see (x - R) (2 * R + 1) ω)) (center R)}

/-- The points of `{a + 1, …, a + D}` that are multiples of `Q`, are rich, and do not lie in the
cluster of `t` inside `{1, …, N}`. The point `i : Fin N` stands for `i + 1`. -/
def missed (N Q R n a D : ℕ) (ω : Config 1) (t : Fin N) : Finset (Fin N) :=
  {i | a ≤ (i : ℕ) ∧ (i : ℕ) < a + D ∧ Q ∣ (i : ℕ) + 1 ∧ ω ∈ Rich R n ((i : ℕ) + 1) ∧
    ¬(interval N).Linked (openBonds (see 1 N ω)) t i}

namespace Renorm
open TwoClusters (seenFrom)

variable {β : Type*} {M M' R n c d : ℕ} {ω ω' : Config 1}

/-! ### Translations -/

theorem see_seenFrom (a : ℤ) (N c : ℕ) (ω : Config 1) :
    see a N (seenFrom c ω) = see (a + c) N ω := by
  funext e
  simp only [see, linePair, seenFrom, Sym2.map_mk]
  refine congrArg ω (congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_) <;>
  · funext i
    simp only [point, Pi.add_apply]
    ring

theorem seenFrom_seenFrom (c d : ℕ) (ω : Config 1) :
    seenFrom c (seenFrom d ω) = seenFrom (c + d) ω := by
  funext e
  simp only [seenFrom, Sym2.map_map]
  refine congrArg (fun f ↦ ω (e.map f)) (funext fun x ↦ funext fun i ↦ ?_)
  simp only [Function.comp, point, Pi.add_apply]
  push_cast
  ring

theorem measurable_seenFrom (c : ℕ) : Measurable (seenFrom c) := by
  unfold seenFrom
  fun_prop

theorem map_seenFrom (K : ℕ → ℝ≥0) (c : ℕ) : (lineLaw K).map (seenFrom c) = lineLaw K := by
  refine (law_map_comp (Sym2.map.injective (add_left_injective (point c))) _).trans ?_
  unfold lineLaw
  congr 1
  funext e
  induction e using Sym2.ind with
  | _ x y => simp [pairRate_mk]

theorem real_seenFrom (K : ℕ → ℝ≥0) (c : ℕ) {A : Set (Config 1)} (hA : MeasurableSet A) :
    (lineLaw K).real {ω | seenFrom c ω ∈ A} = (lineLaw K).real A := by
  conv_rhs => rw [← map_seenFrom K c, map_measureReal_apply (measurable_seenFrom c) hA]
  rfl

theorem integral_seenFrom (K : ℕ → ℝ≥0) (c : ℕ) {f : Config 1 → ℝ} (hf : Measurable f) :
    ∫ ω, f (seenFrom c ω) ∂lineLaw K = ∫ ω, f ω ∂lineLaw K := by
  conv_rhs => rw [← map_seenFrom K c]
  exact (integral_map (measurable_seenFrom c).aemeasurable hf.aestronglyMeasurable).symm

theorem seenFrom_mem_rich {x : ℤ} : seenFrom c ω ∈ Rich R n x ↔ ω ∈ Rich R n (x + c) := by
  simp only [Rich, Set.mem_ofPred_eq, see_seenFrom]
  rw [sub_add_eq_add_sub]

theorem measurableSet_rich (R n : ℕ) (x : ℤ) : MeasurableSet (Rich R n x) :=
  Interface.measurableSet_see _ _ fun ξ ↦
    n ≤ size (interval (2 * R + 1)) (openBonds ξ) (center R)

theorem real_rich (K : ℕ → ℝ≥0) (R n : ℕ) (x : ℤ) :
    (lineLaw K).real (Rich R n x) = (lineLaw K).real (Rich R n 0) :=
  Interface.lineLaw_see_eq K _ _ _ fun ξ ↦
    n ≤ size (interval (2 * R + 1)) (openBonds ξ) (center R)

/-! ### Functions of the pairs inside a block -/

/-- `f` depends only on the pairs inside `{1, …, M}`. -/
def Local (M : ℕ) (f : Config 1 → β) : Prop := ∀ ω ω', see 1 M ω = see 1 M ω' → f ω = f ω'

/-- A configuration with given bits inside `{1, …, M}`. -/
def fill (M : ℕ) (ξ : IntervalEdge M → Bool) : Config 1 :=
  Function.extend (linePair 1 M) ξ fun _ ↦ false

theorem see_fill (ξ : IntervalEdge M → Bool) : see 1 M (fill M ξ) = ξ :=
  funext fun e ↦ (linePair_injective 1 M).extend_apply ξ (fun _ ↦ false) e

variable {f : Config 1 → β}

theorem Local.eq_fill (h : Local M f) (ω : Config 1) : f ω = f (fill M (see 1 M ω)) :=
  h _ _ (see_fill _).symm

theorem Local.measurable [MeasurableSpace β] (h : Local M f) : Measurable f := by
  have h' : f = (fun ξ ↦ f (fill M ξ)) ∘ see 1 M := funext h.eq_fill
  rw [h']
  exact (Measurable.of_discrete).comp (measurable_see 1 M)

/-- The copies of a function of one block in the blocks of a partition are independent. -/
theorem Local.iIndepFun [MeasurableSpace β] (K : ℕ → ℝ≥0) (h : Local M f) :
    iIndepFun (fun (v : ℕ) ω ↦ f (seenFrom (v * M) ω)) (lineLaw K) := by
  let T : ℕ → Set (Pair 1) := fun v ↦ Set.range (linePair (1 + (v * M : ℕ)) M)
  have hT : Pairwise (Function.onFun Disjoint T) := fun v w hvw ↦ by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨e, rfl⟩ ⟨e', he⟩
    refine Interface.linePair_ne ?_ e e' he.symm
    rcases lt_or_gt_of_ne hvw with hlt | hlt
    · have := Nat.mul_le_mul_right M hlt
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right M hlt
      rw [Nat.succ_mul] at this
      omega
  have h₁ := ThresholdBlocks.iIndepFun_restrict (fun e ↦ openProb (pairRate K e)) hT
  let g (v : ℕ) (ξ : T v → Bool) : β := f (fill M fun e ↦ ξ ⟨_, Set.mem_range_self e⟩)
  have hg (v : ℕ) : Measurable (g v) := by
    have : g v = (fun ξ ↦ f (fill M ξ)) ∘ fun (ξ : T v → Bool) (e : IntervalEdge M) ↦
      ξ ⟨linePair (1 + (v * M : ℕ)) M e, Set.mem_range_self e⟩ := rfl
    rw [this]
    exact (Measurable.of_discrete).comp (by fun_prop)
  have h₂ := h₁.comp g hg
  unfold lineLaw
  convert h₂ using 2 with v
  funext ω
  rw [h.eq_fill, see_seenFrom]
  rfl

/-! ### Links inside a block -/

/-- The points `i + 1` and `j + 1` lie in the same cluster of `{1, …, M}`. -/
def Joined (M : ℕ) (ω : Config 1) (i j : ℕ) : Prop :=
  ∃ (hi : i < M) (hj : j < M), (interval M).Linked (openBonds (see 1 M ω)) ⟨i, hi⟩ ⟨j, hj⟩

variable {i j k : ℕ}

theorem Joined.refl (hi : i < M) : Joined M ω i i := ⟨hi, hi, rfl⟩

theorem Joined.symm (h : Joined M ω i j) : Joined M ω j i := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem Joined.trans (h : Joined M ω i j) (h' : Joined M ω j k) : Joined M ω i k :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

theorem local_joined (M i j : ℕ) : Local M fun ω ↦ Joined M ω i j := fun ω ω' h ↦ by
  simp only [Joined, h]

theorem pull_see (h : c + M ≤ M') (ω : Config 1) :
    pull c h (see 1 M' ω) = see 1 M (seenFrom c ω) := by
  rw [see_seenFrom]
  funext e
  have hz (i : ℕ) : (1 : ℤ) + ((i + c : ℕ) : ℤ) = 1 + c + (i : ℤ) := by omega
  exact congrArg ω (congrArg₂ (fun x y ↦ s(point x, point y)) (hz _) (hz _))

/-- Links inside a block are links inside every larger block. -/
theorem Joined.shift (h : c + M ≤ M') (hij : Joined M (seenFrom c ω) i j) :
    Joined M' ω (i + c) (j + c) := by
  obtain ⟨hi, hj, hl⟩ := hij
  rw [← pull_see h] at hl
  exact ⟨by omega, by omega, linked_pull hl⟩

theorem joined_of_open (hij : i < j) (hj : j < M)
    (h : ω s(point (1 + (i : ℕ)), point (1 + (j : ℕ))) = true) : Joined M ω i j :=
  ⟨hij.trans hj, hj, (interval M).edge_linked _
    (e := ⟨(⟨i, hij.trans hj⟩, ⟨j, hj⟩), hij⟩) (mem_filter.mpr ⟨mem_univ _, h⟩)⟩

/-- A window inside a block is seen by the block. -/
theorem local_rich {x : ℕ} (h₁ : R ≤ x) (h₂ : x + R < M) :
    Local M fun ω ↦ ω ∈ Rich R n ((x : ℤ) + 1) := fun ω ω' h ↦ by
  have hs (ω : Config 1) : see ((x : ℤ) + 1 - R) (2 * R + 1) ω =
      pull (x - R) (by omega : x - R + (2 * R + 1) ≤ M) (see 1 M ω) := by
    funext e
    have hz (i : ℕ) : (1 : ℤ) + ((i + (x - R) : ℕ) : ℤ) = (x : ℤ) + 1 - R + (i : ℤ) := by omega
    exact (congrArg ω (congrArg₂ (fun x y ↦ s(point x, point y)) (hz _) (hz _))).symm
  simp only [Rich, Set.mem_ofPred_eq, hs, h]

/-! ### Marked points and losses -/

/-- The data of the first block: `{1, …, 2^s}` with the interval `{a + 1, …, a + 2^e}` in it, the
spacing `2^q` of the marked points, the half-width `R` of the windows and the size `n`. -/
structure Base where
  (s q R n a e : ℕ)
  hq : q ≤ e
  hl : R ≤ a
  hr : a + 2 ^ e + R ≤ 2 ^ s

namespace Base

variable (B : Base) {S r x t v : ℕ}

theorem window_lt : 2 * B.R + 1 ≤ 2 ^ B.s := by
  have := B.hl
  have := B.hr
  have := Nat.one_le_two_pow (n := B.e)
  omega

/-- The marked points `x + 1` of a block of `2^S` points. -/
def pts (S : ℕ) : Finset ℕ := {x ∈ range (2 ^ S) |
  B.a ≤ x % 2 ^ B.s ∧ x % 2 ^ B.s < B.a + 2 ^ B.e ∧ 2 ^ B.q ∣ x + 1}

theorem mem_pts : x ∈ B.pts S ↔
    x < 2 ^ S ∧ B.a ≤ x % 2 ^ B.s ∧ x % 2 ^ B.s < B.a + 2 ^ B.e ∧ 2 ^ B.q ∣ x + 1 := by
  rw [pts, mem_filter, mem_range]

theorem q_le_s : B.q ≤ B.s := by
  refine B.hq.trans ((Nat.pow_le_pow_iff_right one_lt_two).mp ?_)
  have := B.hr
  omega

/-- The windows of the marked points lie in the block. -/
theorem window_mem (hS : B.s ≤ S) (hx : x ∈ B.pts S) : B.R ≤ x ∧ x + B.R < 2 ^ S := by
  obtain ⟨h₁, h₂, h₃, -⟩ := B.mem_pts.mp hx
  have hl := B.hl
  have hr := B.hr
  refine ⟨(hl.trans h₂).trans (Nat.mod_le _ _), ?_⟩
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 hS
  have hd := Nat.div_add_mod x (2 ^ B.s)
  have hlt : x / 2 ^ B.s < k := Nat.div_lt_of_lt_mul (by rwa [← hk])
  have := Nat.mul_le_mul_left (2 ^ B.s) hlt
  rw [Nat.mul_succ] at this
  omega

theorem add_mem_pts (hS : B.s ≤ S) (hv : v < 2 ^ r) (hx : x ∈ B.pts S) :
    x + v * 2 ^ S ∈ B.pts (S + r) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := B.mem_pts.mp hx
  have hd : 2 ^ B.s ∣ v * 2 ^ S := (Nat.pow_dvd_pow 2 hS).mul_left v
  have hm : (x + v * 2 ^ S) % 2 ^ B.s = x % 2 ^ B.s := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, Nat.add_mul_mod_self_left]
  refine B.mem_pts.mpr ⟨?_, by rwa [hm], by rwa [hm], ?_⟩
  · have := Nat.mul_le_mul_right (2 ^ S) hv
    rw [Nat.succ_mul] at this
    rw [pow_add, mul_comm (2 ^ S)]
    omega
  · rw [add_right_comm]
    exact h₄.add ((Nat.pow_dvd_pow 2 B.q_le_s).trans hd)

/-- The marked points of a large block are those of its parts. -/
theorem pts_add (hS : B.s ≤ S) (r : ℕ) : B.pts (S + r) =
    (range (2 ^ r) ×ˢ B.pts S).image fun p ↦ p.2 + p.1 * 2 ^ S := by
  ext y
  simp only [mem_image, mem_product, mem_range, Prod.exists]
  constructor
  · intro hy
    obtain ⟨h₁, h₂, h₃, h₄⟩ := B.mem_pts.mp hy
    have hd : 2 ^ B.s ∣ 2 ^ S := Nat.pow_dvd_pow 2 hS
    have he : y % 2 ^ S + y / 2 ^ S * 2 ^ S = y := by
      rw [mul_comm]
      exact Nat.mod_add_div y _
    refine ⟨y / 2 ^ S, y % 2 ^ S, ⟨Nat.div_lt_of_lt_mul (by rwa [← pow_add]),
      B.mem_pts.mpr ⟨Nat.mod_lt _ (by positivity), ?_, ?_, ?_⟩⟩, he⟩
    · rwa [Nat.mod_mod_of_dvd _ hd]
    · rwa [Nat.mod_mod_of_dvd _ hd]
    · have h₅ : 2 ^ B.q ∣ y / 2 ^ S * 2 ^ S :=
        ((Nat.pow_dvd_pow 2 B.q_le_s).trans hd).mul_left _
      rw [← he, add_right_comm] at h₄
      exact (Nat.dvd_add_left h₅).mp h₄
  · rintro ⟨v, x, ⟨hv, hx⟩, rfl⟩
    exact B.add_mem_pts hS hv hx

theorem part_injOn (r : ℕ) : Set.InjOn (fun p : ℕ × ℕ ↦ p.2 + p.1 * 2 ^ S)
    (range (2 ^ r) ×ˢ B.pts S : Finset (ℕ × ℕ)) := by
  rintro ⟨v, x⟩ h ⟨w, y⟩ h' he
  have hx := (B.mem_pts.mp (mem_product.mp h).2).1
  have hy := (B.mem_pts.mp (mem_product.mp h').2).1
  simp only at he hx hy
  have h₁ := congrArg (· % 2 ^ S) he
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h₁
  subst h₁
  have := Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_left_cancel he)
  rw [this]

theorem card_pts_add (hS : B.s ≤ S) (r : ℕ) : #(B.pts (S + r)) = 2 ^ r * #(B.pts S) := by
  rw [B.pts_add hS, card_image_of_injOn (B.part_injOn r), card_product, card_range]

theorem le_card_pts_base : 2 ^ (B.e - B.q) ≤ #(B.pts B.s) := by
  have hQ : 0 < 2 ^ B.q := by positivity
  have hm := Nat.div_add_mod B.a (2 ^ B.q)
  have hlt := Nat.mod_lt B.a hQ
  have he : 2 ^ B.e = 2 ^ B.q * 2 ^ (B.e - B.q) := by rw [← pow_add, Nat.add_sub_cancel' B.hq]
  have hr := B.hr
  refine (card_range _).symm.le.trans (card_le_card_of_injOn
    (fun u ↦ 2 ^ B.q * (B.a / 2 ^ B.q) + 2 ^ B.q * u + (2 ^ B.q - 1)) (fun u hu ↦ ?_)
    fun u _ w _ h ↦ ?_)
  · beta_reduce
    have hu' := Nat.mul_le_mul_left (2 ^ B.q) (mem_range.mp hu)
    rw [Nat.mul_succ] at hu'
    have hlt' : 2 ^ B.q * (B.a / 2 ^ B.q) + 2 ^ B.q * u + (2 ^ B.q - 1) < 2 ^ B.s := by omega
    refine B.mem_pts.mpr ⟨hlt', ?_, ?_, ?_⟩
    · rw [Nat.mod_eq_of_lt hlt']
      omega
    · rw [Nat.mod_eq_of_lt hlt']
      omega
    · refine ⟨B.a / 2 ^ B.q + u + 1, ?_⟩
      rw [mul_add, mul_add]
      omega
  · simp only at h
    exact Nat.eq_of_mul_eq_mul_left hQ (by omega)

theorem le_card_pts (hS : B.s ≤ S) : 2 ^ (S - B.s) * 2 ^ (B.e - B.q) ≤ #(B.pts S) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hS
  rw [B.card_pts_add le_rfl, Nat.add_sub_cancel_left]
  exact Nat.mul_le_mul_left _ B.le_card_pts_base

theorem card_pts_pos (hS : B.s ≤ S) : 0 < #(B.pts S) :=
  (by positivity : 0 < 2 ^ (S - B.s) * 2 ^ (B.e - B.q)).trans_le (B.le_card_pts hS)

/-- The number of rich marked points of a block outside the cluster of `t + 1`. -/
def lost (S : ℕ) (ω : Config 1) (t : ℕ) : ℕ :=
  #((B.pts S).filter fun x : ℕ ↦ ω ∈ Rich B.R B.n (x + 1) ∧ ¬Joined (2 ^ S) ω t x)

/-- The least number of rich marked points outside a cluster of the block. -/
def loss (S : ℕ) (ω : Config 1) : ℕ := ⨅ t : Fin (2 ^ S), B.lost S ω t

/-- A point of a cluster that attains the loss. -/
def top (S : ℕ) (ω : Config 1) : ℕ :=
  Classical.epsilon fun t ↦ t < 2 ^ S ∧ B.lost S ω t = B.loss S ω

theorem top_spec (S : ℕ) (ω : Config 1) :
    B.top S ω < 2 ^ S ∧ B.lost S ω (B.top S ω) = B.loss S ω := by
  have : Nonempty (Fin (2 ^ S)) := ⟨⟨0, by positivity⟩⟩
  refine Classical.epsilon_spec (p := fun t ↦ t < 2 ^ S ∧ B.lost S ω t = B.loss S ω) ?_
  obtain ⟨t, ht⟩ := Nat.sInf_mem (Set.range_nonempty fun t : Fin (2 ^ S) ↦ B.lost S ω t)
  exact ⟨t, t.2, ht⟩

theorem loss_le (ht : t < 2 ^ S) (ω : Config 1) : B.loss S ω ≤ B.lost S ω t :=
  Nat.sInf_le ⟨⟨t, ht⟩, rfl⟩

theorem loss_le_card (S : ℕ) (ω : Config 1) : B.loss S ω ≤ #(B.pts S) :=
  (B.top_spec S ω).2.symm.le.trans (card_filter_le _ _)

theorem local_lost (hS : B.s ≤ S) (t : ℕ) : Local (2 ^ S) fun ω ↦ B.lost S ω t :=
  fun ω ω' h ↦ by
    refine congrArg card (filter_congr fun x hx ↦ ?_)
    have hw := B.window_mem hS hx
    exact and_congr (iff_of_eq (local_rich hw.1 hw.2 ω ω' h))
      (not_congr (iff_of_eq (local_joined _ t x ω ω' h)))

theorem local_loss (hS : B.s ≤ S) : Local (2 ^ S) (B.loss S) := fun ω ω' h ↦
  iInf_congr fun t ↦ B.local_lost hS t ω ω' h

theorem local_top (hS : B.s ≤ S) : Local (2 ^ S) (B.top S) := fun ω ω' h ↦ by
  unfold top
  have h' (t : ℕ) : B.lost S ω t = B.lost S ω' t := B.local_lost hS t ω ω' h
  simp only [B.local_loss hS ω ω' h, h']

/-- The loss of the first block is at most the number of points that some cluster misses. -/
theorem loss_le_missed (ω : Config 1) (t : Fin (2 ^ B.s)) :
    B.loss B.s ω ≤ #(missed (2 ^ B.s) (2 ^ B.q) B.R B.n B.a (2 ^ B.e) ω t) := by
  refine (B.loss_le t.2 ω).trans ?_
  rw [← card_map Fin.valEmbedding]
  refine card_le_card fun x hx ↦ ?_
  obtain ⟨hp, hR, hj⟩ := mem_filter.mp hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := B.mem_pts.mp hp
  rw [Nat.mod_eq_of_lt h₁] at h₂ h₃
  exact mem_map.mpr ⟨⟨x, h₁⟩, mem_filter.mpr ⟨mem_univ _, h₂, h₃, h₄, hR,
    fun h ↦ hj ⟨t.2, h₁, h⟩⟩, rfl⟩

end Base
end Renorm
end StatMech.Excess
