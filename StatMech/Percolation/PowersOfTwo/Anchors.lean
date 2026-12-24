module

public import StatMech.Percolation.PowersOfTwo.Majority
public import StatMech.Percolation.PowersOfTwo.OneDistance

/-!
# Sets of points with an anchor

Percolation on the line with open pairs of integers, seen inside `{1, …, N}`. An anchor of a finite
set `S` of points is a point whose cluster on the line has at least `M` points and whose cluster
inside `{1, …, N}` contains all but at most `b` rich points of `S`. Let sets `S_y` with anchors be
indexed by the points `y` of a cube, so that a change of one digit is a translation. If the anchors
of two neighbours lie in different clusters, then there are few rich pairs, or many split pairs. So
the union of the sets has an anchor, up to an error in probability.

* `Good`: the event that there is an anchor.
* `real_unrelated_le`: two translates whose anchors lie in different clusters.
* `real_not_good_le`: the union of the sets.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
namespace StatMech.Excess.Anchors
open Renorm (Joined)
open CubeSplit (toggle)
open Majority

variable {K : ℕ → ℝ≥0} {N R n M d t x r : ℕ} {S S' T : Finset ℕ} {a b δ σ : ℝ} {ω : Config 1}

/-- The rich points of `S` outside the cluster of `t + 1` inside `{1, …, N}`. -/
def out (N R n : ℕ) (S : Finset ℕ) (ω : Config 1) (t : ℕ) : Finset ℕ :=
  {x ∈ S | ω ∈ Rich R n x ∧ ¬Joined N ω t (x - 1)}

/-- `1 + t` is an anchor of `S`. -/
def Main (N R n M : ℕ) (S : Finset ℕ) (b : ℝ) (ω : Config 1) (t : ℕ) : Prop :=
  t < N ∧ (M : ℕ∞) ≤ (cluster ω (point (1 + (t : ℤ)))).encard ∧ (#(out N R n S ω t) : ℝ) ≤ b

/-- `S` has an anchor. -/
def Good (N R n M : ℕ) (S : Finset ℕ) (b : ℝ) : Set (Config 1) := {ω | ∃ t, Main N R n M S b ω t}

/-- An anchor of `S`, if there is one. -/
def anchor (N R n M : ℕ) (S : Finset ℕ) (b : ℝ) (ω : Config 1) : ℕ :=
  Classical.epsilon (Main N R n M S b ω)

theorem main_anchor (h : ω ∈ Good N R n M S b) : Main N R n M S b ω (anchor N R n M S b ω) :=
  Classical.epsilon_spec h

/-- The points `x` of `S` for which `x` and `x + d` are rich. -/
def pairs (R n : ℕ) (S : Finset ℕ) (d : ℕ) (ω : Config 1) : Finset ℕ :=
  {x ∈ S | ω ∈ Rich R n x ∧ ω ∈ Rich R n (x + d)}

theorem cluster_eq (hx : 1 ≤ x) (h : Joined N ω t (x - 1)) :
    cluster ω (point (1 + (t : ℤ))) = cluster ω (point x) := by
  obtain ⟨ht, hx', hl⟩ := h
  have hc : Connected ω (point (1 + (t : ℤ))) (point x) := by
    have := connected_of_linked hl
    rwa [show (1 : ℤ) + ((x - 1 : ℕ) : ℤ) = x by omega] at this
  ext z
  exact ⟨fun hz ↦ (connected_symm hc).trans hz, fun hz ↦ hc.trans hz⟩

/-- If the anchors of a set and of its translate lie in different clusters, then almost all of its
rich pairs are split. -/
theorem card_pairs_le (hS : ∀ x ∈ S, 1 ≤ x) (hd : ∀ x ∈ S, x + d ∈ S')
    (h : ω ∈ Good N R n M S b) (h' : ω ∈ Good N R n M S' b)
    (hno : ¬Joined N ω (anchor N R n M S b ω) (anchor N R n M S' b ω)) :
    (#(pairs R n S d ω) : ℝ) ≤ 2 * b + #{x ∈ S | ω ∈ Split N R n M d x} := by
  obtain ⟨-, ht, hb⟩ := main_anchor h
  obtain ⟨-, ht', hb'⟩ := main_anchor h'
  set t := anchor N R n M S b ω
  set t' := anchor N R n M S' b ω
  have hsub : pairs R n S d ω ⊆ (out N R n S ω t ∪ {x ∈ S | x + d ∈ out N R n S' ω t'}) ∪
      {x ∈ S | ω ∈ Split N R n M d x} := by
    intro x hx
    obtain ⟨hxS, h₁, h₂⟩ := mem_filter.mp hx
    have hx₁ := hS x hxS
    have hc : ((x + d : ℕ) : ℤ) = (x : ℤ) + d := by push_cast; rfl
    by_cases h₃ : Joined N ω t (x - 1)
    swap
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hxS, h₁, h₃⟩))
    by_cases h₄ : Joined N ω t' (x + d - 1)
    swap
    · refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hxS,
        mem_filter.mpr ⟨hd x hxS, ?_, h₄⟩⟩))
      rw [hc]
      exact h₂
    refine mem_union_right _ (mem_filter.mpr ⟨hxS, ⟨h₁, fun hD ↦ ?_⟩, ⟨h₂, fun hD ↦ ?_⟩,
      fun hj ↦ hno (h₃.trans (hj.trans h₄.symm))⟩)
    · rw [cluster_eq hx₁ h₃] at ht
      exact hD.2.not_ge ht
    · rw [cluster_eq (by omega) h₄, hc] at ht'
      exact hD.2.not_ge ht'
  have hcard : #{x ∈ S | x + d ∈ out N R n S' ω t'} ≤ #(out N R n S' ω t') :=
    card_le_card_of_injOn (· + d) (fun x hx ↦ (mem_filter.mp hx).2)
      fun x _ y _ h ↦ Nat.add_right_cancel h
  have h₅ := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left hcard _)) _))
  have h₆ : (#(pairs R n S d ω) : ℝ) ≤ #(out N R n S ω t) + #(out N R n S' ω t') +
      #{x ∈ S | ω ∈ Split N R n M d x} := by exact_mod_cast h₅
  linarith

/-- Two translates whose anchors lie in different clusters. -/
theorem real_unrelated_le (K : ℕ → ℝ≥0) (hS : ∀ x ∈ S, 1 ≤ x) (hd : ∀ x ∈ S, x + d ∈ S')
    (ha : 0 < a) : (lineLaw K).real {ω | ω ∈ Good N R n M S b ∧ ω ∈ Good N R n M S' b ∧
        ¬Joined N ω (anchor N R n M S b ω) (anchor N R n M S' b ω)} ≤
      (lineLaw K).real {ω | (#(pairs R n S d ω) : ℝ) ≤ 2 * b + a} +
        (∑ x ∈ S, (lineLaw K).real (Split N R n M d x)) / a := by
  refine le_trans (measureReal_mono fun ω hω ↦ ?_) ((measureReal_union_le _ _).trans
    (add_le_add_right (real_many_le (lineLaw K) S (Split N R n M d) ha) _))
  obtain ⟨h, h', hno⟩ := hω
  have hp := card_pairs_le hS hd h h' hno
  by_cases h₁ : a ≤ #{x ∈ S | ω ∈ Split N R n M d x}
  · exact .inr h₁
  · refine .inl ?_
    change (#(pairs R n S d ω) : ℝ) ≤ 2 * b + a
    linarith [not_le.mp h₁]

/-- **The union of the sets.** -/
theorem real_not_good_le (K : ℕ → ℝ≥0) (hr : 0 < r) (hδ : 0 < δ) (hδ' : 4 * δ < 1)
    {S : (Fin r → Bool) → Finset ℕ} {d : Fin r → ℕ} (hS : ∀ y, ∀ x ∈ S y, 1 ≤ x)
    (hd : ∀ y i, y i = false → ∀ x ∈ S y, x + d i ∈ S (toggle y i)) (hT : T ⊆ univ.biUnion S)
    (hσ : ∀ y, (#(S y) : ℝ) ≤ σ) (hb : 0 ≤ b) (ha : 0 < a) :
    (lineLaw K).real (Good N R n M T (2 * (δ * 2 ^ r) * σ + 2 ^ r * b))ᶜ ≤
      4 * √r / (δ * 2 ^ r) * (∑ y, (lineLaw K).real (Good N R n M (S y) b)ᶜ +
        ∑ e : (Fin r → Bool) × Fin r, if e.1 e.2 = false then
          (lineLaw K).real {ω | (#(pairs R n (S e.1) (d e.2) ω) : ℝ) ≤ 2 * b + a} +
            (∑ x ∈ S e.1, (lineLaw K).real (Split N R n M (d e.2) x)) / a else 0) := by
  have hσ₀ : 0 ≤ σ := (Nat.cast_nonneg _).trans (hσ fun _ ↦ false)
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((real_no_majority_le (lineLaw K) hr
    (Good := fun y ↦ Good N R n M (S y) b)
    (r := fun ω y y' ↦ Joined N ω (anchor N R n M (S y) b ω) (anchor N R n M (S y') b ω))
    (fun ω y hy ↦ .refl (main_anchor hy).1) (fun _ _ _ h ↦ h.symm) (fun _ _ _ _ h h' ↦ h.trans h')
    hδ hδ').trans (mul_le_mul_of_nonneg_left (add_le_add_right (sum_le_sum fun e _ ↦ ?_) _)
      (by positivity)))
  · rintro ⟨y, hy, hcard⟩
    obtain ⟨h₁, h₂, -⟩ := main_anchor hy
    refine hω ⟨_, h₁, h₂, ?_⟩
    set t := anchor N R n M (S y) b ω with ht
    have hsub : out N R n T ω t ⊆ univ.biUnion fun y' ↦ out N R n (S y') ω t := fun x hx ↦ by
      obtain ⟨hxT, hx'⟩ := mem_filter.mp hx
      obtain ⟨y', hy', hxS⟩ := mem_biUnion.mp (hT hxT)
      exact mem_biUnion.mpr ⟨y', hy', mem_filter.mpr ⟨hxS, hx'⟩⟩
    obtain ⟨P, hP⟩ : ∃ P : (Fin r → Bool) → Prop, ∀ y', P y' ↔
        (ω ∈ Good N R n M (S y') b ∧ Joined N ω t (anchor N R n M (S y') b ω)) :=
      ⟨_, fun _ ↦ Iff.rfl⟩
    have hy' (y' : Fin r → Bool) :
        (#(out N R n (S y') ω t) : ℝ) ≤ b + if ¬P y' then σ else 0 := by
      by_cases h : P y'
      · have h := (hP y').mp h
        rw [ite_eq_right (not_not.mpr ((hP y').mpr h)), add_zero]
        refine le_trans (Nat.cast_le.mpr (card_le_card fun x hx ↦ ?_)) (main_anchor h.1).2.2
        obtain ⟨hxS, hR, hj⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hxS, hR, fun hj' ↦ hj (h.2.trans hj')⟩
      · rw [ite_eq_left h]
        have hle : out N R n (S y') ω t ⊆ S y' := filter_subset _ _
        have := (Nat.cast_le (α := ℝ).mpr (card_le_card hle)).trans (hσ y')
        linarith
    have hcard' : (#{y' | ¬P y'} : ℝ) ≤ 2 * (δ * 2 ^ r) := by
      refine le_of_eq_of_le (congrArg (fun S : Finset _ ↦ (#S : ℝ)) ?_) hcard
      ext y'
      simp only [mem_filter, mem_univ, true_and, hP, ht]
    calc (#(out N R n T ω t) : ℝ) ≤ ∑ y', (#(out N R n (S y') ω t) : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ y', (b + if ¬P y' then σ else 0) := sum_le_sum fun y' _ ↦ hy' y'
      _ = 2 ^ r * b + #{y' | ¬P y'} * σ := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, ← sum_filter, sum_const]
          simp [nsmul_eq_mul]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right hcard' hσ₀
          linarith
  · split_ifs with he
    · refine (measureReal_mono fun ω hω ↦ ?_).trans
        (real_unrelated_le K (hS e.1) (hd e.1 e.2 he) ha)
      exact hω.2
    · refine le_of_eq ?_
      have : {ω : Config 1 | e.1 e.2 = false ∧ ω ∈ Good N R n M (S e.1) b ∧
          ω ∈ Good N R n M (S (toggle e.1 e.2)) b ∧ ¬Joined N ω (anchor N R n M (S e.1) b ω)
            (anchor N R n M (S (toggle e.1 e.2)) b ω)} = ∅ := by
        ext ω
        simp [he]
      rw [this, measureReal_empty]

end StatMech.Excess.Anchors
