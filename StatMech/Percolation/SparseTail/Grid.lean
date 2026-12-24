module

public import StatMech.Percolation.SparseTail.Marks

/-!
# A grid of blocks

A block is repeated at the positions `x D + y D'`, `0 ≤ x, y < R`, where `D` is at least the length
of the block and `D' ≥ R D`. Suppose that at most one of these `R²` blocks is not good, and that
good blocks at neighbouring points of the grid are joined. A grid without one point is connected. So
the best clusters of all good blocks lie in one cluster of the large block. The large block is good,
with a proportion of lost points larger by at most `1 / R²`.

* `related_of_grid`: a grid without one point is connected.
* `Marks.real_not_good_le`: a bound for the probability that the large block is not good.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open Peapods.LongRange
namespace StatMech.Excess
open TwoClusters (seenFrom)
open Renorm

/-- If at most one point of the grid `{0, …, R - 1}²`, `R ≥ 2`, is bad, then steps between
neighbouring good points connect all good points. -/
theorem related_of_grid {R : ℕ} (hR : 2 ≤ R) {G : ℕ → ℕ → Prop} {E : ℕ × ℕ → ℕ × ℕ → Prop}
    (hsymm : ∀ u v, E u v → E v u) (htrans : ∀ u v w, E u v → E v w → E u w)
    (hrefl : ∀ x y, G x y → E (x, y) (x, y))
    (h₁ : ∀ x y, x + 1 < R → y < R → G x y → G (x + 1) y → E (x, y) (x + 1, y))
    (h₂ : ∀ x y, x < R → y + 1 < R → G x y → G x (y + 1) → E (x, y) (x, y + 1))
    (hb : ∀ x y x' y', x < R → y < R → x' < R → y' < R → ¬G x y → ¬G x' y' → x = x' ∧ y = y')
    {x y x' y' : ℕ} (hx : x < R) (hy : y < R) (hx' : x' < R) (hy' : y' < R) (h : G x y)
    (h' : G x' y') : E (x, y) (x', y') := by
  have row (y : ℕ) (hy : y < R) (hG : ∀ x < R, G x y) (x : ℕ) (hx : x < R) :
      E (0, y) (x, y) := by
    induction x with
    | zero => exact hrefl _ _ (hG 0 hx)
    | succ x ih =>
      exact htrans _ _ _ (ih (by omega)) (h₁ x y hx hy (hG x (by omega)) (hG _ hx))
  have col (x : ℕ) (hx : x < R) (hG : ∀ y < R, G x y) (y : ℕ) (hy : y < R) :
      E (x, 0) (x, y) := by
    induction y with
    | zero => exact hrefl _ _ (hG 0 hy)
    | succ y ih =>
      exact htrans _ _ _ (ih (by omega)) (h₂ x y hx hy (hG y (by omega)) (hG _ hy))
  obtain ⟨c, r, hc, hr, hcol, hrow, hfull⟩ : ∃ c r, c < R ∧ r < R ∧ (∀ y < R, G c y) ∧
      (∀ x < R, G x r) ∧ ∀ x y, x < R → y < R → G x y →
        (∀ y' < R, G x y') ∨ ∀ x' < R, G x' y := by
    by_cases hall : ∃ b b', b < R ∧ b' < R ∧ ¬G b b'
    · obtain ⟨b, b', hbR, hbR', hG⟩ := hall
      have hcol (x : ℕ) (hx : x < R) (hne : x ≠ b) (y : ℕ) (hy : y < R) : G x y := by
        by_contra hG'
        exact hne (hb x y b b' hx hy hbR hbR' hG' hG).1
      have hrow (y : ℕ) (hy : y < R) (hne : y ≠ b') (x : ℕ) (hx : x < R) : G x y := by
        by_contra hG'
        exact hne (hb x y b b' hx hy hbR hbR' hG' hG).2
      have hother (b : ℕ) : ∃ c < R, c ≠ b := by
        by_cases h : b = 0
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, fun h' ↦ h h'.symm⟩
      obtain ⟨c, hc, hcb⟩ := hother b
      obtain ⟨r, hr, hrb⟩ := hother b'
      refine ⟨c, r, hc, hr, hcol c hc hcb, hrow r hr hrb, fun x y hx hy hxy ↦ ?_⟩
      by_cases hxb : x = b
      · refine .inr (hrow y hy ?_)
        rintro rfl
        exact hG (hxb ▸ hxy)
      · exact .inl (hcol x hx hxb)
    · push Not at hall
      exact ⟨0, 0, by omega, by omega, fun y hy ↦ hall 0 y (by omega) hy,
        fun x hx ↦ hall x 0 hx (by omega), fun x y hx _ _ ↦ .inl fun y' hy' ↦ hall x y' hx hy'⟩
  have key (x y : ℕ) (hx : x < R) (hy : y < R) (h : G x y) : E (x, y) (c, r) := by
    rcases hfull x y hx hy h with hG | hG
    · exact htrans _ _ _ (htrans _ _ _ (hsymm _ _ (col x hx hG y hy)) (col x hx hG r hr))
        (htrans _ _ _ (hsymm _ _ (row r hr hrow x hx)) (row r hr hrow c hc))
    · exact htrans _ _ _ (htrans _ _ _ (hsymm _ _ (row y hy hG x hx)) (row y hy hG c hc))
        (htrans _ _ _ (hsymm _ _ (col c hc hcol y hy)) (col c hc hcol r hr))
  exact htrans _ _ _ (key x y hx hy h) (hsymm _ _ (key x' y' hx' hy' h'))

namespace Marks

variable {I : Type*} [Fintype I] (B : Marks I) {O : Finset ℕ} {V V' R D D' : ℕ} {a q δ δ' ε : ℝ}
  {ω : Config 1} {K : ℕ → ℝ≥0}

/-- The points of the grid. -/
def grid (R : ℕ) : Finset (ℕ × ℕ) := range R ×ˢ range R

/-- The position of a block of the grid. -/
def place (D D' : ℕ) (p : ℕ × ℕ) : ℕ := p.1 * D + p.2 * D'

theorem mem_grid {p : ℕ × ℕ} : p ∈ grid R ↔ p.1 < R ∧ p.2 < R := by simp [grid]

theorem card_grid (R : ℕ) : #(grid R) = R ^ 2 := by simp [grid, sq]

theorem place_left_le (hV : V ≤ D) (hD : R * D ≤ D') {x : ℕ} (hx : x < R) : x * D + V ≤ D' := by
  have := Nat.mul_le_mul_right D (Nat.succ_le_of_lt hx)
  rw [Nat.succ_mul] at this
  omega

/-- The blocks of the grid lie in `{1, …, R D'}`. -/
theorem place_le (hV : V ≤ D) (hD : R * D ≤ D') {p : ℕ × ℕ} (hp : p ∈ grid R) :
    place D D' p + V ≤ R * D' := by
  obtain ⟨h₁, h₂⟩ := mem_grid.mp hp
  have h₃ := place_left_le hV hD h₁
  have h₄ := Nat.mul_le_mul_right D' (Nat.succ_le_of_lt h₂)
  rw [Nat.succ_mul] at h₄
  unfold place
  omega

/-- The blocks of the grid are disjoint. -/
theorem place_sep (hV : V ≤ D) (hD : R * D ≤ D') {p p' : ℕ × ℕ} (hp : p ∈ grid R)
    (hp' : p' ∈ grid R) (hne : p ≠ p') :
    place D D' p + V ≤ place D D' p' ∨ place D D' p' + V ≤ place D D' p := by
  have key {p p' : ℕ × ℕ} (hp : p ∈ grid R) (h : p.2 < p'.2) :
      place D D' p + V ≤ place D D' p' := by
    have h₁ := place_left_le hV hD (mem_grid.mp hp).1
    have h₂ := Nat.mul_le_mul_right D' (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h₂
    unfold place
    omega
  have key' {p p' : ℕ × ℕ} (h : p.1 < p'.1) (h' : p.2 = p'.2) :
      place D D' p + V ≤ place D D' p' := by
    have h₂ := Nat.mul_le_mul_right D (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h₂
    unfold place
    rw [h']
    omega
  rcases lt_trichotomy p.2 p'.2 with h | h | h
  · exact .inl (key hp h)
  · rcases lt_trichotomy p.1 p'.1 with h' | h' | h'
    · exact .inl (key' h' h)
    · exact (hne (Prod.ext h' h)).elim
    · exact .inr (key' h' h.symm)
  · exact .inr (key hp' h)

/-- The positions of the first blocks in the large block. -/
def spread (R D D' : ℕ) (O : Finset ℕ) : Finset ℕ :=
  (grid R ×ˢ O).image fun e ↦ place D D' e.1 + e.2

omit [Fintype I] in
theorem placed_spread (hP : B.Placed O V) (hV : V ≤ D) (hD : R * D ≤ D') :
    B.Placed (spread R D D' O) (R * D') where
  le := by
    intro o ho
    obtain ⟨e, he, rfl⟩ := mem_image.mp ho
    obtain ⟨h₁, h₂⟩ := mem_product.mp he
    have := place_le hV hD h₁
    have := hP.le _ h₂
    omega
  sep := by
    intro o ho o' ho' hne
    obtain ⟨e, he, rfl⟩ := mem_image.mp ho
    obtain ⟨e', he', rfl⟩ := mem_image.mp ho'
    obtain ⟨h₁, h₂⟩ := mem_product.mp he
    obtain ⟨h₁', h₂'⟩ := mem_product.mp he'
    have h₃ := hP.le _ h₂
    have h₃' := hP.le _ h₂'
    by_cases h : e.1 = e'.1
    · have := hP.sep _ h₂ _ h₂' fun h' ↦ hne (by rw [h, h'])
      rw [h]
      omega
    · have := place_sep hV hD h₁ h₁' h
      omega

omit [Fintype I] in
theorem card_spread (hP : B.Placed O V) (hB : 0 < B.size) (hV : V ≤ D) (hD : R * D ≤ D') :
    #(spread R D D' O) = R ^ 2 * #O := by
  rw [spread, card_image_of_injOn, card_product, card_grid]
  intro e he e' he' h
  obtain ⟨h₁, h₂⟩ := mem_product.mp he
  obtain ⟨h₁', h₂'⟩ := mem_product.mp he'
  have h₃ := hP.le _ h₂
  have h₃' := hP.le _ h₂'
  have h : place D D' e.1 + e.2 = place D D' e'.1 + e'.2 := h
  have h₄ : e.1 = e'.1 := by
    by_contra hne
    have := place_sep hV hD h₁ h₁' hne
    omega
  refine Prod.ext h₄ ?_
  rw [h₄] at h
  omega

/-! ### The large block -/

/-- Two blocks of the grid are not good, or two good neighbours are not joined. -/
def Spoiled (V : ℕ) (O : Finset ℕ) (δ : ℝ) (R D D' : ℕ) : Set (Config 1) :=
  (⋃ e ∈ (grid R).offDiag, {ω | seenFrom (place D D' e.1) ω ∉ B.Good V O δ ∧
    seenFrom (place D D' e.2) ω ∉ B.Good V O δ}) ∪
  ⋃ p ∈ grid R, {ω | seenFrom (place D D' p) ω ∈ B.Apart V O δ D} ∪
    {ω | seenFrom (place D D' p) ω ∈ B.Apart V O δ D'}

/-- If two neighbours are good and not apart, then their best clusters are joined. -/
theorem joined_of_not_apart {c d W : ℕ} (hd : 0 < d) (hc : c + V ≤ W) (hc' : d + c + V ≤ W)
    (h₁ : seenFrom c ω ∈ B.Good V O δ) (h₂ : seenFrom (d + c) ω ∈ B.Good V O δ)
    (h : seenFrom c ω ∉ B.Apart V O δ d) :
    Joined W ω (B.top V O δ (seenFrom c ω) + c)
      (B.top V O δ (seenFrom (d + c) ω) + (d + c)) := by
  simp only [Apart, Set.mem_ofPred_eq, seenFrom_seenFrom] at h
  push Not at h
  obtain ⟨y, hy, hy', ho⟩ := h h₁ h₂
  rw [seenFrom_bond] at ho
  have ho : ω (bond d (y + c)) = true := by simpa using ho
  have h₃ := hy.shift hc
  have h₄ := hy'.shift hc'
  have h₅ : Joined W ω (y + c) (y + c + d) :=
    joined_of_open (by omega) (by have := hy.2.1; omega) ho
  rw [show y + c + d = y + (d + c) by omega] at h₅
  exact h₃.trans (h₅.trans h₄.symm)

/-- A point of the best cluster of the block at `p`, seen from the large block. -/
def anchor (V : ℕ) (O : Finset ℕ) (δ : ℝ) (D D' : ℕ) (ω : Config 1) (p : ℕ × ℕ) : ℕ :=
  B.top V O δ (seenFrom (place D D' p) ω) + place D D' p

theorem eq_of_not_spoiled (hω : ω ∉ B.Spoiled V O δ R D D') {p p' : ℕ × ℕ} (hp : p ∈ grid R)
    (hp' : p' ∈ grid R) (h : seenFrom (place D D' p) ω ∉ B.Good V O δ)
    (h' : seenFrom (place D D' p') ω ∉ B.Good V O δ) : p = p' := by
  by_contra hne
  exact hω (.inl (Set.mem_biUnion (mem_coe.mpr (mem_offDiag.mpr ⟨hp, hp', hne⟩ :
    (p, p') ∈ (grid R).offDiag)) ⟨h, h'⟩))

/-- In a grid that is not spoiled the best clusters of all good blocks are joined. -/
theorem joined_of_not_spoiled (hR : 2 ≤ R) (hV : V ≤ D) (hD₀ : 0 < D) (hD : R * D ≤ D')
    (hω : ω ∉ B.Spoiled V O δ R D D') {p p' : ℕ × ℕ} (hp : p ∈ grid R) (hp' : p' ∈ grid R)
    (h : seenFrom (place D D' p) ω ∈ B.Good V O δ)
    (h' : seenFrom (place D D' p') ω ∈ B.Good V O δ) :
    B.anchor V O δ D D' ω p = B.anchor V O δ D D' ω p' ∨
      Renorm.Joined (R * D') ω (B.anchor V O δ D D' ω p) (B.anchor V O δ D D' ω p') := by
  have hD'₀ : 0 < D' := lt_of_lt_of_le (Nat.mul_pos (by omega) hD₀) hD
  have hapart {p : ℕ × ℕ} (hp : p ∈ grid R) : seenFrom (place D D' p) ω ∉ B.Apart V O δ D ∧
      seenFrom (place D D' p) ω ∉ B.Apart V O δ D' := by
    constructor <;> intro h
    · exact hω (.inr (Set.mem_biUnion (mem_coe.mpr hp) (.inl h)))
    · exact hω (.inr (Set.mem_biUnion (mem_coe.mpr hp) (.inr h)))
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  refine related_of_grid (G := fun x y ↦ seenFrom (place D D' (x, y)) ω ∈ B.Good V O δ)
    (E := fun u v ↦ B.anchor V O δ D D' ω u = B.anchor V O δ D D' ω v ∨
      Renorm.Joined (R * D') ω (B.anchor V O δ D D' ω u) (B.anchor V O δ D D' ω v)) hR
    (fun u v h ↦ h.imp Eq.symm Renorm.Joined.symm) (fun u v w h h' ↦ ?_) (fun x y _ ↦ .inl rfl)
    (fun x y hx hy h h' ↦ .inr ?_) (fun x y hx hy h h' ↦ .inr ?_)
    (fun x y x' y' hx hy hx' hy' h h' ↦ ?_) (mem_grid.mp hp).1 (mem_grid.mp hp).2
    (mem_grid.mp hp').1 (mem_grid.mp hp').2 h h'
  · rcases h with h | h
    · rw [h]
      exact h'
    · rcases h' with h' | h'
      · rw [← h']
        exact .inr h
      · exact .inr (h.trans h')
  · have hp : (x, y) ∈ grid R := mem_grid.mpr ⟨by omega, hy⟩
    have he : place D D' (x + 1, y) = D + place D D' (x, y) := by
      simp only [place]
      ring
    have hp' := place_le hV hD (mem_grid.mpr ⟨hx, hy⟩ : (x + 1, y) ∈ grid R)
    simp only [anchor, he] at h h' hp' ⊢
    exact B.joined_of_not_apart hD₀ (place_le hV hD hp) hp' h h' (hapart hp).1
  · have hp : (x, y) ∈ grid R := mem_grid.mpr ⟨hx, by omega⟩
    have he : place D D' (x, y + 1) = D' + place D D' (x, y) := by
      simp only [place]
      ring
    have hp' := place_le hV hD (mem_grid.mpr ⟨hx, hy⟩ : (x, y + 1) ∈ grid R)
    simp only [anchor, he] at h h' hp' ⊢
    exact B.joined_of_not_apart hD'₀ (place_le hV hD hp) hp' h h' (hapart hp).2
  · have := B.eq_of_not_spoiled hω (p := (x, y)) (p' := (x', y')) (mem_grid.mpr ⟨hx, hy⟩)
      (mem_grid.mpr ⟨hx', hy'⟩) h h'
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- A grid that is not spoiled gives a good block. -/
theorem good_of_not_spoiled (hP : B.Placed O V) (hB : 0 < B.size) (hR : 2 ≤ R) (hV : V ≤ D)
    (hD₀ : 0 < D) (hD : R * D ≤ D') (hδ : 0 ≤ δ) (hδ' : δ + 1 / (R : ℝ) ^ 2 ≤ δ')
    (hω : ω ∉ B.Spoiled V O δ R D D') : ω ∈ B.Good (R * D') (spread R D D' O) δ' := by
  have hR₀ : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  obtain ⟨p₀, hp₀, hg₀⟩ : ∃ p₀ ∈ grid R, seenFrom (place D D' p₀) ω ∈ B.Good V O δ := by
    by_contra! hno
    have h₀ : ((0, 0) : ℕ × ℕ) ∈ grid R := mem_grid.mpr ⟨by omega, by omega⟩
    have h₁ : ((1, 0) : ℕ × ℕ) ∈ grid R := mem_grid.mpr ⟨by omega, by omega⟩
    simpa using B.eq_of_not_spoiled hω h₀ h₁ (hno _ h₀) (hno _ h₁)
  set n : ℝ := #O * Fintype.card I with hn
  have hn₀ : 0 ≤ n := by positivity
  let L (p : ℕ × ℕ) : Finset (ℕ × I) := if seenFrom (place D D' p) ω ∈ B.Good V O δ then
    B.lost V O (seenFrom (place D D' p) ω) (B.top V O δ (seenFrom (place D D' p) ω)) else O ×ˢ univ
  have hsub : B.lost (R * D') (spread R D D' O) ω (B.anchor V O δ D D' ω p₀) ⊆
      (grid R).biUnion fun p ↦ (L p).image fun e ↦ (place D D' p + e.1, e.2) := by
    intro e he
    obtain ⟨hp, h₁, h₂⟩ := mem_filter.mp he
    obtain ⟨⟨p, o⟩, hpo, ho⟩ := mem_image.mp (mem_product.mp hp).1
    obtain ⟨hpg, hoO⟩ := mem_product.mp hpo
    refine mem_biUnion.mpr ⟨p, hpg, mem_image.mpr ⟨(o, e.2), ?_, Prod.ext ho rfl⟩⟩
    have hmem : (o, e.2) ∈ O ×ˢ (univ : Finset I) := mem_product.mpr ⟨hoO, mem_univ _⟩
    by_cases hg : seenFrom (place D D' p) ω ∈ B.Good V O δ
    · simp only [L, ite_eq_left hg]
      refine mem_filter.mpr ⟨hmem, ?_, fun hj ↦ h₂ ?_⟩
      · rw [seenFrom_seenFrom, Nat.add_comm]
        exact ho ▸ h₁
      · have h₃ := hj.shift (place_le hV hD hpg)
        rw [show o + B.pos e.2 + place D D' p = e.1 + B.pos e.2 by rw [← ho]; dsimp only; omega]
          at h₃
        rcases B.joined_of_not_spoiled hR hV hD₀ hD hω hp₀ hpg hg₀ hg with h₄ | h₄
        · rw [h₄]
          exact h₃
        · exact h₄.trans h₃
    · simp only [L, ite_eq_right hg]
      exact hmem
  have hL (p : ℕ × ℕ) : (#(L p) : ℝ) ≤
      δ * n + if seenFrom (place D D' p) ω ∈ B.Good V O δ then 0 else n := by
    by_cases hg : seenFrom (place D D' p) ω ∈ B.Good V O δ
    · simp only [L, ite_eq_left hg, add_zero]
      exact B.small_top hg
    · simp only [L, ite_eq_right hg]
      have : (#(O ×ˢ (univ : Finset I)) : ℝ) = n := by
        rw [card_product, card_univ]
        push_cast
        rfl
      rw [this]
      exact le_add_of_nonneg_left (mul_nonneg hδ hn₀)
  have hbad : #{p ∈ grid R | seenFrom (place D D' p) ω ∉ B.Good V O δ} ≤ 1 :=
    card_le_one.mpr fun p hp p' hp' ↦ B.eq_of_not_spoiled hω (mem_filter.mp hp).1
      (mem_filter.mp hp').1 (mem_filter.mp hp).2 (mem_filter.mp hp').2
  refine ⟨B.anchor V O δ D D' ω p₀, ?_⟩
  have h₁ : (#(B.lost (R * D') (spread R D D' O) ω (B.anchor V O δ D D' ω p₀)) : ℝ) ≤
      ∑ p ∈ grid R, (#(L p) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans
      (card_biUnion_le.trans (sum_le_sum fun p _ ↦ card_image_le))
  have h₂ : ∑ p ∈ grid R, (#(L p) : ℝ) ≤ (R : ℝ) ^ 2 * (δ * n) + n := by
    refine (sum_le_sum fun p _ ↦ hL p).trans ?_
    rw [sum_add_distrib, sum_const, card_grid, nsmul_eq_mul, sum_ite, sum_const_zero, zero_add,
      sum_const, nsmul_eq_mul]
    push_cast
    exact add_le_add le_rfl (mul_le_of_le_one_left hn₀ (by exact_mod_cast hbad))
  have h₃ := mul_le_mul_of_nonneg_right hδ' (by positivity : 0 ≤ (R : ℝ) ^ 2 * n)
  have h₄ : (δ + 1 / (R : ℝ) ^ 2) * ((R : ℝ) ^ 2 * n) = (R : ℝ) ^ 2 * (δ * n) + n := by
    field_simp
  rw [Small, B.card_spread hP hB hV hD]
  push_cast
  rw [mul_assoc, ← hn]
  linarith

/-- The probability that the large block is not good. -/
theorem real_not_good_le (hP : B.Placed O V) (hB : 0 < B.size) (hR : 2 ≤ R) (hV : V ≤ D)
    (hD₀ : 0 < D) (hD : R * D ≤ D') (hδ : 0 ≤ δ) (hδ' : δ + 1 / (R : ℝ) ^ 2 ≤ δ')
    (h₁ : (lineLaw K).real (B.Apart V O δ D) ≤ ε) (h₂ : (lineLaw K).real (B.Apart V O δ D') ≤ ε) :
    (lineLaw K).real (B.Good (R * D') (spread R D D' O) δ')ᶜ ≤
      ((R : ℝ) ^ 2) ^ 2 * (lineLaw K).real (B.Good V O δ)ᶜ ^ 2 + (R : ℝ) ^ 2 * (2 * ε) := by
  have hsub : (B.Good (R * D') (spread R D D' O) δ')ᶜ ⊆ B.Spoiled V O δ R D D' := fun ω hω ↦ by
    by_contra h
    exact hω (B.good_of_not_spoiled hP hB hR hV hD₀ hD hδ hδ' h)
  have hloc : Local V fun ω ↦ ω ∉ B.Good V O δ := fun ω ω' h ↦
    congrArg Not (B.local_good hP δ ω ω' h)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun e he ↦ ?_).trans
      (b := ∑ e ∈ (grid R).offDiag, (lineLaw K).real (B.Good V O δ)ᶜ ^ 2) ?_)
    · obtain ⟨h₃, h₄, h₅⟩ := mem_offDiag.mp he
      rw [sq]
      exact (real_inter_seenFrom K hloc hloc (place_sep hV hD h₃ h₄ h₅)).le
    · rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : #(grid R).offDiag ≤ (R ^ 2) ^ 2 := by
        rw [offDiag_card, card_grid, sq (R ^ 2)]
        exact Nat.sub_le _ _
      exact_mod_cast this
  · refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun p _ ↦
      (measureReal_union_le _ _).trans (add_le_add ((real_seenFrom_le K _ _).trans h₁)
        ((real_seenFrom_le K _ _).trans h₂))).trans_eq ?_)
    rw [sum_const, card_grid, nsmul_eq_mul]
    push_cast
    ring

end Marks
end StatMech.Excess
