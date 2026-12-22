module

public import StatMech.Potts.DyadicFlood
public import StatMech.RandomCurrent.Paths
import Mathlib.Algebra.CharP.Two

/-!
# Four crossed strips stop every closed dual path

An open path gives a set of open bonds with exactly two odd vertices, its ends. For a face let
the height be the parity of the number of these bonds that lie below it in its column. Crossing
a closed bond leaves the height unchanged, away from the columns of the two ends. The height
vanishes below the path and is one above it. So the heights of four crossings around a square
separate the faces inside from those outside. No planar topology beyond this count is used.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox.RingsOfCrossings
open RandomCurrent DualFlood Increasing

section Height
variable {V E : Type*} [Fintype E] {G : Network V E} {u v : V → ℤ}

/-- Every bond is one step in the first or in the second coordinate, and is determined by
its first end and its direction. -/
structure Grid (G : Network V E) (u v : V → ℤ) : Prop where
  step : ∀ e, (u (G.dst e) = u (G.src e) + 1 ∧ v (G.dst e) = v (G.src e)) ∨
    (u (G.dst e) = u (G.src e) ∧ v (G.dst e) = v (G.src e) + 1)
  inj : ∀ e f, u (G.src e) = u (G.src f) → v (G.src e) = v (G.src f) →
    u (G.dst e) = u (G.dst f) → e = f

/-- Parity of the bonds of `p` from column `i` to column `i + 1` at or below row `j`. -/
def height (G : Network V E) (u v : V → ℤ) (p : E → Bit) (i j : ℤ) : Bit :=
  ∑ e, p e * if u (G.src e) = i ∧ u (G.dst e) = i + 1 ∧ v (G.src e) ≤ j then 1 else 0

variable {p : E → Bit}

private theorem height_east (hg : Grid G u v) {e : E} (he : p e = 0)
    (hs : u (G.dst e) = u (G.src e) + 1) :
    height G u v p (u (G.src e)) (v (G.src e) - 1) =
      height G u v p (u (G.src e)) (v (G.src e)) := by
  refine sum_congr rfl fun f _ ↦ ?_
  by_cases hf : f = e
  · rw [hf, he, zero_mul, zero_mul]
  have hn : ¬(u (G.src f) = u (G.src e) ∧ v (G.src f) = v (G.src e) ∧
      u (G.dst f) = u (G.dst e)) := fun h ↦ hf (hg.inj f e h.1 h.2.1 h.2.2)
  refine congrArg (p f * ·) (if_congr ?_ rfl rfl)
  omega

private theorem height_north (hg : Grid G u v) {x y : V}
    (hp : flux G p = RandomCurrent.pair x y) {e : E} (he : p e = 0)
    (hs : u (G.dst e) = u (G.src e)) (hx : u x ≠ u (G.src e))
    (hy : u y ≠ u (G.src e)) :
    height G u v p (u (G.src e) - 1) (v (G.src e)) =
      height G u v p (u (G.src e)) (v (G.src e)) := by
  let σ : V → Bit := fun z ↦ if u z = u (G.src e) ∧ v z ≤ v (G.src e) then 1 else 0
  have hf : flux G p σ = 0 := by
    rw [hp]
    simp [RandomCurrent.pair, σ, hx, hy]
  refine CharTwo.add_eq_zero.mp (Eq.trans ?_ hf)
  rw [height, height, ← sum_add_distrib]
  refine sum_congr rfl fun f _ ↦ ?_
  by_cases hf : f = e
  · simp [hf, he]
  have hn : ¬(u (G.src f) = u (G.src e) ∧ v (G.src f) = v (G.src e) ∧
      u (G.dst f) = u (G.dst e)) := fun h ↦ hf (hg.inj f e h.1 h.2.1 h.2.2)
  rw [← mul_add]
  refine congrArg (p f * ·) ?_
  simp only [σ]
  have := hg.step f
  split_ifs <;> first | (exfalso; omega) | decide

private theorem height_low {j : ℤ} (h : ∀ e, p e ≠ 0 → j < v (G.src e)) (i : ℤ) :
    height G u v p i j = 0 := by
  refine sum_eq_zero fun e _ ↦ ?_
  by_cases he : p e = 0
  · rw [he, zero_mul]
  have := h e he
  rw [ite_eq_right (by omega), mul_zero]

private theorem height_high (hg : Grid G u v) {x y : V}
    (hp : flux G p = RandomCurrent.pair x y) {i j : ℤ}
    (h : ∀ e, p e ≠ 0 → v (G.src e) ≤ j) (hx : u x ≤ i) (hy : i < u y) :
    height G u v p i j = 1 := by
  let σ : V → Bit := fun z ↦ if u z ≤ i then 1 else 0
  have hf : flux G p σ = 1 := by
    rw [hp]
    simp [RandomCurrent.pair, σ, hx, hy]
  refine Eq.trans (sum_congr rfl fun e _ ↦ ?_) hf
  by_cases he : p e = 0
  · simp [he]
  refine congrArg (p e * ·) ?_
  have := h e he
  have := hg.step e
  simp only [σ]
  split_ifs <;> first | (exfalso; omega) | decide

end Height

variable {m : ℕ} {u v : ℤ × ℤ → ℤ} {a b lo hi : ℤ} {A : Finset (Edge m)}

/-- An open path whose bonds start in rows `lo` to `hi` joins the columns up to `a` to the
columns from `b` on. The two coordinates are arbitrary, so this also covers upright strips. -/
def Strip (m : ℕ) (u v : ℤ × ℤ → ℤ) (a b lo hi : ℤ) (A : Finset (Edge m)) : Prop :=
  ∃ x y : Vertex m, u x.val ≤ a ∧ b ≤ u y.val ∧
    (net m).Linked (A.filter fun e ↦ lo ≤ v ((net m).src e).val ∧ v ((net m).src e).val ≤ hi) x y

theorem strip_mono (m : ℕ) (u v : ℤ × ℤ → ℤ) (a b lo hi : ℤ) :
    Monotone (Strip m u v a b lo hi) := by
  rintro A B h ⟨x, y, hx, hy, hl⟩
  exact ⟨x, y, hx, hy, (net m).linked_mono _ (filter_subset_filter _ h) hl⟩

theorem Strip.weaken (h : Strip m u v a b lo hi A) {a' b' lo' hi' : ℤ} (ha : a ≤ a')
    (hb : b' ≤ b) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : Strip m u v a' b' lo' hi' A := by
  obtain ⟨x, y, hx, hy, hl⟩ := h
  refine ⟨x, y, hx.trans ha, hb.trans hy, (net m).linked_mono _ ?_ hl⟩
  intro e he
  obtain ⟨hA, h₀, h₁⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hA, hlo.trans h₀, h₁.trans hhi⟩

/-- A function on faces, constant across closed bonds between the columns of the two ends,
which separates the faces above the strip from those below it. -/
private theorem Strip.exists_height (h : Strip m u v a b lo hi A)
    (hg : Grid (net m) (fun x ↦ u x.val) (fun x ↦ v x.val)) :
    ∃ ψ : ℤ → ℤ → Bit,
      (∀ e ∉ A, u e.val.2.val = u e.val.1.val + 1 →
        ψ (u e.val.1.val) (v e.val.1.val - 1) = ψ (u e.val.1.val) (v e.val.1.val)) ∧
      (∀ e ∉ A, u e.val.2.val = u e.val.1.val → a < u e.val.1.val → u e.val.1.val < b →
        ψ (u e.val.1.val - 1) (v e.val.1.val) = ψ (u e.val.1.val) (v e.val.1.val)) ∧
      (∀ i j, j < lo → ψ i j = 0) ∧ ∀ i j, a ≤ i → i < b → hi ≤ j → ψ i j = 1 := by
  obtain ⟨x, y, hx, hy, hl⟩ := h
  obtain ⟨p, hp, hs⟩ := exists_flux_of_linked (net m) _ hl
  have zero (e : Edge m) (he : e ∉ A) : p e = 0 := hs e fun h ↦ he (mem_filter.mp h).1
  have row (e : Edge m) (he : p e ≠ 0) :
      lo ≤ v ((net m).src e).val ∧ v ((net m).src e).val ≤ hi := by
    by_contra hn
    exact he (hs e fun h ↦ hn (mem_filter.mp h).2)
  refine ⟨height (net m) (fun x ↦ u x.val) (fun x ↦ v x.val) p, ?_, ?_, ?_, ?_⟩
  · exact fun e he hd ↦ height_east hg (zero e he) hd
  · exact fun e he hd h₀ h₁ ↦ height_north hg hp (zero e he) hd
      (hx.trans_lt h₀).ne (h₁.trans_le hy).ne'
  · exact fun i j hj ↦ height_low (fun e he ↦ hj.trans_le (row e he).1) i
  · exact fun i j h₀ h₁ hj ↦ height_high hg hp (fun e he ↦ (row e he).2.trans hj)
      (hx.trans h₀) (h₁.trans_le hy)

private theorem grid_flat (m : ℕ) :
    Grid (net m) (fun x ↦ x.val.1) (fun x ↦ x.val.2) := by
  constructor
  · intro e
    have h := e.property
    unfold Forward at h
    exact h
  intro e f h₁ h₂ h₃
  have he := e.property
  have hf := f.property
  unfold Forward at he hf
  simp only [net] at h₁ h₂ h₃
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h₁ h₂)) (Subtype.ext (Prod.ext h₃ ?_)))
  omega

private theorem grid_upright (m : ℕ) :
    Grid (net m) (fun x ↦ x.val.2) (fun x ↦ x.val.1) := by
  constructor
  · intro e
    have h := e.property
    unfold Forward at h
    exact h.symm.imp (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩)
  intro e f h₁ h₂ h₃
  have he := e.property
  have hf := f.property
  unfold Forward at he hf
  simp only [net] at h₁ h₂ h₃
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h₂ h₁)) (Subtype.ext (Prod.ext ?_ h₃)))
  omega

/-- Four open crossings, one in each side of the shell between the squares of radius `lo` and
`k - 1` and each reaching past the square of radius `k`, separate the faces up to level `lo`
from the faces beyond level `k`. -/
theorem bandEvent_of_strips {m lo k hi : ℕ} (hlo : lo ≤ k) (hk : k < hi) (hm : k ≤ m)
    {A : Finset (Edge m)}
    (top : Strip m Prod.fst Prod.snd (-k) k lo (k - 1) A)
    (bottom : Strip m Prod.fst Prod.snd (-k) k (1 - k) (-lo) A)
    (right : Strip m Prod.snd Prod.fst (-k) k lo (k - 1) A)
    (left : Strip m Prod.snd Prod.fst (-k) k (1 - k) (-lo) A) :
    bandEvent (dualNet m) (faceLayer m) lo hi A := by
  obtain ⟨T, Te, Tn, Tl, Th⟩ := top.exists_height (grid_flat m)
  obtain ⟨B, Be, Bn, Bl, Bh⟩ := bottom.exists_height (grid_flat m)
  obtain ⟨R, Re, Rn, Rl, Rh⟩ := right.exists_height (grid_upright m)
  obtain ⟨L, Le, Ln, Ll, Lh⟩ := left.exists_height (grid_upright m)
  -- The corners of the enclosed faces.
  let inside (p : ℤ × ℤ) : Prop := ((-(k : ℤ) ≤ p.1 ∧ p.1 < k) ∧ -(k : ℤ) ≤ p.2 ∧ p.2 < k) ∧
    T p.1 p.2 = 0 ∧ B p.1 p.2 = 1 ∧ R p.2 p.1 = 0 ∧ L p.2 p.1 = 1
  have cell {n : ℕ} {p : ℤ × ℤ} :
      p ∈ cells n ↔ (-(n : ℤ) ≤ p.1 ∧ p.1 < n) ∧ -(n : ℤ) ≤ p.2 ∧ p.2 < n := by
    simp only [cells, mem_product, mem_Ico]
  have face (p : ℤ × ℤ) : (∃ q, faceAt m p = faceAt m q ∧ inside q) ↔ inside p := by
    refine ⟨?_, fun h ↦ ⟨p, rfl, h⟩⟩
    rintro ⟨q, he, hq⟩
    have hm' : q ∈ cells m := cell.mpr (by have := hq.1; omega)
    have hs : faceAt m q = some ⟨q, hm'⟩ := faceAt_some.mpr rfl
    have : p = q := faceAt_some.mp (he.trans hs)
    exact this ▸ hq
  refine success_of_separator (R := {x | ¬∃ q, x = faceAt m q ∧ inside q}) _ _ _ ?_ ?_ ?_
  · rintro x hx ⟨q, rfl, hq⟩
    have : faceLayer m (faceAt m q) ≤ k := (faceLayer_faceAt_le_iff hm q).mpr (cell.mpr hq.1)
    exact absurd (hx.trans this) hk.not_ge
  · refine Set.disjoint_right.mpr fun x hx hn ↦ hn ?_
    cases x with
    | none =>
      have : m + 1 ≤ lo := hx
      omega
    | some p =>
      have hp := cell.mp (faceLayer_some_le_iff.mp hx)
      refine ⟨p.val, (faceAt_some.mpr rfl).symm, by omega, Tl _ _ hp.2.2, ?_, Rl _ _ hp.1.2, ?_⟩
      · exact Bh _ _ (by omega) (by omega) (by omega)
      · exact Lh _ _ (by omega) (by omega) (by omega)
  intro e he
  by_contra hA
  refine (mem_filter.mp he).2 (not_congr ?_)
  change (∃ q, faceAt m e.val.1.val = faceAt m q ∧ inside q) ↔
    ∃ q, faceAt m (across e) = faceAt m q ∧ inside q
  rw [face, face]
  have zo : (0 : Bit) ≠ 1 := by decide
  rcases (show Forward e.val.1.val e.val.2.val from e.property) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have ha : across e = (e.val.1.val.1, e.val.1.val.2 - 1) := by simp [across, h₁]
    have ht := Te e hA h₁
    have hb := Be e hA h₁
    have hr := Rn e hA h₂
    have hl := Ln e hA h₂
    rw [ha]
    generalize e.val.1.val = p at ht hb hr hl ⊢
    constructor
    · rintro ⟨hc, h⟩
      have h₀ : -(k : ℤ) < p.2 := by
        refine lt_of_le_of_ne hc.2.1 fun hp ↦ zo ?_
        exact (Bl p.1 p.2 (by omega)).symm.trans h.2.1
      exact ⟨by dsimp only; omega, ht.trans h.1, hb.trans h.2.1, (hr h₀ hc.2.2).trans h.2.2.1,
        (hl h₀ hc.2.2).trans h.2.2.2⟩
    rintro ⟨hc, h⟩
    dsimp only at hc h
    have h₀ : p.2 < k := by
      by_contra hp
      exact zo (h.1.symm.trans (Th _ _ hc.1.1 hc.1.2 (by omega)))
    exact ⟨by omega, ht.symm.trans h.1, hb.symm.trans h.2.1,
      (hr (by omega) h₀).symm.trans h.2.2.1, (hl (by omega) h₀).symm.trans h.2.2.2⟩
  have ha : across e = (e.val.1.val.1 - 1, e.val.1.val.2) := by simp [across, h₁]
  have ht := Tn e hA h₁
  have hb := Bn e hA h₁
  have hr := Re e hA h₂
  have hl := Le e hA h₂
  rw [ha]
  generalize e.val.1.val = p at ht hb hr hl ⊢
  constructor
  · rintro ⟨hc, h⟩
    have h₀ : -(k : ℤ) < p.1 := by
      refine lt_of_le_of_ne hc.1.1 fun hp ↦ zo ?_
      exact (Ll p.2 p.1 (by omega)).symm.trans h.2.2.2
    exact ⟨by dsimp only; omega, (ht h₀ hc.1.2).trans h.1, (hb h₀ hc.1.2).trans h.2.1,
      hr.trans h.2.2.1, hl.trans h.2.2.2⟩
  rintro ⟨hc, h⟩
  dsimp only at hc h
  have h₀ : p.1 < k := by
    by_contra hp
    exact zo (h.2.2.1.symm.trans (Rh _ _ hc.2.1 hc.2.2 (by omega)))
  exact ⟨by omega, (ht (by omega) h₀).symm.trans h.1, (hb (by omega) h₀).symm.trans h.2.1,
    hr.symm.trans h.2.2.1, hl.symm.trans h.2.2.2⟩

end StatMech.ThreeState.SquareBox.RingsOfCrossings
