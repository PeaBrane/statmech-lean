module

public import StatMech.FK.Tiles.Polygon
public import StatMech.FK.Tiles.SlitComparison
public import StatMech.FK.Tiles.WallWitness

/-!
# Straight wall intervals on the torus

Each slit is given by its first flag on one bank and the distance to the last flag.
Both banks are drawn modulo the period. A margin in the length bound rules out a
shortcut around the torus between two flags of the same slit.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

/-- A straight slit with `span + 1` sides, including the side at `origin`. -/
structure WallInterval (M : ℕ) where
  origin : Flag M
  span : ℕ

namespace WallInterval

variable {M r : ℕ} {S : Finset (WallInterval M)} {D : Diagram M} {s : WallInterval M}

/-- Bank coordinates increase with the tile on the left, hence in opposite directions. -/
def edge (s : WallInterval M) (b : Bool) (x : ℤ) : Flag M :=
  if b then opp (along s.origin (s.span - x)) else along s.origin x

theorem along_edge (s : WallInterval M) (b : Bool) (x k : ℤ) :
    along (s.edge b x) k = s.edge b (x + k) := by
  cases b <;> simp [edge, along_add, along_opp_along, sub_add_eq_sub_sub]

theorem opp_edge (s : WallInterval M) (b : Bool) (x : ℤ) :
    opp (s.edge b x) = s.edge (!b) (s.span - x) := by
  cases b <;> simp [edge, opp_opp]

/-- Draw both banks of all the given intervals, leaving every other flag free. -/
def wall (S : Finset (WallInterval M)) (f : Flag M) : Bool :=
  decide (∃ s ∈ S, ∃ b : Bool, ∃ i : Fin (s.span + 1), f = s.edge b i.val)

theorem wall_iff {f : Flag M} (hw : D.wall = wall S) :
    D.wall f ↔ ∃ s ∈ S, ∃ b x, 0 ≤ x ∧ x ≤ (s.span : ℤ) ∧ f = s.edge b x := by
  rw [hw, wall, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, b, i, rfl⟩
    exact ⟨s, hs, b, i.val, by omega, by omega, rfl⟩
  · rintro ⟨s, hs, b, x, hx, hx', rfl⟩
    exact ⟨s, hs, b, ⟨x.toNat, by omega⟩, by simp [Int.toNat_of_nonneg hx]⟩

theorem wall_opp (hw : D.wall = wall S) (f : Flag M) : D.wall (opp f) = D.wall f := by
  have flip (g : Flag M) (hg : D.wall g) : D.wall (opp g) := by
    obtain ⟨s, hs, b, x, hx, hx', rfl⟩ := (wall_iff hw).mp hg
    exact (wall_iff hw).mpr ⟨s, hs, !b, s.span - x, by omega, by omega, s.opp_edge b x⟩
  exact Bool.eq_iff_iff.mpr ⟨fun h ↦ by simpa only [opp_opp] using flip _ h, flip f⟩

/-- Physical separation of the intervals at scale `r`. The upper bound leaves more
than `4 * r` steps from the last flag back to the first around the torus. -/
structure Separated (r : ℕ) (S : Finset (WallInterval M)) : Prop where
  pos : 0 < r
  long : ∀ s ∈ S, 8 * r ≤ s.span
  short : ∀ s ∈ S, s.span + 4 * r < M
  apart : ∀ s ∈ S, ∀ t ∈ S, ∀ (b c : Bool) (x y : ℤ),
    0 ≤ x → x ≤ s.span → 0 ≤ y → y ≤ t.span →
    Near (4 * r) (s.edge b x).1 (t.edge c y).1 → s = t

private theorem offset_bound {f g : Flag M} {k : ℤ} (hk : |k| + 4 * r < M)
    (e : g = along f k ∨ g = opp (along f k))
    (hn : Near (4 * r) f.1 g.1) : |k| ≤ 4 * r := by
  obtain ⟨a, c, ha, hc, hm⟩ := hn
  obtain ⟨y, hy, he⟩ : ∃ y : ℤ, |y| ≤ 1 ∧ g.1 = place f (k, y) := by
    rcases e with rfl | rfl
    · exact ⟨0, by decide, by rw [along_eq_lift]; rfl⟩
    · exact ⟨-1, by decide, by rw [opp_along_eq_lift]; rfl⟩
  by_cases hk₀ : k = 0
  · simp [hk₀]
  have := abs_pos.mpr hk₀
  have e₀ : place f (0, 0) = f.1 := congrArg Prod.fst (lift_zero f)
  rw [he, ← e₀] at hm
  have h := place_near (R := 4 * (r : ℤ) + 1) hm (by omega) (by omega)
    (by simp only [sub_zero]; omega) (by simp only [sub_zero]; omega)
  have := h.1
  simp only [sub_zero] at this
  omega

namespace Separated

variable (h : Separated r S) (hw : D.wall = wall S)

include h hw

private theorem nearby (hs : s ∈ S) (b : Bool) {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ s.span)
    {g : Flag M} (hg : D.wall g) (hn : Near (4 * r) (s.edge b x).1 g.1) :
    ∃ k : ℤ, 0 ≤ x + k ∧ x + k ≤ s.span ∧ |k| ≤ 4 * r ∧
      (g = along (s.edge b x) k ∨ g = opp (along (s.edge b x) k)) := by
  obtain ⟨t, ht, c, y, hy, hy', rfl⟩ := (wall_iff hw).mp hg
  obtain rfl := h.apart s hs t ht b c x y hx hx' hy hy' hn
  obtain ⟨z, hz, hz', e⟩ : ∃ z : ℤ, 0 ≤ z ∧ z ≤ s.span ∧
      (s.edge c y = s.edge b z ∨ s.edge c y = opp (s.edge b z)) := by
    by_cases he : c = b
    · exact ⟨y, hy, hy', .inl (by rw [he])⟩
    · have ec : c = !b := by cases b <;> cases c <;> simp_all
      exact ⟨s.span - y, by omega, by omega, .inr (by rw [opp_edge, sub_sub_cancel, ec])⟩
  have he : s.edge c y = along (s.edge b x) (z - x) ∨
      s.edge c y = opp (along (s.edge b x) (z - x)) := by
    rwa [along_edge, add_sub_cancel]
  have hshort := h.short s hs
  have hk : |z - x| ≤ s.span := by rw [abs_le]; omega
  exact ⟨z - x, by omega, by omega, offset_bound (by omega) he hn, he⟩

/-- These walls supply the straight fragment field of `Diagram.Polygon` at every flag. -/
theorem fragment (f : Flag M) (hf : D.wall f) : D.StraightFragment r f := by
  obtain ⟨s, hs, b, x, hx, hx', rfl⟩ := (wall_iff hw).mp hf
  have := h.long s hs
  refine ⟨x.toNat, (s.span - x).toNat, by omega, ?_, ?_⟩
  · intro k hk hk'
    exact (wall_iff hw).mpr ⟨s, hs, b, x + k, by omega, by omega, s.along_edge b x k⟩
  · intro g hg hn
    obtain ⟨k, hk, hk', hb, he⟩ := h.nearby hw hs b hx hx' hg hn
    exact ⟨k, by omega, by omega, by omega, he⟩

/-- The local occupancy test includes the gaps beyond both endpoints. -/
theorem wall_along_iff (hs : s ∈ S) (b : Bool) {x k : ℤ} (hx : 0 ≤ x) (hx' : x ≤ s.span)
    (hk : |k| ≤ 4 * r) : D.wall (along (s.edge b x) k) ↔ 0 ≤ x + k ∧ x + k ≤ s.span := by
  constructor
  · intro hg
    obtain ⟨z, hz, hz', -, he | he⟩ := h.nearby hw hs b hx hx' hg
      (near_along _ (by simpa using hk))
    · have hbound := h.short s hs
      have eq := along_inj he (by rw [abs_lt]; rw [abs_le] at hk; omega)
      omega
    · exact False.elim ((by decide : ∀ d : Fin 4, d ≠ d + 2) (s.edge b x).2
        (congrArg Prod.snd he))
  · rintro ⟨hl, hu⟩
    exact (wall_iff hw).mpr ⟨s, hs, b, x + k, hl, hu, s.along_edge b x k⟩

/-- A first missing edge implies a gap of at least `4 * r` edges on that side. -/
theorem gap (f : Flag M) (hf : D.wall f) (d : ℤ) (hd : d ∈ ({1, -1} : Finset ℤ))
    (hg : D.wall (along f d) = false) (k : ℕ) (hk : 1 ≤ k) (hr : k ≤ 4 * r) :
    D.wall (along f (d * k)) = false := by
  obtain ⟨s, hs, b, x, hx, hx', rfl⟩ := (wall_iff hw).mp hf
  rw [Bool.eq_false_iff, ne_eq, h.wall_along_iff hw hs b hx hx' (by
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp <;> omega)]
  rintro ⟨hl, hu⟩
  apply Bool.false_ne_true (hg.symm.trans ?_)
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl <;> simp at hl hu <;>
    exact (h.wall_along_iff hw hs b hx hx' (by simp; omega)).mpr ⟨by omega, by omega⟩

/-- The full interval, with the first free flag at each end, realizes a `TipRun`
on either bank. -/
theorem tipRun (hs : s ∈ S) (b : Bool) : D.TipRun (s.edge b s.span) s.span where
  short := by have := h.short s hs; have := h.pos; omega
  front := by
    have := h.pos
    rw [Bool.eq_false_iff, ne_eq, h.wall_along_iff hw hs b (by omega) le_rfl (by simp; omega)]
    omega
  solid i hi := (wall_iff hw).mpr ⟨s, hs, b, s.span + -(i : ℤ), by omega, by omega,
    s.along_edge b _ _⟩
  back := by
    have := h.pos
    rw [along_edge, show (s.span : ℤ) + (-s.span - 1) = 0 + (-1) by omega,
      ← along_edge, Bool.eq_false_iff, ne_eq,
      h.wall_along_iff hw hs b le_rfl (by omega) (by simp; omega)]
    omega

/-- Every wall flag reaches a free flag within the length of its own interval. -/
theorem finiteSlits : D.FiniteSlits := by
  intro f hf
  obtain ⟨s, hs, b, x, hx, hx', rfl⟩ := (wall_iff hw).mp hf
  refine ⟨(s.span - x + 1).toNat, ?_⟩
  have hg := (h.tipRun hw hs b).front
  rw [along_edge] at hg ⊢
  rwa [show x + ((s.span - x + 1).toNat : ℤ) = s.span + 1 by omega]

variable [NeZero M]

theorem edge_mem_tipEnds_iff (hs : s ∈ S) (b : Bool) {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ s.span) :
    s.edge b x ∈ D.tipEnds ↔ x = s.span := by
  have hw' : D.wall (s.edge b x) := (wall_iff hw).mpr ⟨s, hs, b, x, hx, hx', rfl⟩
  have := h.pos
  rw [tipEnds, mem_filter, Bool.eq_false_iff, ne_eq,
    h.wall_along_iff hw hs b hx hx' (by simp; omega)]
  simp only [mem_univ, hw', true_and]
  omega

/-- Distinct terminal flags are more than `4 * r` apart, even on the same interval. -/
theorem tips_apart {f g : Flag M} (hf : f ∈ D.tipEnds) (hg : g ∈ D.tipEnds)
    (hn : Near (4 * r) f.1 g.1) : f = g := by
  obtain ⟨s, hs, b, x, hx, hx', rfl⟩ := (wall_iff hw).mp (mem_filter.mp hf).2.1
  have he := (h.edge_mem_tipEnds_iff hw hs b hx hx').mp hf
  obtain ⟨k, hk, hk', hb, h₁ | h₂⟩ := h.nearby hw hs b hx hx' (mem_filter.mp hg).2.1 hn
  · rw [along_edge] at h₁
    rw [h₁] at hg ⊢
    exact congrArg (s.edge b) (he.trans ((h.edge_mem_tipEnds_iff hw hs b hk hk').mp hg).symm)
  · rw [along_edge, opp_edge] at h₂
    rw [h₂] at hg
    have := (h.edge_mem_tipEnds_iff hw hs (!b) (by omega) (by omega)).mp hg
    have := h.long s hs
    have := h.pos
    rw [abs_le] at hb
    omega

/-- The terminal flags are precisely the two oriented ends of each drawn interval. -/
theorem tipEnds_eq :
    D.tipEnds = (S ×ˢ (univ : Finset Bool)).image fun p ↦ p.1.edge p.2 p.1.span := by
  ext f
  constructor
  · intro hf
    obtain ⟨s, hs, b, x, hx, hx', rfl⟩ := (wall_iff hw).mp (mem_filter.mp hf).2.1
    have he := (h.edge_mem_tipEnds_iff hw hs b hx hx').mp hf
    exact mem_image.mpr ⟨(s, b), mem_product.mpr ⟨hs, mem_univ _⟩, congrArg (s.edge b) he.symm⟩
  · intro hf
    obtain ⟨⟨s, b⟩, hs, rfl⟩ := mem_image.mp hf
    exact (h.edge_mem_tipEnds_iff hw (mem_product.mp hs).1 b (by omega) le_rfl).mpr rfl

/-- Each interval contributes exactly two tip costs and one fragment cost. -/
theorem counts : D.tipEnds.card = 2 * S.card ∧ D.fragmentEnds.card = S.card := by
  have hinj : Set.InjOn (fun p : WallInterval M × Bool ↦ p.1.edge p.2 p.1.span)
      (S ×ˢ (univ : Finset Bool) : Finset _) := by
    rintro ⟨s, b⟩ hs ⟨t, c⟩ ht he
    change s.edge b s.span = t.edge c t.span at he
    have hn : Near (4 * r) (s.edge b s.span).1 (t.edge c t.span).1 := by
      rw [he]
      exact ⟨0, 0, by simp, by simp, by simp [move]⟩
    obtain rfl := h.apart s (mem_product.mp hs).1 t (mem_product.mp ht).1 b c
      s.span t.span (by omega) le_rfl (by omega) le_rfl hn
    have hne := (by decide : ∀ d : Fin 4, d ≠ d + 2) s.origin.2
    cases b <;> cases c
    · rfl
    · exact (hne (congrArg Prod.snd he)).elim
    · exact (hne (congrArg Prod.snd he.symm)).elim
    · rfl
  have hc : D.tipEnds.card = 2 * S.card := by
    rw [h.tipEnds_eq hw, card_image_of_injOn hinj, card_product, card_univ, Fintype.card_bool,
      mul_comm]
  have := tipEnds_card (wall_opp hw)
  exact ⟨hc, by omega⟩

end Separated
end WallInterval
end StatMech.Tiles.Diagram
