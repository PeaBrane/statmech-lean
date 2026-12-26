module

public import StatMech.FK.Tiles.TipWalk

/-!
# Escaping the slit square

An occupied connection after detaching the common wire forces a path of actual
diagonals. Explore in the signed frame, keeping the two sectors of a split
corner distinct. If the exploration stays in the core, only the common wire
can meet both the explored edges and the remaining occupied edges.
-/

@[expose] public section
noncomputable section
open Finset Classical Relation
namespace StatMech.Tiles.TipChart
open Diagram DiamondCover Occupation

variable {M r : ℕ} {b : ZMod 2} {f : Flag M}

private theorem near_coords {e : Tile M} (he : Near r f.1 e) :
    ∃ x y : ℤ, |x| ≤ r ∧ |y| ≤ r ∧ e = place f (x, y) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := he
  have frames : ∀ d : Fin 4,
      dir (d + 1) = (1, 0) ∧ dir (d + 2) = (0, 1) ∨
      dir (d + 1) = (0, 1) ∧ dir (d + 2) = (-1, 0) ∨
      dir (d + 1) = (-1, 0) ∧ dir (d + 2) = (0, -1) ∨
      dir (d + 1) = (0, -1) ∧ dir (d + 2) = (1, 0) := by decide
  rcases frames f.2 with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩
  · exact ⟨x, y, hx, hy, by simp [place, a, c]⟩
  · exact ⟨y, -x, hy, by simpa using hx, by simp [place, a, c]⟩
  · exact ⟨-x, -y, by simpa using hx, by simpa using hy, by simp [place, a, c]⟩
  · exact ⟨-y, x, by simpa using hy, hx, by simp [place, a, c]⟩

/-- A nearby tile admits a lift whose diagonal begins and ends within radius `r + 1`. -/
theorem start_strip (hr : 8 ≤ r) (b : ZMod 2) {e : Tile M} (he : Near r f.1 e) :
    ∃ t, Strip r t ∧ e = place f t ∧
      radius (west b t).1 ≤ r + 1 ∧ radius (east b t).1 ≤ r + 1 := by
  obtain ⟨x, y, hx, hy, eq⟩ := near_coords (f := f) he
  refine ⟨(x, y), ⟨by dsimp; omega, by dsimp; omega⟩, eq, ?_⟩
  rw [abs_le] at hx hy
  by_cases hp : Primal b (x, y) <;>
    simp [west, east, side, BankChart.west, BankChart.east, hp, radius, max_le_iff, abs_le] <;>
    omega

private theorem core_of_end (t : ℤ × ℤ) {p : Corner} (hp : west b t = p ∨ east b t = p)
    (hl : radius p.1 < 2 * r - 1) : Core r b p := by
  refine ⟨?_, ?_, hl⟩
  · have hb := ZMod.val_lt b
    rcases hp with rfl | rfl <;> by_cases h : Primal b t <;>
      simp only [west, east, side, BankChart.west, BankChart.east, h, ite_true, ite_false] <;>
      simp only [Primal] at h ⊢ <;> omega
  · rcases hp with rfl | rfl <;> simp only [west, east, side, decide_eq_true_eq] <;>
      exact fun h ↦ h.1

variable [NeZero M] {V : Type} {G : Network V (Tile M)} {u : Corner → V} {z : V}
  {A I : Finset (Tile M)}

theorem strip_mem_pointBox {t : ℤ × ℤ} (ht : Strip r t) : place f t ∈ pointBox r f.1 := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have he : place f (0, 0) = f.1 := congrArg Prod.fst (lift_zero f)
  rw [← he]
  unfold Strip at ht
  exact near_place (by simp; omega) (by simp; omega)

/-- Failure of screening with the hub detached forces an occupied path in the slit square,
from radius at most `r + 1` to radius at least `2 * r - 1`. -/
theorem Model.escape (w : Model G f b r u z) (hr : 8 ≤ r)
    (near : ∀ e ∈ I, Near r f.1 e) (ha : A ∈ cell I (pointBox r f.1)ᶜ univ univ)
    (bad : ¬ screened (detach G z) I (pointBox r f.1)ᶜ A) : Escape r b f A := by
  by_contra h
  let Reach (p : Corner) :=
    ∃ x, Core r b x ∧ radius x.1 ≤ r + 1 ∧ ReflTransGen (Travel r b f A) x p
  have small {p} (hp : Reach p) : radius p.1 < 2 * r - 1 := by
    obtain ⟨x, hx, hrx, path⟩ := hp
    exact lt_of_not_ge fun he ↦ h ⟨x, p, hx, hrx, he, path⟩
  have step {p q} (hp : Reach p) (s : Travel r b f A p q) : Reach q := by
    obtain ⟨x, hx, hrx, path⟩ := hp
    exact ⟨x, hx, hrx, path.tail s⟩
  let P := A.filter fun e ↦ ∃ t, Strip r t ∧ e = place f t ∧ Reach (west b t) ∧ Reach (east b t)
  have inner (y) (hy : y ∈ bondEnds G P) : ∃ p, y = u p ∧ Core r b p ∧ Reach p := by
    obtain ⟨e, he, hy⟩ := hy
    obtain ⟨_, t, ht, rfl, hw, he⟩ := mem_filter.mp he
    have ends : y = u (west b t) ∨ y = u (east b t) := by
      rcases w.ends t ht with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rw [hs, hd] at hy
      · exact hy
      exact hy.symm
    rcases ends with rfl | rfl
    · exact ⟨_, rfl, core_of_end t (.inl rfl) (small hw), hw⟩
    exact ⟨_, rfl, core_of_end t (.inr rfl) (small he), he⟩
  have joint (y) (hy : y ∈ bondEnds G P) (hx : y ∈ bondEnds G (A \ P)) : y = z := by
    obtain ⟨p, rfl, hc, hp⟩ := inner y hy
    by_contra hz
    obtain ⟨e, he, hu⟩ := hx
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    obtain ⟨t, ht, rfl, ht'⟩ := w.inside p hc (.inr hz) e (hu.imp Eq.symm Eq.symm)
    apply hn
    refine mem_filter.mpr ⟨he, t, ht, rfl, ?_⟩
    rcases ht' with rfl | rfl
    · exact ⟨hp, step hp ⟨t, ht, he, .inl ⟨rfl, rfl⟩⟩⟩
    exact ⟨step hp ⟨t, ht, he, .inr ⟨rfl, rfl⟩⟩, hp⟩
  have hs := screened_detach_of_joint disjoint_sdiff joint
  rw [union_sdiff_of_subset (show P ⊆ A from filter_subset _ _)] at hs
  have blocks : I ⊆ A ∧ (pointBox r f.1)ᶜ ⊆ A := by
    simpa only [univ_inter, inter_eq_right] using (mem_filter.mp ha).2
  apply bad
  intro i hi o ho
  refine hs i ?_ o ?_
  · obtain ⟨t, ht, rfl, hw, he⟩ := start_strip (f := f) hr b (near i hi)
    exact mem_filter.mpr ⟨blocks.1 hi, t, ht, rfl,
      ⟨_, core_of_end t (.inl rfl) (by omega), hw, .refl⟩,
      ⟨_, core_of_end t (.inr rfl) (by omega), he, .refl⟩⟩
  refine mem_sdiff.mpr ⟨blocks.2 ho, ?_⟩
  intro hp
  obtain ⟨_, t, ht, rfl, _⟩ := mem_filter.mp hp
  exact mem_compl.mp ho (strip_mem_pointBox ht)

end StatMech.Tiles.TipChart
