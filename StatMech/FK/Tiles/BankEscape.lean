module

public import StatMech.FK.Tiles.BankWalk

/-!
# From failed screening to a path in the marked half-box

If no occupied path escapes, the open tiles reachable in the frame meet the
remaining open tiles only at the common wire. Detaching its incidences then
separates the tested blocks.
-/

@[expose] public section
noncomputable section
open Finset Classical Relation
namespace StatMech.Tiles.BankChart
open Diagram DiamondCover Occupation

variable {M r : ℕ} {b : ZMod 2}

private theorem core_of_end {t p : ℤ × ℤ} (ht : Strip r t) (hp : west b t = p ∨ east b t = p)
    (hl : radius p < 2 * r) : Core r b p := by
  have hb := ZMod.val_lt b
  have hy := ht.2.2.1
  refine ⟨?_, ?_, hl⟩ <;> rcases hp with rfl | rfl <;> by_cases h : Primal b t <;>
    simp only [west, east, h, ite_true, ite_false] <;> simp only [Primal] at h ⊢ <;> omega

variable [NeZero M] {V : Type} {G : Network V (Tile M)} {f : Flag M}
  {u : ℤ × ℤ → V} {z : V} {A I : Finset (Tile M)}

/-- Failure of the detached screening test forces an occupied diagonal path
from the inner half-box to the outer rim, without using any cap connections. -/
theorem Model.escape (w : Model G f b r u z) (hr : 8 ≤ r)
    (start : ∀ e ∈ I, ∃ t, Strip r t ∧ e = place f t ∧
      radius (west b t) ≤ r ∧ radius (east b t) ≤ r)
    (ha : A ∈ cell I (bankBox r f)ᶜ univ univ)
    (bad : ¬ screened (detach G z) I (bankBox r f)ᶜ A) : Escape r b f A := by
  by_contra h
  let Reach (p : ℤ × ℤ) := ∃ x, Core r b x ∧ radius x ≤ r ∧ ReflTransGen (Travel r b f A) x p
  have small {p} (hp : Reach p) : radius p < 2 * r := by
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
    · exact ⟨_, rfl, core_of_end ht (.inl rfl) (small hw), hw⟩
    exact ⟨_, rfl, core_of_end ht (.inr rfl) (small he), he⟩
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
  have blocks : I ⊆ A ∧ (bankBox r f)ᶜ ⊆ A := by
    simpa only [univ_inter, inter_eq_right] using (mem_filter.mp ha).2
  apply bad
  intro i hi o ho
  refine hs i ?_ o ?_
  · obtain ⟨t, ht, rfl, hw, he⟩ := start i hi
    exact mem_filter.mpr ⟨blocks.1 hi, t, ht, rfl,
      ⟨_, core_of_end ht (.inl rfl) (by omega), hw, .refl⟩,
      ⟨_, core_of_end ht (.inr rfl) (by omega), he, .refl⟩⟩
  refine mem_sdiff.mpr ⟨blocks.2 ho, ?_⟩
  intro hp
  obtain ⟨_, t, ht, rfl, _⟩ := mem_filter.mp hp
  exact mem_compl.mp ho (mem_filter.mpr ⟨mem_univ _, t.1, t.2,
    abs_le.mpr ⟨ht.1, ht.2.1.le⟩, ht.2.2.1, ht.2.2.2, rfl⟩)

end StatMech.Tiles.BankChart
