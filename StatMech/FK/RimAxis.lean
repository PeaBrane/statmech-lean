module

public import StatMech.Potts.DyadicFlood

/-!
# Horizontal intercepts of a separating rim

Follow the row of faces just above the horizontal axis. Each change of membership
in the hole gives a vertical rim edge whose lower endpoint lies on the axis.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox.Increasing
open DualFlood

private theorem axis_change (P : ℤ → Prop) {a b : ℤ} (hab : a ≤ b) (h : ¬ (P b ↔ P a)) :
    ∃ x : ℤ, a < x ∧ x ≤ b ∧ ¬ (P x ↔ P (x - 1)) := by
  induction b, hab using Int.leInduction with
  | base => exact (h Iff.rfl).elim
  | succ b hb ih =>
    by_cases hs : P (b + 1) ↔ P b
    · obtain ⟨x, hx, hx', hc⟩ := ih (fun he ↦ h (hs.trans he))
      exact ⟨x, hx, by omega, hc⟩
    exact ⟨b + 1, by omega, le_rfl, by simpa using hs⟩

private theorem rim_axis_edge {m t : ℕ} (ht : 1 ≤ t) (hm : t ≤ m)
    {B : Set (Face m)} {p : Face m} (hp : p ∉ B)
    (hd : Disjoint B {f | faceLayer m f ≤ t})
    {a b : ℤ} (ha : -(m : ℤ) - 1 ≤ a) (hb : b ≤ m) (hab : a ≤ b)
    (h : ¬ (faceAt m (b, 0) ∈ (dualNet m).hole B p ↔ faceAt m (a, 0) ∈ (dualNet m).hole B p)) :
    ∃ e ∈ (dualNet m).rim ((dualNet m).hole B p),
      ((net m).src e).val.2 = 0 ∧ a < ((net m).src e).val.1 ∧ ((net m).src e).val.1 ≤ b ∧
        (((net m).src e).val.1 ≤ -(t : ℤ) ∨ (t : ℤ) ≤ ((net m).src e).val.1) := by
  obtain ⟨x, hx, hx', hc⟩ := axis_change (fun i ↦ faceAt m (i, 0) ∈ (dualNet m).hole B p) hab h
  have h₀ : (x, 0) ∈ box m := by simp only [box, mem_product, mem_Icc]; omega
  have h₁ : (x, 1) ∈ box m := by simp only [box, mem_product, mem_Icc]; omega
  let e : Edge m := ⟨(⟨(x, 0), h₀⟩, ⟨(x, 1), h₁⟩), .inr ⟨rfl, rfl⟩⟩
  have he : (dualNet m).dst e = faceAt m (x - 1, 0) := by simp [dualNet, e, across]
  have hr : e ∈ (dualNet m).rim ((dualNet m).hole B p) := by
    rw [Network.mem_rim, he]
    exact hc
  refine ⟨e, hr, rfl, hx, hx', ?_⟩
  change x ≤ -(t : ℤ) ∨ (t : ℤ) ≤ x
  by_contra! hi
  have hc' := (dualNet m).hole_across B p hp ((dualNet m).mem_rim.mp hr)
  rw [he] at hc'
  have safe (i : ℤ) (hi : -(t : ℤ) ≤ i ∧ i < t) : faceAt m (i, 0) ∉ B := by
    apply Set.disjoint_right.mp hd
    change faceLayer m (faceAt m (i, 0)) ≤ t
    rw [faceLayer_faceAt_le_iff hm]
    simp only [cells, mem_product, mem_Ico]
    omega
  exact hc' (iff_of_false (safe x (by omega)) (safe (x - 1) (by omega)))

/-- A separating band supplies linked axis vertices on opposite sides of the inner square. -/
theorem ring_axis {m t : ℕ} (ht : 1 ≤ t) (hm : 2*t ≤ m) {A : Finset (Edge m)}
    (h : DualFlood.bandEvent (dualNet m) (faceLayer m) t (shellRadius t) A) :
    ∃ x y : Vertex m, x.val.2 = 0 ∧ y.val.2 = 0 ∧
      -(shellRadius t : ℤ) ≤ x.val.1 ∧ x.val.1 ≤ -(t : ℤ) ∧
      (t : ℤ) ≤ y.val.1 ∧ y.val.1 ≤ (shellRadius t : ℤ) ∧ (net m).Linked A x y := by
  let _ : DecidableEq (Edge m) := Classical.typeDecidableEq _
  let r := shellRadius t
  let B := reach (dualNet m) (exteriorSeeds r m) (univ \ A)
  let p := faceAt m (0, 0)
  let U := (dualNet m).hole B p
  have hr : r ≤ m := (shellRadius_le t).trans hm
  have ht' : t ≤ m := by omega
  have hd : Disjoint B {f | faceLayer m f ≤ t} := by
    apply (success_iff (dualNet m) (exteriorSeeds r m) _ A).mp
    exact success_of_band _ (faceLayer m) _ _ (fun f hf ↦ (faceLayer_out hr f hf).le)
      (fun _ hf ↦ hf) h
  have hp : p ∉ B := by
    apply Set.disjoint_right.mp hd
    change faceLayer m (faceAt m (0, 0)) ≤ t
    rw [faceLayer_faceAt_le_iff ht']
    simp only [cells, mem_product, mem_Ico]
    omega
  have sub : exteriorSeeds r m ⊆ B := subset_reach _ _ _
  have outside (i : ℤ) (hi : (i, 0) ∉ cells r) : faceAt m (i, 0) ∉ U :=
    fun hu ↦ (dualNet m).hole_subset_compl B p hp hu (sub (faceAt_mem_exteriorSeeds hi))
  have center : faceAt m (0, 0) ∈ U := (dualNet m).mem_hole B p
  obtain ⟨e, he, ey, el, eu, et⟩ := rim_axis_edge ht ht' hp hd
    (a := -(r : ℤ) - 1) (b := 0) (by omega) (by omega) (by omega)
    (fun h' ↦ outside _ (by simp only [cells, mem_product, mem_Ico]; omega) (h'.mp center))
  obtain ⟨f, hf, fy, fl, fu, ft⟩ := rim_axis_edge ht ht' hp hd
    (a := 0) (b := r) (by omega) (by omega) (by omega)
    (fun h' ↦ outside _ (by simp only [cells, mem_product, mem_Ico]; omega) (h'.mpr center))
  have opened : (dualNet m).rim U ⊆ A := by
    intro i hi
    have hc := (dualNet m).hole_across B p hp ((dualNet m).mem_rim.mp hi)
    by_contra hn
    exact Across.not_closed _ _ hc (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
  have ho : none ∈ B := sub (none_mem_exteriorSeeds r m)
  have hb : (dualNet m).ConnectedOn B := reach_connected _ _ _ (exteriorSeeds_connected r m)
  have hc := (dualNet m).hole_compl_connected B p hp dual_connected ho (hb none ho)
  refine ⟨_, _, ey, fy, ?_, by omega, by omega, fu, (net m).linked_mono _ opened ?_⟩
  · change -(r : ℤ) ≤ _
    omega
  exact (net m).rim_linked (dualNet m) (cycles_eq_cuts m)
    ((dualNet m).hole_connected B p hp) hc he hf

end StatMech.ThreeState.SquareBox.Increasing
