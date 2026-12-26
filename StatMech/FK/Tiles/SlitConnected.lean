module

public import StatMech.FK.Tiles.Checker

/-!
# Connectivity around finite slits

Once all tiles are wired, their cluster labels agree across every free side. Along a
straight wall the two labels propagate in parallel until they agree at a gap.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {r : ℕ} {cap : Flag M → Flag M}

omit [NeZero M] in
private theorem across_slit {α : Type*} (hD : D.Regular r) (x : Tile M → α)
    (hfree : ∀ f, D.wall f = false → x f.1 = x (opp f).1)
    (f : Flag M) (k : ℕ) (hk : D.wall (along f k) = false) : x f.1 = x (opp f).1 := by
  induction k generalizing f with
  | zero => exact hfree f (by simpa only [Nat.cast_zero, along_zero] using hk)
  | succ k ih =>
    cases hw : D.wall f with
    | false => exact hfree f hw
    | true =>
      -- Both banks can advance in the same tangential direction.
      have step (g : Flag M) (hg : D.wall g)
          (hne : f.2 + 1 ≠ g.2 ∧ f.2 + 1 ≠ g.2 + 2) :
          x g.1 = x (opp (g.1, f.2 + 1)).1 := by
        apply hfree (g.1, f.2 + 1)
        apply Bool.eq_false_iff.mpr
        intro h
        have hn : Near (4 * r) g.1 g.1 := ⟨0, 0, by simp, by simp, by simp [move]⟩
        obtain ⟨_, _, e | e⟩ := hD.straight g _ hg h hn
        · exact hne.1 (congrArg Prod.snd e)
        · exact hne.2 (congrArg Prod.snd e)
      have turns : ∀ i : Fin 4, (i + 1 ≠ i ∧ i + 1 ≠ i + 2) ∧
          (i + 1 ≠ i + 2 ∧ i + 1 ≠ i + 2 + 2) := by decide
      have ha := step f hw (turns f.2).1
      have hb := step (opp f) (by rwa [hD.wall_opp]) (turns f.2).2
      have he : (opp ((opp f).1, f.2 + 1)).1 = (opp (along f 1)).1 := by
        simp only [opp, along, move, one_mul]
        exact Prod.ext (add_right_comm ..) (add_right_comm ..)
      rw [he] at hb
      have hnext := ih (along f 1) (by rw [along_add, add_comm, ← Nat.cast_succ]; exact hk)
      exact (show x f.1 = x (along f 1).1 by simpa only [along, opp, one_mul] using ha).trans
        (hnext.trans hb.symm)

private theorem constant_on_tiles {α : Type*} (x : Tile M → α)
    (he : ∀ f : Flag M, x f.1 = x (opp f).1) (t : Tile M) : x t = x (0, 0) := by
  have axis (v : ZMod M → α) (h : ∀ a, v a = v (a + 1)) (b : ZMod M) : v b = v 0 := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective b
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, ← h, ih]
  refine (axis (fun a ↦ x (a, t.2)) ?_ t.1).trans (axis (fun b ↦ x (0, b)) ?_ t.2)
  · intro a
    simpa [opp, move, dir] using he ((a, t.2), 0)
  · intro b
    simpa [opp, move, dir] using he ((0, b), 1)

/-- If every wall has a gap ahead, wiring all tiles connects the network for any smoothing
and any choice of caps. -/
theorem connected_of_slits (hD : D.Regular r) (hc : D.Caps cap)
    (ht : ∀ f, D.wall f → ∃ k : ℕ, D.wall (along f k) = false) (σ : Tile M → Bool) :
    (D.network cap σ).count univ ≤ 1 := by
  let b := (D.network cap σ).block univ
  let x := fun t ↦ b (D.port cap σ (t, 0))
  have wired (f : Flag M) : b (D.port cap σ f) = x f.1 := by
    obtain ⟨t, i⟩ := f
    have h₂ : b (D.port cap σ (t, 2)) = x t :=
      Eq.symm ((D.network cap σ).edge_linked univ (mem_univ t))
    have sides : ∀ (s : Bool) (j : Fin 4),
        j = 0 ∨ j = 2 ∨ partner s j = 0 ∨ partner s j = 2 := by decide
    have h := congrArg b (port_pass hD.wall_opp hc σ (t, i))
    simp only [pass] at h
    rcases sides (σ t) i with rfl | rfl | hi | hi
    · rfl
    · exact h₂
    · rw [hi] at h
      exact h
    · rw [hi] at h
      exact h.trans h₂
  have free (f : Flag M) (hf : D.wall f = false) : x f.1 = x (opp f).1 := by
    rw [← wired f, ← wired (opp f)]
    exact congrArg b (port_eq hD.wall_opp hc (.inl (.inr ⟨hf, rfl⟩)))
  have adj (f : Flag M) : x f.1 = x (opp f).1 := by
    cases hw : D.wall f with
    | false => exact free f hw
    | true =>
      obtain ⟨k, hk⟩ := ht f hw
      exact across_slit hD x free f k hk
  have all (q : (D.network cap σ).Cluster univ) : q = x (0, 0) := by
    refine Quotient.inductionOn q ?_
    intro v
    obtain ⟨f, rfl⟩ := D.port_surjective cap σ v
    exact (wired f).trans (constant_on_tiles x adj f.1)
  exact Fintype.card_le_one_iff.mpr fun a c ↦ (all a).trans (all c).symm

end StatMech.Tiles.Diagram
