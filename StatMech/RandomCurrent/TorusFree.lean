module

public import StatMech.RandomCurrent.Torus

/-! Free-boundary comparison with the periodic Ising model. Restrict the torus
interaction to the genuine nearest-neighbor bonds of a cube. Uncoupled exterior
spins contribute the same multiplicity to both spin sums. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent.Torus
open Box

variable {n N : ℕ}

def includeVertex (hn : n < N) (x : Vertex n) : Vertex N := fun j ↦ Fin.castLE hn.le (x j)

@[simp] theorem includeVertex_val (hn : n < N) (x : Vertex n) (j : Fin 3) :
    (includeVertex hn x j).val = (x j).val := rfl

theorem includeVertex_injective (hn : n < N) : Function.Injective (includeVertex hn) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrArg Fin.val (congrFun h i)
  exact hi

def includeEdge (hn : n < N) : Edge n ↪ Edge N where
  toFun e := (e.1, includeVertex hn e.2)
  inj' := fun _ _ h ↦ Prod.ext (congrArg (Prod.fst : Edge N → Fin 3) h)
    (includeVertex_injective hn (congrArg Prod.snd h))

def cubeBonds (hn : n < N) : Finset (Edge N) :=
  (univ.filter fun e : Edge n ↦ (e.2 e.1).val + 1 < n).map (includeEdge hn)

variable [NeZero N]

theorem nextV_includeVertex (hn : n < N) {x : Vertex n} {i : Fin 3} (h : (x i).val + 1 < n) :
    nextV i (includeVertex hn x) = includeVertex hn (step i x) := by
  funext j
  by_cases hj : j = i
  · subst j
    apply Fin.ext
    rw [nextV, Function.update_self,
      Fin.val_add_one_of_lt' (i := includeVertex hn x i) (h.trans hn), includeVertex_val,
      includeVertex_val, step_of_lt h]
  simp [nextV, hj, includeVertex, step_of_ne]

/-- An observable on a subcollection of spins has the same extension multiplicity
for every configuration. The factor counts the assignments on the complement. -/
theorem sum_spin_restriction {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {f : V → W} (hf : Function.Injective f) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : (V → Bit) → ℝ, (∑ σ : W → Bit, F (σ ∘ f)) = c * ∑ τ, F τ := by
  let S := {w : W // w ∉ Set.range f} → Bit
  let e : (W → Bit) ≃ (V → Bit) × S :=
    (Equiv.piEquivPiSubtypeProd (fun w ↦ w ∈ Set.range f) (fun _ ↦ Bit)).trans
      (Equiv.prodCongr ((Equiv.ofInjective f hf).symm.arrowCongr (Equiv.refl Bit)) (Equiv.refl S))
  refine ⟨(Fintype.card S : ℝ), Nat.cast_pos.mpr Fintype.card_pos, ?_⟩
  intro F
  calc
    _ = ∑ p : (V → Bit) × S, F p.1 := e.sum_comp (fun p ↦ F p.1)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [nsmul_eq_mul, mul_sum]

/-- A masked torus with only the bonds internal to an embedded cube is exactly the
free box weight on the restriction. The remaining spins have no interaction. -/
theorem spinWeight_cubeBonds (hn : n < N) (β : ℝ) (σ : Vertex N → Bit) :
    spinWeight (net N) (mask (cubeBonds hn) (coupling N β)) σ =
      nearestWeight β 0 (σ ∘ includeVertex hn) := by
  rw [spinWeight, nearestWeight]
  congr 1
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  let F := fun e : Edge N ↦ β * (spin (σ e.2) * spin (σ (nextV e.1 e.2)))
  calc
    _ = ∑ e ∈ cubeBonds hn, F e := by
      rw [← sum_subset (subset_univ (cubeBonds hn))
        (f := fun e ↦ mask (cubeBonds hn) (coupling N β) e *
          (spin (σ ((net N).src e)) * spin (σ ((net N).dst e)))) (by
            intro e _ he
            simp [mask, he])]
      refine sum_congr rfl fun e he ↦ ?_
      rw [mask, ite_eq_left he]
      rfl
    _ = _ := by
      rw [cubeBonds, sum_map]
      refine sum_congr rfl fun e he ↦ ?_
      change β * (spin (σ (includeVertex hn e.2)) *
        spin (σ (nextV e.1 (includeVertex hn e.2)))) = _
      rw [nextV_includeVertex hn (mem_filter.mp he).2]
      rfl

/-- Free two-point functions on embedded cubes can be computed by masking all
other torus edges and then summing out the exterior spins. -/
theorem free_eq_mask (hn : n < N) (β : ℝ) (x y : Vertex n) :
    free β x y = corr (net N) (mask (cubeBonds hn) (coupling N β))
      (pair (includeVertex hn x) (includeVertex hn y)) := by
  obtain ⟨c, hc, hs⟩ := sum_spin_restriction (includeVertex_injective hn)
  rw [free_eq_expectation, expectation, corr_pair_eq_spin]
  simp only [spinWeight_cubeBonds]
  rw [hs (nearestWeight β 0)]
  conv_lhs => rw [← mul_div_mul_left _ _ hc.ne',
    ← hs (fun τ ↦ spin (τ x) * spin (τ y) * nearestWeight β 0 τ)]
  rfl

/-- Ferromagnetic comparison with a larger periodic cube. -/
theorem free_le_two {β : ℝ} (hβ : 0 ≤ β) (hn : n < N) (x y : Vertex n) :
    free β x y ≤ two β (includeVertex hn x) (includeVertex hn y) := by
  rw [free_eq_mask hn]
  exact corr_mono_mask (net N) (J := coupling N β) (fun _ ↦ hβ) (cubeBonds hn) _

end StatMech.RandomCurrent.Torus
