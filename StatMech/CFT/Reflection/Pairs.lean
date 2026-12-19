module

public import StatMech.CFT.Reflection.DiskGram
public import StatMech.CFT.Reflection.Charge
public import StatMech.CFT.ThermalPair.Reflection
import Mathlib.Tactic.FinCases

/-!
# The vacuum and the closed subspace of centered neutral pairs

The word space and the sector are constructed before introducing any dilation
operator. The sector lies in charge zero. A pair is defined at the origin by
the same chart as every other disk word.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.ThreeState.OS
open ThermalPair

abbrev domain : Set (ℂ × ℂ) := {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 ∧ z.1 ≠ z.2}

def sites (p : domain) : DiskSites 2 :=
  ⟨![p.val.1, p.val.2], Matrix.injective_pair_iff_ne.mpr p.property.2.2, by
    intro i
    fin_cases i
    · exact p.property.1
    · exact p.property.2.1⟩

private theorem continuous_sites : Continuous sites := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst.comp continuous_subtype_val
  · exact continuous_snd.comp continuous_subtype_val

variable (A : SquareBox.ArmInput) (G : GramSpace (gram A.F))

/-- Use zero outside the physical domain. No identities at collisions are needed. -/
def word (x y : ℂ) : G.H :=
  if h : ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ x ≠ y then
    diskVec A G ![true,false] (sites ⟨(x,y), h⟩)
  else 0

theorem word_eq {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h : x ≠ y) :
    word A G x y = diskVec A G ![true,false] (sites ⟨(x,y), ⟨hx,hy,h⟩⟩) := by
  rw [word, dite_eq_left ⟨hx,hy,h⟩]

theorem continuous_word : ContinuousOn (fun p : ℂ × ℂ ↦ word A G p.1 p.2) domain := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine ((continuous_diskVec A G ![true,false]).comp continuous_sites).congr ?_
  intro p
  change _ = word A G p.val.1 p.val.2
  exact (word_eq A G p.property.1 p.property.2.1 p.property.2.2).symm

def noSites : DiskSites 0 := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

def Ω : G.H := diskVec A G Fin.elim0 noSites

theorem diskVec_mem_sector {n : ℕ} (s : Fin n → Bool) (x : DiskSites n) :
    diskVec A G s x ∈ sector A G (∑ i, clock (s i)) :=
  (sector A G _).smul_mem _ (vec_mem_sector A G (upperWord s (chart x)))

def centered (x y : ℂ) : G.H :=
  word A G x y - (↑(vacuum x y) : ℂ) • Ω A G

/-- Close the span after subtracting the vacuum contribution. -/
def pairSector : Submodule ℂ G.H :=
  (Submodule.span ℂ {w | ∃ x y : ℂ, ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ x ≠ y ∧
    centered A G x y = w}).topologicalClosure

instance complete_pairSector : CompleteSpace (pairSector A G) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem pairSector_neutral : pairSector A G ≤ sector A G 0 := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (sector_closed A G 0)
  rintro _ ⟨x,y,hx,hy,h,rfl⟩
  rw [centered, word_eq A G hx hy h]
  refine (sector A G 0).sub_mem ?_ ((sector A G 0).smul_mem _ ?_)
  · simpa [Fin.sum_univ_two, clock] using
      diskVec_mem_sector A G ![true,false] (sites ⟨(x,y), ⟨hx,hy,h⟩⟩)
  · simpa [Ω] using diskVec_mem_sector A G Fin.elim0 noSites

def W (x y : ℂ) : pairSector A G :=
  if h : ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ x ≠ y then
    ⟨centered A G x y, Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨x,y,h.1,h.2.1,h.2.2,rfl⟩)⟩
  else 0

theorem W_val {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h : x ≠ y) :
    (W A G x y).val = centered A G x y := by
  rw [W, dite_eq_left ⟨hx,hy,h⟩]

theorem W_total : Dense (Submodule.span ℂ
    {w | ∃ x y : ℂ, ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ x ≠ y ∧ W A G x y = w} : Set (pairSector A G)) := by
  intro w
  rw [closure_subtype]
  apply closure_mono _ w.property
  change _ ≤ Submodule.map (pairSector A G).subtype _
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,hx,hy,h,rfl⟩
  exact ⟨W A G x y, Submodule.subset_span ⟨x,y,hx,hy,h,rfl⟩, W_val A G hx hy h⟩

/-- A complete pair space with prescribed two- and four-point functions. -/
def pairSpace : PairSpace A.F (W A G) G.H where
  ι := (pairSector A G).subtypeₗᵢ
  Ω := Ω A G
  word := word A G
  base := A.base
  unit := by
    rw [Ω, diskVec_inner A G _ _ _ _ (fun i ↦ Fin.elim0 i)]
    simp [A.base.vacuum]
  two x y hx hy h := by
    rw [Ω, word_eq A G hx hy h, diskVec_inner A G _ _ _ _ (fun i ↦ Fin.elim0 i)]
    rw [Finset.prod_of_isEmpty, Complex.ofReal_one, one_mul]
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  four x y u v hx hu := by
    have hn : ∀ i, (sites ⟨(x,y), ⟨hx.left,hx.right,hx.ne⟩⟩).val i ≠ 0 := by
      intro i
      fin_cases i
      · exact hx.fst
      · exact hx.snd
    rw [word_eq A G hx.left hx.right hx.ne, word_eq A G hu.left hu.right hu.ne,
      diskVec_inner A G _ _ _ _ hn, Fin.prod_univ_two]
    congr 2 <;> funext i <;> fin_cases i <;> rfl
  continuous := continuous_word A G
  centered _ _ hx hy h := W_val A G hx hy h
  total := W_total A G

end StatMech.ThreeState.OS
