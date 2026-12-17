module

public import StatMech.CFT.Virasoro
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The first two descendant levels of an identical-spin block in the chart (0,z,1,∞),
after removing the leading power z^(a−2/15). We use the reflected pairing convention,
so the coefficient at each level is the squared norm of the corresponding state. -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.Virasoro

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The input is a normalized primary and its first two descendant states with the
positive-mode Ward recursions for identical external weights 1/15. -/
structure SpinJet (S : Virasoro K (4 / 5)) (a : ℂ) (u v w : K) : Prop where
  primary : S.HighestWeight a u
  unit : ⟪u, u⟫_ℂ = 1
  first : ∃ d : ℂ, v = d • S.mode (-1) u
  second : ∃ p q : ℂ, w = p • S.mode (-2) u + q • S.mode (-1) (S.mode (-1) u)
  ward_one : S.mode 1 v = a • u
  ward_step : S.mode 1 w = (a + 1) • v
  ward_two : S.mode 2 w = (a + 1 / 15) • u

namespace SpinJet

variable {S : Virasoro K (4 / 5)} {a : ℂ} {u v w : K}

/-- Construct the first two states directly from a normalized primary.
These equations test the positive modes before pairing against a bra. -/
theorem of_primary (hv : S.HighestWeight a u) (hn : ⟪u, u⟫_ℂ = 1) (p q : ℂ)
    (h₁ : p * 3 + q * (4 * a + 2) = (a + 1) * (1 / 2))
    (h₂ : p * (4 * a + (4 / 5) / 2) + q * (6 * a) = a + 1 / 15) :
    S.SpinJet a u ((1 / 2 : ℂ) • S.mode (-1) u)
      (p • S.mode (-2) u + q • S.mode (-1) (S.mode (-1) u)) := by
  refine ⟨hv, hn, ⟨_, rfl⟩, ⟨_, _, rfl⟩, ?_, ?_, ?_⟩
  · rw [map_smul, hv.mode_one_one, smul_smul, show (1 / 2) * (2 * a) = a by ring]
  · rw [map_add, map_smul, map_smul, hv.mode_one_two, hv.mode_one_sq,
      smul_smul, smul_smul, ← add_smul, h₁, smul_smul]
  · rw [map_add, map_smul, map_smul, hv.mode_two_two, hv.mode_two_sq,
      smul_smul, smul_smul, ← add_smul, h₂]

/-- The two Ward levels exist for all four intermediate weights. -/
theorem exists_of_primary (hv : S.HighestWeight a u) (hn : ⟪u, u⟫_ℂ = 1)
    (ha : a = 1 / 15 ∨ a = 2 / 3 ∨ a = 0 ∨ a = 2 / 5) : ∃ v w, S.SpinJet a u v w := by
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨_, _, of_primary hv hn (2 / 7) (-1 / 7) (by norm_num) (by norm_num)⟩
  · exact ⟨_, _, of_primary hv hn (1 / 26) (2 / 13) (by norm_num) (by norm_num)⟩
  · exact ⟨_, _, of_primary hv hn (1 / 6) 0 (by norm_num) (by norm_num)⟩
  · exact ⟨_, _, of_primary hv hn (7 / 30) 0 (by norm_num) (by norm_num)⟩

theorem ward_vector (j : S.SpinJet a u v w) (hu : S.IsUnitary) :
    ⟪S.mode (-1) u, v⟫_ℂ = a ∧
    ⟪S.mode (-2) u, w⟫_ℂ = a + 1 / 15 ∧
    ⟪S.mode (-1) (S.mode (-1) u), w⟫_ℂ = a * (a + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hu, neg_neg, j.ward_one, inner_smul_right, j.unit, mul_one]
  · rw [hu, neg_neg, j.ward_two, inner_smul_right, j.unit, mul_one]
  · rw [hu, neg_neg, hu, neg_neg, j.ward_step, map_smul, j.ward_one, inner_smul_right,
      inner_smul_right, j.unit, mul_one, mul_comm]

-- Testing a candidate solution on a spanning pair suffices even for a singular Gram matrix.
private theorem gram_eval {x y : K} (hw : ∃ b d : ℂ, w = b • x + d • y) (p q : ℂ)
    (hx : ⟪x, w⟫_ℂ = p * ⟪x, x⟫_ℂ + q * ⟪x, y⟫_ℂ)
    (hy : ⟪y, w⟫_ℂ = p * ⟪y, x⟫_ℂ + q * ⟪y, y⟫_ℂ) :
    ⟪w, w⟫_ℂ = conj p * ⟪x, w⟫_ℂ + conj q * ⟪y, w⟫_ℂ := by
  have test (z : K) (hz : ∃ b d : ℂ, z = b • x + d • y) :
      ⟪z, w⟫_ℂ = p * ⟪z, x⟫_ℂ + q * ⟪z, y⟫_ℂ := by
    obtain ⟨b, d, rfl⟩ := hz
    simp only [inner_add_left, inner_smul_left, hx, hy]
    ring
  calc
    _ = conj ⟪w, w⟫_ℂ := (inner_conj_symm w w).symm
    _ = _ := by rw [test w hw, map_add, map_mul, map_mul, inner_conj_symm, inner_conj_symm]

private theorem line_eval {x : K} (hw : ∃ d : ℂ, w = d • x) (p : ℂ)
    (hx : ⟪x, w⟫_ℂ = p * ⟪x, x⟫_ℂ) : ⟪w, w⟫_ℂ = conj p * ⟪x, w⟫_ℂ := by
  obtain ⟨d, hd⟩ := hw
  have h : ⟪x, w⟫_ℂ = p * ⟪x, x⟫_ℂ + 0 * ⟪x, x⟫_ℂ := by simpa using hx
  simpa using gram_eval (w := w) ⟨d, 0, by simpa using hd⟩ p 0 h h

/-- The first coefficient is a/2, also valid at the vacuum. -/
theorem coeff_one (j : S.SpinJet a u v w) (hu : S.IsUnitary) : ⟪v, v⟫_ℂ = a / 2 := by
  have h := (j.ward_vector hu).1
  rw [line_eval j.first (1 / 2), h]
  · norm_num [map_ofNat]
    ring
  · rw [h, level_one_gram hu j.primary, j.unit]
    ring

/-- Any solution of the two Ward equations gives the second coefficient. -/
theorem coeff_two (j : S.SpinJet a u v w) (hu : S.IsUnitary) (p q : ℂ)
    (hx : a + 1 / 15 = p * (4 * a + 2 / 5) + q * (6 * a))
    (hy : a * (a + 1) = p * (6 * a) + q * (4 * a * (2 * a + 1))) :
    ⟪w, w⟫_ℂ = conj p * (a + 1 / 15) + conj q * (a * (a + 1)) := by
  obtain ⟨_, h₁, h₂⟩ := j.ward_vector hu
  obtain ⟨g₁, g₂, g₃, g₄⟩ := level_two_gram hu j.primary
  rw [gram_eval j.second p q, h₁, h₂]
  · rw [h₁, g₁, g₂, j.unit, mul_one, mul_one, hx]
    ring
  · rw [h₂, g₃, g₄, j.unit, mul_one, mul_one, hy]

theorem spin (j : S.SpinJet (1 / 15) u v w) (hu : S.IsUnitary) :
    ⟪v, v⟫_ℂ = 1 / 30 ∧ ⟪w, w⟫_ℂ = 44 / 1575 := by
  constructor
  · rw [j.coeff_one hu]
    norm_num
  · rw [j.coeff_two hu (2 / 7) (-1 / 7) (by norm_num) (by norm_num)]
    norm_num [map_ofNat]

theorem parafermion (j : S.SpinJet (2 / 3) u v w) (hu : S.IsUnitary) :
    ⟪v, v⟫_ℂ = 1 / 3 ∧ ⟪w, w⟫_ℂ = 233 / 1170 := by
  constructor
  · rw [j.coeff_one hu]
    norm_num
  · rw [j.coeff_two hu (1 / 26) (2 / 13) (by norm_num) (by norm_num)]
    norm_num [map_ofNat]

theorem vacuum (j : S.SpinJet 0 u v w) (hu : S.IsUnitary) :
    ⟪v, v⟫_ℂ = 0 ∧ ⟪w, w⟫_ℂ = 1 / 90 := by
  constructor
  · rw [j.coeff_one hu, zero_div]
  · rw [j.coeff_two hu (1 / 6) 0 (by norm_num) (by norm_num)]
    norm_num [map_ofNat]

theorem thermal (j : S.SpinJet (2 / 5) u v w) (hu : S.IsUnitary) :
    ⟪v, v⟫_ℂ = 1 / 5 ∧ ⟪w, w⟫_ℂ = 49 / 450 := by
  constructor
  · rw [j.coeff_one hu]
    norm_num
  have h : ∃ d : ℂ, w = d • S.mode (-1) (S.mode (-1) u) := by
    obtain ⟨p, q, he⟩ := j.second
    rw [thermal_relation hu j.primary, smul_smul, ← add_smul] at he
    exact ⟨_, he⟩
  have hs := (j.ward_vector hu).2.2
  rw [line_eval h (7 / 36), hs]
  · norm_num [map_ofNat]
  · rw [hs, (level_two_gram hu j.primary).2.2.2, j.unit]
    norm_num

/-- At weight 1/8 the Ward data violate the proportionality of the two Gram rows. -/
theorem exclude_eighth (j : S.SpinJet (1 / 8) u v w) (hu : S.IsUnitary) : False := by
  obtain ⟨_, h₁, h₂⟩ := j.ward_vector hu
  obtain ⟨g₁, g₂, g₃, g₄⟩ := level_two_gram hu j.primary
  obtain ⟨p, q, he⟩ := j.second
  have hr : ⟪S.mode (-1) (S.mode (-1) u), w⟫_ℂ = (5 / 6) * ⟪S.mode (-2) u, w⟫_ℂ := by
    rw [he]
    simp only [inner_add_right, inner_smul_right, g₁, g₂, g₃, g₄]
    ring
  rw [h₂, h₁] at hr
  norm_num at hr

end SpinJet
end StatMech.Virasoro
