module

public import StatMech.Potts.SquareFlood
public import StatMech.Potts.WiredJoin

/-! Dyadic repetitions of a fixed shape. The only input for the failure
estimate is the free law on one band, with no prescribed exploration. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox.Increasing
open DualFlood Reveal

/-- Square shell of width one quarter of the inner scale, rounded down. -/
def shellRadius (n : ℕ) := n + n / 4

/-- Under the law closing every bond outside this band, the dual endpoints
at levels at most n and at least n + ⌊n/4⌋ must be disconnected by closed paths
with probability at least δ. -/
def FreeRings (δ : ℝ) (N m : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → 2*n ≤ m →
    δ ≤ event (shutLaw (bandEdges (dualNet m) (faceLayer m) n (shellRadius n))ᶜ)
      (bandEvent (dualNet m) (faceLayer m) n (shellRadius n))

variable {δ u v R S ε a : ℝ} {k m N n : ℕ}

theorem shellRadius_le (n : ℕ) : shellRadius n ≤ 2*n := by unfold shellRadius; omega

theorem shellRadius_sq (n : ℕ) : 2 * (shellRadius n : ℝ)^2 ≤ (2*(n : ℝ))^2 := by
  have h : 4 * (shellRadius n : ℝ) ≤ 5 * n := by
    exact_mod_cast (show 4 * shellRadius n ≤ 5 * n by unfold shellRadius; omega)
  nlinarith [(sq_le_sq₀ (by positivity) (by positivity)).mpr h]

private theorem layer_mono (n : ℕ) : Monotone fun i : ℕ ↦ 2^i*n :=
  fun _ _ h ↦ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

private theorem layer_gap {i j : ℕ} (n : ℕ) (h : i < j) :
    shellRadius (2^i*n) ≤ 2^j*n := by
  refine (shellRadius_le _).trans ?_
  have ht := layer_mono n (show i + 1 ≤ j from h)
  simpa only [pow_succ', mul_assoc] using ht

theorem FreeRings.failure (h : FreeRings δ N m) (hu : u ≤ (n : ℝ))
    (hn : N ≤ n) (hm : 2^k*n ≤ m) :
    (squareFlood u (2^k*n) m).failureProbability (squareFK m) ≤ (1 - δ)^k := by
  let lo (i : ℕ) := 2^i*n
  let hi (i : ℕ) := shellRadius (lo i)
  have base (i : ℕ) : n ≤ lo i := by simpa [lo] using layer_mono n (Nat.zero_le i)
  have top {i : ℕ} (hi : i ∈ range k) : 2 * lo i ≤ 2^k*n := by
    simpa only [lo, pow_succ', mul_assoc] using
      layer_mono n (Nat.succ_le_of_lt (mem_range.mp hi))
  have sep : ((range k : Finset ℕ) : Set ℕ).Pairwise fun i j ↦ hi i ≤ lo j ∨ hi j ≤ lo i := by
    intro i _ j _ hij
    exact (lt_or_gt_of_ne hij).imp (layer_gap n) (layer_gap n)
  have hs (i : ℕ) (hi' : i ∈ range k) (x : Face m) (hx : x ∈ exteriorSeeds (2^k*n) m) :
      hi i ≤ faceLayer m x :=
    (shellRadius_le _).trans ((top hi').trans (faceLayer_out hm x hx).le)
  have hp (i : ℕ) (_ : i ∈ range k) (x : Face m) (hx : x ∈ protectedFaces u m) :
      faceLayer m x ≤ lo i :=
    (faceLayer_protected hu ((base k).trans hm) x hx).trans (base i)
  simpa only [card_range] using flood_failureProbability_le_pow (dualNet m) (faceLayer m)
    (exteriorSeeds (2^k*n) m) (protectedFaces u m) (range k) lo hi (faceLayer_step m)
    sep hs hp (δ := δ) (fun i hi' ↦ h _ (hn.trans (base i)) ((top hi').trans hm))

theorem FreeRings.bridge (h : FreeRings δ N m) (hu : 0 < u) (hu' : u ≤ (n : ℝ))
    (hn : N ≤ n) (hm : 2^k*n ≤ m) (hv : 2 * ((2^k*n : ℕ) : ℝ) ≤ v) (hr : v ≤ R)
    (cost : (1 - δ)^k ≤ ε) : Bridge u v R ε m := by
  have hf := h.failure hu' hn hm
  rw [Tree.failureProbability_eq] at hf
  have hp : 0 < v := by
    have hb : (n : ℝ) ≤ ((2^k*n : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2^k*n by simpa using layer_mono n (Nat.zero_le k))
    linarith
  refine ⟨(squareFlood u (2^k*n) m).success, success_mono _ _ _, by linarith, ?_⟩
  intro A hx hy ha
  have hh := (sq_le_sq₀ (by positivity) hp.le).mpr hv
  obtain ⟨C, hi, ho, hw⟩ := squareFlood_cut hu hp (by nlinarith) ha
  exact wired_join C hw hu hi ho hr hx hy

theorem FreeRings.glued (h : FreeRings δ N m) (hd : 0 < δ) (hd1 : δ ≤ 1) (hk : 0 < k)
    (L : LocalGluing m u v a) (hj : L.JoinsBands)
    (hv : 4*v ≤ (n : ℝ)) (hn : N ≤ n) (hm : 2^k*n ≤ m)
    (hr : 2 * ((2^k*n : ℕ) : ℝ) ≤ R) (hs : R ≤ S)
    (cost : (1 - δ)^k * a^2 ≤ ε) : Glued u v R S ε m := by
  have hb : (n : ℝ) ≤ ((2^k*n : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2^k*n by simpa using layer_mono n (Nat.zero_le k))
  have hvR : 4*v ≤ R := by linarith [L.pos]
  have sq (t : ℝ) (ht : R ≤ t) : 2 * ((2^k*n : ℕ) : ℝ)^2 ≤ t^2 := by
    have ht' := hr.trans ht
    nlinarith [(sq_le_sq₀ (by positivity) (le_trans (by positivity) ht')).mpr ht']
  exact ⟨a, (1-δ)^k, L, squareFlood (4*v) (2^k*n) m, squareRule (2^k*n) m,
    squareFlood_traces L hj hvR (sq R le_rfl),
    squareFlood_traces L hj (hvR.trans hs) (sq S hs), L.root_covers hj hvR,
    pow_lt_one₀ (sub_nonneg.mpr hd1) (sub_lt_self _ hd) hk.ne', h.failure hv hn hm, cost⟩

end StatMech.ThreeState.SquareBox.Increasing
