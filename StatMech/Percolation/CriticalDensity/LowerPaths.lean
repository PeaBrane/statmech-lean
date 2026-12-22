module

public import StatMech.Percolation.CriticalDensity.LowerModel
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Crossed blocks and bridges

A block is an interval of `6 n` integers. It is crossed when a path of open pairs of length at most
`n` passes from its left to its right and only uses pairs that touch the block. A bridge is an open
pair both of whose endpoints are joined, without this pair, to points at distance larger than `R`.
If a long interval is crossed at its own scale, then every block inside it is crossed at the smaller
scale, unless a bridge jumps over the block or a long open pair has an endpoint near it.
-/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.Excess.Lower

variable {A B : ℤ → ℤ → Prop} {ω ω' : Conf} {x y z c : ℤ} {n m L R : ℕ}

/-! ### Paths -/

/-- A path that leaves a set stays in the set up to its first point outside. -/
theorem Conn.first_exit {P : ℤ → Prop} (hc : Conn A ω x z) (hx : P x) (hz : ¬ P z) :
    ∃ w, ¬ P w ∧ Conn (fun u v ↦ P u ∧ A u v) ω x w := by
  suffices h : (∃ w, ¬ P w ∧ Conn (fun u v ↦ P u ∧ A u v) ω x w) ∨
      P z ∧ Conn (fun u v ↦ P u ∧ A u v) ω x z from h.resolve_right fun h ↦ hz h.1
  clear hz
  induction hc with
  | refl => exact .inr ⟨hx, .refl⟩
  | @tail u v _ huv ih =>
    rcases ih with h | ⟨hu, h⟩
    · exact .inl h
    · have h := h.tail (c := v) ⟨⟨hu, huv.1⟩, huv.2⟩
      by_cases hv : P v
      · exact .inr ⟨hv, h⟩
      · exact .inl ⟨v, hv, h⟩

/-- The steps of a path have bounded length. -/
theorem Conn.bounded (hc : Conn A ω x y) :
    ∃ M : ℕ, Conn (fun u v ↦ A u v ∧ (u - v).natAbs ≤ M) ω x y := by
  induction hc with
  | refl => exact ⟨0, .refl⟩
  | @tail u v _ huv ih =>
    obtain ⟨M, h⟩ := ih
    refine ⟨max M (u - v).natAbs, .tail (h.imp fun a b hab ho ↦ ⟨⟨hab.1, ?_⟩, ho⟩)
      ⟨⟨huv.1, le_max_right _ _⟩, huv.2⟩⟩
    exact hab.2.trans (le_max_left _ _)

/-- Two connected points are joined by a path without repeated points. -/
theorem Conn.exists_simple (hA : ∀ u v, A u v → A v u) (hc : Conn A ω x y) :
    ∃ (N : ℕ) (γ : ℕ → ℤ), γ 0 = x ∧ γ N = y ∧ Set.InjOn γ {k | k ≤ N} ∧
      ∀ k < N, A (γ k) (γ (k + 1)) ∧ ω s(γ k, γ (k + 1)) = true := by
  let G : SimpleGraph ℤ := SimpleGraph.fromRel fun u v ↦ A u v ∧ ω s(u, v) = true
  have hG {u v : ℤ} (h : G.Adj u v) : A u v ∧ ω s(u, v) = true := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
    · exact h
    · exact ⟨hA _ _ h.1, by rw [Sym2.eq_swap]; exact h.2⟩
  have hr : G.Reachable x y := by
    induction hc with
    | refl => rfl
    | @tail u v _ huv ih =>
      by_cases h : u = v
      · exact h ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable
          ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, .inl huv⟩))
  obtain ⟨p, hp⟩ := hr.exists_isPath
  exact ⟨p.length, p.getVert, p.getVert_zero, p.getVert_length, hp.getVert_injOn,
    fun k hk ↦ hG (p.adj_getVert_succ hk)⟩

/-- The part of a sequence of steps between two times is a path. -/
theorem conn_of_steps {γ : ℕ → ℤ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → A (γ k) (γ (k + 1)) ∧ ω s(γ k, γ (k + 1)) = true) :
    Conn A ω (γ a) (γ b) := by
  induction b, hab using Nat.le_induction with
  | base => exact .refl
  | succ b hb ih =>
    exact (ih fun k h₁ h₂ ↦ h k h₁ (h₂.trans b.lt_succ_self)).tail (h b hb b.lt_succ_self)

/-! ### Blocks -/

/-- The block of `6 n` integers around `c`. -/
def Block (n : ℕ) (c z : ℤ) : Prop := c - 3 * n ≤ z ∧ z < c + 3 * n

/-- The block around `c` is crossed by a path of open pairs of length at most `n` that all touch
the block. -/
def Crossed (n : ℕ) (c : ℤ) : Set Conf := {ω | ∃ x < c - 3 * n, ∃ y ≥ c + 3 * n,
  Conn (fun u v ↦ (u - v).natAbs ≤ n ∧ (Block n c u ∨ Block n c v)) ω x y}

/-- The pairs that decide whether the block around `c` is crossed. -/
def blockPairs (n : ℕ) (c : ℤ) : Set (Sym2 ℤ) := {e | gap e ≤ n ∧ ∃ z ∈ e, Block n c z}

/-- A path from the left of a block to its right crosses it if no step jumps over the block and all
steps that touch the block are short. -/
theorem crossed_of_conn (hc : Conn A ω x y) (hx : x < c - 3 * n) (hy : c + 3 * n ≤ y)
    (hshort : ∀ u v, A u v → ω s(u, v) = true → Block n c u ∨ Block n c v → (u - v).natAbs ≤ n)
    (hjump : ∀ u v, A u v → ω s(u, v) = true → u < c - 3 * n → c + 3 * n ≤ v → False) :
    ω ∈ Crossed n c := by
  suffices h : ω ∈ Crossed n c ∨ y < c - 3 * n ∨ Block n c y ∧ ∃ x' < c - 3 * n,
      Conn (fun u v ↦ (u - v).natAbs ≤ n ∧ (Block n c u ∨ Block n c v)) ω x' y by
    unfold Block at h
    rcases h with h | h | h
    · exact h
    · omega
    · omega
  clear hy
  induction hc with
  | refl => exact .inr (.inl hx)
  | @tail u v _ huv ih =>
    rcases ih with h | h | ⟨hu, x', hx', h⟩
    · exact .inl h
    · by_cases hv : v < c - 3 * n
      · exact .inr (.inl hv)
      have hv' : Block n c v := ⟨by omega, not_le.mp (hjump u v huv.1 huv.2 h)⟩
      exact .inr (.inr ⟨hv', u, h, .single ⟨⟨hshort u v huv.1 huv.2 (.inr hv'), .inr hv'⟩, huv.2⟩⟩)
    · have h := h.tail (c := v) ⟨⟨hshort u v huv.1 huv.2 (.inl hu), .inl hu⟩, huv.2⟩
      by_cases hv : v < c - 3 * n
      · exact .inr (.inl hv)
      by_cases hv' : v < c + 3 * n
      · exact .inr (.inr ⟨⟨not_lt.mp hv, hv'⟩, x', hx', h⟩)
      · exact .inl ⟨x', hx', v, not_lt.mp hv', h⟩

theorem det_crossed (n : ℕ) (c : ℤ) : Det (blockPairs n c) (Crossed n c) := by
  have key {ω ω' : Conf} (h : ∀ e ∈ blockPairs n c, ω' e = ω e) (hω : ω ∈ Crossed n c) :
      ω' ∈ Crossed n c := by
    obtain ⟨x, hx, y, hy, hc⟩ := hω
    refine ⟨x, hx, y, hy, hc.imp fun u v huv ho ↦ ⟨huv, ?_⟩⟩
    rw [h s(u, v) ⟨huv.1, huv.2.elim (fun h ↦ ⟨u, Sym2.mem_mk_left _ _, h⟩)
      fun h ↦ ⟨v, Sym2.mem_mk_right _ _, h⟩⟩, ho]
  exact fun ω ω' h ↦ ⟨key fun e he ↦ (h e he).symm, key h⟩

/-! ### Bridges -/

/-- The point `x` is joined to a point at distance larger than `R` by open pairs outside `F`. -/
def Esc (R : ℕ) (F : Set (Sym2 ℤ)) (x : ℤ) : Set Conf := {ω | ∃ z, R < (z - x).natAbs ∧
  Conn (fun u v ↦ (u - x).natAbs ≤ R ∧ s(u, v) ∉ F) ω x z}

/-- The pairs that decide whether `x` escapes. -/
def ballPairs (R : ℕ) (F : Set (Sym2 ℤ)) (x : ℤ) : Set (Sym2 ℤ) :=
  {e | e ∉ F ∧ ∃ u ∈ e, (u - x).natAbs ≤ R}

theorem esc_of_agree {F F' : Set (Sym2 ℤ)}
    (h : ∀ e ∈ ballPairs R F x, ω e = true → e ∉ F' ∧ ω' e = true) (hω : ω ∈ Esc R F x) :
    ω' ∈ Esc R F' x := by
  obtain ⟨z, hz, hc⟩ := hω
  refine ⟨z, hz, hc.imp fun u v huv ho ↦ ?_⟩
  have := h _ ⟨huv.2, u, Sym2.mem_mk_left _ _, huv.1⟩ ho
  exact ⟨⟨huv.1, this.1⟩, this.2⟩

theorem det_esc (R : ℕ) (F : Set (Sym2 ℤ)) (x : ℤ) : Det (ballPairs R F x) (Esc R F x) :=
  fun _ _ h ↦ ⟨esc_of_agree fun e he ho ↦ ⟨he.1, h e he ▸ ho⟩,
    esc_of_agree fun e he ho ↦ ⟨he.1, (h e he).trans ho⟩⟩

theorem esc_mono (R : ℕ) (F : Set (Sym2 ℤ)) (x : ℤ) : Monotone fun ω ↦ ω ∈ Esc R F x :=
  fun _ _ h ⟨z, hz, hc⟩ ↦ ⟨z, hz, hc.mono h⟩

theorem esc_of_conn {F : Set (Sym2 ℤ)} (hz : R < (z - x).natAbs)
    (hc : Conn (fun u v ↦ s(u, v) ∉ F) ω x z) : ω ∈ Esc R F x := by
  obtain ⟨w, hw, h⟩ := hc.first_exit (P := fun u ↦ (u - x).natAbs ≤ R) (by simp) (not_le.mpr hz)
  exact ⟨w, not_le.mp hw, h⟩

/-- The pair `e` and all pairs longer than `L`. -/
def cut (L : ℕ) (e : Sym2 ℤ) : Set (Sym2 ℤ) := {f | f = e ∨ L < gap f}

/-- The pair `{u, v}` is open, has length at most `L`, and without it both endpoints escape by pairs
of length at most `L`. -/
def Bridge (L R : ℕ) (u v : ℤ) : Set Conf :=
  {ω | (u - v).natAbs ≤ L ∧ ω s(u, v) = true} ∩
    (Esc R (cut L s(u, v)) u ∩ Esc R (cut L s(u, v)) v)

/-- No bridge jumps over the block around `c`. -/
def NoBridge (n L R : ℕ) (c : ℤ) : Set Conf :=
  ⋂ i : Fin L × Fin L, (Bridge L R (c - 3 * n - 1 - (i.1 : ℕ)) (c + 3 * n + (i.2 : ℕ)))ᶜ

/-- No open pair of length `n + 1, …, n + L` has an endpoint in `{c - r, …, c + r - 1}`. -/
def Quiet (n L r : ℕ) (c : ℤ) : Set Conf :=
  ⋂ i : (Fin (2 * r) × Fin L) × Bool, {ω | ω s(c - r + (i.1.1 : ℕ), c - r + (i.1.1 : ℕ) +
    (if i.2 then (n + 1 + (i.1.2 : ℕ) : ℤ) else -(n + 1 + (i.1.2 : ℕ)))) = false}

theorem quiet_apply {r : ℕ} (h : ω ∈ Quiet n L r c) {u v : ℤ} (h₁ : c - r ≤ u) (h₂ : u < c + r)
    (h₃ : n < (u - v).natAbs) (h₄ : (u - v).natAbs ≤ n + L) : ω s(u, v) = false := by
  have h := Set.mem_iInter.mp h ((⟨(u - (c - r)).toNat, by omega⟩,
    ⟨(u - v).natAbs - (n + 1), by omega⟩), decide (u < v))
  simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at h
  have hu : c - r + ((u - (c - r)).toNat : ℤ) = u := by omega
  rw [hu] at h
  have hv : u + (if u < v then (n + 1 + ((u - v).natAbs - (n + 1) : ℕ) : ℤ)
      else -(n + 1 + ((u - v).natAbs - (n + 1) : ℕ))) = v := by split_ifs <;> omega
  rwa [hv] at h

/-- The block around `c` is unbridged: no bridge jumps over it, and no long open pair has an
endpoint near it. -/
def Unbridged (n L R : ℕ) (c : ℤ) : Set Conf := NoBridge n L R c ∩ Quiet n L (5 * n) c

/-- If the interval `[-3 L, 3 L)` is crossed at scale `L`, then every unbridged block in the middle
of it is crossed at scale `n`. -/
theorem crossed_of_unbridged (hR : R < L) (hc : 0 ≤ c) (hcL : c + 3 * n ≤ L)
    (h : ω ∈ Crossed L 0) (hU : ω ∈ Unbridged n L R c) : ω ∈ Crossed n c := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  obtain ⟨N, γ, rfl, rfl, hinj, hγ⟩ := hxy.exists_simple fun u v h ↦ ⟨by omega, h.2.symm⟩
  let A : ℤ → ℤ → Prop := fun u v ↦ ∃ k < N, u = γ k ∧ v = γ (k + 1)
  have hA : Conn A ω (γ 0) (γ N) :=
    conn_of_steps N.zero_le fun k _ hk ↦ ⟨⟨k, hk, rfl, rfl⟩, (hγ k hk).2⟩
  refine crossed_of_conn hA (by omega) (by omega) ?_ ?_
  · rintro _ _ ⟨k, hk, rfl, rfl⟩ ho hb
    have hL := (hγ k hk).1.1
    by_contra hlong
    unfold Block at hb
    rcases hb with hb | hb
    · have := quiet_apply hU.2 (u := γ k) (v := γ (k + 1)) (by omega) (by omega) (by omega)
        (by omega)
      simp [this] at ho
    · have := quiet_apply hU.2 (u := γ (k + 1)) (v := γ k) (by omega) (by omega) (by omega)
        (by omega)
      rw [Sym2.eq_swap] at this
      simp [this] at ho
  · rintro _ _ ⟨k, hk, rfl, rfl⟩ ho hu hv
    have hL := (hγ k hk).1.1
    have hB := Set.mem_iInter.mp hU.1 (⟨(c - 3 * n - 1 - γ k).toNat, by omega⟩,
      ⟨(γ (k + 1) - (c + 3 * n)).toNat, by omega⟩)
    simp only at hB
    rw [show c - 3 * n - 1 - ((c - 3 * n - 1 - γ k).toNat : ℤ) = γ k by omega,
      show c + 3 * n + ((γ (k + 1) - (c + 3 * n)).toNat : ℤ) = γ (k + 1) by omega] at hB
    -- The other steps of the path avoid the pair at time `k`.
    have avoid (j : ℕ) (hj : j < N) (hjk : j ≠ k) :
        s(γ j, γ (j + 1)) ∉ cut L s(γ k, γ (k + 1)) := by
      rintro (h | h)
      · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, h'⟩
        · exact hjk (hinj (by simp; omega) (by simp; omega) h)
        · have h₁ : j = k + 1 := hinj (by simp; omega) (by simp; omega) h
          have h₂ : j + 1 = k := hinj (by simp; omega) (by simp; omega) h'
          omega
      · have := (hγ j hj).1.1
        rw [gap_mk] at h
        omega
    refine hB ⟨⟨hL, ho⟩, ?_, ?_⟩
    · refine esc_of_conn (z := γ 0) (by omega) (Conn.symm (fun u v h ↦ ?_) ?_)
      · rwa [show s(v, u) = s(u, v) from Sym2.eq_swap]
      exact conn_of_steps k.zero_le fun j _ hj ↦ ⟨avoid j (by omega) (by omega),
        (hγ j (by omega)).2⟩
    · refine esc_of_conn (z := γ N) (by omega) ?_
      exact conn_of_steps hk fun j h₁ hj ↦ ⟨avoid j hj (by omega), (hγ j hj).2⟩

end StatMech.Excess.Lower
