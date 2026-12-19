module

public import StatMech.RandomCurrent.Torus

/-! A bond reflection exchanges the halves and pairs every crossing edge's endpoints. -/
@[expose] public section
noncomputable section
namespace StatMech.RandomCurrent.Torus
open Box

structure Mirror (N : ℕ) [NeZero N] where
  left : Vertex N → Bool
  flip : Vertex N → Vertex N
  invol : Function.Involutive flip
  swap : ∀ x, left (flip x) = !(left x)
  edgePerm : Equiv.Perm (Edge N)
  ends : ∀ e, let f := edgePerm e
              (f.2 = flip e.2 ∧ nextV f.1 f.2 = flip (nextV e.1 e.2)) ∨
              (nextV f.1 f.2 = flip e.2 ∧ f.2 = flip (nextV e.1 e.2))
  cross : ∀ i x, left x ≠ left (nextV i x) → nextV i x = flip x

end StatMech.RandomCurrent.Torus
