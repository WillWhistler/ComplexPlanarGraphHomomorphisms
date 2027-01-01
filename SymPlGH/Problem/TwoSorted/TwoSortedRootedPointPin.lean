module

public import SymPlGH.Problem.TwoSorted.TwoSortedSameShorePointPin
public import PlanarHom.RootedPlanarity
public import PlanarHom.RootedReindex
public import PlanarHom.PlanarStretchDegree

/-! Closing the right port of a marked two-terminal strip into a rooted unary. -/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal
open SymPlGH.TwoSorted.ShoreTyped
open Classical

noncomputable section

variable {I E : Type} {G : TwoTerminal I E}

/-- Keep the old left terminal as root and make the right terminal private. -/
def closeRightEquiv (I : Type) : Bool ⊕ I ≃ PUnit ⊕ (PUnit ⊕ I) where
  toFun
    | .inl false => .inl ()
    | .inl true => .inr (.inl ())
    | .inr i => .inr (.inr i)
  invFun
    | .inl _ => .inl false
    | .inr (.inl _) => .inl true
    | .inr (.inr i) => .inr i
  left_inv := by
    intro v
    rcases v with (b | i)
    · cases b <;> rfl
    · rfl
  right_inv := by
    intro v
    rcases v with (u | u)
    · cases u; rfl
    · rcases u with (u | i)
      · cases u; rfl
      · rfl

/-- The original edge occurrences and their orientations are retained. -/
def closeRight (G : TwoTerminal I E) : RootedGraph (PUnit ⊕ I) E :=
  G.reindex (closeRightEquiv I) (Equiv.refl E)

/-- Rooted open value with a distinct field at every private vertex. -/
def markedRootedSignature {V E C R : Type} [Fintype V] [Fintype E]
    [Fintype C] [CommSemiring R]
    (H : RootedGraph V E) (M : Matrix C C R)
    (weight : V → C → R) (root : C) : R :=
  ∑ σ : V → C, (∏ v, weight v (σ v)) *
    ∏ e, M (RootedGraph.extend root σ (H.src e))
      (RootedGraph.extend root σ (H.dst e))

variable [Fintype I] [Fintype E] {l r : ℕ}

end
end SymPlGH.TwoSorted
