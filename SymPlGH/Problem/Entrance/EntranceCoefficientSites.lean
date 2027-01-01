module

public import SymPlGH.Problem.Entrance.EntrancePaidSiteNumbering

/-!
# Separate the entrance coefficients from their vacuum sources

The coefficient graph is the original graph with its comparison
midpoints. Its fine endpoints have the same physical names in
the paid atlas. The vacuum rails are attached source inputs.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph

variable {V E : Type}

/-- Embed a coefficient site in the physical paid atlas. -/
def entranceCoefficientSite : (V ⊕ E) ↪ EntrancePaidSite V E where
  toFun
    | .inl v => .inl v
    | .inr e => .inr (.inl e)
  inj' := by
    intro a b same
    cases a <;> cases b <;> simp_all

/-- The original vertices precede the comparison vertices in the
coefficient graph. Source numbers belong to the paid atlas. -/
def entranceCoefficientNumber {nv ne : ℕ} (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E) :
    (V ⊕ E) ≃ Fin (nv+ne) :=
  (Equiv.sumCongr vertex.symm edge.symm).trans finSumFinEquiv

variable (G : MultiGraph V E) (width : E × Bool → ℕ)

variable {nv ne : ℕ} (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E)

end SymPlGH.TwoSorted.NativeSourceOneRoster
