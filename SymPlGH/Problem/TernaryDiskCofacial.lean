module

public import SymPlGH.Problem.TernaryDiskQuotient
public import SymPlGH.Problem.Mixed.MixedCofacialNetwork

/-!
# Keep the exposed pair when replacing ternary disks

The marker remains a separate binary occurrence at the
original two variables. All substituted ports use their
original variable names.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles.TernaryDiskSubstitution

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical

end SymPlGH.MixedTriangles.TernaryDiskSubstitution

namespace SymPlGH.MixedTriangles.TwoTerminalNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal SymPlGH.MixedTriangles.TernaryDiskSubstitution
open scoped Classical

variable {I E R S : Type} {W F : S → Type}

/-- The two-terminal network with ordered disks substituted at the selected ternary vertices. -/
def substituteTernaryDisks (N : TwoTerminalNetwork I E (R ⊕ S))
    (inner : ∀ u, MultiGraph (Fin 3 ⊕ W u) (F u)) :
    TwoTerminalNetwork (I ⊕ (Σ u,W u)) (E ⊕ (Σ u,F u)) R :=
  ⟨(diskGraph N.binary.src N.binary.dst N.ports inner).reindex (Equiv.sumAssoc _ _ _) (Equiv.refl _),
    fun r i => Sum.map id Sum.inl (N.ports (.inl r) i)⟩

end SymPlGH.MixedTriangles.TwoTerminalNetwork
