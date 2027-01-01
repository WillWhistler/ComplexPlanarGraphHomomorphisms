module

public import SymPlGH.Problem.Source.SourceCostedTypedRightAccess
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import PlanarHom.ContextualColoredMatrix
public import PlanarHom.TypedContextualGadgetFieldMap

/-!
# Costed right-shore parallel closure

Two parallel binary occurrences multiply their matrices entrywise.
The explicit empty-private-vertex gadget remains planar and respects
the right-shore policy. Its exact generated-field query certifies
closure of the costed right family.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.TypedBipartiteContext

open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open PlanarHom.TypedGadgetAppend
open PlanarHom.TypedBipartiteSpectral
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {x y s : ℕ}

/-- Reindex the planar two-parallel-edge gadget to a `Fin`-coded
empty private vertex set. -/
def rightParallelTwoFin : TwoTerminal (Fin 0) (Fin 2) :=
  (TwoTerminal.parallelEdges 2).reindexInternal
    (Fintype.equivFin Empty) (Equiv.refl (Fin 2))

/-- The right parallel two-edge gadget is planar. -/
theorem rightParallelTwoFin_planar :
    TwoTerminal.PlanarEdgeGadget rightParallelTwoFin :=
  TwoTerminal.reindexInternal_planar _ _ _
    (TwoTerminal.StripDrawing.parallelEdges_planarEdgeGadget 2)

end PlanarHom.TypedBipartiteContext
