module

public import SymPlGH.Paper.Witnesses.PathDirect
public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerPinned

/-!
# One face suffices

The criterion of Section 48. If the value of the matrix can be
computed in polynomial time on connected plane graphs with arbitrarily many
prescribed colours at vertices of one face, then the native witnesses of every
coordinate have a direct pairing, unconditionally. This holds both in the
colour convention (the colours and one integer below the absolute colour
weight) and in the path convention (the colours, an index path through the
integer transition tables and one residue per factor).
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ} (P : Presentation q)

/-- **One face suffices, colour convention** (Section 48). -/
theorem colourPairing_of_pinnedOneFaceEvaluation (h : PinnedOneFaceEvaluation P)
    (j : Fin P.field.dimension) :
    Nonempty (DirectPairing graphBits colourWitnessBits (colourWitnesses P j true)
        (colourWitnesses P j false)) :=
  ⟨colourDirectPairing (colourPrefixProgramOfPinned P h j)⟩

/-- **One face suffices, path convention** (Section 48). -/
theorem pathPairing_of_pinnedOneFaceEvaluation (h : PinnedOneFaceEvaluation P)
    (j : Fin P.field.dimension) :
    Nonempty (DirectPairing graphBits pathWitnessBits (pathWitnesses P j true)
        (pathWitnesses P j false)) :=
  ⟨pathDirectPairing (colourPrefixProgramOfPinned P h j)⟩

end SymPlGH.Paper.Witnesses
