module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyTernaryResources

/-!
# Widened direct-copy interpretation of a planar incidence source

The source's physical code is unchanged when the temporary copy
palette bound grows. This permits a fixed actual gadget with larger
copy rows to fit even a small incidence input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem

/-- The exact original incidence code with all left rows relabelled
by degree, interpreted at any copy bound covering its edge count. -/
def caiFuForwardCopyPlaneInputAtBound
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right))
    (maxArity : ℕ)
    (hmax : (caiFuForwardIncidenceSource P input).val.edgeCount ≤
      maxArity) :
    PlaneInput (caiFuBoundedCopyPresentation P maxArity) := by
  let forward := caiFuForwardIncidenceSource P input
  exact ⟨caiFuLeftArityRelabel forward.val,
    ⟨caiFuLeftArityRelabel_copyWellFormed_le
      P.palette.right forward maxArity hmax,
      caiFuLeftArityRelabel_isPlane
        forward.val forward.property.plane⟩⟩

end SymPlGH.Bridge
