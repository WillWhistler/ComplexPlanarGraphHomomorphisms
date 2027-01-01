module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedInitialRightScope
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedInitialPairScope

/-!
# Initial mixed right port and its physical left-variable mate

The same original raw edge is read from the checked source scope and
from the physical left-row incidence. This identifies the paired
variable index, even for repeated variables inside one constraint.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The left row paired to a source right port is exactly the variable
at that same original constraint and ordered scope port. -/
theorem caiFuMixedForwardCopyShared_rightPort_sourceVariable
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (right : RowPort (caiFuMixedForwardCopySharedPlaneInput P table
      input gadgetBound).val.right) :
    let source := caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound
    let code := source.val
    let hleft := source.property.1.2.2.1
    let left := (sidePortEquiv code.left hleft).symm
      (edgeAt code.right right)
    ∃ occurrence : Fin input.val.1.constraints.length,
      occurrence.val = right.1.val ∧
      ∃ scopePort : Fin (input.val.1.constraints.get occurrence).scope.length,
        scopePort.val = right.2.val ∧
        (input.val.1.constraints.get occurrence).scope.get scopePort =
          left.1.val := by
  dsimp only
  let source := caiFuMixedForwardCopySharedPlaneInput P table input
    gadgetBound
  let code := source.val
  let hleft := source.property.1.2.2.1
  let hright := source.property.1.2.2.2
  let left := (sidePortEquiv code.left hleft).symm
    (edgeAt code.right right)
  have hpair := canonicalTruePort_pairedFalse code hleft hright right
  have hleftScope := caiFuMixedInitialPair_scopeVariable P table input
    gadgetBound right left hpair
  obtain ⟨occurrence, hoccurrence, scopePort, hscopePort, hscope⟩ :=
    caiFuMixedForwardCopyShared_sourceScopeAtFin P table input
      gadgetBound right.1 right.2
  refine ⟨occurrence, hoccurrence, scopePort, hscopePort, ?_⟩
  have hscope' :
      input.val.1.scopeOccurrenceRow[(edgeAt code.right right).val]? =
        some ((input.val.1.constraints.get occurrence).scope.get
          scopePort) := by
    simpa [code, edgeAt] using hscope
  exact Option.some.inj (hscope'.symm.trans hleftScope)

end SymPlGH.Bridge
