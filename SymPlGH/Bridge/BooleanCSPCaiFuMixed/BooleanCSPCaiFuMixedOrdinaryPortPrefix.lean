module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedOrdinaryRowReadout

/-!
# Ordered port lengths in the mixed forward-copy source

The forward incidence compiler relabels right rows without changing
their port lists. Thus its physical right-row arities retain the
original CSP constraint scope lengths at every occurrence, including
nullary constraints and repeated variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Indexed relabeling preserves the complete ordered right-port
length list. -/
theorem caiFuIndexedRightRelabel_rightPortLengths
    (code : RawCode)
    (label : ℕ → Row code.edgeCount → ℕ) :
    (caiFuIndexedRightRelabel code label).right.map
        (fun row => row.ports.length) =
      code.right.map (fun row => row.ports.length) := by
  apply List.ext_get
  · simp only [List.length_map, caiFuIndexedRightRelabel_right_length]
  · intro index hleft hright
    have hindex : index < code.right.length := by
      simpa only [List.length_map,
        caiFuIndexedRightRelabel_right_length] using hleft
    simp only [List.get_eq_getElem, List.getElem_map]
    rw [caiFuIndexedRightRelabel_right_getElem code label index hindex]
    rfl

/-- Every physical right-row arity of the forward-copy source equals
the corresponding original CSP scope length. -/
theorem caiFuForwardCopyPlaneInputWithTernary_rightPortLengths
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    (caiFuForwardCopyPlaneInputWithTernary P input).val.right.map
        (fun row => row.ports.length) =
      input.val.1.constraints.map (fun item => item.scope.length) := by
  rw [caiFuForwardCopyPlaneInputWithTernary_right]
  change (caiFuIndexedRightRelabel input.val.2
      (fun index _ => caiFuForwardRightLabel input.val.1 index)).right.map
        (fun row => row.ports.length) = _
  rw [caiFuIndexedRightRelabel_rightPortLengths]
  exact input.rightPortCounts_eq_scopeLengths P
    (languageOfList P.palette.right)

/-- The public mixed physical source retains each ordered scope's
length at its original occurrence index. -/
theorem caiFuMixedForwardCopy_rightPortLengths
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedForwardCopyExtendedPlaneInput P table input).val.right.map
        (fun row => row.ports.length) =
      input.val.1.constraints.map (fun item => item.scope.length) := by
  change (caiFuForwardCopyPlaneInputWithTernary
      (P.extend [] [caiFuActualTernarySignature table])
      ((caiFuMixedExtendedSourceCastProgram P table).run input)).val.right.map
        (fun row => row.ports.length) = _
  rw [caiFuForwardCopyPlaneInputWithTernary_rightPortLengths]
  rw [caiFuMixedExtendedSourceCastProgram_run_val]

end SymPlGH.Bridge
