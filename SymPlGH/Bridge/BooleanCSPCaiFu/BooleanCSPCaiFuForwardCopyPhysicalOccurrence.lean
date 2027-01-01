module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionFinalRows
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyTernaryResources

/-!
# Source occurrence indices in the physical bounded-copy host

The forward planar incidence compiler changes left copy labels but
keeps every right constraint row, its order, and its ordered ports.
These are the source-row facts needed by the cumulative physical
foreign-occurrence trace.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem

/-- The physical bounded-copy host retains the indexed incidence
source's complete right-row list. -/
theorem caiFuForwardCopyPlaneInputWithTernary_right
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    (caiFuForwardCopyPlaneInputWithTernary P input).val.right =
      (caiFuForwardIncidenceCode P input).right := by
  simp [caiFuForwardCopyPlaneInputWithTernary,
    caiFuForwardIncidenceSource, caiFuLeftArityRelabel,
    RawCode.mapRowLabels, Row.mapLabel]
  rfl

/-- A source constraint and its physical right vertex have the same
zero-based index, including repeated constraint labels and scopes. -/
theorem caiFuForwardCopyPlaneInputWithTernary_right_length
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    (caiFuForwardCopyPlaneInputWithTernary P input).val.right.length =
      input.val.1.constraints.length := by
  rw [caiFuForwardCopyPlaneInputWithTernary_right]
  change (caiFuIndexedRightRelabel input.val.2
    (fun index _ => caiFuForwardRightLabel input.val.1 index)).right.length = _
  rw [caiFuIndexedRightRelabel_right_length]
  exact (input.rowCounts P (languageOfList P.palette.right)).2

/-- The row at a physical source occurrence bears exactly the label
of the original CSP constraint at that occurrence. -/
theorem caiFuForwardCopyPlaneInputWithTernary_right_label
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right))
    (occ : Fin input.val.1.constraints.length) :
    ((caiFuForwardCopyPlaneInputWithTernary P input).val.right[
      occ.val]?).map Row.label =
        some (input.val.1.constraintAt occ).label := by
  rw [caiFuForwardCopyPlaneInputWithTernary_right]
  have hindex : occ.val < input.val.2.right.length := by
    rw [(input.rowCounts P (languageOfList P.palette.right)).2]
    exact occ.isLt
  change ((caiFuIndexedRightRelabel input.val.2
      (fun index _ => caiFuForwardRightLabel input.val.1 index)).right[
        occ.val]?).map Row.label = _
  have hindex' : occ.val < (caiFuIndexedRightRelabel input.val.2
      (fun index _ => caiFuForwardRightLabel input.val.1 index)).right.length := by
    simpa only [caiFuIndexedRightRelabel_right_length] using hindex
  rw [List.getElem?_eq_getElem hindex']
  rw [caiFuIndexedRightRelabel_right_getElem input.val.2
    (fun index _ => caiFuForwardRightLabel input.val.1 index)
    occ.val hindex]
  simp [Row.mapLabel, caiFuForwardRightLabel_at]

/-- The same physical forward-copy host, typed against a fixed base
palette with one exceptional right signature. This is the public
source-host interface used by the actual substitution trace. -/
noncomputable def caiFuForwardCopyExtendedSourcePlaneInput
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource
      (P.extend [] [sig])
      (languageOfList (P.extend [] [sig]).palette.right)) :
    PlaneInput
      ((caiFuBoundedCopyPresentation P
        ((caiFuForwardIncidenceSource (P.extend [] [sig]) input).val.edgeCount +
          2)).extend [] [sig]) := by
  let source := caiFuForwardCopyPlaneInputWithTernary
    (P.extend [] [sig]) input
  refine ⟨source.val, ?_⟩
  rcases source.property with ⟨hwell, hplane⟩
  refine ⟨?_, hplane⟩
  have hpal :
      (caiFuBoundedCopyPresentation (P.extend [] [sig])
        ((caiFuForwardIncidenceSource (P.extend [] [sig]) input).val.edgeCount +
          2)).palette =
      ((caiFuBoundedCopyPresentation P
        ((caiFuForwardIncidenceSource (P.extend [] [sig]) input).val.edgeCount +
          2)).extend [] [sig]).palette := by
    simp [caiFuBoundedCopyPresentation,
      caiFuBoundedCopyPalette, Presentation.extend, Palette.extend]
  exact (congrArg (fun palette => source.val.WellFormed palette) hpal).mp hwell

end SymPlGH.Bridge
