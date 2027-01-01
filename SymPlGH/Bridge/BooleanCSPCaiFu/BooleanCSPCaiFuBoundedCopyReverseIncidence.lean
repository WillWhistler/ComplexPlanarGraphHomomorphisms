module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyTernaryResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryTernarySubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseEQcValue
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEQcRawRename
public import SymPlGH.Bridge.Challenge.ChallengeDisjointMachine

/-!
# Reverse incidence from a bounded direct-copy planar host

Any plane input over a bounded direct-copy palette has one copy row
per left vertex and ordinary fixed-language right constraints. The
right-major reverse-incidence extractor therefore produces a
certified planar structural CSP source. The exact value comparison
below is independent of the numerical copy bound chosen for the host.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open scoped Classical

variable {F : Type} [Field F]

/-- Forget only the bounded copy semantics, keeping the complete
physical code as a certified unrestricted raw incidence source. -/
def caiFuBoundedCopyPlaneToRawSource
    (P : Presentation 2) (maxArity : ℕ)
    (input : PlaneInput (caiFuBoundedCopyPresentation P maxArity)) :
    CaiFuEQcRawSource P.palette.right :=
  ⟨input.val,
    ⟨input.property.1.2.1,
      input.property.1.2.2.1,
      input.property.1.2.2.2,
      input.property.2⟩⟩

/-- The original fixed-language structural planar CSP source
extracted from a bounded direct-copy plane input. -/
noncomputable def caiFuBoundedCopyPlaneReverseSource
    (P : Presentation 2) (maxArity : ℕ)
    (input : PlaneInput (caiFuBoundedCopyPresentation P maxArity)) :
    FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right) :=
  caiFuEQcRawReverseSourceFor P P.palette.right
    (by intro edgeCount row hvalid; exact hvalid)
    (caiFuBoundedCopyPlaneToRawSource P maxArity input)

set_option backward.proofsInPublic true in
/-- A fixed bounded copy presentation has a standard-TM2 reverse
incidence writer to the fixed structural planar CSP source. The
program first erases the official plane-input wrapper and then runs
the uniform raw reverse-incidence machine. -/
noncomputable def caiFuBoundedCopyPlaneReverseSourceProgram
    (P : Presentation 2) (maxArity : ℕ) :
    Program
      (PlaneInput (caiFuBoundedCopyPresentation P maxArity))
      (FixedLanguageRawPlanarIncidenceSource P
        (languageOfList P.palette.right))
      (planeInputBitEncoding
        (caiFuBoundedCopyPresentation P maxArity))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right)) := by
  let Q := caiFuBoundedCopyPresentation P maxArity
  let erase := erasePlaneInputProgram Q
  let raw := erase.certifyOutput (by
    intro input
    exact (caiFuBoundedCopyPlaneToRawSource
      P maxArity input).property)
  exact (caiFuEQcRawReverseSourceForProgram P P.palette.right
    (by intro edgeCount row hvalid; exact hvalid)).comp raw

/-- The reverse source program for the bounded copy presentation computes the reverse incidence
    source. -/
@[simp] theorem caiFuBoundedCopyPlaneReverseSourceProgram_run
    (P : Presentation 2) (maxArity : ℕ)
    (input : PlaneInput
      (caiFuBoundedCopyPresentation P maxArity)) :
    (caiFuBoundedCopyPlaneReverseSourceProgram P maxArity).run
        input =
      caiFuBoundedCopyPlaneReverseSource P maxArity input := by
  rfl

private theorem caiFuBoundedCopyValid_leftDegree
    (right : List (Statement.Signature F 2))
    (maxArity : ℕ)
    (code : RawCode)
    (hwell : code.WellFormed
      (caiFuBoundedCopyPalette right maxArity))
    (row : Row code.edgeCount) (hrow : row ∈ code.left) :
    row.ports.length = row.label := by
  obtain ⟨hlabel, harity⟩ := hwell.1 row hrow
  have hcopyArity :
      ((caiFuBoundedCopyPalette right maxArity).left.get
        ⟨row.label, hlabel⟩).arity = row.label := by
    simp [caiFuBoundedCopyPalette, List.get_eq_getElem,
      List.getElem_map, List.getElem_range,
      caiFuCopySignature]
  exact harity.trans hcopyArity

/-- A bounded direct-copy network has the same exact Holant value as
the input-paid edge-count copy palette, regardless of whether the
original bound is smaller or larger than the final edge count. -/
theorem caiFuBoundedCopyPlane_value_eq_edgeCount
    (P : Presentation 2) (maxArity : ℕ)
    (input : PlaneInput (caiFuBoundedCopyPresentation P maxArity)) :
    planarHolantTarget (caiFuBoundedCopyPresentation P maxArity)
        input =
      holant
        (caiFuBoundedCopyPalette P.palette.right input.val.edgeCount)
        (caiFuLeftArityRelabel input.val) := by
  classical
  let code := input.val
  have hwell : code.WellFormed
      (caiFuBoundedCopyPalette P.palette.right maxArity) :=
    input.property.1
  have hdegree := code.row_degree_le_edgeCount
    hwell.2.2.1 hwell.2.2.2
  change holant (caiFuBoundedCopyPalette P.palette.right maxArity)
      code =
    holant (caiFuBoundedCopyPalette P.palette.right code.edgeCount)
      (caiFuLeftArityRelabel code)
  unfold holant
  apply Finset.sum_congr rfl
  intro assignment _
  congr 1
  · simp only [caiFuLeftArityRelabel, RawCode.mapRowLabels,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro row hrow
    have hlabelEq := caiFuBoundedCopyValid_leftDegree
      P.palette.right maxArity code hwell row hrow
    have hwide : row.ports.length < maxArity + 2 := by
      have hlt := (hwell.1 row hrow).choose
      simpa [caiFuBoundedCopyPalette, hlabelEq] using hlt
    have hnarrow : row.ports.length < code.edgeCount + 2 := by
      have hd := hdegree.1 row hrow
      omega
    have hrowSelf : row.mapLabel (fun _ => row.ports.length) = row := by
      cases row
      simp [Row.mapLabel, hlabelEq]
    change rowValue (caiFuBoundedCopyPalette P.palette.right maxArity).left
        assignment row =
      rowValue (caiFuBoundedCopyPalette P.palette.right code.edgeCount).left
        assignment (row.mapLabel (fun _ => row.ports.length))
    rw [← hrowSelf]
    exact (caiFuBoundedCopy_row_eq_unitIncidenceCopyWeight
      P.palette.right maxArity assignment row hwide).trans
        (caiFuBoundedCopy_row_eq_unitIncidenceCopyWeight
          P.palette.right code.edgeCount assignment row hnarrow).symm
  · simp [caiFuLeftArityRelabel, RawCode.mapRowLabels,
      Row.mapLabel, caiFuBoundedCopyPalette]

/-- The output of an arbitrary bounded direct-copy planar host is
exactly the certified fixed-language structural CSP value after
right-major incidence extraction. No input-dependent copy palette
appears in the target type. -/
theorem caiFuBoundedCopyPlaneReverseSource_value
    (P : Presentation 2) (maxArity : ℕ)
    (input : PlaneInput (caiFuBoundedCopyPresentation P maxArity)) :
    planarHolantTarget (caiFuBoundedCopyPresentation P maxArity)
        input =
      fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)
        (caiFuBoundedCopyPlaneReverseSource P maxArity input) := by
  let raw := caiFuBoundedCopyPlaneToRawSource P maxArity input
  let rename := rawCodeRightMajorPermutation raw.val
    raw.property.rightOnce
  let major := raw.val.renameEdges rename
  have hrename :
      holant
          (caiFuBoundedCopyPalette P.palette.right input.val.edgeCount)
          (caiFuLeftArityRelabel input.val) =
        holant
          (caiFuBoundedCopyPalette P.palette.right major.edgeCount)
          (caiFuLeftArityRelabel major) := by
    change holant
        (caiFuBoundedCopyPalette P.palette.right raw.val.edgeCount)
        (caiFuLeftArityRelabel raw.val) =
      holant
        (caiFuBoundedCopyPalette P.palette.right
          (raw.val.renameEdges rename).edgeCount)
        (caiFuLeftArityRelabel (raw.val.renameEdges rename))
    rw [caiFuLeftArityRelabel_renameEdges]
    exact (holant_renameEdges
      (caiFuBoundedCopyPalette P.palette.right raw.val.edgeCount)
      (caiFuLeftArityRelabel raw.val) rename).symm
  have hreverse := caiFuEQcRawReverseSourceFor_copyValue
    P P.palette.right
      (by intro edgeCount row hvalid; exact hvalid) raw
  have hlast :
      holant
        (caiFuBoundedCopyPalette P.palette.right major.edgeCount)
        (caiFuLeftArityRelabel major) =
      fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)
        (caiFuBoundedCopyPlaneReverseSource P maxArity input) := by
    simpa [raw, rename, major,
      caiFuBoundedCopyPlaneReverseSource] using hreverse
  exact (caiFuBoundedCopyPlane_value_eq_edgeCount
    P maxArity input).trans (hrename.trans hlast)

end SymPlGH.Bridge
