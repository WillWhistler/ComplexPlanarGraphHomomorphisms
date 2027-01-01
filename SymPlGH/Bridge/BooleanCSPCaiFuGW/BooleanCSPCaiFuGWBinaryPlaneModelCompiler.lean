module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWBinaryDegree34Source
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyReverseIncidence

/-!
# Degree-three/four planar binary model to the encoded CSP source

The paper's bounded-degree Holant model has equality vertices of degree
three or four on the left and one binary interaction on the right. We
represent an instance as a planar bounded-copy input with this explicit
left-degree restriction. Reverse incidence extraction is already a paid
TM2 program; this module checks that its output still has the degree
restriction and retains the exact partition value.

This does not assert hardness of the model or of its encoded image.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured
open scoped Classical

/-- A physical planar Holant input whose copy vertices have only the
two equality degrees used in the gcd-one source theorem. -/
abbrev CaiFuGWBinaryPlaneDegree34Model (P : Presentation 2) :=
  { input : PlaneInput (caiFuBoundedCopyPresentation P 4) //
    ∀ row ∈ input.val.left,
      row.ports.length = 3 ∨ row.ports.length = 4 }

/-- The bit encoding of `CaiFuGWBinaryPlaneDegree34Model P`. -/
noncomputable def caiFuGWBinaryPlaneDegree34ModelBitEncoding
    (P : Presentation 2) :
    SymPlGH.BitEncoding (CaiFuGWBinaryPlaneDegree34Model P) :=
  SymPlGH.BitEncoding.restrict
    (planeInputBitEncoding (caiFuBoundedCopyPresentation P 4))
    (fun input => ∀ row ∈ input.val.left,
      row.ports.length = 3 ∨ row.ports.length = 4)

/-- Validity in the bounded-copy palette identifies the physical left
labels as exactly the EQ₃ or EQ₄ labels. -/
theorem CaiFuGWBinaryPlaneDegree34Model.leftLabel
    (P : Presentation 2)
    (input : CaiFuGWBinaryPlaneDegree34Model P)
    (row : Row input.val.val.edgeCount)
    (hrow : row ∈ input.val.val.left) :
    row.label = 3 ∨ row.label = 4 := by
  obtain ⟨hlabel, harity⟩ := input.val.property.1.1 row hrow
  have hcopy :
      ((caiFuBoundedCopyPalette P.palette.right 4).left.get
        ⟨row.label, hlabel⟩).arity = row.label := by
    simp [caiFuBoundedCopyPalette, List.get_eq_getElem,
      List.getElem_map, List.getElem_range,
      caiFuCopySignature]
  have hdegree : row.ports.length = row.label :=
    harity.trans hcopy
  rcases input.property row hrow with hthree | hfour
  · left; omega
  · right; omega

/-- Reverse incidence retains every left-row port count, even though
it normalizes edge names and erases geometry-only row labels. -/
theorem caiFuGWBinaryPlaneReverse_leftDegrees
    (P : Presentation 2)
    (input : PlaneInput (caiFuBoundedCopyPresentation P 4)) :
    ((caiFuForwardIncidenceSource P
      (caiFuBoundedCopyPlaneReverseSource P 4 input)).val.left.map
        (fun row => row.ports.length)) =
      input.val.left.map (fun row => row.ports.length) := by
  change ((caiFuReverseGeometry
      (input.val.renameEdges (rawCodeRightMajorPermutation input.val
        input.property.1.2.2.2))).left.map
          (fun row => row.ports.length)) =
    input.val.left.map (fun row => row.ports.length)
  simp [caiFuReverseGeometry, RawCode.mapRowLabels,
    RawCode.renameEdges_left, List.map_map, Row.mapLabel]

/-- The exact complete-incidence source extracted from the bounded
physical model, with no change to its underlying Holant value. -/
noncomputable def caiFuGWBinaryPlaneDegree34ToSource
    (P : Presentation 2)
    (input : CaiFuGWBinaryPlaneDegree34Model P) :
    CaiFuGWBinaryDegree34Source P := by
  refine ⟨caiFuBoundedCopyPlaneReverseSource P 4 input.val, ?_⟩
  intro row hrow
  have hdegree := caiFuGWBinaryPlaneReverse_leftDegrees P input.val
  have hmem : row.ports.length ∈
      input.val.val.left.map (fun old => old.ports.length) := by
    rw [← hdegree]
    exact List.mem_map.mpr ⟨row, hrow, rfl⟩
  obtain ⟨old, hold, heq⟩ := List.mem_map.mp hmem
  simpa [← heq] using input.property old hold

/-- The physical model's partition function equals the official
degree-three/four CSP source value after the paid reverse extraction. -/
theorem caiFuGWBinaryPlaneDegree34ToSource_value
    (P : Presentation 2)
    (input : CaiFuGWBinaryPlaneDegree34Model P) :
    planarHolantTarget (caiFuBoundedCopyPresentation P 4)
        input.val =
      fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)
        (caiFuGWBinaryPlaneDegree34ToSource P input).val := by
  exact caiFuBoundedCopyPlaneReverseSource_value P 4 input.val

/-- One source-paid TM2 translation from the planar Holant model to
the exact degree-three/four complete-incidence CSP representation. -/
noncomputable def caiFuGWBinaryPlaneDegree34ToSourceProgram
    (P : Presentation 2) :
    Program (CaiFuGWBinaryPlaneDegree34Model P)
      (CaiFuGWBinaryDegree34Source P)
      (caiFuGWBinaryPlaneDegree34ModelBitEncoding P)
      (caiFuGWBinaryDegree34SourceBitEncoding P) := by
  let erased := Program.eraseSubtype
    (planeInputBitEncoding (caiFuBoundedCopyPresentation P 4))
    (fun input => ∀ row ∈ input.val.left,
      row.ports.length = 3 ∨ row.ports.length = 4)
  exact ((caiFuBoundedCopyPlaneReverseSourceProgram P 4).comp erased).certifyOutput
    (by intro input; exact (caiFuGWBinaryPlaneDegree34ToSource P input).property)

/-- The model compiler program computes the source of a plane model. -/
@[simp] theorem caiFuGWBinaryPlaneDegree34ToSourceProgram_run_val
    (P : Presentation 2)
    (input : CaiFuGWBinaryPlaneDegree34Model P) :
    ((caiFuGWBinaryPlaneDegree34ToSourceProgram P).run input).val =
      (caiFuGWBinaryPlaneDegree34ToSource P input).val := rfl

end SymPlGH.Bridge
