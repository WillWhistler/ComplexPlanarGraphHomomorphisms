module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZCubicCoverHardness
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFixedDegreeModelTransport

/-!
# The cubic NAND seed on the official plane model

The complete-incidence source already contains the ordered planar rows.
The fixed-copy compiler relabels each left row by its arity and prints
the official plane word. In particular, the cubic cover hard source
gives a model in which every equality vertex has degree three.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Problem.CSP

noncomputable section

/-- The reverse direction of the model-to-incidence
compiler, using the fixed-copy printer at bound four. -/
def caiFuGWBinaryDegree34ToPlaneModelProgram
    (P : Presentation 2) :
    Program (CaiFuGWBinaryDegree34Source P)
      (CaiFuGWBinaryPlaneDegree34Model P)
      (caiFuGWBinaryDegree34SourceBitEncoding P)
      (caiFuGWBinaryPlaneDegree34ModelBitEncoding P) :=
  ((caiFuFixedDegreeCopyPlaneInputProgram P 4).comp
    (caiFuGWBinaryDegree34ToFixedDegreeProgram P)).certifyOutput (by
    intro input row hrow
    change row ∈ (caiFuLeftArityRelabel (caiFuForwardIncidenceSource P input.val).val).left
      at hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    exact input.property old hold)

/-- The left arities are literally the old left arities in order. -/
theorem caiFuGWBinaryDegree34ToPlaneModel_leftDegrees
    (P : Presentation 2) (input : CaiFuGWBinaryDegree34Source P) :
    ((caiFuGWBinaryDegree34ToPlaneModelProgram P).run input).val.val.left.map
        (fun row => row.ports.length) =
      input.val.val.2.left.map (fun row => row.ports.length) := by
  change (((caiFuFixedDegreeCopyPlaneInputProgram P 4).comp
    (caiFuGWBinaryDegree34ToFixedDegreeProgram P)).run input).val.left.map
      (fun row => row.ports.length) = _
  rw [Program.comp_run, caiFuFixedDegreeCopyPlaneInputProgram_run]
  change (caiFuLeftArityRelabel input.val.val.2).left.map
    (fun row => row.ports.length) = _
  simp [caiFuLeftArityRelabel, RawCode.mapRowLabels, Row.mapLabel, List.map_map]

/-- The binary degree-three-and-four source has the same planar value in the plane model. -/
theorem caiFuGWBinaryDegree34ToPlaneModel_value
    (P : Presentation 2) (input : CaiFuGWBinaryDegree34Source P) :
    planarHolantTarget (caiFuBoundedCopyPresentation P 4)
        ((caiFuGWBinaryDegree34ToPlaneModelProgram P).run input).val =
      fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right) input.val := by
  change planarHolantTarget (caiFuBoundedCopyPresentation P 4)
    (((caiFuFixedDegreeCopyPlaneInputProgram P 4).comp
      (caiFuGWBinaryDegree34ToFixedDegreeProgram P)).run input) = _
  rw [Program.comp_run, caiFuFixedDegreeCopyPlaneInputProgram_run]
  exact caiFuFixedDegreeCopyPlaneInput_value P 4
    (CaiFuGWBinaryDegree34Source.toFixedDegree P input)

abbrev P_booleanCSPCaiFuGWNandFixedDegreeSource := caiFuGWNandSinglePresentation
abbrev Source_booleanCSPCaiFuGWNandFixedDegreeSource := CaiFuXZZCubicBipartitePlaneSource
abbrev BooleanCSPCaiFuGWNandFixedDegreeSource.Target := CaiFuGWBinaryPlaneFixedDegreeModel P_booleanCSPCaiFuGWNandFixedDegreeSource 3
open BooleanCSPCaiFuGWNandFixedDegreeSource
abbrev BooleanCSPCaiFuGWNandFixedDegreeSource.SourceBits := caiFuXZZCubicBipartitePlaneSourceBitEncoding
abbrev BooleanCSPCaiFuGWNandFixedDegreeSource.TargetBits := caiFuGWBinaryPlaneFixedDegreeModelBitEncoding P_booleanCSPCaiFuGWNandFixedDegreeSource 3
abbrev BooleanCSPCaiFuGWNandFixedDegreeSource.Answer := valueBitEncoding P_booleanCSPCaiFuGWNandFixedDegreeSource

theorem cubicIncidence_leftDegree (input : Source_booleanCSPCaiFuGWNandFixedDegreeSource)
    (row : Row (caiFuXZZPublicToNandDegree34Program.run input).val.val.2.edgeCount)
    (hrow : row ∈ (caiFuXZZPublicToNandDegree34Program.run input).val.val.2.left) :
    row.ports.length = 3 := by
  let cubic := (CaiFuXZZCubicBipartitePlaneSource.toGraphCubic input).toPrintedCubic
  change row ∈ (caiFuSignedNandCandidateRawCode
    caiFuGWNandDegree34Palette cubic.val).left at hrow
  exact cubic.property.2 row hrow

/-- The physical model word printed from a cubic bipartite plane cover
has only EQ₃ left vertices, with the single original NAND label. -/
def caiFuXZZPublicToNandFixedThreeProgram :
    Program Source_booleanCSPCaiFuGWNandFixedDegreeSource Target SourceBits TargetBits :=
  ((caiFuGWBinaryDegree34ToPlaneModelProgram P_booleanCSPCaiFuGWNandFixedDegreeSource).comp
    caiFuXZZPublicToNandDegree34Program).certifyOutput (by
    intro input row hrow
    let incidence := caiFuXZZPublicToNandDegree34Program.run input
    have hlen : row.ports.length ∈
        ((caiFuGWBinaryDegree34ToPlaneModelProgram P_booleanCSPCaiFuGWNandFixedDegreeSource).run incidence).val.val.left.map
          (fun old => old.ports.length) :=
      List.mem_map.mpr ⟨row, hrow, rfl⟩
    rw [caiFuGWBinaryDegree34ToPlaneModel_leftDegrees] at hlen
    obtain ⟨old, hold, hdegree⟩ := List.mem_map.mp hlen
    exact hdegree.symm.trans (cubicIncidence_leftDegree input old hold))

/-- The finite-query reduction from the public XZZ vertex-cover source to the cubic NAND model. -/
def caiFuXZZPublicToNandFixedThreeFiniteQuery :
    StructuredFiniteQuery SourceBits TargetBits Answer Answer
      caiFuXZZPublicVertexCoverValue
      (fun input : Target =>
        planarHolantTarget (caiFuBoundedCopyPresentation P_booleanCSPCaiFuGWNandFixedDegreeSource 4) input.val.val) :=
  ({ transformProgram := caiFuXZZPublicToNandFixedThreeProgram
     recoverProgram := projectSecond SourceBits Answer
     correct := by
       intro input
       change planarHolantTarget (caiFuBoundedCopyPresentation P_booleanCSPCaiFuGWNandFixedDegreeSource 4)
         ((caiFuGWBinaryDegree34ToPlaneModelProgram P_booleanCSPCaiFuGWNandFixedDegreeSource).run
           (caiFuXZZPublicToNandDegree34Program.run input)).val = _
       rw [caiFuGWBinaryDegree34ToPlaneModel_value]
       exact caiFuXZZPublicToNandDegree34_value input } :
    ProgramRecovery SourceBits TargetBits Answer Answer
      caiFuXZZPublicVertexCoverValue
      (fun input : Target =>
        planarHolantTarget (caiFuBoundedCopyPresentation P_booleanCSPCaiFuGWNandFixedDegreeSource 4) input.val.val)).toStructuredFiniteQuery 0

/-- The unconditional fixed-degree-three planar NAND model hard seed. -/
theorem cai_fu_gw_nand_fixed_three_encoded_hard :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard P_booleanCSPCaiFuGWNandFixedDegreeSource 3 := by
  intro problem
  obtain ⟨source⟩ := caiFuXZZPublicCubicCover_finiteHard problem
  let reduction := caiFuXZZPublicToNandFixedThreeFiniteQuery.comp source
  obtain ⟨constant, exponent, bound⟩ := caiFuGWBinaryPlaneDegree34_polynomialOutputSize P_booleanCSPCaiFuGWNandFixedDegreeSource
  exact ⟨reduction.toOneRoundAdaptive ⟨constant, exponent, fun input => bound input.val⟩⟩

end

end SymPlGH.Bridge
