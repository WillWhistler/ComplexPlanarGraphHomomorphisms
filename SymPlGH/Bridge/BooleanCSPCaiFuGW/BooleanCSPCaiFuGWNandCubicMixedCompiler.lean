module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWNandIndependentSetValue
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandTypedPlanarProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomGraphCode

/-!
# Unary-free cubic planar graph to the one-binary NAND incidence source

The signed-NAND printer already constructs a complete planar RawCode
from an abstract planar mixed graph. On unary-free inputs its numeric
language contains only the NAND binary. We reuse that paid graph-to-map
printer, certify the one-binary language, and retain the cubic degree
promise as a typed source. Published hardness of this cubic planar
graph class remains a separate theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- A unary-free planar graph whose printed physical variable rows
all have degree three. The row condition counts a loop twice. -/
abbrev CaiFuGWNandCubicMixedSource :=
  {input : CaiFuSignedNandPlanarSource //
    input.val.unaries = [] ∧
      ∀ row ∈ (caiFuSignedNandCandidateRawCode
        caiFuGWNandDegree34Palette input).left,
        row.ports.length = 3 }

/-- The bit encoding of `CaiFuGWNandCubicMixedSource`. -/
noncomputable def caiFuGWNandCubicMixedSourceBitEncoding :
    SymPlGH.BitEncoding CaiFuGWNandCubicMixedSource :=
  SymPlGH.BitEncoding.restrict
    (SymPlGH.BitEncoding.restrict
      MixedCode.encoding.toFinEncoding (MixedCode.PlanarValid 1 1))
    (fun input =>
      input.val.unaries = [] ∧
        ∀ row ∈ (caiFuSignedNandCandidateRawCode
          caiFuGWNandDegree34Palette input).left,
          row.ports.length = 3)

/-- Without unary occurrences, the source's old two-label numeric
writer is well formed over the literal one-binary NAND language. -/
theorem caiFuGWNandMixed_numericWellFormed
    (input : CaiFuSignedNandPlanarSource) (noUnary : input.val.unaries = []) :
    (mixedToBinaryUnaryRaw input.val).WellFormed
      (languageOfList
        caiFuGWNandSinglePresentation.palette.right).toIndexedArityFamily := by
  rw [caiFuGWBinarySingle_language, matrixLanguage_family]
  constructor
  intro item hitem
  have hbinary : item ∈ input.val.edges.map (fun edge =>
      ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint)) := by
    simpa [mixedToBinaryUnaryRaw, noUnary] using hitem
  obtain ⟨edge, hedge, rfl⟩ := List.mem_map.mp hbinary
  have hv := input.property.1.1 edge hedge
  refine ⟨by simp [SymPlGH.Problem.GraphMatrix.binaryFamily], ?_, ?_⟩
  · rfl
  · intro value hvalue
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvalue
    rcases hvalue with hfirst | hsecond
    · subst value
      exact hv.1
    · subst value
      exact hv.2.1

/-- The numeric writer keeps the original graph's ordered edge
occurrences exactly; erasing source binary labels introduces no new
vertices or constraints. -/
theorem caiFuGWNandMixed_numeric_eq_graphCode
    (input : CaiFuSignedNandPlanarSource) (noUnary : input.val.unaries = []) :
    mixedToBinaryUnaryRaw input.val =
      (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
        input.val.underlying
        (input.val.underlying_valid input.property.1)).val := by
  apply RawInstance.ext
  · rfl
  · simp [mixedToBinaryUnaryRaw, noUnary,
      SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode,
      SymPlGH.Problem.GraphMatrix.ofEdges,
      SymPlGH.Problem.GraphMatrix.sourceEdges,
      MixedCode.underlying]
    rw [← List.ofFn_getElem_eq_map input.val.edges
      (fun edge =>
        ({ label := 0, scope := [edge.1, edge.2.1] } : RawConstraint))]
    congr 1

/-- The binary-unary raw code of a cubic mixed source is the local code of its underlying graph. -/
theorem caiFuGWNandCubicMixed_numeric_eq_graphCode
    (input : CaiFuGWNandCubicMixedSource) :
    mixedToBinaryUnaryRaw input.val.val =
      (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
        input.val.val.underlying
        (input.val.val.underlying_valid input.val.property.1)).val :=
  caiFuGWNandMixed_numeric_eq_graphCode input.val input.property.1

/-- The planar geometry and paid rows certify the output
under the one-binary NAND language, rather than the old binary-unary
language. -/
theorem caiFuGWNandMixed_rawPlanarValid
    (input : CaiFuSignedNandPlanarSource) (noUnary : input.val.unaries = []) :
    RawPlanarIncidenceValid
      caiFuGWNandSinglePresentation
      (languageOfList
        caiFuGWNandSinglePresentation.palette.right)
      (mixedToBinaryUnaryRaw input.val,
        caiFuSignedNandCandidateRawCode
          caiFuGWNandDegree34Palette input) := by
  let code := mixedToBinaryUnaryRaw input.val
  let raw := caiFuSignedNandCandidateRawCode
    caiFuGWNandDegree34Palette input
  have hrows := caiFuSignedNandCandidateRawCode_leftRows
    caiFuGWNandDegree34Palette input
  have hnumeric : raw.toNumeric =
      physicalBooleanCSPBaseNumericProgram.run
        (code, raw.left.map
          (fun row => row.ports.map Fin.val)) := by
    rw [hrows]
    exact caiFuSignedNandCandidateRawCode_toNumeric
      caiFuGWNandDegree34Palette input
  have haccepted : physicalRawRotationValidityProgram.run
      (code, raw.left.map
        (fun row => row.ports.map Fin.val)) = true := by
    rw [hrows]
    simpa only [code, caiFuSignedNandCandidateRowsProgram_run]
      using caiFuSignedNandCandidateRowsProgram_accepted input
  exact rawPlanarIncidenceValid_of_baseNumeric
    caiFuGWNandSinglePresentation
    (languageOfList caiFuGWNandSinglePresentation.palette.right)
    code (caiFuGWNandMixed_numericWellFormed input noUnary) raw
    (caiFuSignedNandCandidateRawCode_leftIncidence
      caiFuGWNandDegree34Palette input)
    (caiFuSignedNandCandidateRawCode_rightIncidence
      caiFuGWNandDegree34Palette input)
    hnumeric haccepted
    (caiFuSignedNandCandidateRawCode_isPlane
      caiFuGWNandDegree34Palette input)

/-- The compiled cubic mixed source is a valid raw planar incidence instance. -/
theorem caiFuGWNandCubicMixed_rawPlanarValid
    (input : CaiFuGWNandCubicMixedSource) :
    RawPlanarIncidenceValid caiFuGWNandSinglePresentation
      (languageOfList caiFuGWNandSinglePresentation.palette.right)
      (mixedToBinaryUnaryRaw input.val.val,
        caiFuSignedNandCandidateRawCode caiFuGWNandDegree34Palette input.val) :=
  caiFuGWNandMixed_rawPlanarValid input.val input.property.1

/-- The certified physical graph printer lands in the exact
degree-three/four one-binary source. -/
noncomputable def caiFuGWNandCubicMixedToDegree34
    (input : CaiFuGWNandCubicMixedSource) :
    CaiFuGWBinaryDegree34Source
      caiFuGWNandSinglePresentation := by
  let raw := caiFuSignedNandCandidateRawCode
    caiFuGWNandDegree34Palette input.val
  let source : FixedLanguageRawPlanarIncidenceSource
      caiFuGWNandSinglePresentation
      (languageOfList
        caiFuGWNandSinglePresentation.palette.right) :=
    ⟨(mixedToBinaryUnaryRaw input.val.val, raw),
      caiFuGWNandCubicMixed_rawPlanarValid input⟩
  refine ⟨source, ?_⟩
  intro row hrow
  have hraw : row ∈ raw.left := by
    change row ∈ raw.left at hrow
    exact hrow
  left
  exact input.property.2 row hraw

set_option backward.proofsInPublic true in
/-- The signed-NAND graph-to-incidence machine is reused byte for
byte, then its output is certified as a one-binary cubic source.
No unary row is printed. -/
noncomputable def caiFuGWNandCubicMixedToDegree34Program :
    Program CaiFuGWNandCubicMixedSource
      (CaiFuGWBinaryDegree34Source
        caiFuGWNandSinglePresentation)
      caiFuGWNandCubicMixedSourceBitEncoding
      (caiFuGWBinaryDegree34SourceBitEncoding
        caiFuGWNandSinglePresentation) := by
  let sourceBits := SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding (MixedCode.PlanarValid 1 1)
  let erased := Program.eraseSubtype sourceBits
    (fun input : CaiFuSignedNandPlanarSource =>
      input.val.unaries = [] ∧
        ∀ row ∈ (caiFuSignedNandCandidateRawCode
          caiFuGWNandDegree34Palette input).left,
          row.ports.length = 3)
  let pair :=
    (caiFuSignedNandCandidatePairProgram
      caiFuGWNandDegree34Palette).comp erased
  let typed := pair.certifyOutput (by
    intro input
    change RawPlanarIncidenceValid
      caiFuGWNandSinglePresentation
      (languageOfList
        caiFuGWNandSinglePresentation.palette.right)
      (mixedToBinaryUnaryRaw input.val.val,
        caiFuSignedNandCandidateRawCode
          caiFuGWNandDegree34Palette input.val)
    exact caiFuGWNandCubicMixed_rawPlanarValid input)
  exact typed.certifyOutput (by
    intro input
    exact (caiFuGWNandCubicMixedToDegree34 input).property)

/-- The program to the degree-three-and-four source writes the binary-unary raw code and its
    candidate code. -/
@[simp] theorem caiFuGWNandCubicMixed_toDegree34Program_run_val
    (input : CaiFuGWNandCubicMixedSource) :
    ((caiFuGWNandCubicMixedToDegree34Program.run input).val).val =
      (mixedToBinaryUnaryRaw input.val.val,
        caiFuSignedNandCandidateRawCode
          caiFuGWNandDegree34Palette input.val) := by
  rfl

/-- The graph recovered from the paid output is literally the
original source graph code after forgetting its fixed binary label. -/
theorem caiFuGWNandCubicMixed_output_graphCode
    (input : CaiFuGWNandCubicMixedSource) :
    caiFuGWNandDegree34GraphCode
      (caiFuGWNandCubicMixedToDegree34Program.run input) =
      SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
        input.val.val.underlying
        (input.val.val.underlying_valid input.val.property.1) := by
  apply Subtype.ext
  change mixedToBinaryUnaryRaw input.val.val = _
  exact caiFuGWNandCubicMixed_numeric_eq_graphCode input

/-- The costed cubic graph printer's target value is the exact number
of vertex covers of its certified output graph. -/
theorem caiFuGWNandCubicMixed_toDegree34Program_value
    (input : CaiFuGWNandCubicMixedSource) :
    fixedLanguageRawPlanarIncidenceCSPValue
        caiFuGWNandSinglePresentation
        (languageOfList
          caiFuGWNandSinglePresentation.palette.right)
        (caiFuGWNandCubicMixedToDegree34Program.run input).val =
      (Nat.card {cover : Finset
          (Fin (caiFuGWNandDegree34GraphCode
            (caiFuGWNandCubicMixedToDegree34Program.run input)).val.variableCount) //
        GraphVertexCover
          (edgesOfCode (caiFuGWNandDegree34GraphCode
            (caiFuGWNandCubicMixedToDegree34Program.run input))) cover} : ℚ) := by
  rw [caiFuGWNandDegree34_value_eq_independentSets]
  exact congrArg (fun count : ℕ => (count : ℚ))
    (graphIndependent_card_eq_vertexCover_card _)

/-- The paid planar graph printer preserves the source's vertex-cover
count literally, before any paper-level hardness assertion. -/
theorem caiFuGWNandCubicMixed_sourceValue
    (input : CaiFuGWNandCubicMixedSource) :
    fixedLanguageRawPlanarIncidenceCSPValue
        caiFuGWNandSinglePresentation
        (languageOfList
          caiFuGWNandSinglePresentation.palette.right)
        (caiFuGWNandCubicMixedToDegree34Program.run input).val =
      (Nat.card {cover : Finset
          (Fin (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
            input.val.val.underlying
            (input.val.val.underlying_valid input.val.property.1)).val.variableCount) //
        GraphVertexCover
          (edgesOfCode (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
            input.val.val.underlying
            (input.val.val.underlying_valid input.val.property.1))) cover} : ℚ) := by
  rw [caiFuGWNandCubicMixed_toDegree34Program_value,
    caiFuGWNandCubicMixed_output_graphCode]

end SymPlGH.Bridge
