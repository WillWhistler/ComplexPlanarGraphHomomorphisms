module

public import SymPlGH.Problem.TwoSorted.TwoSortedBalancedScalarFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedFlaggedPlaneInput
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Fixed edge scalars for single-residue palettes

A fixed scalar multiplies every base-edge factor. The representation
of the graph, its literal marks, and the degree-grade certificate
are preserved on both shores.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped BigOperators

variable {l r : ℕ}

/-- The presentation with its block multiplied by a scalar. -/
def Presentation.edgeScaled (P : Presentation l r) (scale : P.field.K) : Presentation l r :=
  { P with block := fun a b => scale * P.block a b }

variable {P : Presentation l r} (R : ResiduePalette P)

/-- Normalize or restore a fixed scalar on the binary table while
retaining the unary tables and their grading. -/
def ResiduePalette.edgeScaled (scale : P.field.K) : ResiduePalette (P.edgeScaled scale) where
  leftOrder := R.leftOrder
  rightOrder := R.rightOrder
  leftPositive := R.leftPositive
  rightPositive := R.rightPositive
  left_grade := R.left_grade
  right_grade := R.right_grade
  leftGrade_lt := R.leftGrade_lt
  rightGrade_lt := R.rightGrade_lt

/-- The same encoded single-residue word is legal for either palette. -/
def ResiduePalette.edgeScaleEquiv (scale : P.field.K) :
    SingleResidueInput R ≃ SingleResidueInput (R.edgeScaled scale) where
  toFun input := ⟨⟨input.val.graph, input.val.leftMarks, input.val.rightMarks⟩, input.property⟩
  invFun input := ⟨⟨input.val.graph, input.val.leftMarks, input.val.rightMarks⟩, input.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Edge scaling keeps the public record. -/
@[simp] theorem ResiduePalette.edgeScaleEquiv_publicRecord (scale : P.field.K)
    (input : SingleResidueInput R) :
    (R.edgeScaleEquiv scale input).val.publicRecord = input.val.publicRecord := rfl

/-- Edge scaling keeps the graph. -/
@[simp] theorem ResiduePalette.edgeScaleEquiv_graph (scale : P.field.K)
    (input : SingleResidueInput R) :
    (R.edgeScaleEquiv scale input).val.graph = input.val.graph := rfl

/-- Interpret the same literal word in the scaled palette. -/
def ResiduePalette.edgeScaleProgram (scale : P.field.K) :
    Program (SingleResidueInput R) (SingleResidueInput (R.edgeScaled scale))
      (singleResidueBits R) (singleResidueBits (R.edgeScaled scale)) :=
  Program.ofPolytime _ _ (R.edgeScaleEquiv scale) (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (raw := (Program.identity (singleResidueBits R)).polytime)
    · intro input
      rfl
    · intro input
      rfl)

/-- Edge scaling keeps the encoding. -/
@[simp] theorem ResiduePalette.edgeScaleProgram_encode (scale : P.field.K)
    (input : SingleResidueInput R) :
    (singleResidueBits (R.edgeScaled scale)).encode ((R.edgeScaleProgram scale).run input) =
      (singleResidueBits R).encode input := rfl

abbrev TwoSortedSingleResidueEdgeScale.ValueBits (F : ExactFieldPresentation) : BitEncoding F.K :=
  valueBitEncoding F.toValueCodecPresentation
open TwoSortedSingleResidueEdgeScale
abbrev TwoSortedSingleResidueEdgeScale.EdgeBits := prodBitEncoding natBitEncoding natBitEncoding

/-- Count the exact physical edge frames in unary. -/
def GraphCode.edgeLengthProgram :
    Program GraphCode ℕ graphNumericEncoding unaryNatBitEncoding :=
  (framedListLengthUnary EdgeBits).comp GraphCode.edgeRowsProgram

/-- Running `GraphCode.edgeLengthProgram` on `g` returns `g.edges.length`. -/
@[simp] theorem GraphCode.edgeLengthProgram_run (g : GraphCode) :
    GraphCode.edgeLengthProgram.run g = g.edges.length := by
  simp [GraphCode.edgeLengthProgram]

/-- Each supplied edge frame pays for one factor of the fixed scalar. -/
def graphEdgeScalarPowerProgram (F : ExactFieldPresentation) (scale : F.K) :
    Program GraphCode F.K graphNumericEncoding (ValueBits F) := by
  let C := F.toValueCodecPresentation
  let base := constant graphNumericEncoding C.bitEncoding scale
  let markers := unaryMarkers.comp GraphCode.edgeLengthProgram
  let result := C.fieldPowerMarkersProgram.comp (base.fanout markers)
  exact (presentation_value_encoding_adapters C).toStatementProgram.comp result

set_option backward.isDefEq.respectTransparency false in
/-- The program computes the scale raised to the number of edges of the graph. -/
@[simp] theorem graphEdgeScalarPowerProgram_run (F : ExactFieldPresentation) (scale : F.K)
    (g : GraphCode) :
    (graphEdgeScalarPowerProgram F scale).run g = scale ^ g.edges.length := by
  change F.toValueCodecPresentation.fieldPowerMarkersProgram.run
    (scale, List.replicate (GraphCode.edgeLengthProgram.run g) ()) = _
  rw [SymPlGH.Statement.Presentation.fieldPowerMarkersProgram_run,
    List.length_replicate, GraphCode.edgeLengthProgram_run]

end SymPlGH.TwoSorted
