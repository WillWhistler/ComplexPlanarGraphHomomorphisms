module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramOriginalFieldInterpolation
public import SymPlGH.Bridge.SingleRightDynamicBoundaryQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedLeftCopyCorollas

/-!
# Paid dynamic planar queries for powers of an actual binary Gram

A unary marker list pays for the physical Gram-chain length. The
dynamic right-boundary insertion replaces every occurrence of a
temporary right binary table with the same literal chain, preserving
the source rotations and its ordered vertex/port list.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram.OrderedGadget
open scoped Matrix

noncomputable section

variable (P : Presentation 2)
variable (copy : CaiFuNamedLeftCopyTwo P.palette)
variable (right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))

/-- An ordered right binary row with the exact entries of `M`. -/
def caiFuGramMatrixSignature (M : Matrix (Fin 2) (Fin 2) P.K) :
    Statement.Signature P.K 2 where
  arity := 2
  table bits := M (bits 0) (bits 1)

/-- The physical right Gram and every positive chain are circle-free
when the original right binary boundary has no circle. -/
theorem caiFuActualBinaryLeftGramBoundary_circles
    (rightFree : right.gadget.shape.circles = 0) :
    (caiFuActualBinaryLeftGramBoundary copy right).gadget.shape.circles = 0 := by
  have copyFree : copy.boundary.gadget.shape.circles = 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  have first := attachFirst_circles P.palette right copy.boundary (by decide)
    right.uniform_boundaryVertexEnded copy.boundary.uniform_boundaryVertexEnded
  have firstEnded := attachFirst_boundaryVertexEnded P.palette right copy.boundary
    (by decide) right.uniform_boundaryVertexEnded
    copy.boundary.uniform_boundaryVertexEnded
  have second := attachFirst_circles P.palette
    (right.attachTwoPortAtFirst copy.boundary (by decide)) right (by decide)
    firstEnded
    right.uniform_boundaryVertexEnded
  change (((right.attachTwoPortAtFirst copy.boundary (by decide)).attachTwoPortAtFirst
    right (by decide)).relabelColour _).gadget.shape.circles = 0
  rw [PaletteFormalBoundary.relabelColour_circles, second, first,
    rightFree, copyFree]

/-- The Gram power boundary has no circles when the right boundary has none. -/
theorem caiFuBinaryGramPowerBoundary_circles
    (rightFree : right.gadget.shape.circles = 0)
    (markers : List Unit) :
    (caiFuBinaryGramPowerBoundary P copy right markers).gadget.shape.circles = 0 := by
  have copyFree : copy.boundary.gadget.shape.circles = 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  have gramFree := caiFuActualBinaryLeftGramBoundary_circles P copy right rightFree
  change (chosenWidthOneRightStarterBoundary P.palette
      (caiFuActualBinaryLeftGramBoundary copy right)
      (chosenWidthOneFactorTransfer P.palette
        (caiFuActualBinaryLeftGramBoundary copy right) copy.boundary)
      markers).gadget.shape.circles = 0
  rw [chosenWidthOneFactorStarter_circles P.palette
    (caiFuActualBinaryLeftGramBoundary copy right) copy.boundary
    (canonicalSignatureEncoding (valueBitEncoding P) 2)]
  rw [chosenWidthOneFactorTransfer_circles]
  simp [gramFree, copyFree]

/-- A source with the same literal rows and rotations, but with the
temporary right equality table reweighted to the selected Gram power. -/
def caiFuGramPowerReweight
    (binary : Fin 2 → Fin 2 → P.K)
    (markers : List Unit)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature])) :
    PlaneInput (P.extend []
      [caiFuGramMatrixSignature P
        ((caiFuBinaryLeftGramMatrix P binary) ^ (markers.length + 1))]) :=
  planeInputEquivOfSameArityProfile _ _ (by
    intro shore
    cases shore <;> simp [Presentation.extend, Palette.extend,
      paletteSide, caiFuRightEqualitySignature,
      caiFuGramMatrixSignature]) input

/-- Reweighting the Gram power instance does not change the underlying plane input. -/
@[simp] theorem caiFuGramPowerReweight_val
    (binary : Fin 2 → Fin 2 → P.K)
    (markers : List Unit)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature])) :
    (caiFuGramPowerReweight P binary markers input).val = input.val := rfl

/-- This standard-TM2 program consumes a public planar source and a
paid unary chain length, and prints the actual original-palette query. -/
def caiFuBinaryGramDynamicPowerQueryProgram :
    Program (PlaneInput (P.extend [] [caiFuRightEqualitySignature]) × List Unit)
      (PlaneInput P)
      (prodBitEncoding
        (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
        (listBitEncoding unitBitEncoding))
      (planeInputBitEncoding P) :=
  (singleRightDynamicBoundaryQueryProgram P caiFuRightEqualitySignature rfl).comp
    ((Program.identity
      (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))).parallel
      (caiFuBinaryGramPowerProgram P copy right))

/-- Exact source-wide value of the printed query: all temporary EQ₂
rows receive the same selected Gram power. -/
theorem caiFuBinaryGramDynamicPowerQueryProgram_value
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v)
    (rightFree : right.gadget.shape.circles = 0)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature]))
    (markers : List Unit) :
    planarHolantTarget P
      ((caiFuBinaryGramDynamicPowerQueryProgram P copy right).run
        (input, markers)) =
      planarHolantTarget
        (P.extend [] [caiFuGramMatrixSignature P
          ((caiFuBinaryLeftGramMatrix P binary) ^ (markers.length + 1))])
        (caiFuGramPowerReweight P binary markers input) := by
  let actual := caiFuBinaryGramPowerBoundary P copy right markers
  let newSig := caiFuGramMatrixSignature P
    ((caiFuBinaryLeftGramMatrix P binary) ^ (markers.length + 1))
  let newInput := caiFuGramPowerReweight P binary markers input
  have free : actual.gadget.shape.circles = 0 :=
    caiFuBinaryGramPowerBoundary_circles P copy right rightFree markers
  have table (ports : Fin 2 → Fin 2) :
      actual.sourceValue ports =
        (1 : P.K) * closedPaletteSignature (P.palette.extend [] [newSig]) 2
          (true, P.palette.right.length) (ports ∘ Fin.revPerm) := by
    rw [one_mul]
    calc
      actual.sourceValue ports =
          ((caiFuBinaryLeftGramMatrix P binary) ^ (markers.length + 1))
            (ports 0) (ports 1) := by
        have ordered : (![ports 0,ports 1] : Fin 2 → Fin 2) = ports := by
          funext i
          fin_cases i <;> rfl
        rw [← ordered]
        exact caiFuBinaryGramPowerBoundary_value P copy right binary htable
          markers (ports 0) (ports 1)
      _ = closedPaletteSignature (P.palette.extend [] [newSig]) 2
          (true, P.palette.right.length) (ports ∘ Fin.revPerm) := by
        change newSig.table ports = _
        exact (caiFuRightSignature_closedDecoder P.palette newSig ports).symm
  have same := singleRightDynamicBoundaryQueryProgram_same_host P
    caiFuRightEqualitySignature newSig rfl rfl input newInput rfl
    (PaletteLabelledOpenBoundary.ofBoundary actual)
  change planarHolantTarget P
    ((singleRightDynamicBoundaryQueryProgram P caiFuRightEqualitySignature rfl).run
      (input, (caiFuBinaryGramPowerProgram P copy right).run markers)) = _
  rw [caiFuBinaryGramPowerProgram_exact P copy right markers]
  change planarHolantTarget P
    ((singleRightDynamicBoundaryQueryProgram P caiFuRightEqualitySignature rfl).run
      (input, PaletteLabelledOpenBoundary.ofBoundary actual)) = _
  rw [same]
  have value := singleRightDynamicBoundaryQueryProgram_value P newSig rfl newInput
    actual free 1 one_ne_zero table
  rw [one_pow, one_mul] at value
  exact value

end

end SymPlGH.Bridge
