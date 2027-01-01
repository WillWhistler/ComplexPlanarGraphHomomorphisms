module

public import SymPlGH.Problem.Binary.BinaryUnaryCSPUnaryWriter
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomQueryProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured

/-!
# Physical mixed-to-checked-CSP query compiler

The source-paid graph writer prints the vertex count and all
binary edge constraints. The unary writer prints the remaining ordered
constraints. A framed append combines both lists, and the checked
output uses exactly the resulting raw complexity word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem
open SymPlGH.Problem.CSP

abbrev BinaryUnaryCSPWriter.C := RawConstraint.bitEncoding
open BinaryUnaryCSPWriter
abbrev BinaryUnaryCSPWriter.E := listBitEncoding C
abbrev U_binaryUnaryCSPWriter := unaryNatBitEncoding
abbrev BinaryUnaryCSPWriter.Fields := prodBitEncoding U_binaryUnaryCSPWriter E
abbrev BinaryUnaryCSPWriter.Raw := RawInstance.complexityBitEncoding

noncomputable def rawFromFieldsProgram :
    Program (ℕ × List RawConstraint) RawInstance Fields Raw := by
  have hpoly : PolytimeComputable Fields Raw
      RawInstance.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawInstance.deserialise)
      (raw := (Program.identity Fields).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ RawInstance.deserialise hpoly

/-- The complete raw CSP word is physically printed from the source
mixed word at polynomial bit cost. -/
noncomputable def mixedRawBinaryUnaryProgram :
    Program MixedCode RawInstance
      MixedCode.encoding.toFinEncoding Raw := by
  let edges := GraphMatrix.mixedEdgeConstraintsProgram
  let unaries := mixedUnaryConstraintsProgram
  let constraints :=
    (appendFramedList C).comp (edges.fanout unaries)
  let fields := GraphMatrix.mixedVertexCountProgram.fanout constraints
  exact rawFromFieldsProgram.comp fields

/-- Running `mixedRawBinaryUnaryProgram` on `g` returns `mixedToBinaryUnaryRaw g`. -/
@[simp] theorem mixedRawBinaryUnaryProgram_run (g : MixedCode) :
    mixedRawBinaryUnaryProgram.run g = mixedToBinaryUnaryRaw g := by
  apply RawInstance.ext
  · rfl
  · simp [mixedRawBinaryUnaryProgram, rawFromFieldsProgram,
      mixedToBinaryUnaryRaw]
    rfl

/-- Checked input type for one fixed binary/unary CSP language. -/
abbrev BinaryUnaryCheckedInput {q labels : ℕ} {P : Presentation q}
    {weight : Fin q → ℕ → P.field.K}
    (D : FiniteDegreeWeightPalette P weight labels) :=
  CheckedRawCSP (binaryUnaryLanguage D)

/-- The source promise supplies both label/range checks and planarity;
the checked CSP code retains the label/range part. -/
def mixedToBinaryUnaryChecked
    {q labels : ℕ} {P : Presentation q}
    {weight : Fin q → ℕ → P.field.K}
    (D : FiniteDegreeWeightPalette P weight labels)
    (input : {g : MixedCode // g.PlanarValid 1 labels}) :
    BinaryUnaryCheckedInput D :=
  ⟨mixedToBinaryUnaryRaw input.val,
    mixedToBinaryUnaryRaw_wellFormed input.val input.property.1⟩

/-- The public source mixed code compiles to the literal checked-CSP
word without a host-language computation hidden in the proof. -/
noncomputable def mixedToBinaryUnaryCheckedProgram
    {q labels : ℕ} {P : Presentation q}
    {weight : Fin q → ℕ → P.field.K}
    (D : FiniteDegreeWeightPalette P weight labels) :
    Program {g : MixedCode // g.PlanarValid 1 labels}
      (BinaryUnaryCheckedInput D)
      (SymPlGH.BitEncoding.restrict
        MixedCode.encoding.toFinEncoding
        (MixedCode.PlanarValid 1 labels))
      (checkedRawCSPBitEncoding (binaryUnaryLanguage D)) := by
  have hpoly : PolytimeComputable
      (SymPlGH.BitEncoding.restrict
        MixedCode.encoding.toFinEncoding
        (MixedCode.PlanarValid 1 labels))
      (checkedRawCSPBitEncoding (binaryUnaryLanguage D))
      (mixedToBinaryUnaryChecked D) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := mixedToBinaryUnaryChecked D)
      (raw := mixedRawBinaryUnaryProgram.polytime)
    · intro _; rfl
    · intro input
      rw [mixedRawBinaryUnaryProgram_run]
      rfl
  exact Program.ofPolytime _ _ (mixedToBinaryUnaryChecked D) hpoly

/-- Running `mixedToBinaryUnaryCheckedProgram` on `input` returns `mixedToBinaryUnaryChecked D
    input`. -/
@[simp] theorem mixedToBinaryUnaryCheckedProgram_run
    {q labels : ℕ} {P : Presentation q}
    {weight : Fin q → ℕ → P.field.K}
    (D : FiniteDegreeWeightPalette P weight labels)
    (input : {g : MixedCode // g.PlanarValid 1 labels}) :
    (mixedToBinaryUnaryCheckedProgram D).run input =
      mixedToBinaryUnaryChecked D input := rfl

end SymPlGH.GHStatement
