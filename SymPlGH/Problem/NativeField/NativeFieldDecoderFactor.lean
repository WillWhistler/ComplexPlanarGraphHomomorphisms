module

public import SymPlGH.Problem.NativeField.NativeFieldReaderResources
public import SymPlGH.Problem.Field.FieldDecoderCutNumbering
public import SymPlGH.Problem.Selected.SelectedReaderPalette
public import SymPlGH.Problem.Native.NativeLeftDecoderWithReaders
public import SymPlGH.Problem.NativeRight.NativeRightDecoderWithReaders

/-!
# The placed factors of a separated field decoder

Each factor uses its literal occupied reference-word chart and exact
coefficient read. The Gram is read on the original colour numbering,
with the field class of the specified mixed powers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The prescribed physical colour numbering of a one-port decoder. -/
def decoderOutput (side : Bool) : Fin q → Fin 1 → Fin q ⊕ Fin q :=
  match side with
  | false => leftColourEmbedding q q
  | true => controlEmbedding q q

/-- The exact supported read of one actual placed decoder and its
original occupied input chart. -/
structure NativeFieldDecoderFactor (R : ResiduePalette P) (side : Bool)
    {Square Field : Type} [Fintype Square] [Fintype Field] [DecidableEq Square] [DecidableEq Field]
    (square : Fin q → Square) (field : Fin q → Field) where
  arity : ℕ
  word : Fin arity → Bool
  charge : Fin arity → R.PortCurrent
  placement : MarkedRectangularOperator R word (fun _ : Fin 1 => side) charge 0
  Input : Type
  inputFinite : Fintype Input
  number : Input → Fin arity → Fin q ⊕ Fin q
  numbering : TypedCutNumbering word number
  chart : Matrix Input (Square × Field) ℂ
  chartIso : letI := inputFinite; chartᴴ*chart=1
  coefficients : ExactFieldPresentation
  scalar : coefficients.K
  scalarLive : scalar ≠ 0
  decoder : Matrix (Fin q) (Square × Field) coefficients.K
  read : letI := inputFinite
    (placement.table.submatrix (decoderOutput side) number).map P.field.complexEmbedding =
      coefficients.complexEmbedding scalar • (decoder.map coefficients.complexEmbedding * chartᴴ)
  width : ℕ
  widthPositive : 0 < width
  phase : Fin q → Fin q → ℂ
  phaseUnit : ∀ y z, ‖phase y z‖ = 1
  phase_diagonal : ∀ y, phase y y = 1
  gram : ∀ y z, let B := decoder.map coefficients.complexEmbedding
    (B*Bᴴ) y z = if square y = square z ∧ field y = field z then (width : ℂ)⁻¹ * phase y z else 0

/-- The original normalized mark, at a pair of specified exponents,
viewed on the unchanged physical colour numbering. -/
def rightRequestedRows {period : ℕ} (conj : P.field.K →+* P.field.K) (f : Fin q → P.field.K)
    (a b : Fin period) : Fin q → Fin q × Fin q → P.field.K :=
  fieldCurrentHost conj (Matrix.of fun x y => P.block x y ^ a.val) (Matrix.of fun x y => P.block x y ^ b.val) f

end SymPlGH.TwoSorted.FieldReaderCycle
