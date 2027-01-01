module

public import SymPlGH.Problem.NativeField.NativeFieldDecoderFactor
public import SymPlGH.Problem.Selected.SelectedUnaryAnchors
public import SymPlGH.Problem.Native.NativeDecoderSeparation

/-!
# Pay a separated decoder in the original marked palette

The joint decoder uses the product of the original occupied charts.
The payment retains every ordered input position and multiplies the
fixed exact placement scalar by the nonzero substitution factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Envelope
open SymPlGH.OrderedGraphDisk (blockPins)
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- An actual decoder on a physical shore, up to its exact nonzero
placement scalar, with the coisometric read in a fixed coefficient field. -/
structure ExactSeparatedDecoder (R : ResiduePalette P) (side : Bool) (L : ExactFieldPresentation) where
  arity : ℕ
  word : Fin arity → Bool
  charge : Fin arity → R.PortCurrent
  placement : MarkedRectangularOperator R word (fun _ : Fin 1 => side) charge 0
  Input : Type
  Carrier : Type
  inputFinite : Fintype Input
  carrierFinite : Fintype Carrier
  carrierEq : DecidableEq Carrier
  number : Input → Fin arity → Fin q ⊕ Fin q
  numbering : TypedCutNumbering word number
  chart : Matrix Input Carrier ℂ
  chartIso : letI := inputFinite; letI := carrierEq; chartᴴ*chart=1
  decoder : Matrix (Fin q) Carrier L.K
  placementScale : L.K
  placementLive : placementScale ≠ 0
  gramScale : L.K
  gramLive : gramScale ≠ 0
  table : letI := carrierFinite
    (placement.table.submatrix (decoderOutput side) number).map P.field.complexEmbedding =
      L.complexEmbedding placementScale • (decoder.map L.complexEmbedding * chartᴴ)
  gram : letI := carrierFinite
    let D := decoder.map L.complexEmbedding
    D*Dᴴ = L.complexEmbedding gramScale • (1 : Matrix (Fin q) (Fin q) ℂ)

namespace PlacedUnaryPalette

variable (A : PlacedUnaryPalette R)

/-- The chosen combined decoder keeps the original factor inputs and
their occupied coordinates in the same dependent product order. -/
structure ExactSeparatorFactorRead {side : Bool} {n : ℕ} {Square : Type}
    {FieldClass : Fin (n+1) → Type} [Fintype Square] [DecidableEq Square]
    [∀ i, Fintype (FieldClass i)] [∀ i, DecidableEq (FieldClass i)]
    {square : Fin q → Square} {field : ∀ i, Fin q → FieldClass i}
    (factor : ∀ i, NativeFieldDecoderFactor A.residuePalette side square (field i))
    {L : ExactFieldPresentation} (coeff : ∀ i, Matrix (Fin q) (Square × FieldClass i) L.K)
    (output : ExactSeparatedDecoder R side L) where
  arity : output.arity = ∑ i, (factor i).arity
  input : output.Input ≃ ∀ i, (factor i).Input
  carrier : output.Carrier ≃ ∀ i, Square × FieldClass i
  numbering : ∀ x, output.number x ∘ Fin.cast arity.symm =
    blockPins (fun i => (factor i).arity) (fun i => (factor i).number (input x i))
  word : output.word ∘ Fin.cast arity.symm =
    blockPins (fun i => (factor i).arity) (fun i => (factor i).word)
  currents : output.charge ∘ Fin.cast arity.symm =
    blockPins (fun i => (factor i).arity) (fun i => (factor i).charge)
  chart : output.chart = (productDecoderChart (fun i => (factor i).chart)).submatrix input carrier
  decoder : output.decoder = (productDecoder coeff).submatrix id carrier
  gramScale : output.gramScale = ∏ i, ((factor i).width : L.K)⁻¹

end PlacedUnaryPalette
end SymPlGH.TwoSorted
