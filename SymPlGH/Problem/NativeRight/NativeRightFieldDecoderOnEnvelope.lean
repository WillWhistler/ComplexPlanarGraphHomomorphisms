module

public import SymPlGH.Problem.NativeField.NativeFieldEnvelopeFactor
public import SymPlGH.Problem.Cyclic.CyclicUnitaryNormalization
public import SymPlGH.Problem.NativeRight.NativeRightSquareEnvelopeResidue
public import SymPlGH.Problem.Marked.MarkedParallelEnvelope
public import SymPlGH.Problem.Marked.MarkedEnvelopeDecoder
public import SymPlGH.Problem.Placed.PlacedFieldDecoderCut
public import SymPlGH.Problem.CommonPresentationField

/-!
# The original right decoder on its reference word

The placed square fan and the occupied field inclusion are
parallel on the two actual charged inputs. Their marked adjoint
plugs into the neutral decoder, keeping the reference-word
projection and all normalizing coefficients exact.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Matrix Classical Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (conj : P.field.K →+* P.field.K)
  (squareChart : FieldReaderClassChart conj (rightSquareRows P) q)
  [Fintype (FieldReaderClass (rightSquareRows P))]
  {rows : Fin q → Fin q × Fin q → P.field.K} {mass : ℕ}
  (fieldChart : FieldReaderClassChart conj rows mass)
  [Fintype (FieldReaderClass rows)]

local notation "embed" => P.field.complexEmbedding
local notation "g" => inverseSquareFundamentalCurrent R
local notation "classAt" => inverseSquareCarrierChart embed conj squareChart
local notation "fieldAt" => fieldClassInclusion fieldChart embed
local notation "rightSites[" m "]" => (fun _ : Fin m => true)
local notation "rightPins" => controlEmbedding q q

end SymPlGH.TwoSorted.FieldReaderCycle
