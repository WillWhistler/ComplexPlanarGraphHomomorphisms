module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareRangeTransport
public import SymPlGH.Core.ProbeCompressionFaithful
public import SymPlGH.Core.CopyExchangeProjection

/-!
# The normalized crossing on the right diagonal code

The physical diagonal inclusion sends one colour to the same
colour at the carrier and its dual. Restrict the unitary cable
using that inclusion. The resulting normalized matrix reads the
original placed sandwich with its fixed scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Emb" => D.presentation.field.complexEmbedding
local notation "pin" => decoderOutput true
local notation "N" => Fin q
local notation "Word" => Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)
local notation "J" => (coordinateCopy (C := N))

variable (positive : 0 < q) (conj : D.presentation.field.K →+* D.presentation.field.K)
    (compatible : ∀ z, D.presentation.field.complexEmbedding (conj z) =
      star (D.presentation.field.complexEmbedding z))
    (M : MarkedMirrorPlacement (localPalette D entry))
    (edge : ∀ x y : Fin q, D.presentation.block x y ^ (M.period-1) = conj (D.presentation.block x y))
    (left : ∀ (i : Fin D.presentation.leftFields.length) (x : Fin q),
      D.presentation.leftFields.get (M.leftLabel i) x = conj (D.presentation.leftFields.get i x))
    (right : ∀ (i : Fin D.presentation.rightFields.length) (y : Fin q),
      D.presentation.rightFields.get (M.rightLabel i) y = conj (D.presentation.rightFields.get i y))

variable (chart : FieldReaderClassChart conj (rightSquareRows D.presentation) q)
    (singleton : chart.width = 1)

variable (finite : (ResidueBoundaryGadget.rays (localPalette D entry) (operatorContour Word Word)).Finite)

end SymPlGH.TwoSorted.FramedCyclicPresentation
