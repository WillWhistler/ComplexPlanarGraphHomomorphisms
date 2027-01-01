module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareRestrictedCrossing
public import SymPlGH.Core.RestrictedProbePassageLaw
public import SymPlGH.Core.MixedProbeCopyNaturality
public import SymPlGH.Core.MixedProbeCableMultiplication
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# Both COPY laws of the right diagonal crossing

The cable retains COPY on its neutral probe. On the carrier
side the preserved diagonal has coordinate product, so the
matrix-host multiplication law restricts to COPY as well.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH SymPlGH.CopyPartition ChannelProjection
open scoped Classical Matrix Kronecker BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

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
    (chart : FieldReaderClassChart conj (rightSquareRows D.presentation) q)
    (singleton : chart.width = 1)
    (finite : (ResidueBoundaryGadget.rays (localPalette D entry) (operatorContour Word Word)).Finite)

end SymPlGH.TwoSorted.FramedCyclicPresentation
