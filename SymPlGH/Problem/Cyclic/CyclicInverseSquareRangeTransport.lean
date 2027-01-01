module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareOwnUnitary
public import SymPlGH.Problem.Cyclic.CyclicInverseSquareRangeMarginal
public import SymPlGH.Core.MixedProbeCablePoint

/-!
# Transport of the square diagonal range at finite raw type

The normalized read of the actual cable is the ordered
mixed-probe passage of its own-block matrix and the genuine mate.
Both units are transparent. The exact charged marginal therefore
forces transport of the diagonal projection by finite raw type.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH SymPlGH.CopyPartition ChannelProjection
open scoped Classical Matrix Kronecker BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Emb" => D.presentation.field.complexEmbedding
local notation "pin" => decoderOutput true
local notation "N" => Fin q
local notation "Word" => Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)

variable (positive : 0 < q) (conj : D.presentation.field.K →+* D.presentation.field.K)
    (compatible : ∀ z, D.presentation.field.complexEmbedding (conj z) =
      star (D.presentation.field.complexEmbedding z))
    (M : MarkedMirrorPlacement (localPalette D entry))
    (edge : ∀ x y : Fin q, D.presentation.block x y ^ (M.period-1) = conj (D.presentation.block x y))
    (left : ∀ (i : Fin D.presentation.leftFields.length) (x : Fin q),
      D.presentation.leftFields.get (M.leftLabel i) x = conj (D.presentation.leftFields.get i x))
    (right : ∀ (i : Fin D.presentation.rightFields.length) (y : Fin q),
      D.presentation.rightFields.get (M.rightLabel i) y = conj (D.presentation.rightFields.get i y))

end SymPlGH.TwoSorted.FramedCyclicPresentation
