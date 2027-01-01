module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareRangeChart
public import SymPlGH.Problem.Marked.MarkedThreePortPartialTrace
public import SymPlGH.Problem.Marked.MarkedSerialPowerRays
public import SymPlGH.Core.Finite.FiniteAnchoredRangeTransport

/-!
# The physical partial trace at the square host

The cable, diagonal range, and genuine mates assemble on the
original three-port cut. Close only the neutral third strand.
The remaining two currents are those of the square carrier
and its dual, and serial powers use this exact four-port word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH
open scoped Classical Matrix Kronecker BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "R'" => (fun _ : Fin 1 => true)
local notation "Word" => Fin.append R' R'
local notation "Emb" => D.presentation.field.complexEmbedding
local notation "I" => Fin q × (Fin q × Fin q)
local notation "J" => (Fin q × Fin q) × Fin q

variable (positive : 0 < q) (M : MarkedMirrorPlacement (localPalette D entry))
  (edge : ∀ x y : Fin q, D.presentation.field.complexEmbedding (D.presentation.block x y ^ (M.period-1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block x y)))
  (left : ∀ (i : Fin D.presentation.leftFields.length) (x : Fin q),
    D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) x) =
      star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i x)))
  (right : ∀ (i : Fin D.presentation.rightFields.length) (y : Fin q),
    D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) y) =
      star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i y)))

end SymPlGH.TwoSorted.FramedCyclicPresentation
