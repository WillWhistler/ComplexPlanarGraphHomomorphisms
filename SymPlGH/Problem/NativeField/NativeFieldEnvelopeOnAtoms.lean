module

public import SymPlGH.Problem.Native.NativeAtomReaderCoordinates
public import SymPlGH.Problem.Placed.PlacedFieldRange
public import SymPlGH.Problem.NativeField.NativeFieldAmbientRange

/-!
# The occupied field chart as a reader-line envelope

The field range is isometric inside the particular carried
atom chart. The original conjugated field coupon reads this
inclusion at its charged cut. One positive square root of
the fixed mass times class width gives its exact multiplier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount

end SymPlGH.TwoSorted.NativeUniformCodeModel

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (F : MarkedRectangularOperator R rightControl leftOutputs p 0)
  (M : MarkedMirrorPlacement R)
  (conj : P.field.K →+* P.field.K)
  (C : NativeUniformCodeModel R false (leftFieldHostColours q) P.field.complexEmbedding)
  {V : Fin q → Fin q × Fin q → P.field.K} {mass : ℕ}
  (chart : FieldReaderClassChart conj V mass) [Fintype (FieldReaderClass V)]

local notation "embed" => P.field.complexEmbedding
local notation "Atom" => Fin C.split.blockCount

end SymPlGH.TwoSorted.FieldReaderCycle
