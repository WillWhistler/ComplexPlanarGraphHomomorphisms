module

public import SymPlGH.Problem.Cyclic.CyclicFramedCheckerboard
public import SymPlGH.Problem.Native.NativeSingletonCommonWord
/-!
# Common right words inside a cyclic framed palette

The tag period supplies the actual edge and mark reflections in
the local residue palette. Its half-period numbers the ordered
square envelopes and their genuine mates in one exact field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "Block" => D.presentation
local notation "K" => D.presentation.field.K
local notation "half" => (C.tagPeriod / 2)
local notation "Site[" n "," side "]" => (fun _ : Fin n => side)

end SymPlGH.TwoSorted.FramedCyclicPresentation
