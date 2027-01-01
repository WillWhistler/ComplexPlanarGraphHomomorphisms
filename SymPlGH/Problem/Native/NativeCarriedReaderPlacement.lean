module

public import SymPlGH.Problem.CarriedProbeCoordinateRead
public import SymPlGH.Problem.Native.NativeCarriedAtomReader
public import SymPlGH.Problem.Marked.MarkedSupportedMixedProbe

/-!
# The actual left reader on the ordered saturated-current cut

The placed cable and right reader compose on their original
four sites. The single probe chart at that seam cancels its
normalization, leaving the exact permutation of the host atoms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "P₀" => C.split.codeAtom
local notation "host" => neutralChannelWord side
local notation "hostPair" => Fin.append host host
local notation "pins" => physicalChannelNumbering colour
local notation "number" => physicalMatrixProductPins colour
local notation "K" => physicalPinChart (physicalChannelNumbering colour)
local notation "H" => I×I
local notation "IH" => (1 : Matrix H H ℂ)

end SymPlGH.TwoSorted.NativeUniformCodeModel
