module

public import SymPlGH.Problem.Native.NativeAtomProbeChart
public import SymPlGH.Problem.Native.NativeCarriedReaderPlacement
public import SymPlGH.Problem.Native.NativeSaturatedAtomProjection
public import SymPlGH.Problem.Native.NativePhysicalSaturationSpan
public import SymPlGH.Problem.Native.NativeProbeFromPassages

/-!
# Both literal readers of the same native saturated current

The common atom projection supplies the probe wire and its
self-dual chart. The same actual passage preserves the entire
physical current. Composing it with the right reader gives the
left reader and reads the permuted rank-one labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "P₀" => C.split.codeAtom
local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => MarkedRectangularOperator.neutralChannelWord side
local notation "hostPair" => Fin.append host host
local notation "pins" => physicalChannelNumbering colour
local notation "number" => physicalMatrixProductPins colour
local notation "S" => physicalPinChart (singleHostNumbering colour)
local notation "η" => (fun _ : I => (1 : ℂ))

end SymPlGH.TwoSorted.NativeUniformCodeModel
