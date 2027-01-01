module

public import SymPlGH.Problem.Initial.InitialDegreeTwoReplay

/-!
# Bind the first host slot to its original marked word

The selected host has one newly forwarded fringe. Its handle reads
the selected original field label in the already printed word deck.
The same theorem reads the original word on either shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.UnitEquation SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "Input" => FieldedNonzeroConnectedInput D.residuePalette
local notation "E" => ScalarLedger G k
private abbrev graph (x : Input) := x.val.val.val.val.graph
private abbrev map (x : Input) := publicBlockFaceMap (graph D x)

attribute [local irreducible] publicBoundaryDiscMap framedInitialDegreeTwoReplayProgram
  framedInitialDegreeTwoDecoderLabelProgram
  framedInitialDegreeTwoHostRosterProgram framedInitialDecoderPacketWordProgram

end SymPlGH.Record
