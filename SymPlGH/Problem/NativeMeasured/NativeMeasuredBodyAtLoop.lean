module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredBodyClosure
public import SymPlGH.Problem.Native.NativeFoldedGenuineSignedCap
public import SymPlGH.Problem.Native.NativePaidInteriorNatural

/-!
# Read the signed old body on the original numbered loop

The retained leads compare with the two original children at the
selected Cat. An ordered input expansion and a change of coordinates
on the output are the only operations after the numbered body caps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open SymPlGH.CopyPartition SymPlGH.PhysicalPassage SymPlGH.NativeOwner SymPlGH.TwoSorted.NativeSourceOneSegment
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}

local notation "Port" => NativeBodyPort R embed I
local notation "Packet" => NativeSourceOneSegment sources one

/-- The read of a source-one packet keeps the same marked word. -/
def atPacket (A : Packet) : Port := ofPacket A.val.packet

/-- The inverse passage at a packet is the adjoint of the shore operator. -/
@[simp] theorem atPacket_inverse (A : Packet) (side : Bool) :
    (atPacket A).inverse side = (A.shoreOperator side)ᴴ := by
  cases side <;> rfl

variable (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

end SymPlGH.TwoSorted.NativeBodyPort
