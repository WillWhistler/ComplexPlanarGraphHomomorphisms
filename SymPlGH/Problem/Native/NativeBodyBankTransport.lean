module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredBodyAtLoop
public import SymPlGH.Problem.Native.NativeFoldedInteriorVacua
public import SymPlGH.Problem.Native.NativePaidSignedBankCubes
public import SymPlGH.Problem.Native.NativeReversedSignedCurrentBank
public import SymPlGH.Problem.Native.NativePassageLedgerFieldRead
/-!
# Transport an occupied current past the original signed suffix

The original whole-word crossing gives the literal paid rectangle and
both passage equations. A graft uses that same crossing from the
transported input label to the child's original label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open SymPlGH.CopyPartition SymPlGH.TwoSorted.NativeSourceOneSegment SymPlGH.TwoSorted.NativeBankShoreData
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}

local notation "Port" => NativeBodyPort R embed I
local notation "Packet" => NativeSourceOneSegment sources one

def relativePort {n : ℕ} {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {X : Type}
    [Fintype X] [DecidableEq X] {A : NativePacketCut R embed u p X} {side other : Bool}
    {colour opposite : I ↪ Fin l ⊕ Fin r}
    (F : NativePacketPassage A side colour) (G : NativePacketPassage A other opposite) : Port :=
  ⟨n,u,p,X,A,fun s => if side then (if s then F.operatorᴴ else G.operatorᴴ)
    else (if s then G.operatorᴴ else F.operatorᴴ)⟩

variable {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)

/-- Read the fixed left bank entry at the original source of
the selected suffix. -/
def leftBankPort (a : left.Label) : Port :=
  let entry := left.selectedBankPacket right.control a (sources one)
  relativePort entry.own entry.opposite

/-- Read the fixed right bank entry at the reflected order of
that same source. -/
def rightBankPort (b : right.Label) : Port :=
  let entry := right.selectedBankPacket left.control b ((sources one).mirrorSource left.control)
  relativePort entry.own entry.opposite

attribute [local irreducible] NativeBankShoreData.selectedBankPacket

variable (S : NativeSourceOneSegment sources one)

end SymPlGH.TwoSorted.NativeBodyPort
