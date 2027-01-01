module

public import SymPlGH.Problem.Native.NativePaidInteriorBlocks
public import SymPlGH.Problem.Native.NativeFoldedRightOwner

/-!
# Read the assigned vacuum of a placed folded interior

The ordered old body comes from its two actual bank cuts. The
opposite vacuum is read on its original side. The remaining owner
is natural on the assigned shore and its filled state is the read
of the same original two-bank body.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.CopyPartition SymPlGH.PhysicalPassage SymPlGH.TwoSorted.NativeSourceOneSegment SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {L : NativeUniformCodeModel R false lc embed} {V : NativeUniformCodeModel R true rc embed}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (left : NativeBankShoreData L) (right : NativeBankShoreData V)

local notation "LeftAtom" => Fin L.split.blockCount
local notation "RightAtom" => Fin V.split.blockCount
local notation "Empty" => NativePacketCut.empty R embed

variable {ell : left.Label} {rho : right.Label}

/-- The source-one word of the actual left bank label. -/
def leftInteriorWord (A : left.SelectedBankPacket ell (sources one)) : NativeSourceOneSegment sources one :=
  ⟨⟨one,one,2,neutralChannelWord false,0,LeftAtom,A.onLeft⟩,rfl,rfl⟩

/-- The source-one word of the actual right bank label. -/
def rightInteriorWord (B : right.SelectedBankPacket rho ((sources one).mirrorSource left.control)) :
    NativeSourceOneSegment sources one :=
  ⟨⟨one,one,2,neutralChannelWord true,0,RightAtom,B.onRight⟩,rfl,rfl⟩

/-- The old body always reads the right bank before the left bank. -/
def pairedInteriorWord (A : left.SelectedBankPacket ell (sources one))
    (B : right.SelectedBankPacket rho ((sources one).mirrorSource left.control)) : NativeSourceOneSegment sources one :=
  (rightInteriorWord left right B).cat left.control right.control (leftInteriorWord left A)

variable {Y : Type} [Fintype Y] [DecidableEq Y] {n : ℕ} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {cut : NativePacketCut R embed u p Y}

section OnLoop

variable (loop : NativeSourceOneSegment sources one)
  (A : left.SelectedBankPacket ell (sources one))
  (B : right.SelectedBankPacket rho ((sources one).mirrorSource left.control))

local notation "Before" => pairedInteriorWord left right A B
local notation "Cut" => loop.val.packet.cut
local notation "LeftCut" => left.labelPacketCut ell
local notation "RightCut" => right.labelPacketCut rho
local notation "Filled[" J "]" => (Matrix.of (fun y (_ : Unit) => J y (right.root,left.root)))

end OnLoop
end SymPlGH.TwoSorted.NativeBankShoreData
