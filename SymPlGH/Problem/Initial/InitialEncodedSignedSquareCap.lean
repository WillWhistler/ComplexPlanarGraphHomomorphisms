module

public import SymPlGH.Problem.Initial.InitialSignedSquareCap
public import SymPlGH.Problem.Native.NativePaidOuterCap
public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment

/-!
# Read both common encoded inputs at the original signed square

The two old arm reads are the paid ones from their chosen slots.
Their original inputs to the two-edge square use the unchanged
literal row and column colours.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

local notation "left" => (fun _ : Fin 1 => false)
local notation "right" => (fun _ : Fin 1 => true)
local notation "negative" => (fun _ : Fin 1 => -((2 : ℕ) : R.PortCurrent))
local notation "Colour" => Fin l ⊕ Fin r

section Occupied

variable (A : NativePacketCut R emb (fun _ : Fin 1 => false) (fun _ : Fin 1 => -((2 : ℕ) : R.PortCurrent)) X)
  (B : NativePacketCut R emb (fun _ : Fin 1 => true) (fun _ : Fin 1 => -((2 : ℕ) : R.PortCurrent)) Y)

end Occupied

section Encoded

variable {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc emb} {one a b c d : U}
  {L : NativeMarkedSourcePacket source a b (fun _ : Fin 1 => false) (fun _ : Fin 1 => -((2 : ℕ) : R.PortCurrent)) X}
  {Q : NativeMarkedSourcePacket source c d (fun _ : Fin 1 => true) (fun _ : Fin 1 => -((2 : ℕ) : R.PortCurrent)) Y}
  (EL : NativeSourceOneEncoding one L) (ER : NativeSourceOneEncoding one Q)

end Encoded

end SymPlGH.TwoSorted
