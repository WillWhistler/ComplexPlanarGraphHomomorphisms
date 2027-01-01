module

public import SymPlGH.Problem.NativePacket.NativePacketInputAssociation
public import SymPlGH.Problem.NativePacket.NativePacketClosePairedStart

/-!
# Pay an adjacent cap on the original signed old word

The closed pair sits between two retained ordered blocks. Its
genuine paid evaluation is inserted once. Reparenthesizing and
removing its empty output keep the actual currents on all
remaining ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open scoped Matrix Kronecker

variable {l r a b c d n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y Z W U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {p : Fin a → Bool} {q : Fin b → Bool} {s : Fin c → Bool} {t : Fin d → Bool} {v : Fin n → Bool}
  {pc : Fin a → R.PortCurrent} {qc : Fin b → R.PortCurrent} {sc : Fin c → R.PortCurrent}
  {tc : Fin d → R.PortCurrent} {vc : Fin n → R.PortCurrent}
  (A : NativePacketCut R embed p pc X) {B : NativePacketCut R embed q qc Y}
  {C : NativePacketCut R embed s sc Z} (D : NativePacketCut R embed t tc W)
  {S : NativePacketCut R embed v vc U} {g : Matrix Unit (Y × Z) ℂ}

local notation "Before" => A.tensor (B.tensor (C.tensor D))
local notation "After" => A.tensor D

/-- The occupied contraction keeps the original order of both
unconsumed blocks. -/
def adjacentCapMatrix (g : Matrix Unit (Y × Z) ℂ) : Matrix (X × W) (X × (Y × (Z × W))) ℂ :=
  (1 : Matrix X X ℂ) ⊗ₖ ((g ⊗ₖ (1 : Matrix W W ℂ)).submatrix
    (Equiv.uniqueProd W Unit).symm (Equiv.prodAssoc Y Z W).symm)

set_option maxRecDepth 2100 in
/-- Insert the genuine cap on the signed cuts while preserving
the two retained occupied identities. -/
def adjacentCap (cap : (B.tensor C).PaidMap (empty R embed) g) :
    (Before).PaidMap (After) (adjacentCapMatrix (X := X) (W := W) g) :=
  (identity A).tensor (((cap.tensor (identity D)).removeEmptyOutputLeft).associateInputRight)

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
