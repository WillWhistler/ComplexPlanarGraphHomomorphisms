module

public import SymPlGH.Problem.NativePacket.NativePacketHostPayments
public import SymPlGH.Problem.Native.NativeHostCornerMoves
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.DoubleHadamardNeutralPassage

/-!
# Read the replay on the original marked packet assignments

The field block is the literal table with the two physical
colours fixed. The occupied chart certifies column products
on these entries, including inputs in the ambient complement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {word : Fin n → Bool} {charge : Fin n → R.PortCurrent}

local notation "Pins" => (Fin n → Fin l ⊕ Fin r)
local notation "pin" => singleHostNumbering colour
local notation "H" => physicalPinChart pin
local notation "Id" => (1 : Matrix I I ℂ)

namespace NativePacketPassage

variable {A : NativePacketCut R embed word charge X} (W : NativePacketPassage A side colour)

omit [Fintype I] in
private theorem inputChart :
    (orderedProductChart H A.chart).submatrix (fun p : I × Pins => Fin.append (pin p.1) p.2) id =
      Id ⊗ₖ A.chart := by
  ext ⟨i,x⟩ ⟨j,y⟩
  change (H ⊗ₖ A.chart) ((Fin.appendEquiv 1 n).symm (Fin.appendEquiv 1 n (pin i,x))) (j,y) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]
  rw [show H (pin i) j = Id i j from congrFun (congrFun (physicalPinChart_read pin) i) j]

omit [Fintype I] in
private theorem output_chart :
    (orderedProductChart A.chart H).submatrix (fun p : Pins × I => Fin.append p.1 (pin p.2)) id =
      A.chart ⊗ₖ Id := by
  ext ⟨x,i⟩ ⟨y,j⟩
  change (A.chart ⊗ₖ H) ((Fin.appendEquiv n 1).symm (Fin.appendEquiv n 1 (x,pin i))) (y,j) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]
  rw [show H (pin i) j = Id i j from congrFun (congrFun (physicalPinChart_read pin) i) j]

end NativePacketPassage

namespace NativePacketCut.PaidMap

variable {A : NativePacketCut R embed word charge X}
    {B : NativePacketCut R embed (fun _ : Fin 1 => side) 0 I}
    {decoder : Matrix I X ℂ} (F : A.PaidMap B decoder)

/-- Read the original decoder table at its one physical output.
The whole counted old input keeps its original marked assignments. -/
def fieldDecoder : Matrix I Pins P.field.K :=
  F.placed.table.submatrix pin id

end NativePacketCut.PaidMap

end SymPlGH.TwoSorted
