module

public import SymPlGH.Problem.NativePacket.NativePacketHostPayments

/-!
# The literal source crossing and its paid reverse

The physical control wires use their original numbered cuts.
The opposite crossing uses the actual marked adjoint on the
same two shores with the conjugate field payment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.PlacedCheckerboardSource

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I : Type} [Fintype I] [DecidableEq I]
  {left right : Bool} {lc rc : I ↪ Fin l ⊕ Fin r}
  (source : PlacedCheckerboardSource R left right lc rc embed)
  (L : CheckerboardEncoderControl R left lc embed) (V : CheckerboardEncoderControl R right rc embed)

private theorem neutralPair :
    Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

end SymPlGH.TwoSorted.PlacedCheckerboardSource
