module

public import SymPlGH.Problem.Native.NativePaidSignedCurrentBank
public import SymPlGH.Problem.Native.NativeSelectedBankPacket
public import SymPlGH.Problem.BankInterchangeNaturality

/-!
# Both original source squares of a signed current crossing

The occupied bank entries carry their paid own and opposite
passages. The opposite comparison uses the original cube of
the whole signed packet at the source of those entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SignedBankCurrentCrossing

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {side other : Bool} {colour probeColour : I ↪ Fin l ⊕ Fin r}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {A : NativePacketCut R emb u p X}
  {C : NativeUniformCodeModel R side colour emb} (D : NativeBankShoreData C)
  {W : NativePacketPassage A side colour} {a b : D.Label} (T : SignedBankCurrentCrossing D W a b)

local notation "Id[" V "]" => (1 : Matrix V V ℂ)
local notation "J[" i "]" => C.carriedAtomProbeChart
  (NativeBasedCurrentPlacement.representative (ActualCurrentBank.selected i)) D.root
local notation "Own[" i "]" => checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J[i]
local notation "Source" => PlacedCheckerboardSource R side other colour probeColour emb

end SymPlGH.TwoSorted.SignedBankCurrentCrossing
