module

public import SymPlGH.Problem.Native.NativeBankCodePassage
public import SymPlGH.Problem.NativePacket.NativePacketAdjoint

/-!
# Exact paid COPY and exchange at the neutral code atom

The atom operations use the original marked tables and their
actual source-field payments on the original occupied charts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I A B : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {left : Fin a → Bool} {right : Fin b → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

private theorem appendZero {a b : ℕ} : (0 : Fin (a+b) → R.PortCurrent) = Fin.append 0 0 := by
  funext i
  exact Fin.addCases (fun j => (Fin.append_left (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) j).symm)
    (fun j => (Fin.append_right (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) j).symm) i

namespace NativeProbePlacement

end NativeProbePlacement

namespace NativeProbeExchange

end NativeProbeExchange
end SymPlGH.TwoSorted
