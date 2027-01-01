module

public import SymPlGH.Problem.Native.NativeCounterReaderChart

/-!
# Read a counter-reader across the original signed word

The overlap of two occupied charts respects the ordered product
and the genuine reversal of both cuts. It can therefore be read
from the original letter charts, in the printed Cat and Dual order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {X Y Z W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  (A : NativePacketCut R embed u p X) (B : NativePacketCut R embed u p Y)

local notation "Colour" => Fin l ⊕ Fin r

private def reversedPins : (Fin a → Colour) ≃ (Fin a → Colour) where
  toFun s := s ∘ Fin.rev
  invFun s := s ∘ Fin.rev
  left_inv s := by funext i; simp only [Function.comp_apply,Fin.rev_rev]
  right_inv s := by funext i; simp only [Function.comp_apply,Fin.rev_rev]

end SymPlGH.TwoSorted.NativePacketCut
