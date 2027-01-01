module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderSourceConjugation
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderCopyProduct
public import SymPlGH.Problem.Marked.MarkedUnbendTailChart
public import SymPlGH.Problem.NeutralCodeMapBankAssociator

/-!
# Place the comparison at a checkerboard encounter

The old packet is supplied at the input of the final dual
leg of the comparison. The two surviving intervals keep
their physical indices and their original currents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Matrix Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

local notation "Colour" => Fin l ⊕ Fin r

variable (G : MarkedRectangularOperator R u (Fin.append v (Fin.append w (v ∘ Fin.rev)))
    p (Fin.append q (Fin.append s (fun i => -q i.rev)))) (mirror : MarkedMirrorPlacement R)

end SymPlGH.TwoSorted.MarkedRectangularOperator
