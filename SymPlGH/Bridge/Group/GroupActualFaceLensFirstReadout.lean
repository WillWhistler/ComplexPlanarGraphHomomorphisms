module

public import SymPlGH.Bridge.Group.GroupActualFaceLensOneCable
public import SymPlGH.Bridge.Group.GroupActualUnaryTailRecord
/-!
# Recording the face-lens base label before cable passage

The inversion cup's first leg is the physical base label `y`.
Before passing that strand through the record cables, the actual left
readout creates its neutral cable `h₀`. The cable stays on the left of
the physical strand and has coefficient one. Both boundary rotations
only change the cut, so the readout is the sole added gadget cost.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

private theorem allPositiveAppend (a b : ℕ) :
    Fin.append (fun _ : Fin a => true)
      (fun _ : Fin b => true) =
        (fun _ : Fin (a+b) => true) := by
  funext i
  cases i using Fin.addCases with
  | left _ => simp
  | right _ => simp

end SymPlGH.Bridge
