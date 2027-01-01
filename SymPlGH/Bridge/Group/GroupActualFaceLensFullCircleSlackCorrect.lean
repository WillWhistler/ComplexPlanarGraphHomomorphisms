module

public import SymPlGH.Bridge.Group.GroupActualFaceLensSourceCircleSlackProgram
public import SymPlGH.Bridge.Group.GroupActualFaceLensBaseCircleSlackCap
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Bridge.Group.GroupNamedProductCircleSlackCap
/-!
# Exact source-paid face-lens code with circle-inclusive caps

The original circle-free tensor code prints the unary circle
allowance used by both capped physical folds. No item bound on a
later intermediate gadget is an additional hypothesis.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical
set_option maxRecDepth 2048

variable {G F : Type} [Group G] [Fintype G] [Field F]
    {d : ℕ} {palette : Palette F d}
    {basis : G ≃ Domain d} {k R : ℕ}

private theorem allPositiveAppend (a b : ℕ) :
    Fin.append (fun _ : Fin a => true)
      (fun _ : Fin b => true) =
        (fun _ : Fin (a+b) => true) := by
  funext i
  cases i using Fin.addCases with
  | left _ => simp
  | right _ => simp

namespace GroupNamedActualRecordCore

end GroupNamedActualRecordCore

end SymPlGH.Bridge
