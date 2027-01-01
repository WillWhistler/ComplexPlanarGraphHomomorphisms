module

public import SymPlGH.Problem.RoutedParentFrameProgram
public import SymPlGH.Problem.Local.LocalRightColumnRoute

/-!
# The complete frame at a routed binary cut

The right state chooses a predecessor, and its occupied left
state is read in that column. All compatible complete
assignments therefore belong to one semantic piece of the
chosen parent state. Child frames and the actual local test
pay for the parent witness step.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured

/-- Each physically retained state carries its exact relation,
and every realized state occurs in the roster. -/
structure RecordStateFrames {d n : ℕ} {Name : Type}
    (op : Fin d → Fin d → Fin d → Fin d)
    (relation : Name → (Fin n → Fin d) → Prop)
    (rows : List (Name × RecordFrameCode d)) : Prop where
  frame : ∀ row ∈ rows, RecordFrameFor (relation row.1) row.2
  preserved : ∀ row ∈ rows, PreservesRelation op (relation row.1)
  covers : ∀ name a, relation name a → ∃ code, (name,code) ∈ rows

variable {d blocks locals leftArity rightArity : ℕ} {L R P Gamma : Type}
variable (left : (Fin leftArity → Fin d) → Fin blocks → Option L)
variable (right : (Fin rightArity → Fin d) → Gamma → Option (Fin blocks × R)) (column : Gamma)
variable (transition : (Fin locals → Fin d) → (L × (Fin blocks × R)) → Option P)
variable (leftBits : BitEncoding L) (rightBits : BitEncoding R) (parentBits : BitEncoding P)
variable (accept : Program (RoutedStateTransitionQuery d blocks L R P) Bool
  (routedStateTransitionBits d blocks leftBits rightBits parentBits) boolBitEncoding)

local notation "Tuples" => (Fin (locals + (leftArity + rightArity)) → Fin d)
local notation "Raw" => RoutedParentFrameInput d blocks L R P

end SymPlGH.Record
