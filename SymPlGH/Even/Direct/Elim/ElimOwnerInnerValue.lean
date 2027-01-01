module

public import SymPlGH.Even.Direct.Elim.ElimOwnerRouteAnchors
public import SymPlGH.Even.Direct.TerminalMembers

/-!
# The value of an owner at an inner start

See Section 12.

The value of an end of an owner recipe is the anchor value of the anchor of its cut strand carried along the strand
(`ownerVal`); at the anchor itself it is the anchor value, the unit off the places of the target at which a strand
enters (`ownerVal_anchor_eq_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The value of an owner at the anchor of a cut strand off the places of the target at which a strand enters is the
unit** (Section 12): the anchor of an anchor is itself, and its anchor value is the unit. -/
theorem ownerVal_anchor_eq_one {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
    {NT : NodeTables R.signature} {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
    {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {p : MacroState} {v : MacroVertex} {r : Recipe}
    {e a : (ℕ × ℕ) × Bool} (ha : ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r e = a)
    (hlink : Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r a e)
    (hnot : ¬ (a ∈ Expr.tgtEnds p.1.1 r ∧ Expr.endOut (ownerLab listOne tsrc p v) a = false)) :
    ownerVal listOne tsrc rail NT ws ra cutsAt segs p (anchorValue listOne tsrc rail NT p v r) v r a = .one := by
  unfold ownerVal
  rw [Expr.endVal_of_anchor _ _ ((Expr.anchorOf_congr hlink).trans ha)]
  unfold anchorValue
  split_ifs
  rfl

end SymPlGH.Record.Direct
