module

public import SymPlGH.Evaluation.Odd.Record.BendingDensitySteps
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts
public import SymPlGH.Evaluation.Odd.Phase.CheckEntries

/-!
# The density of a state coupon

Lemmas 15.17 and 15.23 (a state coupon is a tree with one
vertex; its block is the group of all its positions).

A state coupon `k` is a tree state with one vertex, at the positions `0, …, m - 1` of its output
word, with no twists. Read on a word of pieces `U`, its key is the coupon, its label and the
pieces of `U` with the trivial twist (`treeOutputKeys_freshVertex`); the block product of the single
block at the positions `0, …, m - 1` is the block spinor itself, with sign one
(`blockProductC_single`). Casting a state along an equality of words keeps it a diagram and keeps
its fibre image (`diagrams_ocast_state`, `omega_ocast_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  (V : VerificationData R laws)

/-- A state transported along an equality of words is its cast. -/
theorem cast_state_eq_ocast {w : List (Fin R.letters)} (U : List (Fin V.pieces))
    (hU : U.map V.base = w) (Y : R.OMap [] w) :
    (hU ▸ Y : R.OMap [] (U.map V.base)) = ocast R rfl hU.symm Y := by
  subst hU
  rfl

end SymPlGH.Evaluation.Odd.Record
