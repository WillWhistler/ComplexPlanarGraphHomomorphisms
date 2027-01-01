module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireWindow
public import SymPlGH.Evaluation.Odd.Record.Wire.WireAppend

/-!
# A state factored through moving wires splits at the cut

Lemma 15.24 (the three neutral inputs are carried along
the word to their actions, the remaining inputs passing the earlier letters by their supplied passages, so that at
most three moving factors are needed; every interval cut keeps its two end indices and those of the at
most two other moving inputs; a cut over the fixed algebra $R$ adds only a bounded number of matrix indices).

A state `S` of `A ++ B` factored as `(1_{H_A} ⊗ z) y` through letter-algebra wires `W` crossing the cut, with an
actual (or bimodule) state `y` of `A W` and a neutral uncut map `z : H_W → H_B`, acts on chain composites through
the window `R × R × idx(jflat W)` (`windowSplits_of_wireCut`): the action is
`(1_{T_A} ⊗ wireOp W B [] z)(wireOp [] A W y ⊗ 1_{T_B})` (`act_heq_wireCut`), and the window lemma
`atUnit_wire_chainComp` applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace VerificationData
open VerShared (chainOn)

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- Neutral maps stay neutral after transporting the target. -/
theorem neutral_ocast {W B B' : List (Fin V.pieces)} (h : B = B') {z : R.OMap (R.jflat V.base W) (R.jflat V.base B)}
    (hz : z ∈ V.neutral W B) : ocast R rfl (congrArg (R.jflat V.base) h) z ∈ V.neutral W B' := by
  subst h
  exact hz

/-- The left half of a state factored through the wires `W`: `wireOp [] A W y : T_A → T_A H_W`. -/
abbrev cutLeft (A W : List (Fin V.pieces)) (y : R.OMap [] (R.jflat V.base (A ++ W))) :
    R.OMap (A.map V.base) (A.map V.base ++ R.jflat V.base W) :=
  V.wireOp [] A W y

/-- The right half of a state factored through the wires `W`: `wireOp W B [] z : H_W T_B → T_B`. -/
abbrev cutRight (W B : List (Fin V.pieces)) (z : R.OMap (R.jflat V.base W) (R.jflat V.base B)) :
    R.OMap (R.jflat V.base W ++ B.map V.base) (B.map V.base) :=
  ocast R rfl (List.append_nil _)
    (V.wireOp W B [] (ocast R rfl (congrArg (R.jflat V.base) (List.append_nil B).symm) z))

end VerificationData

end SymPlGH.Evaluation.Odd.Record
