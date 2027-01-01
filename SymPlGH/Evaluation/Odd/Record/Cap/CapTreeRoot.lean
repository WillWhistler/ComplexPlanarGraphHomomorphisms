module

public import SymPlGH.Evaluation.Odd.Record.RootReading
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSameFibre
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnitAct
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelectsRead

/-!
# The tree density at the member of the reading before a cap

Lemma 15.23 (the positive test at `α` computes `Σ_j`), Lemma 15.24 (`P_U u = u`).

Along a natural cap system, a nonzero spine state before a cap whose comp label is `1` has the comp label of the
system `1` (`topLabel_one_of_spineNZ`: a natural cap passing a state with the next comp label `1` has comp label
`1`, `compLabel_one_of_spineNext`). At the root label `1` the tree layer before the caps then has the top label `1`
and its state does not vanish (`treeLayer_of_spineNZ`). At the tree layer the state of depth one is the tree state
(`termX_comp_id_one`), the readers fix it (`treeSelects_readAll`), and when the component reads its
gram (Section 15) the
root lemma gives the nonzero density of the tree at the member (`treeDensity_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **A nonzero spine state comes from a nonzero state.** -/
theorem ne_zero_of_spineNZ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim u → L.K) :
    ∀ j, R.spineNZ laws c ℓ x j → x ≠ 0
  | 0, h => by cases c <;> exact h
  | j + 1, h => ne_zero_of_spineNZ c ℓ x j ((R.spineNZ_succ laws c ℓ x j).mp h).1

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
