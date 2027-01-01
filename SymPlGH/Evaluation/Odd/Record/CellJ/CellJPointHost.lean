module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCornerPoint
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairPoint
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The central idempotent point of the comparison code at the corners from a point on the host letters (Lemma 15.17)

Lemma 15.17 (`J′` on the two host letters, carried to the lift word along the inclusion
of the lifts), Lemma 15.17 (the inclusion of the units of the diagonal ideals is a central idempotent; the diagonal
ideals are commutative).

A point `q` of the range of the comparison code on the two host letters, with the laws of a central idempotent point
with a braided commutative ideal, the crossing being the self-crossing of the lift word read back on the host letters,
and the unit a map out of `q`, gives `JPointIdeal` (`RNatCell.jPointIdeal_of_host`), when its pull-back to the lift
word and the pulled endomorphism are natural for the lift detectors and the pulled point is passed by the pair as
through the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.RawY Notation.InclY Notation.PLiftY Notation.UReal Notation.HutY_2 Notation.PFixY
  Notation.PLawY Notation.PSymmY Notation.PairW Notation.PLL Notation.HY

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

/-- **The self-crossing of the lift word, read on the one-word object.** -/
abbrev jLiftCrossW : PairW ⊗ PairW ⟶ PairW ⊗ PairW :=
  Detectors.Alpha.liftPairCrossW (D := ExtCY) (S := (ExtCY).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (PLiftY) (fun k => ((UReal) k).unit_retract) (PFixY) (HutY) (PLawY) (PSymmY)
    true false

end RNatCell

end SymPlGH.Evaluation.Odd.Record
