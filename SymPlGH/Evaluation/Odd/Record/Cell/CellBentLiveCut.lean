module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Util.StmtDef

/-!
# The live slot pieces of a cut

Lemma 15.17.

A slot piece `a` of the host of the cell is live at a cut `e` when the cut by `e` of the reader of the piece is
nonzero (`RNatCell.CellBentData.LiveCut`). The statement is made once over any extended readers `E`: the cut is taken
in the bend datum with the wire, and the reader of the piece lives over the fused datum with the wire, the same datum
with other coupons.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Rb_3 SymPlGH.Evaluation.Odd.Record.Notation.Ib

/-- **The live slot pieces of a cut** (Lemma 15.17): the cut by `e` of the reader of the slot piece `a` is
nonzero. -/
def CellBentData.LiveCut (I : CellBentData Y Np R' X E) (e : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces) :
    Prop :=
  RecordDatum.ocut (Rb) e (I.rdW a) ≠ 0

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
