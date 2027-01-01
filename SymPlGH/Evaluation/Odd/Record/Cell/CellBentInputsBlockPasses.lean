module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentInputsBlockData
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentreCopies
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The block data of the host of the cell are realized physically (Section 15)

See Section 15.

* `RNatCell.cellBentInputsBP_phys`: the block data of every vacuum at a record frame (`cellBentInputsBP`) and the cap
  of the dual of the block letter are realized physically with their adjoints at the physical frame of the bend datum
  (the field `hbp_p` of `CellBentInputs`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

without_info_trees
open scoped RNatCell.Notation.Eb

without_info_trees
open scoped RNatCell.Notation.Rb_2

without_info_trees
open scoped RNatCell.Notation.lawsb_2

without_info_trees
open scoped RNatCell.Notation.Cfc

without_info_trees
open scoped RNatCell.Notation.srcD

without_info_trees
open scoped RNatCell.Notation.HostY

without_info_trees
open scoped RNatCell.Notation.LObjY

without_info_trees
open scoped RNatCell.Notation.AlphY

without_info_trees
open scoped RNatCell.Notation.CTY

without_info_trees
open scoped RNatCell.Notation.KW

without_info_trees
open scoped RNatCell.Notation.PW

without_info_trees
open scoped RNatCell.Notation.hWW

without_info_trees
open scoped RNatCell.Notation.eH

without_info_trees
open scoped RNatCell.Notation.mH

without_info_trees
open scoped RNatCell.Notation.uH

without_info_trees
open scoped RNatCell.Notation.Rn_2

without_info_trees
open scoped RNatCell.Notation.TPk

without_info_trees
open scoped RNatCell.Notation.W0

without_info_trees
open scoped RNatCell.Notation.UL₀

without_info_trees
open scoped RNatCell.Notation.p₀

without_info_trees
open scoped RNatCell.Notation.X₀

without_info_trees
open scoped RNatCell.Notation.c₀b

without_info_trees
open scoped RNatCell.Notation.rH

without_info_trees
open scoped RNatCell.Notation.s₀b

without_info_trees
open scoped RNatCell.Notation.Ob

without_info_trees
open scoped RNatCell.Notation.Ab

without_info_trees
open scoped RNatCell.Notation.CuI_2

section Bent

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell


without_info_trees
variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
  (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

include rd hδ in
/-- **The block data at a record frame are realized physically with their adjoints** (the field
`hbp_p`, Lemmas 15.17 and 15.19) at the physical frame of the bend datum. -/
theorem cellBentInputsBP_phys
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair) (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b)) :
    (cellBentInputsBP Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest).Phys
      (Np.bendWirePhysFrame R' Y.xfer Y.roots C Y.conj Y.keep X E false) :=
  ⟨kcast% (kappr% (ophys_bentDualCap Y Np R' X E rd hδ) hav hX), fun p b =>
    ⟨kcast% (kappr% (ophys_bentPassD Y N R' X Np E rd hδ hK hO) (Ob) p b hav hX (hNB b true)),
      kcast% (kappr% (ophys_bentPassDv Y N R' X Np E rd hδ hK hO) (Ob) p b hav hX (hNB b false)),
      kcast% (kappr% (ophys_bentChart Y Np R' X E rd hδ hK hO) p b hav hX (hNC b))⟩⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
