module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentC2OfNat
public import SymPlGH.Evaluation.Odd.Record.RefinedExtended
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# (C2) at the single-lift cables as the cut of the lists of codes (Section 15)

Lemmas 15.16 and 15.17.

* `RNatBentCopyCutsHL`: the cut of every list of codes of the cell at every list of position pairs, at every cell
  (the setting of `RNatBentC2`): the presented passage of the lift through the list, merged at the pairs and
  compressed by the range of the codes, is the old passage beside the transported strand passage through the copied
  cell words, after the copies of the code inclusions.
* `rnatBentC2_of_copyCutsHL`: **(C2) at the single-lift cables from the cut of the lists of codes**
  (`rnatBentC2_of_cutNat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]


open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.ONEX Notation.scR Notation.LcR Notation.NR Notation.EbR
  Notation.SwR_IR_etc Notation.CTY

/-- **The cut of the lists of codes at every cell** (Section 15): at every cell, every lift `x`, every
list of codes `ts` and every list of position pairs `cs`, the presented passage of the lift through the list, merged at
the pairs and compressed by the range of the codes, is the old passage of the lift beside the transported strand
passage through the copied cell words, after the copies of the code inclusions. -/
def _root_.SymPlGH.Evaluation.Odd.Record.RNatBentCopyCutsHL : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (Y : RNatCell S C finite) (hper : 2 < 2 ^ s)
  (Hg : RNatCell.CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : RNatCell.CentreLetterData Y)
  (comp : Fin 2 → RNatCell.CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, RNatCell.CellDiagData Y (comp j).K (comp j).Pw (kc j))
  (_hB : ∀ j, Y.SortBridged (comp j) hper) (_hJ : Y.CutComp comp)
  (L : CrossLaws (cellCodes Y (LcR))) (J : RNatCell.CellReadersActP Y (cellCodes Y (LcR)) L)
  {Cd : (NR).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NR).charged) (NR).letterSort
    (pointReaders R'.toSlotFrame ((NR).points R') ((NR).readers R')))
  (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
    X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
      X.L.complexEmbedding.range)
  (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts) (HL : H.Legs)
  (LR : H.LegReads HL)
  (_hHA : Y.HeadsAtOpened rfl R' X (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
  (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
    (Y.hostDB : X.L.K))
  (_hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NR).G (NR).mixed Cd Y.O R').K)
  (_hO : MatOverL X.L Y.O.res.ι)
  (_hR : MatOverL X.L R'.ι) (_hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range),
  ∀ x, ∀ (ts : List (NR).τ) (cs : Fin ts.length → PositionPair S.outer Y.O),
    (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ
    (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) ((SwR) t)) ts))
    (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) ((SwR) t)) ts)) ℂ))ᴴ) *
    listPresentedPass Y (NR) (SwR) (I := IR) (eIR) x (QR) ts *
    (listPresentProj Y (NR) (SwR) x ts *
      (Matrix.kroneckerMap (fun a b : ℂ => a * b) (listCodesIncl Y (NR) (SwR) (I := IR) (eIR) (embR) ts)
        ONEX)) =
    besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
    (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) ((SwR) t)) ts)) *
    (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y (SwR) (codesAtPairs Y (NR) ts cs)))).submatrix
    (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y (SwR) (codesAtPairs Y (NR) ts cs)) (liftBaseEquiv Y x)
    (pairsEquiv Y (NR) (SwR) ts cs))
    (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y (SwR) (codesAtPairs Y (NR) ts cs)) (liftBaseEquiv Y x)
    (pairsEquiv Y (NR) (SwR) ts cs)) *
    (listOldConj Y (NR) (SwR) x ts *
      (Matrix.kroneckerMap (fun a b : ℂ => a * b) (listCopyJ Y (NR) (SwR) (I := IR) (eIR) (embR) ts cs)
        ONEX))

/-- **(C2) at the single-lift cables from the cut of the lists of codes**
(Lemmas 15.16 and 15.17). -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.rnatBentC2_of_copyCutsHL (h : RNatBentCopyCutsHL) : RNatBentC2 :=
  rnatBentC2_of_cutNat (by kernel_exact @h)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
