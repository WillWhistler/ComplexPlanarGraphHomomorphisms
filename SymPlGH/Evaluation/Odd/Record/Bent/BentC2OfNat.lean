module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameRestOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentC2Of
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyBundle
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsBundleLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsBundleRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockNaturalsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLiftPassDiag
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodesJ
public import SymPlGH.Evaluation.Odd.Record.RefinedExtended
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# (C2) at the single-lift cables from the cut of the lists of codes and the naturality of the realized identity of the
lift (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

* `rnatBentC2_of_cutNat`: **(C2) at the single-lift cables** (`RNatBentC2`) at the codes of the cell at the sorts from
  the cut of every list of codes at every list of position pairs (`hL`): the realized identity of the lift is natural
  for the passages of the extra words by the projection rule at the bridged realized codes of the cell
  (`cellNatural_id_bridged`, `cellSorts_codeBridge`), and `cellC2SL_of_bundle_rel` applies with the relations of
  the pairs at the codes with the comparison codes on their sub-codes, `RelLeft` only at the bundle codes (the codes
  of rank `0`, `_hrank`), and the relative units passing the record word of every lift (`sortsLeftD_relPassY`).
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


open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.AlphY Notation.ONEX Notation.scR Notation.LcR Notation.NR
  Notation.EbR Notation.SwR_IR_etc Notation.CTY

set_option maxHeartbeats 350000 in
/-- **(C2) at the single-lift cables at the cell's own codes from the cut of the lists of codes and the naturality of
the realized identity of the lift** (Lemmas 15.16 and 15.17). -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.rnatBentC2_of_cutNat
    (hL :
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
      (_hHA : Y.HeadsAtOpened rfl R' X (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H
        HL LR)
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
            ONEX)))
    : RNatBentC2 := by
  intro q P Rp D s C hs finite roots pair inR inL S Y hper Hg Hz comp kc Dd hB hJ L J Cd k' R' X hmem H HL LR hHA
    hcnt hrank hK hOm hR hE x
  have hNat := Y.cellNatural_id_diag hper (scR) kc Dd L R' X (EbR)
    (fun t => cellSorts_codeBridge Y Hg Hz comp hper hB t) (cellLiftLetter Y x)
  have hl := kapp% (@hL) q P Rp D s C hs finite roots pair inR inL S Y hper Hg Hz comp kc Dd hB hJ L (@J) Cd k' R' X
    hmem H HL LR hHA hcnt hK hOm hR hE x
  kernel_exact kapp% (cellC2SL_of_bundle_rel Y (NR) R' X (EbR) (SwR) (I := IR) (eIR) (embR) x)
    (Y.sortsRelD hper (scR) kc Dd)
    (fun t => (cellCodes Y (LcR) t).embIso) (Y.sortsLeftD_relLeftOn_rank hper (scR) kc Dd L Cd hrank)
    (Y.sortsLeftD_relMix hper (scR) kc Dd L) (Y.sortsLeftD_relCross hper (scR) kc Dd L)
    (Y.sortsLeftD_relMixOpened hper (scR) kc Dd L)
    (Y.sortsLeftD_relPassY hper (scR) kc Dd L R' X (EbR) ((AlphY).rword (cellLiftLetter Y x)))
    (QR) (Y.sortsLeftD_codes_natural hper (scR) kc Dd L R' X (EbR) x) (@hl) hNat

end RNatCell

end SymPlGH.Evaluation.Odd.Record
