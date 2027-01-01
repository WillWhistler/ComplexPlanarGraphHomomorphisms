module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentC2CopyCutsHL
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCrossSortsD
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCrossLt

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
/-!
# The cut of the lists of codes at every cell from the comparison at independent positions (Section 15)

See Section 15.

* `RNatBentCrossInputs`: at every cell (the setting of `RNatBentC2`) and every lift, the comparison `CrossCompare` at
  the codes of the cell at the sorts with the comparison codes on their sub-codes: at every code and every position
  pair, the host cable and the transported strand passage through the cell word of the code agree after the code
  projection on the transported identity of the lift;
* `rnatBentCopyCutsHL_of_cross`: **the cut of the lists of codes at every cell from the comparison inputs**
  (`crossInputs_of_compare`, `cutCell_sortsD_of_cross`), hence (C2) at the single-lift cables
  (`rnatBentC2_of_copyCutsHL`, `rnatBentC2_of_cross`).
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

/-- **The comparison inputs at every cell** (Section 15). -/
structure _root_.SymPlGH.Evaluation.Odd.Record.RNatBentCrossInputs : Prop where
  intro ::
  h :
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
    ∀ x, RNatCell.CrossCompare Y (NR) (fun t : (NR).τ => (scR t).U) x
      (fun t d => sortsHostAt Y (scR) x t d) (fun t d => sortsCodeAt Y (scR) x t d)

/-- **The cut of the lists of codes at every cell from the comparison inputs** (Section 15). -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.rnatBentCopyCutsHL_of_cross (h : RNatBentCrossInputs) :
    RNatBentCopyCutsHL := by
  intro q P Rp D s C hs finite roots pair inR inL S Y hper Hg Hz comp kc Dd hB hJ L J Cd k' R' X hmem H HL LR hHA
    hcnt hK hOm hR hE x ts cs
  have hC := kapp% (@h.h) q P Rp D s C hs finite roots pair inR inL S Y hper Hg Hz comp kc Dd hB hJ L (@J) Cd k' R'
    X hmem H HL LR hHA hcnt hK hOm hR hE x
  have hX := kapp% (RNatCell.crossInputs_of_compare Y (NR) (fun t : (NR).τ => (scR t).U) x (QR)
    (fun t d => sortsHostAt Y (scR) x t d) (fun t d => sortsCodeAt Y (scR) x t d)) hC
  kernel_exact RNatCell.cutCell_sortsD_of_cross Y hper (scR) kc Dd L R' X (EbR) x hX ts cs

end RNatCell

end SymPlGH.Evaluation.Odd.Record
