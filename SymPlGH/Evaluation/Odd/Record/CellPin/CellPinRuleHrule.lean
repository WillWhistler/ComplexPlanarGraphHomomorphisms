module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentPinRuleSorted
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSortsLeftDWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrandLaws
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The rule of the partial merges of the copies at the bundle pairs for the bent frame (Section 15)

See Section 15.

* `rnatBentSortedCopiesRule`: **the premise `hrule` of `rnatBentPinRule_of_sortedCopies`**, the rule of the partial
  merges of the copies of the single-lift cable at the bundle pairs for every member `G` of the bend frame placement
  that is a full-power representative, at the words of the wires: `cellPinCopy_sortedRule_sortsLeftD_wire` at the
  sorts `cellSorts` (`ownLeftD_eq_sortsLeftD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Even.Record (pointReaders)
open RNatCell (cellLiftLetter cellPinCopyW wireListWord cellWord cellWordEquiv)
open scoped Kronecker

open scoped RNatCell.Notation.scR RNatCell.Notation.LcR RNatCell.Notation.NR RNatCell.Notation.NpR RNatCell.Notation.EbR
  RNatCell.Notation.NY_Rn_etc RNatCell.Notation.YB RNatCell.Notation.PcY RNatCell.Notation.LObjY
  RNatCell.Notation.CBaseY RNatCell.Notation.TAY_Sw_etc RNatCell.Notation.Xc RNatCell.Notation.Wv Notation.eI
open scoped RNatCell.Notation.FExtY RNatCell.Notation.FSidesY RNatCell.Notation.FUnitY RNatCell.Notation.FVacY
  RNatCell.Notation.FRngY RNatCell.Notation.FAlphY RNatCell.Notation.FObjY RNatCell.Notation.FFixY
  RNatCell.Notation.FHutY RNatCell.Notation.FLawY
open RNatCell (copyBase cellPair₀)

/-- **The rule of the partial merges of the copies at the bundle pairs of a strand for the bent frame**
(Section 15): for a strand `A` with the passages `g`, carried to the pair of the cell as `Z` with the coordinates `eZ`,
the cut `ec` and the passages `p`, satisfying the laws of the carried strand (`StrandCopyLaws`), the premise `hrule` of
`rnatBentStrandPinRule_of_sortedCopies`. -/
theorem rnatBentStrandSortedCopiesRule :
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
      (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
      (HL : H.Legs) (LR : H.LegReads HL)
      (_hHA : Y.HeadsAtOpened rfl R' X
        (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
      (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
        (Y.hostDB : X.L.K))
      (_hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0),
      ∀ (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
        (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
        (ec : Z ⟶ Z) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z),
      RNatCell.StrandCopyLaws Y A g Z eZ ec p → ∀ l : List Bool,
      ∀ {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
          (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
        {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
          (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ},
        (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l)))) (.prod .ref (.word (cwd (wireListWord Y l)))) G →
        FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l)))) R'.ι
          Jm G →
        ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O,
          sortedCopy S.outer Y.O Cd.RankZero
              (RNatCell.strandPinCopyW Y (NY) (Sw) A g Z eZ p (wireListWord Y l)) cB *
              ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
                ((FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY) (emb) (fun t => (CBaseY) (scR t).U)
                  (eI)
                  (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                    ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
                  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
                  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB) =
            (pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
                ((FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY) (emb) (fun t => (CBaseY) (scR t).U)
                  (eI)
                  (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                    ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
                  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
                  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB ⊗ₖ
                (1 : Matrix (Wv A) (Wv A) ℂ)) *
              sortedCopy S.outer Y.O Cd.RankZero
              (RNatCell.strandPinCopyW Y (NY) (Sw) A g Z eZ p (wireListWord Y l)) cB  := by
  intro q P Rp D s C hs finite hroots pair _ _ S Y hper Hg Hz comp kc Dd _hB _hJ L J Cd k' R' X hmem H HL LR _hHA
    _hcnt hrank A g Z eZ ec p hL l Jm G hS hG cB
  kernel_exact kapp% (RNatCell.strandPinCopy_sortedRule_sortsLeftD_wire Y hper (scR) kc Dd L R' X
    (H.refinedExtended HL LR) hrank) A g Z eZ p ec hL l Jm G hS hG cB

/-- **The rule of the partial merges of the copies at the bundle pairs for the bent frame** (Section 15):
the premise `hrule` of `rnatBentPinRule_of_sortedCopies`. -/
theorem rnatBentSortedCopiesRule :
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
      (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
      (HL : H.Legs) (LR : H.LegReads HL)
      (_hHA : Y.HeadsAtOpened rfl R' X
        (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
      (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
        (Y.hostDB : X.L.K))
      (_hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0),
      ∀ (x : Bool) (l : List Bool),
      ∀ {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
          (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
        {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
          (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ},
        (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l)))) (.prod .ref (.word (cwd (wireListWord Y l)))) G →
        FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l)))) R'.ι
          Jm G →
        ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O,
          sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y (NY) (Sw) x (wireListWord Y l)) cB *
              ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
                ((FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY) (emb) (fun t => (CBaseY) (scR t).U)
                  (eI)
                  (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                    ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
                  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
                  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB) =
            (pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
                ((FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY) (emb) (fun t => (CBaseY) (scR t).U)
                  (eI)
                  (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                    ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
                  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
                  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB ⊗ₖ
                (1 : Matrix (Xc x) (Xc x) ℂ)) *
              sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y (NY) (Sw) x (wireListWord Y l)) cB := by
  intro q P Rp D s C hs finite hroots pair _ _ S Y hper Hg Hz comp kc Dd _hB _hJ L J Cd k' R' X hmem H HL LR _hHA
    _hcnt hrank x l Jm G hS hG cB
  kernel_exact kapp% (RNatCell.cellPinCopy_sortedRule_sortsLeftD_wire Y hper (scR) kc Dd L R' X
    (H.refinedExtended HL LR) hrank x l (Jm := Jm) (G := G)) hS hG cB

end SymPlGH.Evaluation.Odd.Record
