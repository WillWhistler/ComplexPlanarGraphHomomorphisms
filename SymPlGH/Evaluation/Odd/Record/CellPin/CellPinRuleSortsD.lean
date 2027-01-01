module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSorted
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsBundleLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The rule of the single-lift cable at the codes with the pin-summed comparison sub-codes (Section 15)

See Section 15.

At the codes `sortsLeftD` of the cell (the comparison codes on their sub-codes), for coordinates ranking the
comparison codes positively (`hrank`), the points of rank `0` are those of the grade and the centre:

* `cellPinRule_sortsLeftD`: **`CellPinRule` at `sortsLeftD`**, from `cellPinRule_of_bundleCopies` with `RelLeft` at the
  bundle codes (`sortsLeftD_relLeftOn_rank`), `RelCross`, `RelMix` (`sortsLeftD_relCross`, `sortsLeftD_relMix`), the
  index condition by `Coords.newEnum_lt_iff`, and the rule of the partial merges of the copies at the bundle pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

section Bend

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (sc : RNatSort → CellSortCode Y) (hper : 2 < period) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (Np : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).Placement)
  {Yp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Yp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Yp.palette.rightOrder}
  (xfer : FineToLocal D period Yp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).points R')
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.NY_3 Notation.Eb Notation.Rn_2 Notation.RLaws_2 Notation.Rb_2 Notation.lawsb_2 Notation.WFPB_2
  Notation.cwe_cwd_3 Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY Notation.TAY_4 Notation.Xc Notation.Wv
  Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY
  Notation.FFixY Notation.FHutY Notation.FLawY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2

set_option hygiene false in
local notation "Sw" => fun t => (sc t).U

open scoped Notation.eI_emb

include Np in
/-- **The rule of the single-strand cable of a strand at the codes with the pin-summed comparison sub-codes**
(Lemmas 15.17 and 15.16 at `K′`), for coordinates ranking the comparison codes positively, from the rule of the partial
merges of the copies at the bundle pairs. -/
theorem strandPinRuleW_sortsLeftD (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0)
    (A : Detectors.Alpha.AWords (LObjY))
    (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (l : List Bool)
    (hrule : ∀ {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
      {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ},
      (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l)))) (.prod .ref (.word (cwd (wireListWord Y l)))) G →
      FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l)))) R'.ι
        Jm G →
      ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O,
        sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y (NY) (Sw) A g Z eZ p (wireListWord Y l)) cB *
            ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
              ((FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY) (emb) (fun t => (CBaseY) (sc t).U) (eI)
                (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                  ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB) =
          (pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
              ((FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY) (emb) (fun t => (CBaseY) (sc t).U) (eI)
                (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                  ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB ⊗ₖ
              (1 : Matrix (Wv A) (Wv A) ℂ)) *
            sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y (NY) (Sw) A g Z eZ p (wireListWord Y l)) cB) :
    StrandPinRuleW Y (NY) R' Np xfer roots conj keep X E (Sw) (eI) (emb) A g Z eZ p l := by
  kernel_exact kapp% (strandPinRuleW_of_bundleCopies Y (NY) R' Np xfer roots conj keep X E (Sw) (eI) (emb)
    A g Z eZ p l (Y.sortsRelD hper sc kc Dd) (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).embIso)
    (sortsLeftD_relLeftOn_rank Y hper sc kc Dd L Cd hrank) (sortsLeftD_relCross Y hper sc kc Dd L)
    (sortsLeftD_relMix Y hper sc kc Dd L)
    (fun jj hjj => (Cd.newEnum_lt_iff _).mp (by simpa [FrameChain.newPoint] using hjj))) @hrule

include Np in
/-- **`CellPinRule` at the codes with the pin-summed comparison sub-codes** (Lemmas 15.17 and 15.16 at `K′`), for
coordinates ranking the comparison codes positively, from the rule of the partial merges of the copies at the bundle
pairs. -/
theorem cellPinRule_sortsLeftD (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) (x : Bool) (l : List Bool)
    (hrule : ∀ {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
      {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ},
      (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l)))) (.prod .ref (.word (cwd (wireListWord Y l)))) G →
      FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l)))) R'.ι
        Jm G →
      ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O,
        sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y (NY) (Sw) x (wireListWord Y l)) cB *
            ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
              ((FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY) (emb) (fun t => (CBaseY) (sc t).U) (eI)
                (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                  ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB) =
          (pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
              ((FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY) (emb) (fun t => (CBaseY) (sc t).U) (eI)
                (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                  ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB ⊗ₖ
              (1 : Matrix (Xc x) (Xc x) ℂ)) *
            sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y (NY) (Sw) x (wireListWord Y l)) cB) :
    CellPinRule Y (NY) R' Np xfer roots conj keep X E (Sw) (eI) (emb) x l := by
  kernel_exact kapp% (strandPinRuleW_sortsLeftD Y sc hper kc Dd L R' Np xfer roots conj keep X E hrank
    (cellLiftLetter Y x) (StrandY x).pass (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x) l) @hrule

end Bend

end RNatCell

end SymPlGH.Evaluation.Odd.Record
