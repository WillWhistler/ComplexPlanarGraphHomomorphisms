module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSorted
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSortsD
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSortsLeftDWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrandLaws
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftRule
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The rule of the single-strand cable of a cut strand from the copies at the bundle pairs (Section 15)

Lemmas 15.16 and 15.17 at a cut strand `T` of the cell.

* `strandPinRule_of_sortedCopies`: **`StrandPinRule` at `T`**, the rule of Lemma 15.16 at `K′` for the single-strand
  cable of `T`, from the rule of the partial merges of its copies at the bundle pairs
  (`strandPinRuleW_of_sortedCopies` at the word, passages and carried word of `T`);
* `strandPinRuleW_sortsLeftD_of_copyLaws`, `strandPinRule_sortsLeftD_of_copyLaws`: **the rule at the codes with the
  pin-summed comparison sub-codes for a strand satisfying the laws of the carried strand** (`StrandCopyLaws`), for
  coordinates ranking the comparison codes positively: `strandPinRuleW_sortsLeftD` with the rule of the partial merges
  of the copies at the bundle pairs given by `strandPinCopy_sortedRule_sortsLeftD_wire`.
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


section General

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (Np : N.Placement) {Yp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Yp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Yp.palette.rightOrder}
  (xfer : FineToLocal D period Yp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Rn_2 Notation.RLaws_2 Notation.Rb_2 Notation.lawsb_2 Notation.WFPB_2 Notation.cwe_cwd
  Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY Notation.TAY_2 Notation.Xc Notation.Wv
  Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY
  Notation.FFixY Notation.FHutY Notation.FLawY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2

variable (Sw : N.τ → Detectors.Alpha.AWords (LObjY)) {I : N.τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

set_option hygiene false in
local notation "KJ" => adjoinedSort S.outer Y.O (Fintype.card (Σ t, Cd.X (Sum.inr t)))

open scoped Notation.KB Notation.XL

include Np in
/-- **The rule of the single-strand cable of a cut strand from the copies at the bundle pairs** (Lemmas 15.17 and
15.16 at `K′`): for every member of the member frame placement of the bend datum that is a full-power representative,
the lift of its reading on the base word commutes with the elements independent of the pairs of rank `> 0` (`hX`) and
the partial merges of the copies of the single-strand cable of `T` are natural for the summands at the bundle pairs
(`hrule`); then `StrandPinRule`. -/
theorem strandPinRule_of_sortedCopies (T : CellCutStrand Y) (l : List Bool)
    (hX : ∀ {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
      {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ},
      (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l)))) (.prod .ref (.word (cwd (wireListWord Y l)))) G →
      FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l)))) R'.ι
        Jm G →
      ∀ v : S.outer.Tup (KB) → ℂ,
        ((leftMulM (S.outer.frameMul (KJ)) (adjoinedTailConst S.outer Y.O (card_sorted_add Cd.RankZero).symm v) ⊗ₖ
            (1 : Matrix (TAY) (TAY) ℂ)) ⊗ₖ (1 : Matrix (Wv (wireListWord Y l)) (Wv (wireListWord Y l)) ℂ)) *
            FrameChain.adjoinedLift S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI
              (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)) =
          FrameChain.adjoinedLift S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI
              (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)) *
            ((leftMulM (S.outer.frameMul (KJ)) (adjoinedTailConst S.outer Y.O (card_sorted_add Cd.RankZero).symm v) ⊗ₖ
              (1 : Matrix (TAY) (TAY) ℂ)) ⊗ₖ (1 : Matrix (Wv (wireListWord Y l)) (Wv (wireListWord Y l)) ℂ)))
    (hrule : ∀ {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
      {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ},
      (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l)))) (.prod .ref (.word (cwd (wireListWord Y l)))) G →
      FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l)))) R'.ι
        Jm G →
      ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O,
        sortedCopy S.outer Y.O Cd.RankZero
              (strandPinCopyW Y N Sw T.obj T.pass T.copyObj T.copyCoords T.copyPass (wireListWord Y l)) cB *
            ((1 : Matrix (Wv T.obj) (Wv T.obj) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
              ((FrameChain.adjoinedLift S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI
                (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                  ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB) =
          (pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
              ((FrameChain.adjoinedLift S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI
                (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
                  ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))).submatrix
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))
                (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv (wireListWord Y l)))) cB ⊗ₖ
              (1 : Matrix (Wv T.obj) (Wv T.obj) ℂ)) *
            sortedCopy S.outer Y.O Cd.RankZero
              (strandPinCopyW Y N Sw T.obj T.pass T.copyObj T.copyCoords T.copyPass (wireListWord Y l)) cB) :
    StrandPinRule Y N R' Np xfer roots conj keep X E Sw eI emb T l := by
  kernel_exact kapp% (strandPinRuleW_of_sortedCopies Y N R' Np xfer roots conj keep X E Sw eI emb T.obj T.pass
    T.copyObj T.copyCoords T.copyPass l) @hX @hrule

end General

section SortsD

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (sc : RNatSort → CellSortCode Y) (hper : 2 < period) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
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

set_option hygiene false in
local notation "NpD" => cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L

/-- **The rule of the single-strand cable of a strand satisfying the laws of the carried strand at the codes with the
pin-summed comparison sub-codes** (Lemmas 15.17 and 15.16 at `K′`), for coordinates ranking the comparison codes
positively. -/
theorem strandPinRuleW_sortsLeftD_of_copyLaws (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0)
    (A : Detectors.Alpha.AWords (LObjY))
    (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (ec : Z ⟶ Z) (hL : StrandCopyLaws Y A g Z eZ ec p)
    (l : List Bool) :
    StrandPinRuleW Y (NY) R' (NpD) Y.xfer Y.roots Y.conj Y.keep X E (Sw) (eI) (emb) A g Z eZ p l := by
  kernel_exact kapp% (strandPinRuleW_sortsLeftD Y sc hper kc Dd L R' (NpD) Y.xfer Y.roots Y.conj Y.keep X E hrank)
    A g Z eZ p l (kapp% (strandPinCopy_sortedRule_sortsLeftD_wire Y hper sc kc Dd L R' X E hrank) A g Z eZ p ec hL l)

/-- **The rule of the single-strand cable of a cut strand satisfying the laws of the carried strand at the codes with
the pin-summed comparison sub-codes** (Lemmas 15.17 and 15.16 at `K′`), for coordinates ranking the comparison codes
positively: `StrandPinRule` at `T`. -/
theorem strandPinRule_sortsLeftD_of_copyLaws (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) (T : CellCutStrand Y)
    (ec : T.copyObj ⟶ T.copyObj) (hL : StrandCopyLaws Y T.obj T.pass T.copyObj T.copyCoords ec T.copyPass)
    (l : List Bool) :
    StrandPinRule Y (NY) R' (NpD) Y.xfer Y.roots Y.conj Y.keep X E (Sw) (eI) (emb) T l := by
  kernel_exact kapp% (strandPinRuleW_sortsLeftD_of_copyLaws Y sc hper kc Dd L R' X E hrank) T.obj T.pass T.copyObj
    T.copyCoords T.copyPass ec hL l

end SortsD

end RNatCell

end SymPlGH.Evaluation.Odd.Record
