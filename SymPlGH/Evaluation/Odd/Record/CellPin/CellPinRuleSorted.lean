module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinSLMerge
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedCable
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedBundleCarried
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The rule of the single-lift cable from the copies at the bundle pairs (Section 15)

The proof of Lemma 15.17 (`A` presented by all the old slots, one old pair for every factor that is a
bundle, where Lemma 15.16 applies), Lemma 15.17.

The points of the new codes are numbered with the points of rank `0` (the bundle codes) first (`Coords.newEnum =
sortedEnum RankZero`). At the cell, for the vacuum lift `x`, a word `V` and a full-power representative `Gm`:

* `cellPinSL_square_sorted`: **the single-lift cable is natural for the compression of the lift of `Gm`** when the
  lift commutes with the left multiplications by the elements independent of the pairs of rank `> 0` and the partial
  merges over those pairs of the copies of the single-lift cable (`sortedCopy` of `cellPinCopyW`) are natural for the
  summands at the bundle pairs of the lift read with the other points in the word (`pairsCable_natural_sorted`,
  with the merges `cellPinSLW_merge`);
* `cellPinRule_of_sortedCopies`: hence `CellPinRule`, the rule of Lemma 15.16 at `K′`, with no copy of the presentation
  at the points of rank `> 0`.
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
/-- **The rule of the single-strand cable of a strand through the word of a list `l` of the letters `W`, `Wᵛ`**
(Lemma 15.16 at `K′`): for every member `G` of the member frame placement of the bend datum that is a full-power
representative of an idempotent `J` of the opening of the record word, the single-strand cable of the strand `A` with
the passages `g`, carried to the pair of the cell as `Z` with the coordinates `eZ` and the passages `p`, is natural for
the compression of the lift of `G` read on the base word. -/
def StrandPinRuleW (A : Detectors.Alpha.AWords (LObjY))
    (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (l : List Bool) : Prop :=
  ∀ {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
      (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
    {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
      (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ},
    (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l)))) (.prod .ref (.word (cwd (wireListWord Y l)))) G →
    FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l)))) R'.ι
      Jm G →
    strandCableW Y N.G N.mixed Cd Sw A (wireListWord Y l) (g (wireListWord Y l)) (strandOldSL Y N Sw A Z eZ p) *
        strandCompressR Y N.G N.mixed Cd emb Sw eI A (wireListWord Y l)
          (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
            ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)) =
      strandCompressL Y N.G N.mixed Cd emb Sw eI A (wireListWord Y l)
          (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
            ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)) *
        strandCableW Y N.G N.mixed Cd Sw A (wireListWord Y l) (g (wireListWord Y l)) (strandOldSL Y N Sw A Z eZ p)

/-- **The single-strand cable of a strand is natural for the compression of the lift from the copies at the bundle
pairs** (Section 15). -/
theorem strandPinSL_square_sorted (A : Detectors.Alpha.AWords (LObjY))
    (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (V : Detectors.Alpha.AWords (LObjY))
    (Gm : Matrix (Cd.frameCode.H × Wv V) (Cd.frameCode.H × Wv V) ℂ)
    (hX : ∀ v : S.outer.Tup (KB) → ℂ,
      ((leftMulM (S.outer.frameMul (KJ)) (adjoinedTailConst S.outer Y.O (card_sorted_add Cd.RankZero).symm v) ⊗ₖ
          (1 : Matrix (TAY) (TAY) ℂ)) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ)) * XL =
        XL * ((leftMulM (S.outer.frameMul (KJ)) (adjoinedTailConst S.outer Y.O (card_sorted_add Cd.RankZero).symm v)
          ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ)))
    (hrule : ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O,
      sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y N Sw A g Z eZ p V) cB *
          ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
            ((XL).submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))
              (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))) cB) =
        (pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
            ((XL).submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))
              (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))) cB ⊗ₖ (1 : Matrix (Wv A) (Wv A) ℂ)) *
          sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y N Sw A g Z eZ p V) cB) :
    strandCableW Y N.G N.mixed Cd Sw A V (g V) (strandOldSL Y N Sw A Z eZ p) *
        strandCompressR Y N.G N.mixed Cd emb Sw eI A V Gm =
      strandCompressL Y N.G N.mixed Cd emb Sw eI A V Gm *
        strandCableW Y N.G N.mixed Cd Sw A V (g V) (strandOldSL Y N Sw A Z eZ p) :=
  pairsCable_natural_sorted S.outer Y.O Cd.RankZero (XL) hX
    (strandCableW Y N.G N.mixed Cd Sw A V (g V) (strandOldSL Y N Sw A Z eZ p))
    (strandPinCopyW Y N Sw A g Z eZ p V) (strandPinSLW_merge Y N Sw A g Z eZ p V) hrule

include Np in
/-- **The rule of the single-strand cable from the copies at the bundle pairs**
(Lemmas 15.17 and 15.16 at `K′`): for every
member of the member frame placement of the bend datum that is a full-power representative, the lift of its reading
on the base word commutes with the elements independent of the pairs of rank `> 0` (`hX`) and the partial merges of
the copies are natural for the summands at the bundle pairs (`hrule`); then `StrandPinRuleW`. -/
theorem strandPinRuleW_of_sortedCopies (A : Detectors.Alpha.AWords (LObjY))
    (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (l : List Bool)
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
        sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y N Sw A g Z eZ p (wireListWord Y l)) cB *
            ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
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
              (1 : Matrix (Wv A) (Wv A) ℂ)) *
            sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y N Sw A g Z eZ p (wireListWord Y l)) cB) :
    StrandPinRuleW Y N R' Np xfer roots conj keep X E Sw eI emb A g Z eZ p l := by
  intro Jm G hS hG
  kernel_exact kapp% (strandPinSL_square_sorted Y N Sw eI emb A g Z eZ p (wireListWord Y l)
    (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
      ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm))) (hX hS hG) (hrule hS hG)

include Np in
/-- **The rule of the single-strand cable at the bundle pairs, with RelLeft only at the bundle codes** (Lemmas 15.17 and
15.16 at `K′`): the lift commutes with the elements independent of the pairs of rank `> 0` by
`adjoinedLift_comm_adjoinedTailConst` (`RelLeftOn` at the codes `B` of the points of rank `0`, `RelCross`, `RelMix`),
so `cellPinRule_of_sortedCopies` leaves the rule of the partial merges of the copies at the bundle pairs. -/
theorem strandPinRuleW_of_bundleCopies (A : Detectors.Alpha.AWords (LObjY))
    (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (l : List Bool)
    (rel : ∀ t, Matrix (N.G.code t).H (S.outer.X false × S.outer.X true) ℂ) (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    {B : N.τ → Prop} (hRL : FrameChain.RelLeftOn S.outer N.G emb (fun t => (CBaseY) (Sw t)) eI rel B)
    (hRC : FrameChain.RelCross S.outer N.G (PcY) emb (fun t => (CBaseY) (Sw t)) eI rel)
    (hRM : FrameChain.RelMix S.outer N.G N.mixed rel)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, Cd.X (Sum.inr t))), (jj : ℕ) < Fintype.card {a // Cd.RankZero a} →
      B (FrameChain.newPoint S.outer N.G N.mixed Cd jj).1)
    (hrule : ∀ {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
      {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ},
      (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l)))) (.prod .ref (.word (cwd (wireListWord Y l)))) G →
      FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l)))) R'.ι
        Jm G →
      ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O,
        sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y N Sw A g Z eZ p (wireListWord Y l)) cB *
            ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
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
              (1 : Matrix (Wv A) (Wv A) ℂ)) *
            sortedCopy S.outer Y.O Cd.RankZero (strandPinCopyW Y N Sw A g Z eZ p (wireListWord Y l)) cB) :
    StrandPinRuleW Y N R' Np xfer roots conj keep X E Sw eI emb A g Z eZ p l := by
  kernel_exact kapp% (strandPinRuleW_of_sortedCopies Y N R' Np xfer roots conj keep X E Sw eI emb A g Z eZ p l)
    (fun {Jm G} (_ : (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l))))
        (.prod .ref (.word (cwd (wireListWord Y l)))) G)
      (hG : FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l))))
        R'.ι Jm G) v => FrameChain.adjoinedLift_comm_adjoinedTailConst S.outer N.G N.mixed Cd Y.O (PcY) emb
      (fun t => (CBaseY) (Sw t)) eI rel R' hemb (hG.reindexCarrier (cwe (wireListWord Y l)).symm) hRL hRC hRM
      (card_sorted_add Cd.RankZero).symm hB v) @hrule

/-! ### The vacuum lifts -/

/-- **The single-lift cable is natural for the compression of the lift from the copies at the bundle pairs**
(Section 15). -/
theorem cellPinSL_square_sorted (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (Gm : Matrix (Cd.frameCode.H × Wv V) (Cd.frameCode.H × Wv V) ℂ)
    (hX : ∀ v : S.outer.Tup (KB) → ℂ,
      ((leftMulM (S.outer.frameMul (KJ)) (adjoinedTailConst S.outer Y.O (card_sorted_add Cd.RankZero).symm v) ⊗ₖ
          (1 : Matrix (TAY) (TAY) ℂ)) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ)) * XL =
        XL * ((leftMulM (S.outer.frameMul (KJ)) (adjoinedTailConst S.outer Y.O (card_sorted_add Cd.RankZero).symm v)
          ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ)))
    (hrule : ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O,
      sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y N Sw x V) cB *
          ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
            ((XL).submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))
              (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))) cB) =
        (pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
            ((XL).submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))
              (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))) cB ⊗ₖ (1 : Matrix (Xc x) (Xc x) ℂ)) *
          sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y N Sw x V) cB) :
    cellPinSLW Y N Sw x V * cellCompressR Y N.G N.mixed Cd emb Sw eI x V Gm =
      cellCompressL Y N.G N.mixed Cd emb Sw eI x V Gm * cellPinSLW Y N Sw x V := by
  kernel_exact kapp% (strandPinSL_square_sorted Y N Sw eI emb (cellLiftLetter Y x) (StrandY x).pass
    (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x) V Gm) hX hrule

include Np in
/-- **The rule of the single-lift cable from the copies at the bundle pairs**
(Lemmas 15.17 and 15.16 at `K′`): for every
member of the member frame placement of the bend datum that is a full-power representative, the lift of its reading
on the base word commutes with the elements independent of the pairs of rank `> 0` (`hX`) and the partial merges of
the copies are natural for the summands at the bundle pairs (`hrule`); then `CellPinRule`. -/
theorem cellPinRule_of_sortedCopies (x : Bool) (l : List Bool)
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
        sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y N Sw x (wireListWord Y l)) cB *
            ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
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
              (1 : Matrix (Xc x) (Xc x) ℂ)) *
            sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y N Sw x (wireListWord Y l)) cB) :
    CellPinRule Y N R' Np xfer roots conj keep X E Sw eI emb x l := by
  kernel_exact kapp% (strandPinRuleW_of_sortedCopies Y N R' Np xfer roots conj keep X E Sw eI emb
    (cellLiftLetter Y x) (StrandY x).pass (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x) l)
    @hX @hrule

include Np in
/-- **The rule of the single-lift cable at the bundle pairs, with RelLeft only at the bundle codes**
(Lemmas 15.17 and 15.16 at `K′`): the lift commutes with the elements independent of the pairs of rank `> 0` by
`adjoinedLift_comm_adjoinedTailConst` (`RelLeftOn` at the codes `B` of the points of rank `0`, `RelCross`, `RelMix`),
so `cellPinRule_of_sortedCopies` leaves the rule of the partial merges of the copies at the bundle pairs. -/
theorem cellPinRule_of_bundleCopies (x : Bool) (l : List Bool)
    (rel : ∀ t, Matrix (N.G.code t).H (S.outer.X false × S.outer.X true) ℂ) (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    {B : N.τ → Prop} (hRL : FrameChain.RelLeftOn S.outer N.G emb (fun t => (CBaseY) (Sw t)) eI rel B)
    (hRC : FrameChain.RelCross S.outer N.G (PcY) emb (fun t => (CBaseY) (Sw t)) eI rel)
    (hRM : FrameChain.RelMix S.outer N.G N.mixed rel)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, Cd.X (Sum.inr t))), (jj : ℕ) < Fintype.card {a // Cd.RankZero a} →
      B (FrameChain.newPoint S.outer N.G N.mixed Cd jj).1)
    (hrule : ∀ {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
      {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
        (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ},
      (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l)))) (.prod .ref (.word (cwd (wireListWord Y l)))) G →
      FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l)))) R'.ι
        Jm G →
      ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O,
        sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y N Sw x (wireListWord Y l)) cB *
            ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ pairsSummand S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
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
              (1 : Matrix (Xc x) (Xc x) ℂ)) *
            sortedCopy S.outer Y.O Cd.RankZero (cellPinCopyW Y N Sw x (wireListWord Y l)) cB) :
    CellPinRule Y N R' Np xfer roots conj keep X E Sw eI emb x l := by
  kernel_exact kapp% (strandPinRuleW_of_bundleCopies Y N R' Np xfer roots conj keep X E Sw eI emb
    (cellLiftLetter Y x) (StrandY x).pass (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x) l
    rel hemb hRL hRC hRM hB) @hrule

end General

end RNatCell

end SymPlGH.Evaluation.Odd.Record
