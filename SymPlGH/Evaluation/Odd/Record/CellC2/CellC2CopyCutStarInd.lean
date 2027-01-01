module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutTail
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cell-level cut at every list of codes from its star form, by induction on the list (Lemma 15.17)

Lemma 15.17 (the copies over the position pairs, the merges made one pair at a time),
Lemma 13.19.

* `RNatCell.copyCutStar_all`: **the star form of the cut at every list of codes and every list of pairs**, by
  induction on the list, from the star form at the empty list (`hnil`) and the step from `ts` at the later pairs to
  `t :: ts` (`hcons`);
* `RNatCell.cutCell_all_of_star`: **the cell-level cut at every list of codes and every list of pairs** (the binder
  `hL` of `rnatBentC2_of_dec` at one cell), from the star form at every list (`cutCell_of_star`,
  `listPresentedPass_rel`);
* `RNatCell.strandCopyCutStar_all`, `RNatCell.strandCutCell_all_of_star`: the same at a cut strand `A` with the cut
  `e`, its carried word `Z` read through `eZ` and the adjoint passages `κ`; the vacuum statements are their instances
  at the lift.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY

section StarInd

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.XC Notation.ONEX_2 Notation.WOf_VOf_etc

set_option hygiene false in
local notation "ONEA" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)

set_option hygiene false in
local notation "KOfA[" us ", " ds "]" => (copyTransport Y (κ (copyCellWord Y Sw (codesAtPairs Y N us ds)))).submatrix
  (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N us ds)) eZ (pairsEquiv Y N Sw us ds))
  (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N us ds)) eZ (pairsEquiv Y N Sw us ds))

set_option hygiene false in
local notation "VOfA[" us "]" => strandListPresentProj Y N Sw e us * (listCodesIncl Y N Sw eI emb us ⊗ₖ ONEA)

set_option hygiene false in
local notation "STARA[" us ", " ds "]" =>
  (((mergeCoordOn S.outer Y.O (List.length us) ds)ᴴ ⊗ₖ ONEA) ⊗ₖ (1 : Matrix WOf[us] WOf[us] ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm id *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q us).submatrix relRows relCols *
      (VOfA[us]) =
    KOfA[us, ds] * ((((mergeCoordOn S.outer Y.O (List.length us) ds) ⊗ₖ (1 : Matrix WOf[us] WOf[us] ℂ))ᴴ ⊗ₖ ONEA) *
      (VOfA[us]))

/-- **The star form of the cut at every list of codes and every list of pairs, at a cut strand** (Lemma 15.17), by
induction on the list: from the star form at the empty list and the step from `ts` at the later pairs `cs ∘ succ` to
`t :: ts` at `cs` (the merges made one pair at a time). -/
theorem strandCopyCutStar_all {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (hnil : ∀ cs : Fin ([] : List N.τ).length → PositionPair S.outer Y.O, STARA[([] : List N.τ), cs])
    (hcons : ∀ (t : N.τ) (ts : List N.τ) (cs : Fin (t :: ts).length → PositionPair S.outer Y.O),
      STARA[ts, (fun i => cs i.succ)] → STARA[(t :: ts), cs]) :
    ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O), STARA[ts, cs] := by
  intro ts
  induction ts with
  | nil => exact hnil
  | cons t ts ih => exact fun cs => hcons t ts cs (ih _)

/-- **The cell-level cut at every list of codes and every list of pairs, at a cut strand** (Lemma 15.17): the merge
after the presented passage of the strand through the codes on the realized cut is the passage of the old frame beside
the cell word after the transported copy, from the star form at every list. -/
theorem strandCutCell_all_of_star {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (hstar : ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O), STARA[ts, cs])
    (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
    (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix WOf[ts] WOf[ts] ℂ))ᴴ) *
        strandListPresentedPass Y N Sw eI A Q ts * (VOfA[ts]) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (WOf[ts]) * KOfA[ts, cs] *
        (strandListOldConj Y N Sw e ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEA)) := by
  have hrel := strandListPresentedPass_rel Y N Sw eI A Q ts
  have H := (congrArg (fun M => (((mergeCoordOn S.outer Y.O ts.length cs)ᴴ ⊗ₖ ONEA) ⊗ₖ
      (1 : Matrix WOf[ts] WOf[ts] ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id * M * (VOfA[ts])) hrel).trans
    (hstar ts cs)
  exact strandCutCell_of_star Y N Sw eI emb e Z eZ κ Q ts cs H

/-- **The star form of the cut at every list of codes and every list of pairs** (Lemma 15.17), by induction on the
list: from the star form at the empty list and the step from `ts` at the later pairs `cs ∘ succ` to `t :: ts` at
`cs` (the merges made one pair at a time). -/
theorem copyCutStar_all (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (hnil : ∀ cs : Fin ([] : List N.τ).length → PositionPair S.outer Y.O, STAR[([] : List N.τ), cs])
    (hcons : ∀ (t : N.τ) (ts : List N.τ) (cs : Fin (t :: ts).length → PositionPair S.outer Y.O),
      STAR[ts, (fun i => cs i.succ)] → STAR[(t :: ts), cs]) :
    ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O), STAR[ts, cs] := by
  kernel_exact strandCopyCutStar_all Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassFAdj Y x) Q hnil hcons

/-- **The cell-level cut at every list of codes and every list of pairs** (Lemma 15.17): the merge after the
presented passage of the lift through the codes on the realized projection is the passage of the old frame beside the
cell word after the transported copy, from the star form at every list. -/
theorem cutCell_all_of_star (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (hstar : ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O), STAR[ts, cs])
    (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
    (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix WOf[ts] WOf[ts] ℂ))ᴴ) *
        listPresentedPass Y N Sw eI x Q ts * (VOf[ts]) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (WOf[ts]) * KOf[ts, cs] *
        (listOldConj Y N Sw x ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEX)) := by
  kernel_exact strandCutCell_all_of_star Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassFAdj Y x) Q hstar ts cs

end StarInd

end RNatCell

end SymPlGH.Evaluation.Odd.Record
