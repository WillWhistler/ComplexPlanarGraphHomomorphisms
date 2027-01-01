module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortHBr
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairPinRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cable of a code through the lift on the range of the code, read on the realization lists (Lemma 15.17)

Lemma 15.17 (the passage of a code through a lift; the passage through a supported range by the
inclusion and its adjoint).

* `RNatCell.sortReadG`, `RNatCell.sortPinG`, `RNatCell.sortPinOldG`: the reading of the host cable of the code through
  the realization list of the lift (`sortG1`) on the coordinates of the code word beside the lift, read at the pins,
  and after the lift passing the pins;
* `RNatCell.sortG1_actual`, `RNatCell.sort_mergeReadG`: `sortG1` is actual, and the step merge at the pair of the
  cell carries its reading at the pins to its transport (`stepOne_cellPair_read`, `merge_read_reindex`);
* `RNatCell.sort_cableBridge`: **the passage of the code through the lift on the range of the code is the reading of
  `sortG1` after the pins of the lift**, with no projection beside the lift (`centre_bridge_algebra` at the identity).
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
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY

variable (c : CellSortCode Y)

open scoped Notation.CCY_WdY_etc Notation.TxY Notation.WAY Notation.LxY Notation.BXY

/-- **The reading of `sortG1` on the coordinates of the lift beside the code word and the code word beside the
lift.** -/
def sortReadG (x : Bool) :
    Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x ⊗ (CCY).U)))
      (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗ cellLiftLetter Y x))) ℂ :=
  ((CRY) (Y.sortG1 c x)).submatrix
    ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
      (Y.rword_sortR c x)))).symm).symm
    ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
      (Y.rword_sortL c x)))).symm).symm

/-- **The adjoint reading of `sortG1` at the pins**, in the coordinates of `cellPinRead`. -/
def sortPinG (x : Bool) :
    Matrix ((S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) (CCY).U)) × BXY)
      (S.outer.Tup (Fine.lastTwo Y.O.sort) × (BXY × Fine.wordTy (YB) ((CBaseY) (CCY).U))) ℂ :=
  (Y.sortReadG c x)ᴴ.submatrix
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (cellAppendEquiv Y (CCY).U (cellLiftLetter Y x)).symm))
    ((Equiv.refl _).prodCongr (cellAppendEquiv Y (cellLiftLetter Y x) (CCY).U).symm)

/-- **The pin cable of `sortG1`**: the lift passing the pins, then the adjoint reading of `sortG1` at the pins. -/
def sortPinOldG (x : Bool) :
    Matrix ((S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) (CCY).U)) × BXY)
      (BXY × (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) (CCY).U))) ℂ :=
  Y.sortPinG c x * (cellPinFramePass Y x ⊗ₖ
    (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (CCY).U)) (Fine.wordTy (YB) ((CBaseY) (CCY).U)) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm

set_option maxHeartbeats 1000000 in
/-- **The passage of a code through the lift on the range of the code is the pin cable of `sortG1`** (Lemma 15.17):
the cable of the half-passages of the code through the letters of the realization list of the lift, on the range of
the code, is the adjoint of the reading of the host cable `sortG1` after the lift passing the pins. -/
theorem sort_cableBridge (hper : 2 < period) (x : Bool) :
    Y.sortOwnPass c x * ((((CCY).K.embR * (CCY).K.embRᴴ) ⊗ₖ (1 : Matrix (BXY) (BXY) ℂ)) *
        (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗
          cellLiftLetter Y x))) (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗
          cellLiftLetter Y x))) ℂ).submatrix (ΨY) (ΨY) * ((CCY).K.embR ⊗ₖ (1 : Matrix (BXY) (BXY) ℂ))) =
      ((Y.sortPinOldG c x)ᴴ.submatrix ((Equiv.refl _).prodCongr ((κY).trans ((pinEquiv Y).symm.prodCongr
          (Equiv.refl _)))) (((κY).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))) *
        ((CCY).K.embR ⊗ₖ (1 : Matrix (BXY) (BXY) ℂ)) := by
  have h57 := Y.sortHostCab_read (CCY) hper (LxY)
  have hPP := (slotPairPass_unitary (oldWordCarrier S (wireKept period (LxY)))).2
  have hFP := Y.centre_framePass x
  have hcoh := Y.centre_treeCoords x
  have hσr := Y.sort_rowCoords c hper x
  have hσc := Y.sort_colCoords c hper x
  have hE : HMul.hMul (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗
      cellLiftLetter Y x))) (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗
      cellLiftLetter Y x))) ℂ) (((CCY).K.embR ⊗ₖ (1 : Matrix (BXY) (BXY) ℂ)).submatrix (ΨY).symm id) =
      HMul.hMul (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗
      cellLiftLetter Y x))) (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗
      cellLiftLetter Y x))) ℂ) (((CCY).K.embR ⊗ₖ (1 : Matrix (BXY) (BXY) ℂ)).submatrix (ΨY).symm id) := rfl
  have hread : HMul.hMul (Y.sortReadG c x) (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB)
      ((CBaseY) ((CCY).U ⊗ cellLiftLetter Y x))) (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB)
      ((CBaseY) ((CCY).U ⊗ cellLiftLetter Y x))) ℂ) =
      HMul.hMul (((CRY) (Y.sortG1 c x)).submatrix
        ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
          (Y.rword_sortR c x)))).symm).symm
        ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
          (Y.rword_sortL c x)))).symm).symm)
        (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB)
          ((CBaseY) ((CCY).U ⊗ cellLiftLetter Y x))) (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB)
          ((CBaseY) ((CCY).U ⊗ cellLiftLetter Y x))) ℂ) := rfl
  have h := centre_bridge_algebra (Bx := BXY) (Bu := Fine.wordTy (YB) ((CBaseY) (CCY).U))
    (Wl := WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period (LxY)))
    (Wu := WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (CCY).U))
    (Y.sortReadG c x)ᴴ (Y.sortReadG c x) (conjTranspose_conjTranspose _) 1 1 ((CRY) (Y.sortG1 c x))
    ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
      (Y.rword_sortR c x)))).symm).symm
    ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
      (Y.rword_sortL c x)))).symm).symm hread (Matrix.mul_one _)
    (cellAppendEquiv Y (CCY).U (cellLiftLetter Y x)) (cellAppendEquiv Y (cellLiftLetter Y x) (CCY).U)
    (S.outer.framePassage (cellLiftCar Y x) (Fine.lastTwo Y.O.sort)) (pinEquiv Y) (cellKeptEquiv Y (CCY).U)
    (wireCoordEquiv Y (LxY)) _ _ hσr hσc (pairPassage (oldWordCarrier S (wireKept period (LxY)))) hPP hFP
    (treeCable (fun b => reindexMatrixPassage (keptIdxEquiv Y (CCY).U) (letterTq Y (CCY).Pw b))
      (WireTree.ofList (LxY))) (treeWordEquiv (q := q) (period := period) (LxY) rfl) (wireTreeEquiv Y (LxY))
    (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y (LxY)).symm)).symm hcoh
    ((CCY).K.embR * (CCY).K.embRᴴ) h57 (κY) (fun _ _ => rfl) (CCY).K.embR hE
  exact h

/-- The host cable of the code through the realization list of the lift, carried to the realization list of the
code, is actual. -/
theorem sortG1_actual (x : Bool) : (Y.sortG1 c x).hom ∈ (EActY).actual := by
  have hι := Y.sortIota_actual (CCY)
  exact (EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).adjoint_mem hι)) ((EActY).comp_mem
    (hostCable_actual Y (CCY).K (CCY).Pw ((AlphY).rword (cellLiftLetter Y x))) ((EActY).whiskerLeft_mem _ hι))

set_option maxHeartbeats 1000000 in
/-- **The step merge at the pair of the cell carries the reading of `sortG1` at the pins to its transport**
(Lemma 15.17, `stepOne_cellPair_read` at `sortG1`). -/
theorem sort_mergeReadG (x : Bool) :
    ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (BXY × Fine.wordTy (YB) ((CBaseY) (CCY).U))
        (BXY × Fine.wordTy (YB) ((CBaseY) (CCY).U)) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (Y.sortPinG c x)ᴴ.submatrix
          (fun r => ((pinEquiv Y).symm r.1.1, (r.1.2, r.2)))
          (fun c => (((pinEquiv Y).symm c.1.1, c.1.2), c.2))).submatrix
          (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) (fun c => (c.1.1, ((c.1.2, c.2.1), c.2.2))) =
      (((CTY) (Y.sortG1 c x))ᴴ.submatrix
          ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
            (congrArg (ExtCY).wordObj (Y.rword_sortL c x)))).symm.trans
              (cellAppendEquiv Y (CCY).U (cellLiftLetter Y x))).symm))
          ((Equiv.refl _).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
            (congrArg (ExtCY).wordObj (Y.rword_sortR c x)))).symm.trans
              (cellAppendEquiv Y (cellLiftLetter Y x) (CCY).U)).symm))ᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm *
        ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (CCY).U) × BXY)
          (Fine.wordTy (YB) ((CBaseY) (CCY).U) × BXY) ℂ)) := by
  have h := stepOne_cellPair_read Y (Y.sortG1_actual c x)
  exact merge_read_reindex (stepOne S.outer Y.O (cellPair₀ Y))ᴴ (pinEquiv Y)
    ((Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.rword_sortR c x)))).symm.trans
      (cellAppendEquiv Y (cellLiftLetter Y x) (CCY).U))
    ((Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.rword_sortL c x)))).symm.trans
      (cellAppendEquiv Y (CCY).U (cellLiftLetter Y x)))
    ((CRY) (Y.sortG1 c x))ᴴ ((CTY) (Y.sortG1 c x))ᴴ _ _ (conjTranspose_conjTranspose _).symm
    (conjTranspose_conjTranspose _).symm (Y.sortPinG c x) (by ext ⟨⟨t, u⟩, b⟩ ⟨t', b', u'⟩; rfl) _ rfl h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
