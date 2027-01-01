module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreHBr
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The bridge of a code of the cell with the pin cable, from one realized identity (Section 15)

Lemma 15.17 (the mutual symmetries of the bundles: the passage of a code through a lift and the
passage of the lift through the code are inverse on the ranges), Section 15.

For a code `c` of the cell and a vacuum lift `x`, given the identity of actual maps `hreal`: the inverse of the
passage of the strand of `x` through the word of the code, cut by the projection of the code and realized at its
output, is the host cable of the code through the word of the realization list of `x`, realized at its input:

* `square_of_realize`, `RNatCell.sortLift_readG`: the reading of the square on the words of the realization lists;
* `RNatCell.sort_hBr`: **the half-passages of the code through the lift, after the reading of the identity of the
  word of the code beside the lift and the range projection of the code, agree on the range of the code with the
  opened word of the code passing the lift (the adjoint of the pin cable).**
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

section Square

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] (dg : MonoidalDagger 𝒞)

end Square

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

/-- **The inverse of the passage of the strand of the vacuum lift `x` through the word of a code of the cell**,
between the word beside the letter of the lift and the letter of the lift beside the word. -/
def sortLiftAdj (x : Bool) : (CCY).U ⊗ cellLiftLetter Y x ⟶ cellLiftLetter Y x ⊗ (CCY).U :=
  detectorPassAdj (StrandY x) (CCY).U

/-- The realization list of the word of the code beside the letter of the lift `x` is that of the words of their
realization lists. -/
theorem rword_sortL (x : Bool) : (AlphY).rword ((CCY).U ⊗ cellLiftLetter Y x) = (AlphY).rword ((WdY) ⊗ (TxY)) :=
  (congrArg (· ++ (AlphY).rword (cellLiftLetter Y x)) (Y.sortList_rword (CCY)).symm).trans
    (congrArg ((AlphY).rword (WdY) ++ ·) (Y.liftWire_rword x).symm)

/-- The realization list of the letter of the lift `x` beside the word of the code is that of the words of their
realization lists. -/
theorem rword_sortR (x : Bool) : (AlphY).rword (cellLiftLetter Y x ⊗ (CCY).U) = (AlphY).rword ((TxY) ⊗ (WdY)) :=
  (congrArg (· ++ (AlphY).rword (CCY).U) (Y.liftWire_rword x).symm).trans
    (congrArg ((AlphY).rword (TxY) ++ ·) (Y.sortList_rword (CCY)).symm)

/-- **The host cable of the code through the word of the realization list of the vacuum lift `x`,
carried along the realization of the word of the code to the word of its realization list.** -/
def sortG1 (x : Bool) : (WdY) ⊗ (TxY) ⟶ (TxY) ⊗ (WdY) :=
  ((AWY).adjoint (Y.sortIota (CCY)) ▷ (TxY)) ≫
    treeHostCab Y (CCY).Pw (WireTree.ofList ((AlphY).rword (cellLiftLetter Y x))) ≫
    ((TxY) ◁ Y.sortIota (CCY))

/-- **The passage of a code of the cell through the vacuum lift `x`**: its half-passages through the letters of the
realization list of `x`, cabled along the tree of the list, on the coordinates of the base word of `x`. -/
def sortOwnPass (x : Bool) :
    Matrix (BXY × openedIdx S (keptWord Y (CCY).U)) (openedIdx S (keptWord Y (CCY).U) × BXY) ℂ :=
  SymPlGH.CopyPartition.reindexCarrierPassage
    (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y (LxY)).symm)).symm
    ((treeCable (fun b => reindexMatrixPassage (keptIdxEquiv Y (CCY).U) (letterTq Y (CCY).Pw b))
      (WireTree.ofList (LxY))).submatrix (Prod.map (wireTreeEquiv Y (LxY)) id) (Prod.map id (wireTreeEquiv Y (LxY))))

set_option maxHeartbeats 900000 in
/-- The rows of the reading of the square at the words of the realization lists are those of the reading of the host
cable at the pair. -/
theorem sort_rowCoords (hper : 2 < period) (x : Bool) :
    ∀ (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) (b : BXY) (u : Fine.wordTy (YB) ((CBaseY) (CCY).U)),
      ((Equiv.refl _).prodCongr (Equiv.cast
        (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.rword_sortR c x)))).symm).symm
          (t, (cellAppendEquiv Y (cellLiftLetter Y x) (CCY).U).symm (b, u)) =
        (((Equiv.refl (S.outer.X false × S.outer.X true)).prodCongr (AY).symm).trans (cellPairEquivW Y _))
          (pinEquiv Y t, ((wireCoordEquiv Y (LxY)).symm b, (cellKeptEquiv Y (CCY).U).symm u)) := by
  have hpin := Y.cellPair_pinEquiv
  have hb : ∀ b : BXY, HEq b (((listPassive S (LxY)).coord (RY)).symm ((wireCoordEquiv Y (LxY)).symm b)) :=
    fun b => (heq_of_eq (Equiv.apply_symm_apply _ b).symm).trans
      (Y.sortCoords_heq (LxY) ((wireCoordEquiv Y (LxY)).symm b)).symm
  have hu : ∀ u : Fine.wordTy (YB) ((CBaseY) (CCY).U), HEq u ((wireWordCoords (RY) (Y.sortRealized (CCY) hper).l
      (Y.sortRealized (CCY) hper).word).symm ((cellKeptEquiv Y (CCY).U).symm u)) :=
    fun u => (heq_of_eq (Equiv.apply_symm_apply _ u).symm).trans
      (Y.sortCoords_heq (Y.sortList (CCY)) ((cellKeptEquiv Y (CCY).U).symm u)).symm
  intro t b u
  refine Prod.ext (hpin t).symm ?_
  exact eq_of_heq ((cast_heq (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.rword_sortR c x)))
    ((cellAppendEquiv Y (cellLiftLetter Y x) (CCY).U).symm (b, u))).trans
    (Y.wireAppend_heq (Y.liftWire_rword x).symm (Y.sortList_rword (CCY)).symm b _ u _ (hb b) (hu u)))

set_option maxHeartbeats 300000 in
/-- The columns of the reading of the square at the words of the realization lists are those of the reading of the
host cable at the pair. -/
theorem sort_colCoords (hper : 2 < period) (x : Bool) :
    ∀ (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) (u : Fine.wordTy (YB) ((CBaseY) (CCY).U)) (b : BXY),
      ((Equiv.refl _).prodCongr (Equiv.cast
        (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.rword_sortL c x)))).symm).symm
          (t, (cellAppendEquiv Y (CCY).U (cellLiftLetter Y x)).symm (u, b)) =
        (((Equiv.refl (S.outer.X false × S.outer.X true)).prodCongr (BY).symm).trans (cellPairEquivW Y _))
          (pinEquiv Y t, ((cellKeptEquiv Y (CCY).U).symm u, (wireCoordEquiv Y (LxY)).symm b)) := by
  have hpin := Y.cellPair_pinEquiv
  have hb : ∀ b : BXY, HEq b (((listPassive S (LxY)).coord (RY)).symm ((wireCoordEquiv Y (LxY)).symm b)) :=
    fun b => (heq_of_eq (Equiv.apply_symm_apply _ b).symm).trans
      (Y.sortCoords_heq (LxY) ((wireCoordEquiv Y (LxY)).symm b)).symm
  have hu : ∀ u : Fine.wordTy (YB) ((CBaseY) (CCY).U), HEq u ((wireWordCoords (RY) (Y.sortRealized (CCY) hper).l
      (Y.sortRealized (CCY) hper).word).symm ((cellKeptEquiv Y (CCY).U).symm u)) :=
    fun u => (heq_of_eq (Equiv.apply_symm_apply _ u).symm).trans
      (Y.sortCoords_heq (Y.sortList (CCY)) ((cellKeptEquiv Y (CCY).U).symm u)).symm
  intro t u b
  refine Prod.ext (hpin t).symm ?_
  exact eq_of_heq ((cast_heq (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.rword_sortL c x)))
    ((cellAppendEquiv Y (CCY).U (cellLiftLetter Y x)).symm (u, b))).trans
    (Y.wireAppend_heq (Y.sortList_rword (CCY)).symm (Y.liftWire_rword x).symm u _ b _ (hu u) (hb b)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
