module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadHostAssoc
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPtRead
public import SymPlGH.Evaluation.Odd.Record.RealizedStructural
public import SymPlGH.Evaluation.Odd.Record.PtReadCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Every word of the cell is a base word for the reading at the pairs of outer points (Lemmas 15.17 and 13.19)

Lemma 15.17 (the reading at the pairs of outer points), Lemma 13.19.

The inverse associator before a map out of `(U V) W` reads as the reindexing of the coordinates of the base words
before the reading of the map, for any words (`pairReadAll_associator_inv_comp`; the realization of the map starts in
the range of its source, so the range projections in the realization of the associator are absorbed). Hence every
word of the cell, in particular the word of two host letters of the comparison code, whose identity does not read as
`1`, is a base word for the reading at the pairs of outer points (`RNatCell.cellPtRead_baseAssoc`), and the reading of
a cable of passages of it through a list of letters `W`, `Wᵛ` is the successive passage of the opened readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY Notation.CRY
  Notation.CRc Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BWY Notation.WAY Notation.EWY Notation.crComp

/-- **The inverse associator before a map out of `(U V) W` reads as the reindexing of the coordinates before the
reading of the map**, for any words `U`, `V`, `W` Lemmas 15.17 and 13.19. -/
theorem pairReadAll_associator_inv_comp {U V W Z : Detectors.Alpha.AWords (LObjY)} {g : (U ⊗ V) ⊗ W ⟶ Z}
    (hg : g.hom ∈ (EActY).actual) :
    pairReadAll Y ((α_ U V W).inv ≫ g) = pairReadAll Y g *
      (1 : Matrix (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U) × (Fine.wordTy (YB) ((CBaseY) V) ×
          Fine.wordTy (YB) ((CBaseY) W)))) (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U) ×
          (Fine.wordTy (YB) ((CBaseY) V) × Fine.wordTy (YB) ((CBaseY) W)))) ℂ).submatrix
        (Prod.map id fun x => ((cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W x).1).1,
          ((cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W x).1).2, (cellAppendEquiv Y (U ⊗ V) W x).2)))
        (Prod.map id fun x => ((cellAppendEquiv Y U (V ⊗ W) x).1,
          cellAppendEquiv Y V W (cellAppendEquiv Y U (V ⊗ W) x).2)) := by
  have h₁ := (ExtCY).appendIso_hom_actual ((AlphY).rword U) (((AlphY).rword V) ++ ((AlphY).rword W))
  have h₂ := (EActY).whiskerLeft_mem ((ExtCY).wordObj ((AlphY).rword U))
    ((ExtCY).appendIso_hom_actual ((AlphY).rword V) ((AlphY).rword W))
  have h₃ := ChainData.associator_inv_actual (act := EActY) ((ExtCY).wordObj ((AlphY).rword U))
    ((ExtCY).wordObj ((AlphY).rword V)) ((ExtCY).wordObj ((AlphY).rword W))
  have h₄ := (EActY).whiskerRight_mem ((ExtCY).wordObj ((AlphY).rword W))
    ((ExtCY).appendIso_inv_actual ((AlphY).rword U) ((AlphY).rword V))
  have h₅ := (ExtCY).appendIso_inv_actual (((AlphY).rword U) ++ ((AlphY).rword V)) ((AlphY).rword W)
  have hc := (EActY).comp_mem h₁ ((EActY).comp_mem h₂ ((EActY).comp_mem h₃ ((EActY).comp_mem h₄ h₅)))
  have hr := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hg
  have e : (CRY) ((α_ U V W).inv ≫ g) = (CRc) ((((ExtCY).appendIso ((AlphY).rword U)
      (((AlphY).rword V) ++ ((AlphY).rword W))).hom ≫
        ((ExtCY).wordObj ((AlphY).rword U) ◁ ((ExtCY).appendIso ((AlphY).rword V) ((AlphY).rword W)).hom) ≫
        (α_ _ _ _).inv ≫
        (((ExtCY).appendIso ((AlphY).rword U) ((AlphY).rword V)).inv ▷ (ExtCY).wordObj ((AlphY).rword W)) ≫
        ((ExtCY).appendIso (((AlphY).rword U) ++ ((AlphY).rword V)) ((AlphY).rword W)).inv) ≫
      (AlphY).realize g.hom) :=
    congrArg (fun φ => (CRc) φ) (Detectors.Alpha.Realized.realize_associator_inv_comp (AlphY) g.hom)
  have a := crComp hc hr
  have b := cellRead_associatorInvChain Y ((AlphY).rword U) ((AlphY).rword V) ((AlphY).rword W)
  have eg : (CRY) g = (CRc) ((AlphY).realize g.hom) := rfl
  have e3 := e.trans a
  unfold pairReadAll
  refine (congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _)) e3).trans ?_
  refine (Matrix.submatrix_mul_equiv _ _ _ (cellPairEquivW Y _) _).symm.trans ?_
  refine congrArg₂ (· * ·)
    (congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _)) eg.symm) ?_
  refine (congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _)) b).trans ?_
  exact (one_kronecker_submatrix_prodCongr (cellPairEquiv Y) _).trans
    (one_kronecker_ofEquiv_assoc_inv_eq_submatrix (cellAppendEquiv Y (U ⊗ V) W) (cellAppendEquiv Y U V)
      (cellAppendEquiv Y V W) (cellAppendEquiv Y U (V ⊗ W)))

/-- **Every word of the cell is a base word for the reading at the pairs of outer points** (Lemmas 15.17 and 13.19):
its associators with any words are actual and are absorbed into an adjacent actual map as the regrouping of the
coordinates of the base words. -/
theorem cellPtRead_baseAssoc (V : Detectors.Alpha.AWords (LObjY)) : PtBaseAssoc (cellPtRead Y) V :=
  PtBaseAssoc.of_all V (fun _ _ _ => (EActY).associator_mem _ _ _)
    (fun _ _ _ => ChainData.associator_inv_actual (act := EActY) _ _ _)
    (fun hg => pairReadAll_associator_inv_comp Y hg) (fun hg => pairReadAll_comp_associator_inv Y hg)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
