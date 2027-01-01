module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizeAssocTarget
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The inverse associator after a map into a word with a host leg, read at the cell (Lemmas 15.17 and 13.19)

Lemma 15.17 (the reading at the pairs of outer points), Lemma 13.19.

The reading at the pairs of outer points (`pairReadAll`) of a map `g` into `U (V W)` followed by the inverse
associator is the reindexing of the coordinates of the base words of `U`, `V`, `W` after the reading of `g`
(`pairReadAll_comp_associator_inv`), for any words `U`, `V`, `W`, in particular for the word of two host letters of
the comparison code, whose identity does not read as `1`: the realization of `g` lands in the range of its target, so
the range projections of the letters in the realization of the associator are absorbed
(`Realized.realize_comp_associator_inv`).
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

/-- **The inverse associator after a map into `U (V W)` reads as the reindexing of the coordinates after the
reading of the map**, for any words `U`, `V`, `W` Lemmas 15.17 and 13.19. -/
theorem pairReadAll_comp_associator_inv {Z U V W : Detectors.Alpha.AWords (LObjY)} {g : Z ⟶ U ⊗ (V ⊗ W)}
    (hg : g.hom ∈ (EActY).actual) :
    pairReadAll Y (g ≫ (α_ U V W).inv) =
      (1 : Matrix (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U) × (Fine.wordTy (YB) ((CBaseY) V) ×
          Fine.wordTy (YB) ((CBaseY) W)))) (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U) ×
          (Fine.wordTy (YB) ((CBaseY) V) × Fine.wordTy (YB) ((CBaseY) W)))) ℂ).submatrix
        (Prod.map id fun x => ((cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W x).1).1,
          ((cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W x).1).2, (cellAppendEquiv Y (U ⊗ V) W x).2)))
        (Prod.map id fun x => ((cellAppendEquiv Y U (V ⊗ W) x).1,
          cellAppendEquiv Y V W (cellAppendEquiv Y U (V ⊗ W) x).2)) * pairReadAll Y g := by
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
  have e : (CRY) (g ≫ (α_ U V W).inv) = (CRc) ((AlphY).realize g.hom ≫
      (((ExtCY).appendIso ((AlphY).rword U) (((AlphY).rword V) ++ ((AlphY).rword W))).hom ≫
        ((ExtCY).wordObj ((AlphY).rword U) ◁ ((ExtCY).appendIso ((AlphY).rword V) ((AlphY).rword W)).hom) ≫
        (α_ _ _ _).inv ≫
        (((ExtCY).appendIso ((AlphY).rword U) ((AlphY).rword V)).inv ▷ (ExtCY).wordObj ((AlphY).rword W)) ≫
        ((ExtCY).appendIso (((AlphY).rword U) ++ ((AlphY).rword V)) ((AlphY).rword W)).inv)) :=
    congrArg (fun φ => (CRc) φ) ((AlphY).realize_comp_associator_inv g.hom)
  have a := crComp hr hc
  have b := cellRead_associatorInvChain Y ((AlphY).rword U) ((AlphY).rword V) ((AlphY).rword W)
  have eg : (CRY) g = (CRc) ((AlphY).realize g.hom) := rfl
  have e3 := e.trans (a.trans (congrArg (· * (CRc) ((AlphY).realize g.hom)) b))
  unfold pairReadAll
  refine (congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _)) e3).trans ?_
  refine (Matrix.submatrix_mul_equiv _ _ _ (cellPairEquivW Y _) _).symm.trans ?_
  refine congrArg₂ (· * ·) ?_
    (congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _)) eg.symm)
  exact (one_kronecker_submatrix_prodCongr (cellPairEquiv Y) _).trans
    (one_kronecker_ofEquiv_assoc_inv_eq_submatrix (cellAppendEquiv Y (U ⊗ V) W) (cellAppendEquiv Y U V)
      (cellAppendEquiv Y V W) (cellAppendEquiv Y U (V ⊗ W)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
