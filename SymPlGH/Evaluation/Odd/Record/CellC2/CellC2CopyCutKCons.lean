module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandCons
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutRel
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transported copy of a list of codes with one more code, on the coordinates of the copy (Lemma 15.17)

See Lemmas 15.17 and 13.19.

* `copyCellWord_codesAtPairs_cons`: the copy word of `t :: ts` at `cs` is the cell word of `t` at `cs 0` beside the
  copy word of `ts` at the later pairs;
* `cutK_of_eq`: the copy coordinates of a word equal to a juxtaposition are the cons coordinates (`consRows`,
  `consCols`) of the juxtaposition, through the identification of the coordinates;
* `cutK_cons`: **the transported copy of `t :: ts` at `cs`, on the coordinates of the copy (`copyRowsAt`,
  `copyColsAt`, `pairsEquiv`), is the transported copy through the juxtaposition on the cons coordinates**; with
  `copyTransport_strandAdj_cons` it is the product of the three factors of the passage through a juxtaposition.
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

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.CBaseY Notation.LObjY

section Bridge

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))

/-- The copy word of `t :: ts` at `cs` is the cell word of `t` at `cs 0` beside the copy word of `ts`. -/
theorem copyCellWord_codesAtPairs_cons (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O) :
    copyCellWord Y Sw (codesAtPairs Y N (t :: ts) cs) =
      (cellWordAtPair Y.M Y.O (cs 0) (Sw t) ⊗ copyCellWord Y Sw (codesAtPairs Y N ts (fun i => cs i.succ)) :
        Detectors.Alpha.AWords (FObjY)) := rfl

/-- **The copy coordinates of a word equal to a juxtaposition, for a cut strand**, are the cons coordinates of the
juxtaposition. -/
theorem strandCutK_of_eq (A : Detectors.Alpha.AWords (LObjY)) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : FYw[Z] ≃ Fine.wordTy (YB) ((CBaseY) A)) (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    {Wu Wv : Type} [Fintype Wu] [DecidableEq Wu] [Fintype Wv] [DecidableEq Wv]
    {W U V : Detectors.Alpha.AWords (FObjY)} (hW : W = U ⊗ V) (eW : FYw[W] ≃ Wu × Wv) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv)
    (he : ∀ y, eW y = ((copyAppendEquiv Y U V).trans (eU.prodCongr eV)) (cast (congrArg (fun Z => FYw[Z]) hW) y)) :
    ((FCTY) (κ W)).submatrix (copyRowsAt Y Z W eZ eW) (copyColsAt Y Z W eZ eW) =
      ((FCTY) (κ (U ⊗ V))).submatrix (strandConsRows Y Z U V eZ eU eV) (strandConsCols Y Z U V eZ eU eV) := by
  subst hW
  have h : eW = (copyAppendEquiv Y U V).trans (eU.prodCongr eV) := Equiv.ext fun y => (he y).trans rfl
  subst h
  rfl

/-- **The transported copy of `t :: ts` at `cs` for a cut strand, on the coordinates of the copy**, is the transported
copy through the cell word of `t` at `cs 0` beside the copy word of `ts`, on the cons coordinates. -/
theorem strandCutK_cons (A : Detectors.Alpha.AWords (LObjY)) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : FYw[Z] ≃ Fine.wordTy (YB) ((CBaseY) A)) (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O) :
    ((FCTY) (κ (copyCellWord Y Sw (codesAtPairs Y N (t :: ts) cs)))).submatrix
        (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N (t :: ts) cs)) eZ (pairsEquiv Y N Sw (t :: ts) cs))
        (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N (t :: ts) cs)) eZ (pairsEquiv Y N Sw (t :: ts) cs)) =
      ((FCTY) (κ (cellWordAtPair Y.M Y.O (cs 0) (Sw t) ⊗
          copyCellWord Y Sw (codesAtPairs Y N ts (fun i => cs i.succ))))).submatrix
        (strandConsRows Y Z (cellWordAtPair Y.M Y.O (cs 0) (Sw t)) (copyCellWord Y Sw (codesAtPairs Y N ts
          (fun i => cs i.succ))) eZ (copyBaseEquiv Y (cs 0) (Sw t)) (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
        (strandConsCols Y Z (cellWordAtPair Y.M Y.O (cs 0) (Sw t)) (copyCellWord Y Sw (codesAtPairs Y N ts
          (fun i => cs i.succ))) eZ (copyBaseEquiv Y (cs 0) (Sw t)) (pairsEquiv Y N Sw ts (fun i => cs i.succ))) :=
  strandCutK_of_eq Y A Z eZ κ (copyCellWord_codesAtPairs_cons Y N Sw t ts cs) _ _ _ (fun _ => rfl)

/-- **The copy coordinates of a word equal to a juxtaposition** are the cons coordinates of the juxtaposition. -/
theorem cutK_of_eq (x : Bool) {Wu Wv : Type} [Fintype Wu] [DecidableEq Wu] [Fintype Wv] [DecidableEq Wv]
    {W U V : Detectors.Alpha.AWords (FObjY)} (hW : W = U ⊗ V) (eW : FYw[W] ≃ Wu × Wv) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv)
    (he : ∀ y, eW y = ((copyAppendEquiv Y U V).trans (eU.prodCongr eV)) (cast (congrArg (fun Z => FYw[Z]) hW) y)) :
    ((FCTY) (copyStrandPassFAdj Y x W)).submatrix (copyRowsAt Y (copyLiftLetter Y x) W (liftBaseEquiv Y x) eW)
        (copyColsAt Y (copyLiftLetter Y x) W (liftBaseEquiv Y x) eW) =
      ((FCTY) (copyStrandPassFAdj Y x (U ⊗ V))).submatrix (consRows Y x U V (liftBaseEquiv Y x) eU eV)
        (consCols Y x U V (liftBaseEquiv Y x) eU eV) :=
  strandCutK_of_eq Y (cellLiftLetter Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassFAdj Y x)
    hW eW eU eV he

/-- **The transported copy of `t :: ts` at `cs`, on the coordinates of the copy**, is the transported copy through the
cell word of `t` at `cs 0` beside the copy word of `ts`, on the cons coordinates. -/
theorem cutK_cons (x : Bool) (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O) :
    ((FCTY) (copyStrandPassFAdj Y x (copyCellWord Y Sw (codesAtPairs Y N (t :: ts) cs)))).submatrix
        (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N (t :: ts) cs)) (liftBaseEquiv Y x)
          (pairsEquiv Y N Sw (t :: ts) cs))
        (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N (t :: ts) cs)) (liftBaseEquiv Y x)
          (pairsEquiv Y N Sw (t :: ts) cs)) =
      ((FCTY) (copyStrandPassFAdj Y x (cellWordAtPair Y.M Y.O (cs 0) (Sw t) ⊗
          copyCellWord Y Sw (codesAtPairs Y N ts (fun i => cs i.succ))))).submatrix
        (consRows Y x (cellWordAtPair Y.M Y.O (cs 0) (Sw t)) (copyCellWord Y Sw (codesAtPairs Y N ts
          (fun i => cs i.succ))) (liftBaseEquiv Y x) (copyBaseEquiv Y (cs 0) (Sw t))
          (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
        (consCols Y x (cellWordAtPair Y.M Y.O (cs 0) (Sw t)) (copyCellWord Y Sw (codesAtPairs Y N ts
          (fun i => cs i.succ))) (liftBaseEquiv Y x) (copyBaseEquiv Y (cs 0) (Sw t))
          (pairsEquiv Y N Sw ts (fun i => cs i.succ))) :=
  strandCutK_cons Y N Sw (cellLiftLetter Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassFAdj Y x) t ts cs

end Bridge

end RNatCell

end SymPlGH.Evaluation.Odd.Record
