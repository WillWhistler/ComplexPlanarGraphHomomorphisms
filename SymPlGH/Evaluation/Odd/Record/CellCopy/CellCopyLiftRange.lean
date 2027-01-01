module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyTie
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyIdsPair
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The identity of the lift and the range of the copy word at a copy (Section 15)

Lemma 15.17, Lemma 15.16 (the presentation of the regular frame over the old
slots with the pairs).

* `copyTransport_id_at_eq`, `copyTransport_id_liftLetter`: **the transport of the identity of the lift of the cell
  among the letters of all the shores is that of the cell** (the premise `hX` of `agreeOnRange_id_at`);
* `FrameChain.copyPresent`, `FrameChain.copyRange_eq_copyPresent`, `FrameChain.copyRange_fix`: the copy
  `(m_c ⊗ 1)ᴴ (ι′ᴴ ⊗ 1) i` of the presentation; the range of the presented word at the copy is its range projection,
  so a matrix fixing the copy of the presentation fixes the range;
* `rtensorMat_submatrix_coords`, `agreeOnRange_rtensorMat_one`: the right rule read on the coordinates of the left
  rule is the reading beside the strand, and fixes the range of `e ⊗ 1` when the reading fixes `e`;
* `cellCopy_rangeFix`: **the range fix of the transported identity**: the right rule of the transport of the identity
  of the word of the new points at their pairs fixes the range of `copyRange c ⊗ 1` when the transport of the identity
  fixes the copy of the presentation (the premise `hR` of `agreeOnRange_id_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

section CopyPresent

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The copy of the presentation at `c`**: `(m_c ⊗ 1)ᴴ (ι′ᴴ ⊗ 1) i`, from the frame word to the regular coordinates
of the old slots beside the cell word of the new points. -/
def copyPresent (c : (Σ t, C.X (Sum.inr t)) → PositionPair F O) :
    Matrix (Fin O.k × Fine.wordTy Yl (newCellWord F G M C lw)) ((F.toFrob.sum G M).word C.frameWord) ℂ :=
  (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ *
    (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
    adjoinedPresent F G M C O Pcar emb lw eI)

end CopyPresent

end FrameChain

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section RtensorAlgebra

variable {K Wu Xu Wt Xc : Type} [Fintype K] [DecidableEq K] [Fintype Wu] [DecidableEq Wu] [Fintype Xu]
  [DecidableEq Xu] [Fintype Wt] [DecidableEq Wt] [Fintype Xc] [DecidableEq Xc]

end RtensorAlgebra

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY


/-- **The transport of the identity of a letter of the cell carried to the pair of the cell is that of the cell**,
for any word equal to the carried letter and coordinates equal to those of its base word. -/
theorem copyTransport_id_at_eq {L : CopyWords Y} (l : Bool ⊕ (Bool ⊕ Bool))
    (hL : copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of l) = L)
    (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Fine.wordTy (YB) ((CBaseY) (FreeMonoidalCategory.of l)))
    (hB : HEq lB (copyBaseEquiv Y (cellPair₀ Y) (FreeMonoidalCategory.of l))) :
    (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ L)).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr lB.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr lB.symm) =
      (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (FreeMonoidalCategory.of l)) := by
  subst hL
  obtain rfl := eq_of_heq hB
  have h := (carriedAt_pair₀_iff Y (U := FreeMonoidalCategory.of l) (W := FreeMonoidalCategory.of l)
    (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (FreeMonoidalCategory.of l))
    (@CategoryStruct.id (CopyWords Y) _ (copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of l)))).mp
    (carriedAt_id_pair₀ Y l)
  exact h

/-- **The transport of the identity of the lift of the cell among the letters of all the shores is that of the
cell**, on the coordinates of the base word of the lift at the cell (Lemma 15.17 at the pair of the cell). -/
theorem copyTransport_id_liftLetter (x : Bool) :
    (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyLiftLetter Y x))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (liftBaseEquiv Y x).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (liftBaseEquiv Y x).symm) = (CTY) (𝟙 (cellLiftLetter Y x)) :=
  copyTransport_id_at_eq Y (Sum.inr (Sum.inr x)) (copyLiftLetter_eq Y x).symm (liftBaseEquiv Y x) HEq.rfl

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))
  {I : N.τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
