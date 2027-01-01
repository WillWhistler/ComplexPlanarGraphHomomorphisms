module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyProj
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection of the lift at a copy, with the identity of the lift actual (Section 15)

See Section 15.

* `cellCopy_proj_id`: **the copy `i_c` of the presentation carries `cellCopyProj x` to `Ê_x`**, the transport of the
  identity of the lift commuting with the left multiplications of the reference because the identity is actual
  (`realNat_leftLin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.EActY

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The copy of the presentation carries the transported projection of the lift to `Ê_x`** (C3 at the copy `c`),
the identity of the lift being actual: the premise `hE` of `cellC2Copy_of_tie` with `Ec := cellCopyProj x`. -/
theorem cellCopy_proj_id (x : Bool) (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb
      (fun t => (CBaseY) (Sw t)) eI)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    cellCopyProj Y N Sw x * (((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
        FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R') ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
          (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ)) =
      (((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
        FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R') ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
          (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ)) * cellLiftProj Y N R' x :=
  cellCopy_proj Y N R' Sw eI emb x hm (realNat_leftLin Y ((EActY).id_mem _)) c

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
