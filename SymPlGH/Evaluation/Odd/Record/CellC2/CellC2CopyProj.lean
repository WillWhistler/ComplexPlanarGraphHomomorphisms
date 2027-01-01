module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2SingleLift
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedCopyRealize
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentRight
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection of the lift at a copy of the presentation ((Section 15); C3 at the copy)

See Section 15.

* `strandCopyProj e`, `strandCopy_proj`: the same for the cut `e` of a strand, with the transport of `e` left linear;
* `cellCopyProj x`: the transported projection of the vacuum lift `x` at a copy, `Πᴴ (1 ⊗ CT(1_X)) Π` with `Π` the
  passage of the old regular frame through the carrier of the cell word of the new points (the same at every copy);
* `cellCopy_proj`: **the copy `i_c` of the presentation carries `cellCopyProj x` to `Ê_x`** (the premise `hE` of
  `cellC2Copy_of_tie` with `Ec := cellCopyProj x`).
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

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.CTY Notation.CBaseY

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The transported projection of the cut `e` of a strand `A` at a copy**: the transport of `e` passed back through
the carrier of the cell word of the new points. -/
def strandCopyProj {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        × Fine.wordTy (YB) ((CBaseY) A))
      ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        × Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  (FrameChain.passBeside (S.outer.compPass (Fine.wordCar (PcY)
      (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι)
      (Fine.wordTy (YB) ((CBaseY) A)))ᴴ *
    ((1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
      (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ) ⊗ₖ
      (CTY) e) *
    FrameChain.passBeside (S.outer.compPass (Fine.wordCar (PcY)
      (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι)
      (Fine.wordTy (YB) ((CBaseY) A))

/-- **The transported projection of the vacuum lift `x` at a copy**: the transport of the identity of the lift passed
back through the carrier of the cell word of the new points. -/
abbrev cellCopyProj (x : Bool) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandCopyProj Y N Sw (𝟙 (cellLiftLetter Y x))

/-- **The copy of the presentation carries the transported projection of a cut `e` to `Ê`** (C3 at the copy `c`),
when the transport of `e` is left linear. -/
theorem strandCopy_proj {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A)
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hf : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) ((CTY) e))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    strandCopyProj Y N Sw e * (((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
        FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R') ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)) =
      (((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
        FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R') ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)) * strandProj Y N R' e :=
  (FrameChain.adjoinedPresentCopy_realizeMat (FrameChain.presentRight_of S.outer N.G N.mixed Cd Y.O (PcY) emb
    (fun t => (CBaseY) (Sw t)) eI hm R') hf c).symm

/-- **The copy of the presentation carries the transported projection of the lift to `Ê_x`** (C3 at the copy `c`):
the premise `hE` of `cellC2Copy_of_tie`, with the same projection at every copy. -/
theorem cellCopy_proj (x : Bool) (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb
      (fun t => (CBaseY) (Sw t)) eI)
    (hf : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) ((CTY) (𝟙 (cellLiftLetter Y x))))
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
  strandCopy_proj Y N R' Sw eI emb (𝟙 (cellLiftLetter Y x)) hm hf c

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
