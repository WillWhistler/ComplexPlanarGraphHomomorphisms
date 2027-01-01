module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProjId
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# (C2) at a copy from the passage on the range of the lift

(C2) at a copy follows from the cable on the range of the lift `Ê` together with the vanishing of the old cable off
it. At the copy `c` this gives (C2) from the frame form of the compressed passage restricted to the range of the lift
(Section 15).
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.EActY

section CopyAlgebraE

variable {P K Xc T W : Type} [Fintype P] [DecidableEq P] [Fintype K] [DecidableEq K] [Fintype Xc] [DecidableEq Xc]
  [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]

/-- An isometry on the columns of `V` is one on the columns of `V Ê`. -/
theorem iso_mul_right {R S N M : Type} [Fintype R] [Fintype S] [Fintype N] (G : Matrix R S ℂ) (V : Matrix S N ℂ)
    (Eh : Matrix N M ℂ) (h : (G * V)ᴴ * (G * V) = Vᴴ * V) :
    (G * (V * Eh))ᴴ * (G * (V * Eh)) = (V * Eh)ᴴ * (V * Eh) := by
  calc (G * (V * Eh))ᴴ * (G * (V * Eh)) = Ehᴴ * ((G * V)ᴴ * (G * V)) * Eh := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (V * Eh)ᴴ * (V * Eh) := by rw [h, conjTranspose_mul]; simp only [Matrix.mul_assoc]

end CopyAlgebraE

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The realized cut of a strand is idempotent**, the cut being actual and idempotent. -/
theorem strandProj_idem {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (ha : e.hom ∈ (EActY).actual)
    (he : e ≫ e = e) : strandProj Y N R' e * strandProj Y N R' e = strandProj Y N R' e := by
  have hl := realNat_leftLin Y (g := e) ha
  have h := (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').realizeMat_mul hl hl
  refine h.symm.trans (congrArg (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').realizeMat ?_)
  rw [← cellTransport_comp, he]

/-- **The copy of the presentation carries the transported projection of an actual cut to `Ê`** (C3 at the copy
`c`): the premise `hE` of the copy law, with `Ec := strandCopyProj e`. -/
theorem strandCopy_proj_cut {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (ha : e.hom ∈ (EActY).actual)
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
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
  strandCopy_proj Y N R' Sw eI emb e hm (realNat_leftLin Y ha) c

/-- **The transported identity of the lift is idempotent.** -/
theorem cellLiftProj_idem (x : Bool) : cellLiftProj Y N R' x * cellLiftProj Y N R' x = cellLiftProj Y N R' x := by
  have hl := realNat_leftLin Y (g := 𝟙 (cellLiftLetter Y x)) ((EActY).id_mem _)
  have e := (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').realizeMat_mul hl hl
  exact e.symm.trans (congrArg (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').realizeMat
    (cellTransport_id_mul Y (𝟙 (cellLiftLetter Y x))))

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
