module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassageE
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentCarry
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyOff
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCellUse
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBimod
public import SymPlGH.Evaluation.Odd.Fine.OpenedRightMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# The unit column of the mirror of the copy law at a copy, read in the old frame (Lemma 15.16)

Lemmas 13.19, 15.16 and 15.17.

* `cellCopy_unitCol_of_old`: the premise `h0` of `cellCopy_mirror_of_nat` (the mirror on the unit column), from the
  same identity read through the chain `K` of the old reference: the regular frame passes its unit through the
  record word of the lift, `Ê` is the transport of the identity along `K`, and the regular frame passes the record
  word along `K` as the old frame passes its base word (`chainK_pass_wireWord`), so only old data remain.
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
  Notation.FObjY Notation.LObjY Notation.EActY_2_cellC2 Notation.AlphY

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

open scoped Notation.Cfc Notation.ONEX Notation.EActZ

set_option hygiene false in
local notation "ONEA" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)

/-- **The unit column of the mirror at the copy `c`, read in the old frame, for a strand** (Lemmas 13.19 and 15.16): the premise
`h0` of `cellCopy_mirror_of_nat` from the identity on the columns `(1 ⊗ K)(1 ⊗ u)` of the unit, where the passage
of the regular frame is the passage of the old frame along `K` and `Ê` is the transport `CTY(1_X)` along `K`. -/
theorem strandCopy_unitCol_of_old {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A)
    (ha : e.hom ∈ (EActZ).actual) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (e' : Z ⟶ Z) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (h :
      ((Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
          (copyTransport Y e')).submatrix
            (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
              (cellCopyEquiv Y N Sw c))
            (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
              (cellCopyEquiv Y N Sw c))) *
        ((besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ *
          ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
          A)) ℂ) ⊗ₖ ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
          FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R'))) *
        ((ONEA ⊗ₖ (Cfc).K) * (ONEA ⊗ₖ Y.O.res.unitCol)) =
      ((besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ *
          ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
          A)) ℂ) ⊗ₖ ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
          FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R'))) *
        ((ONEA ⊗ₖ (Cfc).K) * S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι) *
        ((CTY) e * ((Y.O.res.unitCol ⊗ₖ ONEA) *
          (unitCarrierPassage (H := Fine.wordTy (YB) ((CBaseY) A)))ᴴ))) :
    ((Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
          (copyTransport Y e')).submatrix
            (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
              (cellCopyEquiv Y N Sw c))
            (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
              (cellCopyEquiv Y N Sw c))) *
        ((besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ *
          ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
          A)) ℂ) ⊗ₖ ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
          FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R'))) *
        ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
          A)) ℂ) ⊗ₖ Cd.compUnit R'.ι) =
      (besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ *
          ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
              A)) ℂ) ⊗ₖ ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
              (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
                (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
              FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R')) *
        strandPass Y N R' X E A * strandProj Y N R' e *
        (strandPass Y N R' X E A)ᴴ *
        ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
          A)) ℂ) ⊗ₖ Cd.compUnit R'.ι) := by
  have hu := FrobCodeFamily.Coords.FrameResolution.carrierPass_unitary R' (strandRecordCar Y N R' X E A)
  have hpu := FrobCodeFamily.Coords.FrameResolution.carrierPass_natural_unit R' (strandRecordCar Y N R' X E A)
  have hW := (Cfc).realizeMat_wire (realNat_leftLin Y (g := e) ha)
  have htie := chainK_pass_wireWord Y N R' X E ((AlphY).rword A)
  have a := Fine.unitCol_of_tie (strandPass Y N R' X E A) hu.1
    ((besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ *
      ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
        A)) ℂ) ⊗ₖ ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
        FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R')))
    ((Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
        (copyTransport Y e')).submatrix
          (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
            (cellCopyEquiv Y N Sw c))
          (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
            (cellCopyEquiv Y N Sw c)))
    (strandProj Y N R' e) (Cfc).K Y.O.res.unitCol
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
    ((CTY) e) hpu hW (Cfc).unit htie h
  exact a

/-- **The unit column of the mirror at the copy `c`, read in the old frame** (Lemmas 13.19 and 15.16): the premise
`h0` of `cellCopy_mirror_of_nat` from the identity on the columns `(1 ⊗ K)(1 ⊗ u)` of the unit, where the passage
of the regular frame is the passage of the old frame along `K` and `Ê` is the transport `CTY(1_X)` along `K`. -/
theorem cellCopy_unitCol_of_old (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (h :
      ((Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
          (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix
            (copyPairRows Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
              (cellCopyEquiv Y N Sw c))
            (copyPairRows Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
              (cellCopyEquiv Y N Sw c))) *
        ((besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ *
          ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
          (cellLiftLetter Y x))) ℂ) ⊗ₖ ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
          FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R'))) *
        ((ONEX ⊗ₖ (Cfc).K) * (ONEX ⊗ₖ Y.O.res.unitCol)) =
      ((besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ *
          ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
          (cellLiftLetter Y x))) ℂ) ⊗ₖ ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
          FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R'))) *
        ((ONEX ⊗ₖ (Cfc).K) * S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι) *
        ((CTY) (𝟙 (cellLiftLetter Y x)) * ((Y.O.res.unitCol ⊗ₖ ONEX) *
          (unitCarrierPassage (H := Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))))ᴴ))) :
    ((Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
          (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix
            (copyPairRows Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
              (cellCopyEquiv Y N Sw c))
            (copyPairRows Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
              (cellCopyEquiv Y N Sw c))) *
        ((besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ *
          ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
          (cellLiftLetter Y x))) ℂ) ⊗ₖ ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
          FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R'))) *
        ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
          (cellLiftLetter Y x))) ℂ) ⊗ₖ Cd.compUnit R'.ι) =
      (besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ *
          ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
              (cellLiftLetter Y x))) ℂ) ⊗ₖ ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
              (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
                (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
              FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R')) *
        cellLiftPass Y N R' X E x * cellLiftProj Y N R' x *
        (cellLiftPass Y N R' X E x)ᴴ *
        ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
          (cellLiftLetter Y x))) ℂ) ⊗ₖ Cd.compUnit R'.ι) :=
  strandCopy_unitCol_of_old Y N R' X E Sw eI emb (𝟙 (cellLiftLetter Y x)) ((EActZ).id_mem _) (copyLiftLetter Y x)
    (liftBaseEquiv Y x) (𝟙 (copyLiftLetter Y x)) c h

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
