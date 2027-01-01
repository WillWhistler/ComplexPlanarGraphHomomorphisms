module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2MirrorOld
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassageE
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentCarry
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyOff
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCellUse
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBimod
public import SymPlGH.Evaluation.Odd.Fine.OpenedRightMirror
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLeft
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLeftOld
public import SymPlGH.Evaluation.Odd.Fine.UnitColLeftLin
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# The unit column of the mirror of the copy law at every copy (Lemma 15.16)

Lemmas 13.19, 15.16 and 15.17.

* `cellCopy_unitCol`: **the premise `h0` of `cellCopy_mirror_of_nat` at every copy `c`**: by
  `cellCopy_unitCol_of_old` it is an identity on the old frame through the copy `i_c K` of the head; that copy commutes
  with the left multiplications of the old reference (`copy_presentRegK_leftLin`), so its blocks are right
  multiplications, whose conjugates by the passage of the lift commute with `CTY(1_X)` (`unitCol_of_leftLin`,
  `cellTransport_right_old`), and the unit passes the lift literally (`compPass_unitK`);
* `cellC2SL_of_cutNatUnit`: **(C2) at the single-lift cable** from `cellC2SL_of_cutNatAll` with the unit column at
  every copy.
* `cellC2SL_of_cutNatUnit_copy`: the same with the copy laws and the left linearity of the copies of the
  presentation as premises.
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

/-- **The unit column of the mirror of the copy law at the copy `c`** (Lemma 15.16), for a strand: the premise `h0` of
`cellCopy_mirror_of_nat`. -/
theorem strandCopy_unitCol {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A)
    (ha : e.hom ∈ (EActZ).actual) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (e' : Z ⟶ Z)
    (hXe : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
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
  have hX := Y.O.res.compPass_unitary' (Fine.wordCar (PcY) ((CBaseY) A))
  have hpu := Fine.compPass_unitK Y.O.res (Fine.wordCar (PcY) ((CBaseY) A))
  have hφ := FrameChain.copy_presentRegK_leftLin S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI
    R' c
  have hF := strandCut_copyPairRows_apply Y N Sw e Z eZ e' hXe c
  have a := Fine.unitCol_of_leftLin Y.O.res.specialDaggerFrobenius
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι) hpu
    ((CTY) e) (fun t => cellTransport_right_old Y e t) _
    (fun a => hφ a) _ hF
  refine strandCopy_unitCol_of_old Y N R' X E Sw eI emb e ha Z eZ e' c ?_
  have e3 : ∀ {γ : Type} [Fintype γ] (Z : Matrix (Fine.wordTy (YB) ((CBaseY) A) × Fin Y.O.k) γ ℂ),
      (besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ * ((1 : Matrix
            (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)
            ⊗ₖ ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ (1 : Matrix (Fine.wordTy (YB)
            (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) (Fine.wordTy (YB)
            (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
        FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R')) * (((1 :
            Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ) ⊗ₖ (Cfc).K) * Z) =
        (besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ * ((1 : Matrix
            (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)
            ⊗ₖ (((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ (1 : Matrix (Fine.wordTy (YB)
            (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) (Fine.wordTy (YB)
            (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
        FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R') *
            (Cfc).K)) * Z := by
    intro γ _ Z
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A))
        (Fine.wordTy (YB) ((CBaseY) A)) ℂ) ⊗ₖ ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t))
            (Cd).newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
        FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R')), ←
            mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.mul_assoc]
  have b1 := e3 ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
      A)) ℂ) ⊗ₖ Y.O.res.unitCol)
  have b2 := e3 (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)

  exact (Matrix.mul_assoc _ _ _).trans ((congrArg (fun M => _ * M) b1).trans (a.trans (congrArg (fun M => M * _)
      b2.symm)))

/-- **The unit column of the mirror of the copy law at the copy `c`** (Lemma 15.16): the premise `h0` of
`cellCopy_mirror_of_nat`. -/
theorem cellCopy_unitCol (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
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
          (cellLiftLetter Y x))) ℂ) ⊗ₖ Cd.compUnit R'.ι) := by
  have e0 : copyTransport Y (𝟙 (copyLiftLetter Y x)) =
      copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyLiftLetter Y x)) :=
    copyTransport_congr_hom Y (f := 𝟙 (copyLiftLetter Y x))
      (g := @CategoryStruct.id (CopyWords Y) _ (copyLiftLetter Y x)) rfl
  exact strandCopy_unitCol Y N R' X E Sw eI emb (𝟙 (cellLiftLetter Y x)) ((EActZ).id_mem _) (copyLiftLetter Y x)
    (liftBaseEquiv Y x) (𝟙 (copyLiftLetter Y x)) (by rw [e0]; exact copyTransport_id_liftLetter Y x) c

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
