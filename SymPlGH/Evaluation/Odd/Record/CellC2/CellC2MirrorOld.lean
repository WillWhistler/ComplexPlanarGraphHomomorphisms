module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2MirrorUnit
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentRight
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyLiftRange
public import SymPlGH.Evaluation.Odd.Fine.BesideRightComm
public import SymPlGH.Evaluation.Odd.Fine.RefChainNaturalGen
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# The old generators at a copy of the mirror of the copy law (Lemma 15.16)

Lemmas 13.19, 15.16 and 15.17.

* `liftId_copyPairRows_apply`: the transported identity of the lift beside the word of the copy `c` is `CTY(1_X)`
  beside the identity of the cell word;
* `cellCopy_mirrorCarried_old`: **the image of every element of the old reference is carried at the copy `c`** (the
  premise `hS` of `cellCopy_mirror_of_nat` at the old generators): the copy carries its right multiplication to the
  opened right action through the cell word (`copy_presentRight`), the passage of the lift beside the word conjugates it
  to a map whose blocks are opened right actions through the lift, and `CTY(1_X)` commutes with those
  (`cellTransport_right_old`).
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

/-- **The transported cut `e'` of the word of a strand beside the word of the copy `c`** is `CTY(e)` beside the
identity of the cell word, when the transport of `e'` reads as that of `e`. -/
theorem strandCut_copyPairRows_apply {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (e' : Z ⟶ Z)
    (hX : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (r q : Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) A) ×
      Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))) :
    ((Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
          (copyTransport Y e')).submatrix
            (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ (cellCopyEquiv Y N Sw c))
            (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ (cellCopyEquiv Y N Sw c))) r q =
      (CTY) e (r.1, r.2.1) (q.1, q.2.1) *
        (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ)
          r.2.2 q.2.2 := by
  have e1 := congrFun (congrFun hX (r.1, r.2.1)) (q.1, q.2.1)
  have e2 : (1 : Matrix (Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (newPairs Y N c))))
      (Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))) ℂ)
        ((cellCopyEquiv Y N Sw c).symm r.2.2) ((cellCopyEquiv Y N Sw c).symm q.2.2) =
      (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ)
        r.2.2 q.2.2 := by
    simp only [Matrix.one_apply, (cellCopyEquiv Y N Sw c).symm.injective.eq_iff]
  exact (congrArg₂ (· * ·) e1 e2 : _)

/-- **The transported identity of the lift beside the word of the copy `c`** is `CTY(1_X)` beside the identity of the
cell word. -/
theorem liftId_copyPairRows_apply (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (r q : Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) ×
      Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))) :
    ((Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
          (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix
            (copyPairRows Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
              (cellCopyEquiv Y N Sw c))
            (copyPairRows Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
              (cellCopyEquiv Y N Sw c))) r q =
      (CTY) (𝟙 (cellLiftLetter Y x)) (r.1, r.2.1) (q.1, q.2.1) *
        (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
          (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ)
          r.2.2 q.2.2 := by
  have e0 : copyTransport Y (𝟙 (copyLiftLetter Y x)) =
      copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyLiftLetter Y x)) :=
    copyTransport_congr_hom Y (f := 𝟙 (copyLiftLetter Y x))
      (g := @CategoryStruct.id (CopyWords Y) _ (copyLiftLetter Y x)) rfl
  exact strandCut_copyPairRows_apply Y N Sw (𝟙 (cellLiftLetter Y x)) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (𝟙 (copyLiftLetter Y x)) (by rw [e0]; exact copyTransport_id_liftLetter Y x) c r q

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
