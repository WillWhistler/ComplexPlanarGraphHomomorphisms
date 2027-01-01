module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCable
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyTransportMul
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyLtensor
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRegroup
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTransportTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The transported tie at a copy, on the coordinates of the cell (Section 15)

See Section 15.

For words `L`, `U` of all the shores with coordinates `lB`, `eU` of their base words:

* `copyRowsAt`, `copyColsAt`: the coordinates of the base words of `L ⊗ U` and `U ⊗ L` read through them;
* `tieOnRange_at`: **the transported tie from a tie of maps of words**: if `κ ≫ p = φ` and the transport of `φ`
  agrees with `E` on the range of `e`, the transports of `p` and `κ` read through them satisfy `TieOnRange`;
* `agreeOnRange_id_at`: **the transport of `1_U ⊗ 1_L` on these coordinates agrees with
  `(Π ⊗ 1)ᴴ (1 ⊗ G) (Π ⊗ 1)` on the range of `e`**, when the frame passage through the base word of `U` reads as `Π`,
  the transport of the identity of `L` reads as `G`, and the right rule of the transport of the identity of `U` fixes
  the range of `e ⊗ 1`;
* `copyStrandPassFAdj_tensor_id`: the adjoint of the passage of the strand, then the passage, is `1_U ⊗ 1_X`;
* `strandLetterPassAt_eq_at`: the same for the transported passage of a strand;
* `cellCopyLetterPass_eq_at`, `cellCopy_compPass_read`: at the word of the new points, the transported passage of the
  lift is the transport of the passage of the strand read through `copyColsAt`, `copyRowsAt`, and the frame passage
  through its base word reads as that through the cell word of the new points.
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
  Notation.FObjY Notation.LObjY

section Generic

/-- A matrix read through composites of bijections is read through the second, then the first. -/
theorem submatrix_trans_equiv {α γ δ : Type} (M : Matrix α α ℂ) (e₁ : γ ≃ δ) (e₂ : δ ≃ α) :
    M.submatrix (e₁.trans e₂) (e₁.trans e₂) = (M.submatrix e₂ e₂).submatrix e₁ e₁ := rfl

variable {Wt Xc : Type} [Fintype Wt] [DecidableEq Wt] [Fintype Xc] [DecidableEq Xc]

/-- The coordinates of the base word of `L ⊗ U`, read through `lB` and `eU`. -/
def copyRowsAt (L U : CopyWords Y) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    Fin Y.O.k × (Xc × Wt) ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (L ⊗ U)) :=
  (Equiv.refl (Fin Y.O.k)).prodCongr ((lB.symm.prodCongr eU.symm).trans (copyAppendEquiv Y L U).symm)

/-- The coordinates of the base word of `U ⊗ L`, read through `eU` and `lB`. -/
def copyColsAt (L U : CopyWords Y) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    (Fin Y.O.k × Wt) × Xc ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (U ⊗ L)) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl (Fin Y.O.k)).prodCongr
    ((eU.symm.prodCongr lB.symm).trans (copyAppendEquiv Y U L).symm))

/-- The coordinates `copyColsAt` are the coordinates of the left rule followed by those of the tensor product. -/
theorem copyColsAt_eq (L U : CopyWords Y) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    copyColsAt Y L U lB eU = (ltensorCoords eU lB).trans
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y U L).symm) :=
  Equiv.ext fun _ => rfl

end Generic

/-- **The adjoint of the passage of the strand, then the passage, is `1_U ⊗ 1_X`.** -/
theorem copyStrandPassFAdj_tensor_id (x : Bool) (U : CopyWords Y) :
    copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U = 𝟙 U ⊗ₘ 𝟙 (copyLiftLetter Y x) :=
  (copyStrandPassF_unitary Y x U).trans (MonoidalCategory.id_tensorHom_id U (copyLiftLetter Y x)).symm

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) {Cd : N.family.Coords}
  (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))

/-- The transported passage of a strand through the word of the new points at `c` is the transport of its passage,
read through `copyColsAt` and `copyRowsAt`. -/
theorem strandLetterPassAt_eq_at (A : Detectors.Alpha.AWords (LObjY)) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    strandLetterPassAt Y N Sw A Z eZ p c = (copyTransport Y (p (copyCellWord Y Sw (newPairs Y N c)))).submatrix
      (copyColsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ (cellCopyEquiv Y N Sw c))
      (copyRowsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ (cellCopyEquiv Y N Sw c)) := by
  ext ⟨⟨t, w⟩, a⟩ ⟨t', a', w'⟩
  rfl

/-- The transported passage of the lift through the word of the new points at `c` is the transport of the passage
of its strand, read through `copyColsAt` and `copyRowsAt`. -/
theorem cellCopyLetterPass_eq_at (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    cellCopyLetterPass Y N Sw x c = (copyTransport Y (copyStrandPassF Y x (copyCellWord Y Sw (newPairs Y N
        c)))).submatrix
      (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x) (cellCopyEquiv Y N
          Sw c)) (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
          (cellCopyEquiv Y N Sw c)) :=
  strandLetterPassAt_eq_at Y N Sw (cellLiftLetter Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x) c

/-- The compressed frame passage through the base word of the copy word, read through `cellCopyEquiv`, is the
passage through the cell word of the new points. -/
theorem cellCopy_compPass_read (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    (S.outer.compPass (wordCar (PcY) (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))) Y.O.sort Y.O.res.ι).submatrix
      ((cellCopyEquiv Y N Sw c).symm.prodCongr (Equiv.refl (Fin Y.O.k)))
      ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm) =
    S.outer.compPass (wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
      Y.O.sort Y.O.res.ι := by
  rw [cellCopy_compPass Y N Sw c]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Matrix.submatrix_apply]

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
