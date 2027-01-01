module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProjId
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedCopyRange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# (C2) at a copy from the transported tie of the lift with the word at the pairs (Section 15)

See Section 15.

* `besideCable`, `besideCable_adj_mul`: a passage of a strand through the frame beside a word, `Π ⊗ 1`, reassociated;
  an isometry when `Π` is;
* `CableOnRange G Π K e`, `TieOnRange L K e E`, `tie_of_frame_cancel`: the abstract algebra of the tie at a copy:
  the cable `L (Π ⊗ 1)ᴴ` after a passage that is `(Π ⊗ 1) K` on the range of `e` is `L K` there;
* `strandLetterPassAt A Z eZ p c`, `strandOldCopy_eq`: the same for a strand `A` with the passages `p` of its word
  `Z` among the letters of all the shores;
* `cellCopyLetterPass x c`, `cellOldCopy_eq`: **the copy of the single-lift cable at `c` is the
  transported passage of the lift through the word of the factors at their pairs after the adjoint of the passage of
  the old regular frame through the lift** (`compPass_copyBase` at the pair of the cell);
* `cellC2Copy_of_cable`: **(C2) at the copy `c`** from the frame form of the compressed passage (on the range
  `copyRange c` of the presented word the compressed passage is the passage of the old regular frame after a passage
  `K` of the factors at their pairs) and the transported tie (on that range the transported passage of the lift
  through the word after `K` is the transported projection `cellCopyProj x` of the lift).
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

section Algebra

variable {T Xc W : Type} [Fintype T] [DecidableEq T] [Fintype Xc] [DecidableEq Xc] [Fintype W] [DecidableEq W]

/-- **A passage of a strand through the frame beside a word**: `Π ⊗ 1`, reassociated. -/
def besideCable (Pi : Matrix (Xc × T) (T × Xc) ℂ) (W : Type) [Fintype W] [DecidableEq W] :
    Matrix (Xc × (T × W)) (T × (Xc × W)) ℂ :=
  (Pi ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm

/-- The passage beside a word is an isometry when the passage is. -/
theorem besideCable_adj_mul (Pi : Matrix (Xc × T) (T × Xc) ℂ) (hu : Piᴴ * Pi = 1) :
    (besideCable Pi W)ᴴ * besideCable Pi W = 1 := by
  unfold besideCable
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, hu, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

end Algebra

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.EActY Notation.LObjY Notation.FExtY Notation.FSidesY
  Notation.FVacY Notation.FObjY

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The transported passage of a strand `A` through the word of the new points at the pairs `c`**, with the
passages `p` of its word `Z` among the letters of all the shores, read on the coordinates of the cell through `eZ`. -/
def strandLetterPassAt (A : Detectors.Alpha.AWords (LObjY)) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) A))
      (Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) A) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))) ℂ :=
  (strandCopyLetterPass Y Z p (copyCellWord Y Sw (newPairs Y N c))).submatrix
    (Prod.map (Prod.map id (cellCopyEquiv Y N Sw c).symm) eZ.symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (cellCopyEquiv Y N Sw c).symm))

/-- **The transported passage of the lift `x` through the word of the new points at the pairs `c`**, read on the
coordinates of the cell. -/
abbrev cellCopyLetterPass (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))) ℂ :=
  strandLetterPassAt Y N Sw (cellLiftLetter Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x) c

/-- **The copy of the single-strand cable is the transported passage of the strand through the word at the pairs
after the adjoint of the passage of the old regular frame through the strand**, on the coordinates of the cell, when
the frame passage through the base word of `Z` reads through `eZ` as that through the base word of `A`. -/
theorem strandOldCopy_eq (A : Detectors.Alpha.AWords (LObjY)) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (hZ : S.outer.compPass (Fine.wordCar (PcY) (copyBase Y Z)) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι).submatrix
        (eZ.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr eZ))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    strandOldCopy Y N Sw A Z eZ p c = strandLetterPassAt Y N Sw A Z eZ p c * (besideCable
      (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
      (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ := by
  unfold strandOldCopy strandCopyOld
  rw [← Matrix.submatrix_mul_equiv _ _ _
    ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (cellCopyEquiv Y N Sw c).symm)) _]
  refine congrArg (fun M => strandLetterPassAt Y N Sw A Z eZ p c * M) ?_
  unfold strandCopyFramePassW strandCopyFramePass besideCable
  rw [hZ]
  ext ⟨t, a, w⟩ ⟨a', t', w'⟩
  simp only [submatrix_apply, conjTranspose_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply, Prod.map_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, id_eq, Equiv.apply_symm_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  by_cases hw : w = w'
  · subst hw
    simp
  · simp [hw, Ne.symm hw]

/-- **The copy of the single-lift cable is the transported passage of the lift through the word at the pairs after the
adjoint of the passage of the old regular frame through the lift**, on the coordinates of the cell. -/
theorem cellOldCopy_eq (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    cellOldCopy Y N Sw x c = cellCopyLetterPass Y N Sw x c * (besideCable
      (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
      (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))ᴴ :=
  strandOldCopy_eq Y N Sw (cellLiftLetter Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x)
    (compPass_copyBase Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x)))) c

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
