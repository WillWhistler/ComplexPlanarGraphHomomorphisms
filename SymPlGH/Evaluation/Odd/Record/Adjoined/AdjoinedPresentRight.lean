module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRealize
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergePoints
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightOld
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightFrame
public import SymPlGH.Evaluation.Odd.Codes.FrameChainPins
public import SymPlGH.Evaluation.Odd.Codes.FrobMergedFrameFull
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameSlotRight

/-!
# The presentation carries the right multiplications by the old reference (Section 15)

Lemma 15.17 (the right `K'`-action is the inverse passage of `K'`, and
`(A X^c) ⊗_A F_A(T) = X^c ⊗_(K') F_A(T)`), Section 15 (the old slot maps into the copies by the relative unit; the
`c`-summand is the transported copy), Lemma 13.19.

* `FrameChain.cellWordPass_eq_compress`, `FrameChain.cellFramePassage_regular`: the passage `Π′` of the cell word is
  the passage of the frame with the pairs through the carrier of the cell word, compressed by `ι′`, and that passage
  keeps the range of `ι′`;
* `FrameChain.adjoinedRight_pin`: **at the pin of an old slot, the right action on `K′ ⊗ T_A` is the compression by
  `ι′` of the right action of the point at that slot of the frame with the pairs, passed back through the cell word**
  (the adjoints of the merges keep the point, `adjoinedIota_rightMulM_merges`);
* `FrameChain.placesOld_symm_old`, `FrameChain.placeVec_congr`, `FrameChain.frobRight_compress_regular`: the place
  of an old slot is the place of its frame point; the image of a pin under the chain acts from the right as the
  slot embedding of the point at that place (`frameChainOf_pinCol`);
* `FrameChain.presentRight_pin`: **the presentation carries the right multiplication by the image of a pin**: the
  presentation carries the point at the old slot passed back through the cell word to the right multiplication of the
  frame word at the place of the slot (`presentFrame_rightMul_old`), on the regular part (`adjoinedPresent_oldReg`);
* `FrameChain.adjoinedRight_add`, `_smul`, `_unit`, `_mul`, `FrameChain.compress_frameProd`: the right action on
  `K′ ⊗ T_A` is linear, unital and reverses products, as the right multiplications of the regular frame do;
* `FrameChain.presentRight_of`: **the presentation carries the right multiplication by the image of every element of
  the old reference** (`PresentRight`), the pins generating the old reference;
* `FrameChain.adjoinedPresentReg_realizeMat_of`, `FrameChain.adjoinedPresentReg_realizeMat_letter_of`: **the
  realization along the chain through the presentation**, `(i_R ⊗ 1) realize f = (Π′ᴴ ⊗ 1)(1 ⊗ mergedMap m f)
  (Π′ ⊗ 1)(i_R ⊗ 1)`, for every left-linear `f`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

/-- Rows and columns of a product reindexed: the rows of the first factor and the columns of the second. -/
theorem submatrix_mul_sides {A A' B D D' : Type} [Fintype B] (M : Matrix A B ℂ) (N : Matrix B D ℂ) (r : A' → A)
    (c : D' → D) : (M * N).submatrix r c = M.submatrix r id * N.submatrix id c := by
  ext i j
  simp [Matrix.mul_apply]

/-- Columns of a product reindexed: the columns of the second factor. -/
theorem submatrix_mul_right {A B D D' : Type} [Fintype B] (M : Matrix A B ℂ) (N : Matrix B D ℂ) (c : D' → D) :
    (M * N).submatrix id c = M * N.submatrix id c := by
  ext i j
  simp [Matrix.mul_apply]

/-- The insertion of a vector on the right is its tensor with the identity. -/
theorem insertRight_eq_colTensor {A : Type} [Fintype A] [DecidableEq A] (z : A → ℂ) :
    insertRight z = colTensor (1 : Matrix A A ℂ) z := by
  ext ⟨a, b⟩ c
  by_cases h : a = c <;> simp [insertRight, colTensor, Matrix.one_apply, h]

/-- **The right multiplication by a projected vector**, for a projection central on the right of the product:
`R_(P v) = P R_v`. -/
theorem rightMulM_mulVec_central {A : Type} [Fintype A] [DecidableEq A] (m : Matrix A (A × A) ℂ)
    (P : Matrix A A ℂ) (central : m * ((1 : Matrix A A ℂ) ⊗ₖ P) = P * m) (v : A → ℂ) :
    rightMulM m (P *ᵥ v) = P * rightMulM m v := by
  rw [rightMulM_eq_mul, rightMulM_eq_mul, insertRight_eq_colTensor, insertRight_eq_colTensor, colTensor_mulVec,
    ← Matrix.mul_assoc, central, Matrix.mul_assoc]

/-- A column of a product, read at a point of its columns. -/
theorem of_mul_col {H H' Q : Type} [Fintype H] (P : Matrix H' H ℂ) (X : Matrix H Q ℂ) (y : Q) :
    (Matrix.of fun z (_ : Unit) => (P * X) z y) = P * Matrix.of fun z (_ : Unit) => X z y := by
  ext z u
  simp [Matrix.mul_apply]

namespace FrameChain

section Right

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- A slot point is the point of the fused frame at the slot. -/
theorem slotPoint_eq_tupSlotPoint {N : ℕ} (s : Fin N → Bool) (k : Fin N) (a : F.X (s k)) :
    slotPoint F s k a = tupSlotPoint F s k ⟨s k, a⟩ := by
  funext x
  simp only [slotPoint, tupSlotPoint, CodeFamily.sectorEmb, Sigma.mk.inj_iff, heq_eq_eq, true_and]

/-- **The right multiplication of the old reference by the pin of a slot** is the compression of the right
multiplication of the old frame by the point at the slot. -/
theorem frobRight_pinCol (j : Fin (O.n + 2)) (a : F.X (O.sort j)) :
    frobRight (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * pinCol F O j a) =
      O.res.ιᴴ * rightMulM (F.frameMul O.sort) (slotPoint F O.sort j a) * O.res.ι := by
  rw [frobRight_compMulOf F O.res]
  have hv : (O.res.ι *ᵥ fun i => (O.res.ιᴴ * pinCol F O j a) i ()) =
      (O.res.ι * O.res.ιᴴ) *ᵥ slotPoint F O.sort j a := by
    rw [← Matrix.mulVec_mulVec]
    congr 1
  rw [hv, rightMulM_mulVec_central _ _ (CodeFamily.SlotResolution.frameMul_regular_right O.res),
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, O.res.iso, Matrix.one_mul]

/-- The passage of the frame with the pairs of the new points through the carrier of the cell word. -/
abbrev cellFramePassage :
    Matrix (Fine.wordTy Yl (newCellWord F G M C lw) × F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
      (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ :=
  F.framePassage (Fine.wordCar Pcar (newCellWord F G M C lw)) (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))

/-- **The passage of the cell word is the compressed passage of the frame with the pairs.** -/
theorem cellWordPass_eq_compress :
    cellWordPass F G M C O Pcar lw =
      ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
        (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ) * cellFramePassage F G M C O Pcar lw *
        (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) := by
  rw [cellWordPass_eq, adjoinedPass, cellFramePassage, CodeFamily.framePassage_eq_fused, adjoinedIota_eq]
  unfold fusedAdjoinedIota
  rw [conjTranspose_mul, show ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
      (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ ((adjoinedIotaOn F O (Fintype.card (Σ t, C.X (Sum.inr t))))ᴴ *
        (F.sectorMat (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))ᴴ)) =
      ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
        (adjoinedIotaOn F O (Fintype.card (Σ t, C.X (Sum.inr t))))ᴴ) *
      ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
        (F.sectorMat (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))ᴴ) by
      rw [← mul_kronecker_mul, Matrix.one_mul],
    show (F.sectorMat (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) *
        adjoinedIotaOn F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) =
      (F.sectorMat (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
      (adjoinedIotaOn F O (Fintype.card (Σ t, C.X (Sum.inr t))) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul]]
  have k1 : (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
      ((adjoinedIotaOn F O (Fintype.card (Σ t, C.X (Sum.inr t)))).submatrix id (newPairsEquiv F G M C O))ᴴ =
      ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
        (adjoinedIotaOn F O (Fintype.card (Σ t, C.X (Sum.inr t))))ᴴ).submatrix
        ((Equiv.refl _).prodCongr (newPairsEquiv F G M C O)) id := by
    ext ⟨w, a⟩ ⟨w', t⟩
    rfl
  have k2 : (adjoinedIotaOn F O (Fintype.card (Σ t, C.X (Sum.inr t)))).submatrix id (newPairsEquiv F G M C O) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) =
      (adjoinedIotaOn F O (Fintype.card (Σ t, C.X (Sum.inr t))) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)).submatrix
        id ((newPairsEquiv F G M C O).prodCongr (Equiv.refl _)) := by
    ext ⟨t, w⟩ ⟨a, w'⟩
    rfl
  rw [k1, k2]
  simp only [Matrix.mul_assoc]
  rw [submatrix_mul_sides]
  simp only [submatrix_mul_right]

/-- **The passage of the frame with the pairs through the cell word keeps the range of `ι′`.** -/
theorem cellFramePassage_regular :
    cellFramePassage F G M C O Pcar lw * ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum *
        (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) =
      ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
        (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ)) *
        cellFramePassage F G M C O Pcar lw := by
  set S := F.sectorMat (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) with hS
  set A := adjoinedIotaOn F O (Fintype.card (Σ t, C.X (Sum.inr t))) with hA
  set W := Fine.wordTy Yl (newCellWord F G M C lw)
  have same : adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ
      = A * Aᴴ := by
    rw [adjoinedIota_eq, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hr := fusedCable_adjoinedRange F O (Fine.wordCar Pcar (newCellWord F G M C lw))
    (Fintype.card (Σ t, C.X (Sum.inr t)))
  unfold fusedAdjoinedIota at hr
  rw [← hS, ← hA] at hr
  have hSA : S * (A * Aᴴ) = S * A * (S * A)ᴴ * S := by
    rw [conjTranspose_mul, Matrix.mul_assoc (S * A), Matrix.mul_assoc Aᴴ, hS, F.sectorMat_iso, Matrix.mul_one,
      Matrix.mul_assoc]
  have hAS : Sᴴ * (S * A * (S * A)ᴴ) = A * Aᴴ * Sᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hS, F.sectorMat_iso, Matrix.one_mul, conjTranspose_mul,
      Matrix.mul_assoc]
  have e1 : (S ⊗ₖ (1 : Matrix W W ℂ)) * ((A * Aᴴ) ⊗ₖ (1 : Matrix W W ℂ)) =
      ((S * A * (S * A)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * (S ⊗ₖ (1 : Matrix W W ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hSA]
  have e2 : ((1 : Matrix W W ℂ) ⊗ₖ Sᴴ) * ((1 : Matrix W W ℂ) ⊗ₖ (S * A * (S * A)ᴴ)) =
      ((1 : Matrix W W ℂ) ⊗ₖ (A * Aᴴ)) * ((1 : Matrix W W ℂ) ⊗ₖ Sᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hAS]
  rw [same, cellFramePassage, CodeFamily.framePassage_eq_fused, ← hS]
  calc ((1 : Matrix W W ℂ) ⊗ₖ Sᴴ) * F.fusedCable (Fine.wordCar Pcar (newCellWord F G M C lw))
        (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t))) * (S ⊗ₖ (1 : Matrix W W ℂ)) *
        ((A * Aᴴ) ⊗ₖ (1 : Matrix W W ℂ))
      = ((1 : Matrix W W ℂ) ⊗ₖ Sᴴ) * (F.fusedCable (Fine.wordCar Pcar (newCellWord F G M C lw))
          (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t))) * ((S * A * (S * A)ᴴ) ⊗ₖ (1 : Matrix W W ℂ))) *
          (S ⊗ₖ (1 : Matrix W W ℂ)) := by
        rw [Matrix.mul_assoc _ (S ⊗ₖ (1 : Matrix W W ℂ)), e1]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix W W ℂ) ⊗ₖ Sᴴ) * ((1 : Matrix W W ℂ) ⊗ₖ (S * A * (S * A)ᴴ)) *
          F.fusedCable (Fine.wordCar Pcar (newCellWord F G M C lw))
          (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t))) * (S ⊗ₖ (1 : Matrix W W ℂ)) := by
        rw [hr]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [e2]
        simp only [Matrix.mul_assoc]

/-- **At the pin of an old slot, the right action on `K′ ⊗ T_A` is the compression by `ι′` of the right action of
the point at that slot of the frame with the pairs, passed back through the cell word.** -/
theorem adjoinedRight_pin (j : Fin (O.n + 2)) (a : F.X (O.sort j)) :
    adjoinedRight F G M C O Pcar lw (O.res.ιᴴ * pinCol F O j a) =
      ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        ((cellFramePassage F G M C O Pcar lw)ᴴ *
          ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
            rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
              (tupSlotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ⟨j, by omega⟩ ⟨O.sort j, a⟩)) *
          cellFramePassage F G M C O Pcar lw) *
        (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) := by
  have hcore := adjoinedIota_rightMulM_merges F O (Σ t, C.X (Sum.inr t)) C.newEnum
    (tupSlotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ⟨j, by omega⟩ ⟨O.sort j, a⟩)
    (tupSlotPoint F O.sort ⟨j, j.isLt⟩ ⟨O.sort j, a⟩)
    (fun c => rawAdjoinedMerge_adjoint_mulVec_point F O _ _ c j j.isLt _)
  rw [adjoinedRight, frobRight_pinCol, slotPoint_eq_tupSlotPoint, ← hcore, cellWordPass_eq_compress]
  exact compress_passRight _ (adjoinedIota_iso F O _ _) _ (cellFramePassage_regular F G M C O Pcar lw) _

/-- **The place of an old slot among the places with the old points first** is the place of its frame point. -/
theorem placesOld_symm_old (j : Fin (O.n + 2))
    (hku : (j : ℕ) < (oldWord τ O.sort ++ newWord F G M C).length) :
    (placesOld F G M C O).symm ⟨j, hku⟩ =
      C.framePos ⟨Sum.inl (O.sort j), slotFramePoint F G M C O j⟩ := by
  apply (placesOld F G M C O).injective
  rw [Equiv.apply_symm_apply]
  simp only [placesOld, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumSigmaDistrib_apply,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
  ext
  simp [oldPos, slotFramePoint]

/-- The vector of the right multiplication at a place by a point of an old code, along equal places and sorts. -/
theorem placeVec_congr (p p' : Fin C.frameWord.length) (hp : p = p') (b b' : Bool) (hb : b = b')
    (h : C.frameWord.get p = Sum.inl b) (h' : C.frameWord.get p' = Sum.inl b') (a : F.X b) (a' : F.X b')
    (ha : HEq a a') :
    (fun z => ∑ x, mat ((F.toFrob.sum G M).insertAt C.frameWord p (Sum.inl b) h) z
        ((wordHeadEquiv _ (Sum.inl b) []).symm (x, ())) * pointInd (oldPoint F G M b a) x) =
      fun z => mat ((F.toFrob.sum G M).insertAt C.frameWord p' (Sum.inl b') h') z
        ((wordOne (fun t => ((F.toFrob.sum G M).code t).H) (Sum.inl b')).symm a') := by
  subst hp
  subst hb
  obtain rfl := eq_of_heq ha
  funext z
  simp only [pointInd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- **The right multiplication of the regular frame by the compression of a regular vector**, lifted by the
coordinates of the resolution: `ι R^c_(ιᴴ P v) = R_v ι`. -/
theorem frobRight_compress_regular {k' : ℕ} (R'' : C.FrameResolution k') (gF : C.frameCode.H → ℂ) :
    R''.ι * frobRight (C.compMul R''.ι) (R''.ιᴴ * (C.frameCode.P * Matrix.of fun z (_ : Unit) => gF z)) =
      rightMulM C.fullMul gF * R''.ι := by
  rw [show frobRight (C.compMul R''.ι) (R''.ιᴴ * (C.frameCode.P * Matrix.of fun z (_ : Unit) => gF z)) =
    rightMulM (C.compMul R''.ι) (fun i => (R''.ιᴴ * (C.frameCode.P * Matrix.of fun z (_ : Unit) => gF z)) i ())
    from rfl, R''.rightMulM_compMul]
  have hv : (R''.ι *ᵥ fun i => (R''.ιᴴ * (C.frameCode.P * Matrix.of fun z (_ : Unit) => gF z)) i ()) =
      C.frameCode.P *ᵥ gF := by
    have e : (fun i => (R''.ιᴴ * (C.frameCode.P * Matrix.of fun z (_ : Unit) => gF z)) i ()) =
        (R''.ιᴴ * C.frameCode.P) *ᵥ gF := by
      funext i
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [e, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, R''.range, C.frameCode.idem]
  rw [hv, rightMulM_mulVec_central _ _ C.fullMul_mul_one_kronecker_P, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    R''.range, ← Matrix.mul_assoc, C.frameCode.idem, rightMulM_commute _ _ C.fullMul_mul_P_kronecker_one,
    Matrix.mul_assoc,
    R''.P_mul_ι]

/-- **The presentation carries the right multiplication by the image of the pin of an old slot**
(Section 15): `i_R R_(K p) = ρ(p) i_R` at the pin `p` of a slot of the opening at a point. -/
theorem presentRight_pin (hm : RelMixOpened F G M Pcar emb lw eI) {k' : ℕ} (R'' : C.FrameResolution k')
    (j : Fin (O.n + 2)) (a : F.X (O.sort j)) :
    adjoinedPresentReg F G M C O Pcar emb lw eI R'' *
        frobRight (C.compMul R''.ι) ((frameChainOf F G M C O R'').K * (O.res.ιᴴ * pinCol F O j a)) =
      adjoinedRight F G M C O Pcar lw (O.res.ιᴴ * pinCol F O j a) *
        adjoinedPresentReg F G M C O Pcar emb lw eI R'' := by
  have hu : (j : ℕ) < (oldWord τ O.sort).length := by rw [sortWord_length]; exact j.isLt
  have hku : (j : ℕ) < (oldWord τ O.sort ++ newWord F G M C).length := by
    rw [List.length_append]; omega
  set k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2) := ⟨j, by omega⟩ with hkdef
  have hs : adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k = O.sort j :=
    (adjoinedSort_old F O _ j j.isLt _).trans (congrArg O.sort (Fin.eta j _))
  set a'' : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) := cast (congrArg F.X hs).symm a
    with ha''
  have hsig : (⟨adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k, a''⟩ : F.Pt) = ⟨O.sort j, a⟩ :=
    Sigma.ext hs (cast_heq _ _)
  have hc : (oldWord τ O.sort).get ⟨k, hu⟩ = Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) :=
    (sortWord_get (fun i => (Sum.inl (O.sort i) : Bool ⊕ τ)) j).trans (congrArg Sum.inl hs.symm)
  have hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) := by
    rw [placesOld_symm_get, List.get_eq_getElem, List.getElem_append_left hu]
    exact hc
  have hP := presentFrame_rightMul_old F G M C O Pcar emb lw eI hm k j.isLt hku hfw a''
  have hiP : adjoinedPresent F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI =
      adjoinedPresent F G M C O Pcar emb lw eI := by
    unfold adjoinedPresent
    rw [← adjoinedPresentProd_proj]
  rw [hiP] at hP
  have hT : (∑ a', rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a') ⊗ₖ
        (passageBlock ((Fine.wordCar Pcar (newCellWord F G M C lw)).pass
          (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) a'' a')ᴴ) =
      (cellFramePassage F G M C O Pcar lw)ᴴ *
        ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
          rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
            (tupSlotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ⟨j, by omega⟩ ⟨O.sort j, a⟩)) *
        cellFramePassage F G M C O Pcar lw := by
    rw [← hsig, ← slotPoint_eq_tupSlotPoint, cellFramePassage, framePassage_conj_rightMulM, rightActM_slotPoint]
  rw [hT] at hP
  have hreg : ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * (adjoinedIota F O (Σ t, C.X (Sum.inr t))
      C.newEnum)ᴴ) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
      adjoinedPresent F G M C O Pcar emb lw eI * Jw F G M C R'' =
      adjoinedPresent F G M C O Pcar emb lw eI * Jw F G M C R'' := by
    rw [adjoinedPresent_oldReg, Matrix.mul_assoc, oldRegDiag_mul_Jw]
  have hK := frameChainOf_pinCol F G M C O (newWord F G M C) (newWord_disjoint F G M C O) R'' j a
  have hg : (Matrix.of fun (z : (F.toFrob.sum G M).word C.frameWord) (_ : Unit) =>
      C.gmat (Sum.inl (O.sort j)) (slotFramePoint F G M C O j) z a) =
      C.frameCode.P * Matrix.of fun z (_ : Unit) =>
        C.gmatFull (Sum.inl (O.sort j)) (slotFramePoint F G M C O j) z a := by
    rw [C.gmat_eq_P_mul_gmatFull]
    exact of_mul_col _ _ _
  have hpm : (F.toFrob.sum G M).placeMulR C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
      (pointInd (oldPoint F G M _ a'')) =
      rightMulM (wordPairMul (mat ((F.toFrob.sum G M).wordMul C.frameWord)))
          (fun z => C.gmatFull (Sum.inl (O.sort j)) (slotFramePoint F G M C O j) z a) *
        (F.toFrob.sum G M).wordProj C.frameWord := by
    rw [placeMulR_eq_rightMulM,
      placeVec_congr F G M C _ _ (placesOld_symm_old F G M C O j hku) _ _ hs _ _ a'' a (cast_heq _ _)]
    rfl
  have hR : Jw F G M C R'' *
      frobRight (C.compMul R''.ι) ((frameChainOf F G M C O R'').K * (O.res.ιᴴ * pinCol F O j a)) =
      (F.toFrob.sum G M).placeMulR C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
        (pointInd (oldPoint F G M _ a'')) * Jw F G M C R'' := by
    rw [hK, hg, hpm, Matrix.mul_assoc, wordProj_mul_Jw]
    exact frobRight_compress_regular F G M C R'' _
  have hRi : adjoinedPresentReg F G M C O Pcar emb lw eI R'' *
      frobRight (C.compMul R''.ι) ((frameChainOf F G M C O R'').K * (O.res.ιᴴ * pinCol F O j a)) =
      ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        ((cellFramePassage F G M C O Pcar lw)ᴴ *
          ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
            rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
              (tupSlotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ⟨j, by omega⟩ ⟨O.sort j, a⟩)) *
          cellFramePassage F G M C O Pcar lw) *
        (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresentReg F G M C O Pcar emb lw eI R'' := by
    unfold adjoinedPresentReg
    rw [Matrix.mul_assoc _ (Jw F G M C R''), hR, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (adjoinedPresent F G M C O Pcar emb lw eI), ← hP]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ _), ← mul_kronecker_mul,
        Matrix.one_mul]
    rw [Matrix.mul_assoc] at hreg
    conv_rhs => rw [hreg]
  rw [hRi, adjoinedRight_pin]

/-! ### The right action on `K′ ⊗ T_A` is an anti-representation -/

/-- The adjoined right action is additive. -/
theorem adjoinedRight_add (b b' : Matrix (Fin O.k) Unit ℂ) :
    adjoinedRight F G M C O Pcar lw (b + b') =
      adjoinedRight F G M C O Pcar lw b + adjoinedRight F G M C O Pcar lw b' := by
  simp only [adjoinedRight, frobRight_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, kronecker_add]

/-- The adjoined right action is homogeneous. -/
theorem adjoinedRight_smul (t : ℂ) (b : Matrix (Fin O.k) Unit ℂ) :
    adjoinedRight F G M C O Pcar lw (t • b) = t • adjoinedRight F G M C O Pcar lw b := by
  simp only [adjoinedRight, frobRight_smul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, kronecker_smul]

/-- **The right action at the unit of the old reference is the identity.** -/
theorem adjoinedRight_unit : adjoinedRight F G M C O Pcar lw O.res.unitCol = 1 := by
  rw [adjoinedRight, frobRight_unit O.res.specialDaggerFrobenius]
  simp only [Matrix.mul_one]
  rw [mergeCoord_sum, one_kronecker_one, Matrix.mul_one, cellWordPass_iso]

/-- **The right action reverses products**: `ρ(a b) = ρ(b) ρ(a)`. -/
theorem adjoinedRight_mul (a b : Matrix (Fin O.k) Unit ℂ) :
    adjoinedRight F G M C O Pcar lw (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a * b) =
      adjoinedRight F G M C O Pcar lw b * adjoinedRight F G M C O Pcar lw a := by
  have hsum : (∑ c, mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c *
        (frobRight (F.compMulOf O.sort O.res.ι) b * frobRight (F.compMulOf O.sort O.res.ι) a) *
        (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c)ᴴ) =
      (∑ c, mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c * frobRight (F.compMulOf O.sort O.res.ι) b *
        (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c)ᴴ) *
      (∑ c, mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c * frobRight (F.compMulOf O.sort O.res.ι) a *
        (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c)ᴴ) := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single c]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (mergeCoord F O _ _ c)ᴴ, mergeCoord_adjoint_mul]
      simp only [↓reduceIte, Matrix.one_mul]
    · intro c' _ hc'
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (mergeCoord F O _ _ c)ᴴ, mergeCoord_adjoint_mul]
      simp only [Ne.symm hc', ↓reduceIte, Matrix.zero_mul, Matrix.mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [adjoinedRight, frobRight_mul O.res.specialDaggerFrobenius, hsum, adjoinedRight, adjoinedRight]
  rw [← Matrix.one_mul (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
    (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ), mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (cellWordPass F G M C O Pcar lw) (cellWordPass F G M C O Pcar lw)ᴴ,
    cellWordPass_coiso, Matrix.one_mul]

/-- The compression to the old reference of the frame product is the product of the compressions. -/
theorem compress_frameProd (v w : F.Tup O.sort → ℂ) :
    Fine.vecCol (O.res.ιᴴ *ᵥ F.frameProd O.sort v w) =
      frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (Fine.vecCol (O.res.ιᴴ *ᵥ v)) *
        Fine.vecCol (O.res.ιᴴ *ᵥ w) := by
  have h := Fine.compMulOf_col O.res.ι (Fine.vecCol (O.res.ιᴴ *ᵥ v)) (Fine.vecCol (O.res.ιᴴ *ᵥ w))
  have hP : ∀ x : F.Tup O.sort → ℂ, O.res.ι *ᵥ Fine.colVec (Fine.vecCol (O.res.ιᴴ *ᵥ x)) =
      (O.res.ι * O.res.ιᴴ) *ᵥ x := fun x => Matrix.mulVec_mulVec _ _ _
  rw [hP, hP, F.frameProd_regular O.res, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, O.res.iso,
    Matrix.one_mul] at h
  ext i u
  exact (congrFun h i).symm

/-- **The presentation carries the right multiplications by the old reference** (Section 15): for every element
`b` of the old reference, `i_R` carries the right multiplication of the regular frame by `K b` to the right action
of `b` on `K′ ⊗ T_A`. The pins of the slots generate the old reference (`frame_induction`). -/
theorem presentRight_of (hm : RelMixOpened F G M Pcar emb lw eI) {k' : ℕ} (R'' : C.FrameResolution k') :
    PresentRight F G M C O Pcar emb lw eI R'' := by
  have hQ : ∀ y : F.Tup O.sort → ℂ,
      adjoinedPresentReg F G M C O Pcar emb lw eI R'' *
          frobRight (C.compMul R''.ι) ((frameChainOf F G M C O R'').K * Fine.vecCol (O.res.ιᴴ *ᵥ y)) =
        adjoinedRight F G M C O Pcar lw (Fine.vecCol (O.res.ιᴴ *ᵥ y)) *
          adjoinedPresentReg F G M C O Pcar emb lw eI R'' := by
    intro y
    refine frame_induction F O.sort (fun y => adjoinedPresentReg F G M C O Pcar emb lw eI R'' *
          frobRight (C.compMul R''.ι) ((frameChainOf F G M C O R'').K * Fine.vecCol (O.res.ιᴴ *ᵥ y)) =
        adjoinedRight F G M C O Pcar lw (Fine.vecCol (O.res.ιᴴ *ᵥ y)) *
          adjoinedPresentReg F G M C O Pcar emb lw eI R'') ?_ ?_ ?_ ?_ ?_ y
    · intro k a
      have e : Fine.vecCol (O.res.ιᴴ *ᵥ slotPoint F O.sort k a) = O.res.ιᴴ * pinCol F O k a := by
        ext i u
        simp [Fine.vecCol, pinCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp only [e]
      exact presentRight_pin F G M C O Pcar emb lw eI hm R'' k a
    · have e : Fine.vecCol (O.res.ιᴴ *ᵥ F.frameUnit O.sort) = O.res.unitCol := rfl
      simp only [e]
      rw [(frameChainOf F G M C O R'').unit, frobRight_unit (frameChainOf F G M C O R'').laws, adjoinedRight_unit,
        Matrix.mul_one, Matrix.one_mul]
    · intro v w hv hw
      have e : Fine.vecCol (O.res.ιᴴ *ᵥ (v + w)) = Fine.vecCol (O.res.ιᴴ *ᵥ v) + Fine.vecCol (O.res.ιᴴ *ᵥ w) := by
        ext i u
        simp [Fine.vecCol, Matrix.mulVec_add]
      simp only [e]
      rw [Matrix.mul_add, frobRight_add, Matrix.mul_add, hv, hw, adjoinedRight_add, Matrix.add_mul]
    · intro t v hv
      have e : Fine.vecCol (O.res.ιᴴ *ᵥ (t • v)) = t • Fine.vecCol (O.res.ιᴴ *ᵥ v) := by
        ext i u
        simp [Fine.vecCol, Matrix.mulVec_smul]
      simp only [e]
      rw [Matrix.mul_smul, frobRight_smul, Matrix.mul_smul, hv, adjoinedRight_smul, Matrix.smul_mul]
    · intro v w hv hw
      simp only [compress_frameProd]
      rw [(frameChainOf F G M C O R'').mul, frobRight_mul (frameChainOf F G M C O R'').laws, ← Matrix.mul_assoc,
        hw, Matrix.mul_assoc, hv, ← Matrix.mul_assoc, adjoinedRight_mul]
  intro b
  have hb : b = Fine.vecCol (O.res.ιᴴ *ᵥ (O.res.ι *ᵥ Fine.colVec b)) := by
    ext i u
    simp [Fine.vecCol, Matrix.mulVec_mulVec, O.res.iso]
  rw [hb]
  exact hQ _

/-- **The realization along the chain, through the presentation** (Section 15), with the right multiplications carried
by `presentRight_of`: `(i_R ⊗ 1) realize f = (Π′ᴴ ⊗ 1)(1 ⊗ mergedMap m f)(Π′ ⊗ 1)(i_R ⊗ 1)`. -/
theorem adjoinedPresentReg_realizeMat_of (hm : RelMixOpened F G M Pcar emb lw eI) {k' : ℕ}
    (R'' : C.FrameResolution k') {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ} (hf : LeftLin (F.compMulOf O.sort O.res.ι) f) :
    (adjoinedPresentReg F G M C O Pcar emb lw eI R'' ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (frameChainOf F G M C O R'').realizeMat f =
      ((cellWordPass F G M C O Pcar lw ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc _ _ Z).symm id)ᴴ *
        ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
          mergedMap (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum) f) *
        (cellWordPass F G M C O Pcar lw ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc _ _ Y).symm id *
        (adjoinedPresentReg F G M C O Pcar emb lw eI R'' ⊗ₖ (1 : Matrix Y Y ℂ)) :=
  adjoinedPresentReg_realizeMat (presentRight_of F G M C O Pcar emb lw eI hm R'') hf

end Right

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
