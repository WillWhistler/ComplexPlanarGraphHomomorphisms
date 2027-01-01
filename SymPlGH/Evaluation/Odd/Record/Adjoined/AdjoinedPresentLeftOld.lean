module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLeft

/-!
# The presentation carries the left multiplications by the old reference (Section 15)

Lemmas 13.19 and 15.17.

* `FrameChain.presentFrame_leftMul_old`: the left multiplication by a point at an old slot of the frame with the pairs,
  beside the cell word, is carried by the presentation `i` to the left multiplication of the frame word at the place of
  the slot;
* `FrameChain.compress_leftAction`: `ι L^c_x = L_(ι x) ι` for the compressed product of a resolution;
* `FrameChain.presentLeft_oldK`: **the presentation `i_R` carries the left multiplication by `K a` to `L_a` beside the
  pairs and the cell word**, for every element `a` of the old reference (the pins generate the old reference);
* `FrameChain.copy_presentReg_K_leftLin`: hence the copy `i_c K` of the head commutes with the left multiplications of
  the old reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

namespace FrameChain

section LeftOld

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- The presented frame carries the left multiplication by a point at an old slot. -/
theorem presentFrame_leftMul_old
    (k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2)) (hk : (k : ℕ) < O.n + 2)
    (a : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
    (hku : (k : ℕ) < (oldWord τ O.sort ++ newWord F G M C).length)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) :
    (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI =
      adjoinedPresent F G M C O Pcar emb lw eI *
        (F.toFrob.sum G M).placeMul C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
          (pointInd (oldPoint F G M _ a)) := by
  have hu : (k : ℕ) < (oldWord τ O.sort).length := by
    rw [sortWord_length]
    exact hk
  have hc : (oldWord τ O.sort).get ⟨k, hu⟩ = Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) :=
    (sortWord_get (fun j => (Sum.inl (O.sort j) : Bool ⊕ τ)) ⟨k, hk⟩).trans
      (congrArg Sum.inl (adjoinedSort_old F O _ k hk k.isLt).symm)
  have hcu : (oldWord τ O.sort ++ newWord F G M C).get ⟨k, hku⟩ =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) := by
    rw [List.get_eq_getElem, List.getElem_append_left hu]
    exact hc
  rw [leftMulM_adjoined_old F G M O _ _ k hu hc a]
  unfold adjoinedPresent
  refine (kron_submatrix_mul _ _ _).trans (Eq.trans ?_ (submatrix_id_mul_right _ _ _).symm)
  congr 1
  rw [adjoinedPresentProd_eq_pre, ← Matrix.mul_assoc, presentPre_old_comm]
  rw [Matrix.mul_assoc, ← permDiag_old_comm F G M C O k hu hku _ hc hcu hfw]
  exact (Matrix.mul_assoc _ _ _).symm


/-- The left action is the left multiplication by the column. -/
theorem frobLeft_eq_leftMulM {H : Type} [Fintype H] [DecidableEq H] (m : Matrix H (H × H) ℂ) (x : Matrix H Unit ℂ) :
    frobeniusLeftAction m x = leftMulM m (fun i => x i ()) := by
  ext i j
  rw [frobeniusLeftAction_apply]
  simp only [leftMulM, Matrix.of_apply]

/-- **The compressed left multiplication, lifted by the coordinates of the resolution**: `ι L^c_x = L_(ι x) ι`. -/
theorem compress_leftAction {k' : ℕ} (R'' : C.FrameResolution k') (x : Matrix (Fin k') Unit ℂ) :
    R''.ι * frobeniusLeftAction (C.compMul R''.ι) x = frobeniusLeftAction C.fullMul (R''.ι * x) * R''.ι := by
  have e1 : frobeniusLeftAction (C.compMul R''.ι) x = R''.ιᴴ * frobeniusLeftAction C.fullMul (R''.ι * x) * R''.ι := by
    rw [frobeniusLeftAction, R''.compMul_eq_fullMul, Matrix.mul_assoc, Fine.kron_insertLeftUnit, ← Matrix.mul_assoc]
    simp only [frobeniusLeftAction, Matrix.mul_assoc]
  rw [e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R''.range, frobLeft_eq_leftMulM,
    frameP_comm_leftMulM, Matrix.mul_assoc, R''.P_mul_ι]

/-- The left multiplication by a regular projection of a vector: `L_(P g) = P L_g`. -/
theorem leftMulM_P_mulVec (g : C.frameCode.H → ℂ) :
    leftMulM C.fullMul (C.frameCode.P *ᵥ g) = C.frameCode.P * leftMulM C.fullMul g := by
  ext i j
  have e : ∀ b, ∑ a, C.fullMul i (a, j) * C.frameCode.P a b = ∑ a, C.frameCode.P i a * C.fullMul a (b, j) := by
    intro b
    have h := congrFun (congrFun C.fullMul_mul_P_kronecker_one i) (b, j)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type] at h
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    exact h
  simp only [leftMulM, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  calc ∑ a, C.fullMul i (a, j) * ∑ b, C.frameCode.P a b * g b
      = ∑ b, (∑ a, C.fullMul i (a, j) * C.frameCode.P a b) * g b := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ b, (∑ a, C.frameCode.P i a * C.fullMul a (b, j)) * g b := by simp only [e]
    _ = ∑ a, C.frameCode.P i a * ∑ b, C.fullMul a (b, j) * g b := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring


/-- **The left multiplication by a point at an old slot of the frame with the pairs, in the regular coordinates, is
the left multiplication of the old reference by the pin beside the pairs.** -/
theorem adjoinedIota_leftMulM_pin (j : Fin (O.n + 2)) (a : F.X (O.sort j)) :
    (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ * leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t,
        C.X
        (Sum.inr t))))) (tupSlotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ⟨j, by omega⟩ ⟨O.sort
        j, a⟩) * (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum) =
      frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * pinCol F O j a) ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr
          t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ) := by
  have hw : ∀ c, (rawAdjoinedMerge F O (Σ t, C.X (Sum.inr t)) C.newEnum c)ᴴ *ᵥ tupSlotPoint F (adjoinedSort F O
      (Fintype.card (Σ t, C.X (Sum.inr t)))) ⟨j, by omega⟩ ⟨O.sort j, a⟩ =
      slotPoint F O.sort j a := by
    intro c
    rw [slotPoint_eq_tupSlotPoint]
    exact rawAdjoinedMerge_adjoint_mulVec_point F O (Σ t, C.X (Sum.inr t)) C.newEnum c j j.isLt ⟨O.sort j, a⟩
  rw [adjoinedIota_leftMulM_merges F O (Σ t, C.X (Sum.inr t)) C.newEnum _ _ hw]
  have hcomp : O.res.ιᴴ * leftMulM (F.frameMul O.sort) (slotPoint F O.sort j a) * O.res.ι =
      frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * pinCol F O j a) := by
    rw [Fine.leftAction_compMulOf O.res.ι]
    have hv : O.res.ι *ᵥ Fine.colVec (O.res.ιᴴ * pinCol F O j a) =
        (O.res.ι * O.res.ιᴴ) *ᵥ slotPoint F O.sort j a := by
      funext x
      simp [Fine.colVec, pinCol, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
      simp only [Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hv, Fine.frameLeft_regular_left O.res, ← Matrix.mul_assoc, ← Matrix.mul_assoc, O.res.iso, Matrix.one_mul]
    rfl
  rw [hcomp]
  exact mergedLeft_mergeCoord F G M C O _

/-- **The presentation carries the left multiplication by the image of the pin of an old slot** (Section 15):
`i_R L_(K p) = (L_p ⊗ 1) i_R`. -/
theorem presentLeft_pin {k' : ℕ} (R'' : C.FrameResolution k') (j : Fin (O.n + 2)) (a : F.X (O.sort j)) :
    adjoinedPresentReg F G M C O Pcar emb lw eI R'' * frobeniusLeftAction (C.compMul R''.ι) ((frameChainOf F G M C O
        R'').K * (O.res.ιᴴ * pinCol F O j a)) =
      ((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * pinCol F O j a) ⊗ₖ (1 : Matrix ((Σ t, C.X
          (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) ⊗ₖ (1 : Matrix
          (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * adjoinedPresentReg
          F G M C O Pcar emb lw eI R'' := by
  have hu : (j : ℕ) < (oldWord τ O.sort).length := by rw [sortWord_length]; exact j.isLt
  have hku : (j : ℕ) < (oldWord τ O.sort ++ newWord F G M C).length := by
    rw [List.length_append]; omega
  set k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2) := ⟨j, by omega⟩ with hkdef
  have hs : adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k = O.sort j :=
    (adjoinedSort_old F O _ j j.isLt _).trans (congrArg O.sort (Fin.eta j _))
  set a'' : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) := cast (congrArg F.X hs).symm a with ha''
  have hsig : (⟨adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k, a''⟩ : F.Pt) = ⟨O.sort j, a⟩ :=
    Sigma.ext hs (cast_heq _ _)
  have hc : (oldWord τ O.sort).get ⟨k, hu⟩ = Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) :=
    (sortWord_get (fun i => (Sum.inl (O.sort i) : Bool ⊕ τ)) j).trans (congrArg Sum.inl hs.symm)
  have hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) := by
    rw [placesOld_symm_get, List.get_eq_getElem, List.getElem_append_left hu]
    exact hc
  have hP := presentFrame_leftMul_old F G M C O Pcar emb lw eI k j.isLt a'' hku hfw
  have hpm : (F.toFrob.sum G M).placeMul C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
      (pointInd (oldPoint F G M _ a'')) =
      leftMulM (wordPairMul (mat ((F.toFrob.sum G M).wordMul C.frameWord)))
          (fun z => C.gmatFull (Sum.inl (O.sort j)) (slotFramePoint F G M C O j) z a) *
        (F.toFrob.sum G M).wordProj C.frameWord := by
    rw [placeMul_eq_leftMulM,
      placeVec_congr F G M C _ _ (placesOld_symm_old F G M C O j hku) _ _ hs _ _ a'' a (cast_heq _ _)]
    rfl
  have hK := frameChainOf_pinCol F G M C O (newWord F G M C) (newWord_disjoint F G M C O) R'' j a
  have hg : (Matrix.of fun (z : (F.toFrob.sum G M).word C.frameWord) (_ : Unit) =>
      C.gmat (Sum.inl (O.sort j)) (slotFramePoint F G M C O j) z a) =
      C.frameCode.P * Matrix.of fun z (_ : Unit) =>
        C.gmatFull (Sum.inl (O.sort j)) (slotFramePoint F G M C O j) z a := by
    rw [C.gmat_eq_P_mul_gmatFull]
    exact of_mul_col _ _ _
  have hL : Jw F G M C R'' * frobeniusLeftAction (C.compMul R''.ι) ((frameChainOf F G M C O R'').K * (O.res.ιᴴ *
      pinCol F O j a)) =
      (F.toFrob.sum G M).placeMul C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
        (pointInd (oldPoint F G M _ a'')) * Jw F G M C R'' := by
    rw [hpm, Matrix.mul_assoc, wordProj_mul_Jw, hK, hg]
    show R''.ι * frobeniusLeftAction (C.compMul R''.ι) (R''.ιᴴ * (C.frameCode.P * Matrix.of fun z (_ : Unit) =>
        C.gmatFull (Sum.inl (O.sort j)) (slotFramePoint F G M C O j) z a)) = _
    rw [compress_leftAction F G M C R'', ← Matrix.mul_assoc R''.ι, R''.range, ← Matrix.mul_assoc,
      C.frameCode.idem, frobLeft_eq_leftMulM]
    have e3 : (fun i => (C.frameCode.P * Matrix.of fun z (_ : Unit) => C.gmatFull (Sum.inl (O.sort j)) (slotFramePoint
        F G M C O j) z a) i ()) =
        C.frameCode.P *ᵥ fun z => C.gmatFull (Sum.inl (O.sort j)) (slotFramePoint F G M C O j) z a := by
      funext i
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [e3, leftMulM_P_mulVec, frameP_comm_leftMulM, Matrix.mul_assoc, R''.P_mul_ι]
    rfl
  have hreg : (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum) * (adjoinedIota F O (Σ t, C.X (Sum.inr t))
      C.newEnum)ᴴ) ⊗ₖ (1 : Matrix
      (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * adjoinedPresent F G M
      C O Pcar emb lw eI * Jw F G M C R'' =
      adjoinedPresent F G M C O Pcar emb lw eI * Jw F G M C R'' := by
    rw [adjoinedPresent_oldReg, Matrix.mul_assoc, oldRegDiag_mul_Jw]
  have hΛ := adjoinedIota_leftMulM_pin F G M C O j a
  have hΛ' : (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ * leftMulM (F.frameMul (adjoinedSort F O
      (Fintype.card (Σ t,
      C.X (Sum.inr t))))) (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a'') * (adjoinedIota
      F O (Σ t, C.X (Sum.inr t)) C.newEnum) =
      frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * pinCol F O j a) ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr
          t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ) := by
    rw [slotPoint_eq_tupSlotPoint, hsig]
    exact hΛ
  unfold adjoinedPresentReg
  rw [← hΛ']
  have e : (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ * leftMulM (F.frameMul (adjoinedSort F O
      (Fintype.card (Σ t,
      C.X (Sum.inr t))))) (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a'') * (adjoinedIota
      F O (Σ t, C.X (Sum.inr t)) C.newEnum)) ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl
      (newCellWord F G M C lw)) ℂ)) * ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix
          (Fine.wordTy Yl
      (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) =
      ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
          (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t,
          C.X (Sum.inr t))))) (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a'') ⊗ₖ (1 :
          Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
          (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum) * (adjoinedIota F O (Σ t, C.X (Sum.inr t))
              C.newEnum)ᴴ) ⊗ₖ (1 : Matrix
          (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) := by
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  calc ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
      (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * adjoinedPresent F G M C O Pcar emb lw eI * Jw F G M C R'' *
      frobeniusLeftAction (C.compMul R''.ι) ((frameChainOf F G M C O R'').K * (O.res.ιᴴ * pinCol F O j a))
      = ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
          (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * (adjoinedPresent F G M C O Pcar emb lw eI * (F.toFrob.sum G
          M).placeMul C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _
          hfw (pointInd (oldPoint F G M _ a''))) * Jw F G M C R'' := by
        rw [Matrix.mul_assoc _ (Jw F G M C R''), hL]; simp only [Matrix.mul_assoc]
    _ = ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
        (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t,
        C.X (Sum.inr t))))) (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a'') ⊗ₖ (1 :
        Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        ((((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum) * (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ)
            ⊗ₖ (1 : Matrix
        (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * adjoinedPresent F G
        M C O Pcar emb lw eI * Jw F G M C R'') := by
        rw [← hP, hreg]; simp only [Matrix.mul_assoc]
    _ = _ := by symm; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e]; simp only [Matrix.mul_assoc]


/-- **The presentation carries the left multiplications by the old reference** (Section 15): for every element `b`
of the old reference, `i_R L_(K b) = (L_b ⊗ 1) i_R`. The pins of the slots generate the old reference. -/
theorem presentLeft_oldK {k' : ℕ} (R'' : C.FrameResolution k') (b : Matrix (Fin O.k) Unit ℂ) :
    adjoinedPresentReg F G M C O Pcar emb lw eI R'' * frobeniusLeftAction (C.compMul R''.ι) ((frameChainOf F G M C O
        R'').K * b) = ((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) b ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) →
        F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) ⊗ₖ (1 : Matrix (Fine.wordTy Yl
        (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * adjoinedPresentReg F G M C O Pcar
        emb lw eI R'' := by
  have hQ : ∀ y : F.Tup O.sort → ℂ,
      adjoinedPresentReg F G M C O Pcar emb lw eI R'' * frobeniusLeftAction (C.compMul R''.ι) ((frameChainOf F G M C O
          R'').K * Fine.vecCol (O.res.ιᴴ *ᵥ y)) =
        ((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (Fine.vecCol (O.res.ιᴴ *ᵥ y)) ⊗ₖ (1 : Matrix ((Σ t, C.X
            (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) ⊗ₖ (1 : Matrix
            (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
            adjoinedPresentReg F G M C O Pcar emb lw eI R'' := by
    intro y
    refine frame_induction F O.sort (fun y => adjoinedPresentReg F G M C O Pcar emb lw eI R'' * frobeniusLeftAction
        (C.compMul R''.ι) ((frameChainOf F G M C O R'').K * Fine.vecCol (O.res.ιᴴ *ᵥ y)) =
        ((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (Fine.vecCol (O.res.ιᴴ *ᵥ y)) ⊗ₖ (1 : Matrix ((Σ t, C.X
            (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) ⊗ₖ (1 : Matrix
            (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
            adjoinedPresentReg F G M C O Pcar emb lw eI R'') ?_ ?_ ?_ ?_ ?_ y
    · intro k a
      have e : Fine.vecCol (O.res.ιᴴ *ᵥ slotPoint F O.sort k a) = O.res.ιᴴ * pinCol F O k a := by
        ext i u
        simp [Fine.vecCol, pinCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp only [e]
      exact presentLeft_pin F G M C O Pcar emb lw eI R'' k a
    · have e : Fine.vecCol (O.res.ιᴴ *ᵥ F.frameUnit O.sort) = O.res.unitCol := rfl
      simp only [e]
      rw [(frameChainOf F G M C O R'').unit]
      simp only [frobeniusLeftAction]
      rw [(frameChainOf F G M C O R'').laws.leftUnit, O.res.specialDaggerFrobenius.leftUnit, one_kronecker_one,
          one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
    · intro v w hv hw
      have e : Fine.vecCol (O.res.ιᴴ *ᵥ (v + w)) = Fine.vecCol (O.res.ιᴴ *ᵥ v) + Fine.vecCol (O.res.ιᴴ *ᵥ w) := by
        ext i u
        simp [Fine.vecCol, Matrix.mulVec_add]
      simp only [e]
      rw [Matrix.mul_add, Fine.leftAction_add, Matrix.mul_add, hv, hw, Fine.leftAction_add, add_kronecker,
        add_kronecker, Matrix.add_mul]
    · intro t v hv
      have e : Fine.vecCol (O.res.ιᴴ *ᵥ (t • v)) = t • Fine.vecCol (O.res.ιᴴ *ᵥ v) := by
        ext i u
        simp [Fine.vecCol, Matrix.mulVec_smul]
      simp only [e]
      rw [Matrix.mul_smul, Fine.leftAction_smul, Matrix.mul_smul, hv, Fine.leftAction_smul, smul_kronecker,
        smul_kronecker, Matrix.smul_mul]
    · intro v w hv hw
      simp only [compress_frameProd]
      rw [(frameChainOf F G M C O R'').mul, Fine.leftAction_leftAction (frameChainOf F G M C O R'').laws,
        ← Matrix.mul_assoc, hv, Matrix.mul_assoc, hw, ← Matrix.mul_assoc,
        Fine.leftAction_leftAction O.res.specialDaggerFrobenius, ← Matrix.one_mul (1 : Matrix ((Σ t, C.X (Sum.inr t))
            → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ), mul_kronecker_mul,
        ← Matrix.one_mul (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C
            lw)) ℂ), mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hb : b = Fine.vecCol (O.res.ιᴴ *ᵥ (O.res.ι *ᵥ Fine.colVec b)) := by
    ext i u
    simp [Fine.vecCol, Matrix.mulVec_mulVec, O.res.iso]
  rw [hb]
  exact hQ _


/-- **The copy of the presentation of the head commutes with the left multiplications of the old reference**
(Section 15): `(L_a ⊗ 1) i_c K = i_c K L_a`, `i_c = (m_c ⊗ 1)ᴴ i_R`. -/
theorem copy_presentRegK_leftLin {k' : ℕ} (R'' : C.FrameResolution k') (c : (Σ t, C.X (Sum.inr t)) → PositionPair F O)
    (a : Matrix (Fin O.k) Unit ℂ) :
    (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
        (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * ((mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ (1 :
            Matrix
        (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ * adjoinedPresentReg
        F G M C O Pcar emb lw eI R'' * (frameChainOf F G M C O R'').K) = (mergeCoord F O (Σ t, C.X (Sum.inr t))
            C.newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ *
        adjoinedPresentReg F G M C O Pcar emb lw eI R'' * (frameChainOf F G M C O R'').K * frobeniusLeftAction
        (F.compMulOf O.sort O.res.ι) a := by
  have hK : (frameChainOf F G M C O R'').K * frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a = frobeniusLeftAction
      (C.compMul R''.ι) ((frameChainOf F G M C O R'').K * a) * (frameChainOf F G M C O R'').K := by
    ext i j
    have e := congrFun (congrFun ((frameChainOf F G M C O R'').mul a
      (Matrix.of fun x (_ : Unit) => if x = j then (1 : ℂ) else 0)) i) ()
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at e
    simp only [Matrix.mul_apply]
    rw [← e]
  have hM : (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C
      lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ (1 :
          Matrix
      (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ = (mergeCoord F O (Σ t,
      C.X (Sum.inr t)) C.newEnum c ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl
          (newCellWord F G M C
      lw)) ℂ))ᴴ * ((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X
      false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) ⊗ₖ (1 : Matrix (Fine.wordTy Yl
      (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      mergeCoord_adjoint_leftAction F G M O (Σ t, C.X (Sum.inr t)) C.newEnum c a]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hM]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t))
      → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) ⊗ₖ (1 : Matrix (Fine.wordTy Yl
      (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))) (adjoinedPresentReg F G M C O Pcar emb
      lw eI R''),
    ← presentLeft_oldK F G M C O Pcar emb lw eI R'' a, Matrix.mul_assoc, ← hK]

end LeftOld

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
