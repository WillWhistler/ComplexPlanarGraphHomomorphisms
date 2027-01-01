module

public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjection
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedCopyPass
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedBundleRightCarried
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameSlotRight
public import SymPlGH.Evaluation.Odd.Codes.FrobPairPass

/-!
# Lemma 15.72(iii): the two actions on the projection presented over the adjoined frame

For a central idempotent `z` of the algebra of numberings, `ι L_z ιᴴ` beside the unit is a full-power representative
of `L_z` (`fullPowerRep_central`): it commutes with every left multiplication of the frame code (as `ι R_z ιᴴ`, the
compression of a right multiplication), with every right multiplication (as the compression of `L_z`, which commutes
with the compressed right multiplications), and with the regular projection.

Paper: Lemma 15.72(iii) (realisable central projections lie in `𝒞`); Lemmas 15.17, 13.19.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Central

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- The passage of the frame through the unit carrier is the reassociation beside the unit. -/
theorem framePass_unitC_eq : C.framePass (FrobCodeFamily.Carrier.unitC F) = unitBesidePass := by
  ext ⟨u, a⟩ ⟨b, v⟩
  have h := congrFun (congrFun (C.framePass_unitC_block a b) u) v
  simp only [SymPlGH.CopyPartition.passageBlock] at h
  rw [h]
  cases u
  cases v
  by_cases hab : a = b <;> simp [hab, unitBesidePass]

/-- **The regular frame of a central idempotent is a full-power representative**: `ι L_z ιᴴ` beside the unit
represents `L_z`. -/
theorem fullPowerRep_central {z : Fin k → ℂ} (hz : RegAlgCentral (frobRegAlg R) z)
    (hzz : regAlgProd (frobRegAlg R) z z = z) :
    Record.FullPowerRep C.fullMul (C.framePass (FrobCodeFamily.Carrier.unitC F)) R.ι
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Unit Unit ℂ))
      ((R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  have hassoc := Record.assoc_apply_of_laws C.fullMul_laws
  have hl := R.fullMul_mul_one_kronecker_range
  have hr := R.fullMul_mul_range_kronecker_one
  have hPι : R.ι * R.ιᴴ * R.ι = R.ι := by rw [Matrix.mul_assoc, R.iso, Matrix.mul_one]
  have hιP : R.ιᴴ * (R.ι * R.ιᴴ) = R.ιᴴ := by rw [← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  have hL2 : leftMulR (frobRegAlg R) z * leftMulR (frobRegAlg R) z = leftMulR (frobRegAlg R) z := by
    rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hzz]
  -- `L_z = R_z`, the compression of the full right multiplication by `ι z`
  have hLR : leftMulR (frobRegAlg R) z = R.ιᴴ * rightMulM C.fullMul (R.ι *ᵥ z) * R.ι := by
    rw [hz]
    exact R.rightMulM_compMul z
  have hG0 : R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ =
      R.ι * R.ιᴴ * rightMulM C.fullMul (R.ι *ᵥ z) * (R.ι * R.ιᴴ) := by
    rw [hLR]; simp only [Matrix.mul_assoc]
  -- the regular projection commutes with the left and right multiplications
  have hPl : ∀ x, leftMulM C.fullMul x * (R.ι * R.ιᴴ) = R.ι * R.ιᴴ * leftMulM C.fullMul x := fun x => by
    rw [leftMulM_mul_eq, mul_leftMulM_eq, hl]
  have hPr : ∀ x, rightMulM C.fullMul x * (R.ι * R.ιᴴ) = R.ι * R.ιᴴ * rightMulM C.fullMul x := fun x => by
    rw [rightMulM_mul_eq, mul_rightMulM_eq, hr]
  -- the compression of a right multiplication
  have hcR : ∀ x, R.ιᴴ * rightMulM C.fullMul x * R.ι = rightMulR (frobRegAlg R) (R.ιᴴ *ᵥ x) := fun x => by
    rw [compress_rightMulM C.fullMul R.ι R.iso hl x, ← R.compMul_eq_fullMul]
    rfl
  refine ⟨?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · rw [← mul_kronecker_mul, Matrix.mul_one]
    congr 1
    calc R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ * (R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ)
        = R.ι * leftMulR (frobRegAlg R) z * (R.ιᴴ * R.ι) * leftMulR (frobRegAlg R) z * R.ιᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [R.iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (leftMulR _ z) (leftMulR _ z), hL2]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
    congr 1
    rw [hG0]
    have hc := leftMulM_rightMulM_comm_of_assoc C.fullMul hassoc x (R.ι *ᵥ z)
    have hc' : ∀ Y : Matrix C.frameCode.H C.frameCode.H ℂ, leftMulM C.fullMul x * (rightMulM C.fullMul (R.ι *ᵥ z) * Y) =
        rightMulM C.fullMul (R.ι *ᵥ z) * (leftMulM C.fullMul x * Y) := fun Y => by
      rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
    have hP1 : ∀ Y : Matrix C.frameCode.H C.frameCode.H ℂ, leftMulM C.fullMul x * (R.ι * (R.ιᴴ * Y)) =
        R.ι * (R.ιᴴ * (leftMulM C.fullMul x * Y)) := fun Y => by
      rw [← Matrix.mul_assoc R.ι, ← Matrix.mul_assoc, hPl x]; simp only [Matrix.mul_assoc]
    have hP2 : leftMulM C.fullMul x * (R.ι * R.ιᴴ) = R.ι * (R.ιᴴ * leftMulM C.fullMul x) := by
      rw [hPl x, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc, hP1, hP2, hc']
  · rw [framePass_unitC_eq]
    erw [unitBesidePass_conj]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
    congr 1
    have hc := StepsBimoduleMaps.leftMulR_mul_rightMulR (frobRegAlg R) (frobRegAlg_assoc R) z (R.ιᴴ *ᵥ x)
    have e1 : rightMulM C.fullMul x * (R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ) =
        R.ι * (rightMulR (frobRegAlg R) (R.ιᴴ *ᵥ x) * leftMulR (frobRegAlg R) z) * R.ιᴴ := by
      rw [← hcR]
      calc rightMulM C.fullMul x * (R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ)
          = rightMulM C.fullMul x * (R.ι * R.ιᴴ * R.ι) * leftMulR (frobRegAlg R) z * R.ιᴴ := by
            rw [hPι]; simp only [Matrix.mul_assoc]
        _ = R.ι * R.ιᴴ * rightMulM C.fullMul x * R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ := by
            rw [← Matrix.mul_assoc, hPr]
        _ = _ := by simp only [Matrix.mul_assoc]
    have e2 : R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ * rightMulM C.fullMul x =
        R.ι * (leftMulR (frobRegAlg R) z * rightMulR (frobRegAlg R) (R.ιᴴ *ᵥ x)) * R.ιᴴ := by
      rw [← hcR]
      calc R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ * rightMulM C.fullMul x
          = R.ι * leftMulR (frobRegAlg R) z * (R.ιᴴ * (R.ι * R.ιᴴ)) * rightMulM C.fullMul x := by rw [hιP]
        _ = R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ * (rightMulM C.fullMul x * (R.ι * R.ιᴴ)) := by
            rw [hPr]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e1, e2, hc]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
    congr 1
    calc R.ι * R.ιᴴ * (R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ)
        = R.ι * R.ιᴴ * R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ := by simp only [Matrix.mul_assoc]
      _ = R.ι * leftMulR (frobRegAlg R) z * (R.ιᴴ * (R.ι * R.ιᴴ)) := by
          rw [hPι, hιP]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
    congr 1
    calc R.ιᴴ * (R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ) * R.ι
        = (R.ιᴴ * R.ι) * leftMulR (frobRegAlg R) z * (R.ιᴴ * R.ι) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [R.iso, Matrix.one_mul, Matrix.mul_one]

end Central

/-! ### Every element of the adjoined frame is independent of an empty tail -/

section Tail

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **With no pairs in the tail, every element of the adjoined frame is independent of the tail.** -/
theorem exists_adjoinedTailConst_zero (p : ℕ) (y : F.Tup (adjoinedSort F O p) → ℂ) :
    ∃ v : F.Tup (adjoinedSort F O p) → ℂ, adjoinedTailConst F O (Nat.add_zero p).symm v = y := by
  have hs : ∀ a b : F.Tup (pairSorts 0), a = b := fun a b => funext fun i => (Fin.elim0 (i.cast (by omega)))
  obtain ⟨t0⟩ : Nonempty (F.Tup (pairSorts 0)) := ⟨fun i => Fin.elim0 (i.cast (by omega))⟩
  refine ⟨fun u => y ((adjoinedSplit F O (Nat.add_zero p).symm).symm (u, t0)), funext fun z => ?_⟩
  show y ((adjoinedSplit F O (Nat.add_zero p).symm).symm ((adjoinedSplit F O (Nat.add_zero p).symm z).1, t0)) = y z
  congr 1
  rw [Equiv.symm_apply_eq]
  exact Prod.ext rfl (hs _ _)

end Tail

/-! ### The left action at the presentation -/

section PresentLeft

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) {k' : ℕ} (R'' : C.FrameResolution k')

/-- The lift beside a word of `ι L ιᴴ` is `E = J L Jᴴ` beside the word. -/
theorem adjoinedLift_unit_eq {Y : Type} [Fintype Y] [DecidableEq Y] (Lz : Matrix (Fin k') (Fin k') ℂ) :
    adjoinedLift F G M C O Pcar emb lw eI ((R''.ι * Lz * R''.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      presentProj F G M C O Pcar emb lw eI R'' Lz ⊗ₖ (1 : Matrix Y Y ℂ) := by
  unfold adjoinedLift presentProj presentJ
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_one]
  congr 1
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rfl

/-- Beside the unit, a matrix is determined. -/
theorem kron_unit_cancel {A B : Type} {X Y : Matrix A B ℂ}
    (h : X ⊗ₖ (1 : Matrix Unit Unit ℂ) = Y ⊗ₖ (1 : Matrix Unit Unit ℂ)) : X = Y := by
  ext a b
  have := congrFun (congrFun h (a, ())) (b, ())
  simpa [Matrix.kroneckerMap_apply] using this

/-- **`E = J L Jᴴ` commutes with every left multiplication of the adjoined frame beside the cell word**, for a
full-power representative `ι L ιᴴ` beside the unit, when the relative units relate the pairs at every new code. -/
theorem presentProj_comm_leftMulM (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {Lz : Matrix (Fin k') (Fin k') ℂ}
    {c : Matrix (Unit × C.frameCode.H) (C.frameCode.H × Unit) ℂ} {Jp : Matrix (Fin k' × Unit) (Fin k' × Unit) ℂ}
    (hG : Record.FullPowerRep C.fullMul c R''.ι Jp ((R''.ι * Lz * R''.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))
    (hRL : RelLeftOn F G emb lw eI rel fun _ => True) (hRC : RelCross F G Pcar emb lw eI rel)
    (hRM : RelMix F G M rel) (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        presentProj F G M C O Pcar emb lw eI R'' Lz =
      presentProj F G M C O Pcar emb lw eI R'' Lz *
        (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) := by
  obtain ⟨v, rfl⟩ := exists_adjoinedTailConst_zero F O _ y
  have h := adjoinedLift_comm_adjoinedTailConst F G M C O Pcar emb lw eI rel R'' hemb hG hRL hRC hRM
    (Nat.add_zero _).symm (fun _ _ => trivial) v
  rw [adjoinedLift_unit_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul] at h
  exact kron_unit_cancel h

end PresentLeft

/-! ### The right action at the presentation -/

section PresentRight

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) {k' : ℕ} (R'' : C.FrameResolution k')

/-- The unit carrier of the joint family passes the old codes as the unit carrier of the old codes. -/
theorem relPassYOld_unitC :
    RelPassYOld F G M Pcar (.empty : Word L)
      (FrobCodeFamily.Carrier.unitC (F.toFrob.sum G M) : (F.toFrob.sum G M).Carrier Unit) := fun _ => rfl

/-- Every relative unit is natural for the unit carrier. -/
theorem relPassY_unitC :
    RelPassY F G M Pcar rel (.empty : Word L)
      (FrobCodeFamily.Carrier.unitC (F.toFrob.sum G M) : (F.toFrob.sum G M).Carrier Unit) := by
  intro t
  unfold MatrixPassNatural
  ext ⟨u, h⟩ ⟨⟨a, b⟩, v⟩
  cases u
  cases v
  simp [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, FrobCodeFamily.Carrier.unitC,
    coordinateCodeExchange, successiveCablePassage, SymPlGH.CopyPartition.passageBlock, Fine.wordCar,
    CodeFamily.Carrier.unitC, Matrix.one_apply, Matrix.submatrix_apply, Prod.ext_iff]

/-- The tuples of no pairs. -/
def pairsZeroEquiv : Unit ≃ F.Tup (pairSorts 0) where
  toFun _ i := Fin.elim0 (i.cast (by omega))
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun i => Fin.elim0 (i.cast (by omega))

/-- The empty tail of pairs, its tuples and the unit carrier. -/
theorem unitC_pass_pairs_zero (r : Bool) (x x' : F.X r) (A C' : Unit) :
    star ((CodeFamily.Carrier.unitC F).pass r (A, x) (x', C')) =
      cableBlocks (fun j => F.cross (pairSorts 0 j) r)
        (pairsZeroEquiv F C') (pairsZeroEquiv F A) x' x := by
  unfold cableBlocks
  have e : (List.ofFn fun i : Fin (2 * 0) => passageBlock (F.cross (pairSorts 0 i) r) (pairsZeroEquiv F C' i)
      (pairsZeroEquiv F A i)) = [] := List.ofFn_eq_nil_iff.2 rfl
  rw [e, List.prod_nil]
  cases A
  cases C'
  by_cases hx : x = x'
  · subst hx
    simp [CodeFamily.Carrier.unitC, coordinateCodeExchange, Matrix.one_apply]
  · simp [CodeFamily.Carrier.unitC, coordinateCodeExchange, Matrix.one_apply, hx, Ne.symm hx]

/-- **`E = J L Jᴴ` commutes with every right action of the adjoined frame through the cell word**, for a full-power
representative `ι L ιᴴ` beside the unit carrier, when the relative units relate the pairs at every new code from the
right. -/
theorem presentProj_comm_rightThrough (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {Lz : Matrix (Fin k') (Fin k') ℂ}
    {Jp : Matrix (Fin k' × Fine.wordTy Yl (.empty : Word L)) (Fin k' × Fine.wordTy Yl (.empty : Word L)) ℂ}
    (hG : Record.FullPowerRep C.fullMul (C.framePass ((FrobCodeFamily.Carrier.unitC (F.toFrob.sum G M) :
      (F.toFrob.sum G M).Carrier Unit) : (F.toFrob.sum G M).Carrier (Fine.wordTy Yl (.empty : Word L)))) R''.ι Jp
      ((R''.ι * Lz * R''.ιᴴ) ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.empty : Word L)) (Fine.wordTy Yl (.empty : Word L)) ℂ)))
    (hm : RelMixOpened F G M Pcar emb lw eI)
    (hPR : PairRightCarriedOn F G M C O Pcar lw emb eI rel fun _ => True)
    (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    (presentProj F G M C O Pcar emb lw eI R'' Lz ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.empty : Word L)) (Fine.wordTy Yl (.empty : Word L)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * rightThrough F G M C O Pcar lw (.empty : Word L) y =
      rightThrough F G M C O Pcar lw (.empty : Word L) y *
        (presentProj F G M C O Pcar emb lw eI R'' Lz ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.empty : Word L)) (Fine.wordTy Yl (.empty : Word L)) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  obtain ⟨v, rfl⟩ := exists_adjoinedTailConst_zero F O _ y
  have h := adjoinedLift_comm_rightThrough_bundle F G M C O Pcar lw (.empty : Word L) emb eI
    ((R''.ι * Lz * R''.ιᴴ) ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.empty : Word L)) (Fine.wordTy Yl (.empty : Word L)) ℂ)) rel hemb hm hPR (R'' := R'')
    hG
    (relPassYOld_unitC F G M Pcar) (relPassY_unitC F G M Pcar rel) (Nat.add_zero _).symm (fun _ _ => trivial)
    (CodeFamily.Carrier.unitC F) (pairsZeroEquiv F) (unitC_pass_pairs_zero F) v
  rwa [adjoinedLift_unit_eq] at h

end PresentRight

/-! ### Reindexing a passage along an equivalence of the carried coordinates -/

section Reindex

variable {Y Y' Gt : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Gt] [DecidableEq Gt]

/-- **A passage read along an equivalence of the carried coordinates conjugates alike.** -/
theorem passage_conj_reindex (Pp : Matrix (Y' × Gt) (Gt × Y') ℂ) (h : Y ≃ Y') (X : Matrix Gt Gt ℂ) :
    (Pp.submatrix (Prod.map h id) (Prod.map id h))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ X) *
        Pp.submatrix (Prod.map h id) (Prod.map id h) =
      (Ppᴴ * ((1 : Matrix Y' Y' ℂ) ⊗ₖ X) * Pp).submatrix (Prod.map id h) (Prod.map id h) := by
  have e1 : (Prod.map h id : Y × Gt → Y' × Gt) = h.prodCongr (Equiv.refl Gt) := rfl
  have e2 : (Prod.map id h : Gt × Y → Gt × Y') = (Equiv.refl Gt).prodCongr h := rfl
  have e3 : (1 : Matrix Y Y ℂ) ⊗ₖ X = ((1 : Matrix Y' Y' ℂ) ⊗ₖ X).submatrix (h.prodCongr (Equiv.refl Gt))
      (h.prodCongr (Equiv.refl Gt)) := by
    ext ⟨a, g⟩ ⟨b, g'⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [e1, e2, e3, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

end Reindex

/-! ### The two actions at the joint family of the bundles -/

section Bundles

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Fine

variable {k : ℕ} {Cs : (jointFamily lxfer W).Coords} (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

/-- `E''` is the projection `J L_z Jᴴ` of the presentation, read on the string of legs. -/
theorem adjoinedProj_eq (z : Fin k → ℂ) :
    adjoinedProj M xfer roots conj keep positive d lxfer W R O z =
      (presentProj (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M)
        (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W)
        (bundleCellEquiv M xfer roots conj keep positive d W) R (leftMulR (frobRegAlg R) z)).submatrix
        ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm)
        ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm) := by
  unfold adjoinedProj adjoinedJ presentProj
  have e : (Prod.map id (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm :
      (shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) → _) =
      ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm) := rfl
  rw [e, conjTranspose_submatrix]
  ext a b
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- The cell word of the new points beside the empty word, read on the string of legs. -/
def adjoinedLegsUnitEquiv (Cs : (jointFamily lxfer W).Coords) :
    strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) ≃
      Fine.wordTy (fun _ : Bool => Fin q) (newCellWord (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs (bundleCellWord M xfer roots conj keep positive d W)) ×
        Fine.wordTy (fun _ : Bool => Fin q) (.empty : Word Bool) where
  toFun x := ((adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm x, ())
  invFun p := adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs p.1
  left_inv x := by simp
  right_inv p := by
    obtain ⟨a, u⟩ := p
    cases u
    simp

/-- **The passage of the lists through the string of legs of the new points** is the passage through the cell word
beside the empty word. -/
theorem framePassage_adjoinedLegs :
    (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) =
      (cellPassY (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d W) (.empty : Word Bool)).submatrix
        (Prod.map (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs) id)
        (Prod.map id (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs)) := by
  ext ⟨x, a⟩ ⟨c, x'⟩
  have h := framePassage_wordLegs (shoreKindCharts M) (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
    (newCellWord (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs (bundleCellWord M xfer roots conj keep positive d W))
    ((adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm x)
    ((adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm x') a c
  simp only [Equiv.apply_symm_apply] at h
  rw [h]
  have hu : ∀ H : (shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O),
      (shoreFamily M).framePassage (Fine.wordCar (bundleLetterCarrier M) (.empty : Word Bool)) (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ((), a) (H, ()) =
        if a = H then 1 else 0 :=
    fun H => framePassage_unitC_apply (sort := (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)) () () a H
  show _ = (shoreFamily M).framePassage ((Fine.wordCar (bundleLetterCarrier M) (newCellWord (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs (bundleCellWord M xfer roots conj keep positive d W))).tensor
    (Fine.wordCar (bundleLetterCarrier M) (.empty : Word Bool))) (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
    (((adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm x, ()), a)
    (c, ((adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm x', ()))
  rw [framePassage_tensor_apply]
  simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **`E''` commutes with the two actions of the list algebra of the adjoined frame** (Lemma 15.72(iii), the realisable
central projections), for a central idempotent `z` of the algebra of numberings, when the relative units `rel` relate
the pairs of the bundles from the left and from the right. -/
theorem adjoinedProj_actsCommute {z : Fin k → ℂ} (hz : RegAlgCentral (frobRegAlg R) z)
    (hzz : regAlgProd (frobRegAlg R) z z = z)
    (rel : ∀ t, Matrix ((bundleFamily lxfer W).code t).H ((shoreFamily M).X false × (shoreFamily M).X true) ℂ)
    (hRL : RelLeftOn (shoreFamily M) (bundleFamily lxfer W) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W) rel fun _ => True)
    (hRC : RelCross (shoreFamily M) (bundleFamily lxfer W) (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W) rel)
    (hRM : RelMix (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) rel)
    (hm : RelMixOpened (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W))
    (hPR : PairRightCarriedOn (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d W) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellEquiv M xfer roots conj keep positive d W) rel fun _ => True) :
    ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedProj M xfer roots conj keep positive d lxfer W R O z) := by
  have hG := fullPowerRep_central R hz hzz
  intro η
  constructor
  · have hP := presentProj_comm_leftMulM (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W) rel R
      (bundleEmb_iso M xfer roots conj keep positive d lxfer W) hG hRL hRC hRM η
    have hL : adjLeft (shoreFamily M) (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) η =
        (leftMulM ((shoreFamily M).frameMul (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)) η ⊗ₖ
          (1 : Matrix (Fine.wordTy (fun _ : Bool => Fin q) (newCellWord (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs (bundleCellWord M xfer roots conj keep positive d W)))
            (Fine.wordTy (fun _ : Bool => Fin q) (newCellWord (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs (bundleCellWord M xfer roots conj keep positive d W))) ℂ)).submatrix
          ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm)
          ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm) := by
      ext ⟨a, x⟩ ⟨b, x'⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [adjoinedProj_eq, hL, submatrix_mul_equiv, submatrix_mul_equiv, hP]
  · have hR := presentProj_comm_rightThrough (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W) rel R
      (bundleEmb_iso M xfer roots conj keep positive d lxfer W) hG hm hPR η
    have hA : adjRight (shoreFamily M) (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ((shoreKindCharts M).strCarrier (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) η =
        (rightThrough (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d W) (.empty : Word Bool) η).submatrix
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs))
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs)) := by
      rw [adjRight_eq_conj, framePassage_adjoinedLegs, passage_conj_reindex]
      rfl
    have hE : adjoinedProj M xfer roots conj keep positive d lxfer W R O z =
        ((presentProj (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W) R (leftMulR (frobRegAlg R) z) ⊗ₖ
          (1 : Matrix (Fine.wordTy (fun _ : Bool => Fin q) (.empty : Word Bool))
            (Fine.wordTy (fun _ : Bool => Fin q) (.empty : Word Bool)) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs))
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs)) := by
      rw [adjoinedProj_eq]
      ext ⟨a, x⟩ ⟨b, x'⟩
      simp [Matrix.kroneckerMap_apply, adjoinedLegsUnitEquiv]
    rw [hA, hE, submatrix_mul_equiv, submatrix_mul_equiv, hR]

end Bundles

end SymPlGH.Paper.Section15Steps
