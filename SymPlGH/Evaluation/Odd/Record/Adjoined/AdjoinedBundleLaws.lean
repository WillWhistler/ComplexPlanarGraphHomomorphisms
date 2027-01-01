module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedBundleCarried
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLeftBeside
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedCopyPass

/-!
# The copy laws of the presentation at the bundle copies (Section 15)

See Section 15.

For a type of pairs `J` and the pairs `P` of the bundle codes, the **bundle merge** `bundleMerge cB` merges the
pairs of `P` at `c_B` and keeps the points of the other pairs (`m_(c_B) ⊗ 1`, read through `sortedColEquiv`). The
bundle merges are isometries with orthogonal ranges summing to the identity (`bundleMerge_adjoint_mul`,
`bundleMerge_sum`), with ranges `bundleMergeRange cB` (`bundleMerge_range`).

At the frame of the new codes, with the bundle codes those of rank `0` and `RelLeft` only at them:

* `bundle_presentReg`: the range of a bundle merge beside the cell word is carried by the presentation `i_R` to an
  operator commuting with the right multiplications of the regular frame;
* `presentReg_copyPass_bundle` (hCA at the bundle copies): a passage carrying a passage `c` along `i_R`, with `c`
  natural for the compressed bundle range, carries it along the bundle copy `(bundleMerge c_B ⊗ 1)ᴴ i_R`;
* `copy_presentReg_leftLin_bundle` (hLL at the bundle copies): the bundle copy carries every right multiplication of
  the regular frame to a map commuting with the left multiplications of the old reference beside the points of the
  other pairs and the cell word.

The naturality of the passage for the compressed bundle range (hCB at the bundle copies) is `merge_natural_bundle`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {A Kc W X ι α : Type} [Fintype A] [DecidableEq A] [Fintype Kc] [DecidableEq Kc] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- **The copy of an isometric presentation carries an operator to a map commuting with a self-adjoint family**
(Section 15): `copy_carried_leftLin` for a family `Lo` indexed by any type. -/
theorem copy_carried_leftLin_idx (Lo : α → Matrix Kc Kc ℂ)
    (hLadj : ∀ a, ∃ a', (Lo a)ᴴ = Lo a') (iR : Matrix (A × W) X ℂ) (hiso : iRᴴ * iR = 1)
    (mm : ι → Matrix A Kc ℂ) (hadj : ∀ c c', (mm c)ᴴ * mm c' = if c = c' then 1 else 0) (R : Matrix X X ℂ)
    (c : ι)
    (hZ : ∃ Z : Matrix X X ℂ, ((mm c * (mm c)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * iR = iR * Z ∧ Z * R = R * Z)
    (hΛ : ∀ a, ∃ Λ : Matrix X X ℂ, (mergedLeft mm (Lo a) ⊗ₖ (1 : Matrix W W ℂ)) * iR = iR * Λ ∧ Λ * R = R * Λ) :
    ∃ σ : Matrix (Kc × W) (Kc × W) ℂ,
      ((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * iR * R = σ * (((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * iR) ∧
      ∀ a, (Lo a ⊗ₖ (1 : Matrix W W ℂ)) * σ = σ * (Lo a ⊗ₖ (1 : Matrix W W ℂ)) := by
  have hcc : (mm c)ᴴ * mm c = 1 := by simp [hadj]
  refine ⟨((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * iR * R * iRᴴ * (mm c ⊗ₖ (1 : Matrix W W ℂ)), ?_, ?_⟩
  · obtain ⟨Z, hZ1, hZ2⟩ := hZ
    have k1 : (mm c ⊗ₖ (1 : Matrix W W ℂ)) * (((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * iR) = iR * Z := by
      rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hZ1]
    have k2 : ((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * (iR * Z) = ((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * iR := by
      rw [← hZ1, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hcc,
        Matrix.one_mul]
    calc ((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * iR * R
        = ((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * (iR * Z) * R := by rw [k2]
      _ = ((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * iR * R * (iRᴴ * iR) * Z := by
          rw [hiso, Matrix.mul_one]; simp only [Matrix.mul_assoc]; rw [hZ2]
      _ = _ := by simp only [Matrix.mul_assoc]; rw [← k1]
  · intro a
    obtain ⟨a', ha'⟩ := hLadj a
    obtain ⟨Λ, hΛ1, hΛ2⟩ := hΛ a
    obtain ⟨Λ', hΛ1', -⟩ := hΛ a'
    have e2 : (mergedLeft mm (Lo a) ⊗ₖ (1 : Matrix W W ℂ))ᴴ = mergedLeft mm (Lo a') ⊗ₖ (1 : Matrix W W ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one, mergedLeft_conjTranspose, ha']
    have e3 : iRᴴ * (mergedLeft mm (Lo a) ⊗ₖ (1 : Matrix W W ℂ)) = Λ'ᴴ * iRᴴ := by
      have h := congrArg conjTranspose hΛ1'
      rw [conjTranspose_mul, conjTranspose_mul, ← e2, conjTranspose_conjTranspose] at h
      exact h
    have hΛΛ : Λ = Λ'ᴴ := by
      have e1 : Λ = iRᴴ * (mergedLeft mm (Lo a) ⊗ₖ (1 : Matrix W W ℂ)) * iR := by
        rw [Matrix.mul_assoc, hΛ1, ← Matrix.mul_assoc, hiso, Matrix.one_mul]
      rw [e1, e3, Matrix.mul_assoc, hiso, Matrix.mul_one]
    have hR : iRᴴ * (mergedLeft mm (Lo a) ⊗ₖ (1 : Matrix W W ℂ)) = Λ * iRᴴ := by
      rw [hΛΛ]
      exact e3
    have kL : (Lo a ⊗ₖ (1 : Matrix W W ℂ)) * ((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) =
        ((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * (mergedLeft mm (Lo a) ⊗ₖ (1 : Matrix W W ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, adj_mul_mergedLeft mm hadj]
    have kR : (mm c ⊗ₖ (1 : Matrix W W ℂ)) * (Lo a ⊗ₖ (1 : Matrix W W ℂ)) =
        (mergedLeft mm (Lo a) ⊗ₖ (1 : Matrix W W ℂ)) * (mm c ⊗ₖ (1 : Matrix W W ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, mergedLeft_mul mm hadj]
    calc (Lo a ⊗ₖ (1 : Matrix W W ℂ)) *
          (((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * iR * R * iRᴴ * (mm c ⊗ₖ (1 : Matrix W W ℂ)))
        = ((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * ((mergedLeft mm (Lo a) ⊗ₖ (1 : Matrix W W ℂ)) * iR) * R * iRᴴ *
            (mm c ⊗ₖ (1 : Matrix W W ℂ)) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (Lo a ⊗ₖ (1 : Matrix W W ℂ)), kL]
          simp only [Matrix.mul_assoc]
      _ = ((mm c)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * iR * R * (Λ * iRᴴ) * (mm c ⊗ₖ (1 : Matrix W W ℂ)) := by
          rw [hΛ1]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Λ R, hΛ2]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← hR]; simp only [Matrix.mul_assoc]; rw [← kR]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

section BundleMerges

variable (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop)
  [DecidablePred P]

/-- **The bundle merge at `c_B`**: the merge of the pairs of `P` at `c_B` beside the identity on the points of the
other pairs, on the functions on all the pairs. -/
def bundleMerge (cB : {a // P a} → PositionPair F O) :
    Matrix (Fin O.k × (J → F.X false × F.X true)) (Fin O.k × ({a // ¬ P a} → F.X false × F.X true)) ℂ :=
  (mergeCoord F O {a // P a} (Fintype.equivFin _) cB ⊗ₖ
    (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)).submatrix
    (sortedColEquiv P (F.X false × F.X true) O.k) id

omit [DecidableEq J] [DecidablePred P] in
/-- A finite sum of submatrices along fixed reindexings is the submatrix of the sum. -/
theorem sum_submatrix_eq {ι' A B A' B' : Type} [Fintype ι'] (s : Finset ι') (Mf : ι' → Matrix A B ℂ) (e : A' → A)
    (f : B' → B) : ∑ i ∈ s, (Mf i).submatrix e f = (∑ i ∈ s, Mf i).submatrix e f := by
  ext x y
  simp [Matrix.sum_apply]

/-- **A conjugation by a bundle merge** is the conjugation by the merge of the pairs of `P` beside the identity on the
points of the other pairs. -/
theorem bundleMerge_conj (cB : {a // P a} → PositionPair F O) (Xm : Matrix (Fin O.k) (Fin O.k) ℂ) :
    bundleMerge F O P cB * (Xm ⊗ₖ
        (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)) *
        (bundleMerge F O P cB)ᴴ =
      ((mergeCoord F O {a // P a} (Fintype.equivFin _) cB * Xm * (mergeCoord F O {a // P a} (Fintype.equivFin _) cB)ᴴ)
        ⊗ₖ (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)).submatrix
        (sortedColEquiv P (F.X false × F.X true) O.k) (sortedColEquiv P (F.X false × F.X true) O.k) := by
  have e : ∀ (A : Matrix ((Fin O.k × ({a // P a} → F.X false × F.X true)) × ({a // ¬ P a} → F.X false × F.X true))
      (Fin O.k × ({a // ¬ P a} → F.X false × F.X true)) ℂ)
      (B : Matrix (Fin O.k × ({a // ¬ P a} → F.X false × F.X true)) (Fin O.k × ({a // ¬ P a} → F.X false × F.X true)) ℂ)
      (Cm : Matrix (Fin O.k × ({a // ¬ P a} → F.X false × F.X true))
        ((Fin O.k × ({a // P a} → F.X false × F.X true)) × ({a // ¬ P a} → F.X false × F.X true)) ℂ),
      A.submatrix (sortedColEquiv P (F.X false × F.X true) O.k) id * B *
        Cm.submatrix id (sortedColEquiv P (F.X false × F.X true) O.k) =
      (A * B * Cm).submatrix (sortedColEquiv P (F.X false × F.X true) O.k)
        (sortedColEquiv P (F.X false × F.X true) O.k) := by
    intro A B Cm
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  unfold bundleMerge
  rw [conjTranspose_submatrix, e, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

/-- The bundle merges are isometries with orthogonal ranges. -/
theorem bundleMerge_adjoint_mul (cB cB' : {a // P a} → PositionPair F O) :
    (bundleMerge F O P cB)ᴴ * bundleMerge F O P cB' = if cB = cB' then 1 else 0 := by
  unfold bundleMerge
  rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ id (⇑(sortedColEquiv P (F.X false × F.X true) O.k)) id
    (sortedColEquiv P (F.X false × F.X true) O.k).bijective, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, mergeCoord_adjoint_mul, Matrix.one_mul, Matrix.submatrix_id_id]
  by_cases h : cB = cB'
  · simp only [h, ite_true, Matrix.one_kronecker_one]
  · simp only [h, ite_false, Matrix.zero_kronecker]

/-- The range of the bundle merge is `bundleMergeRange`. -/
theorem bundleMerge_range (cB : {a // P a} → PositionPair F O) :
    bundleMerge F O P cB * (bundleMerge F O P cB)ᴴ = bundleMergeRange F O P cB := by
  unfold bundleMerge bundleMergeRange
  rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]

/-- The functions on `J` beside the old coordinates, split by `P`, carry the identity beside the old coordinates. -/
theorem kron_one_sortedCol (L : Matrix (Fin O.k) (Fin O.k) ℂ) :
    ((L ⊗ₖ (1 : Matrix ({a // P a} → F.X false × F.X true) ({a // P a} → F.X false × F.X true) ℂ)) ⊗ₖ
        (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)).submatrix
        (sortedColEquiv P (F.X false × F.X true) O.k) (sortedColEquiv P (F.X false × F.X true) O.k) =
      L ⊗ₖ (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ) := by
  ext ⟨k, f⟩ ⟨k', f'⟩
  have hiff : (fun b : {a // P a} => f b.1) = (fun b => f' b.1) ∧ (fun b : {a // ¬ P a} => f b.1) = (fun b => f' b.1)
      ↔ f = f' := by
    refine ⟨fun ⟨h1, h2⟩ => funext fun a => ?_, fun h => h ▸ ⟨rfl, rfl⟩⟩
    by_cases ha : P a
    · exact congrFun h1 ⟨a, ha⟩
    · exact congrFun h2 ⟨a, ha⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, sortedColEquiv, Equiv.coe_fn_mk]
  by_cases h : f = f'
  · have := hiff.mpr h
    simp [h]
  · have h' : ¬ ((fun b : {a // P a} => f b.1) = (fun b => f' b.1) ∧
        (fun b : {a // ¬ P a} => f b.1) = (fun b => f' b.1)) := fun h'' => h (hiff.mp h'')
    by_cases h1 : (fun b : {a // P a} => f b.1) = (fun b => f' b.1)
    · have h2 : ¬ (fun b : {a // ¬ P a} => f b.1) = (fun b => f' b.1) := fun h2 => h' ⟨h1, h2⟩
      simp [h, h1, h2]
    · simp [h, h1]

end BundleMerges

namespace FrameChain

section BundleLaws

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The range of a bundle merge is carried by the presentation** to an operator commuting with the right
multiplications of the regular frame (Section 15): it is the compressed pattern of the bundle pairs
(`mergeCoord_bundle_range`), which does not depend on the other pairs (`presentLeft_adjoinedTailConst`). -/
theorem bundle_presentReg (hRL : RelLeftOn F G emb lw eI rel (fun t => C.rank (Sum.inr t) = 0))
    (hRM : RelMix F G M rel) (hRC : RelCross F G Pcar emb lw eI rel) (cB : {a // C.RankZero a} → PositionPair F O) :
    ∃ Z : Matrix (Fin k') (Fin k') ℂ,
      (bundleMergeRange F O C.RankZero cB ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresentReg F G M C O Pcar emb lw eI R'' = adjoinedPresentReg F G M C O Pcar emb lw eI R'' * Z ∧
      ∀ v : Matrix (Fin k') Unit ℂ,
        Z * Fine.frobRight (C.compMul R''.ι) v = Fine.frobRight (C.compMul R''.ι) v * Z := by
  obtain ⟨Z, h1, h2⟩ := presentReg_leftM F G M C O Pcar emb lw eI R''
    (presentLeftM_of (presentLeft_adjoinedTailConst F G M C O Pcar emb lw eI rel hRL hRC hRM
      (card_sorted_add C.RankZero).symm (fun jj h => newPoint_rankZero jj h)
      (allPairsValue F O (Fintype.card {a // C.RankZero a}) (cB ∘ (Fintype.equivFin {a // C.RankZero a}).symm))))
  refine ⟨Z, ?_, h2⟩
  have e := mergeCoord_bundle_range F O C.RankZero cB
  unfold bundleMergeRange
  rw [e]
  exact h1

/-- **(C2)'s passage part at the bundle copies** (hCA at `c_B`; Lemma 15.17): a passage `Pp` of the
adjoined frame carrying a passage `cx` along `i_R`, with `cx` natural for the compressed range of the bundle merge,
carries `cx` along the bundle copy `(bundleMerge c_B ⊗ 1)ᴴ i_R`. -/
theorem presentReg_copyPass_bundle (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hRL : RelLeftOn F G emb lw eI rel (fun t => C.rank (Sum.inr t) = 0))
    (hRM : RelMix F G M rel) (hRC : RelCross F G Pcar emb lw eI rel) {Yc : Type} [Fintype Yc] [DecidableEq Yc]
    (cx : Matrix (Yc × Fin k') (Fin k' × Yc) ℂ)
    (Pp : Matrix (Yc × ((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) ×
        Fine.wordTy Yl (newCellWord F G M C lw)))
      (((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw)) × Yc)
      ℂ)
    (hP : MatrixPassNatural cx Pp (adjoinedPresentReg F G M C O Pcar emb lw eI R''))
    (cB : {a // C.RankZero a} → PositionPair F O)
    (hD : MatrixPassNatural cx cx ((adjoinedPresentReg F G M C O Pcar emb lw eI R'')ᴴ *
        (bundleMergeRange F O C.RankZero cB ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresentReg F G M C O Pcar emb lw eI R'')) :
    MatrixPassNatural cx
      (((1 : Matrix Yc Yc ℂ) ⊗ₖ (bundleMerge F O C.RankZero cB ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ) * Pp *
        ((bundleMerge F O C.RankZero cB ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
          (1 : Matrix Yc Yc ℂ)))
      ((bundleMerge F O C.RankZero cB ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ *
        adjoinedPresentReg F G M C O Pcar emb lw eI R'') := by
  have hiso := adjoinedPresentReg_iso F G M C O Pcar emb lw eI R'' hemb
  obtain ⟨Z, h1, -⟩ := bundle_presentReg F G M C O Pcar emb lw eI rel R'' hRL hRM hRC cB
  have hZ : (adjoinedPresentReg F G M C O Pcar emb lw eI R'')ᴴ *
      (bundleMergeRange F O C.RankZero cB ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
      adjoinedPresentReg F G M C O Pcar emb lw eI R'' = Z := by
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hiso, Matrix.one_mul]
  refine copyPass_of_range cx Pp _ _ _ ?_ hP hD ?_
  · rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, bundleMerge_adjoint_mul, ite_eq_left rfl,
      Matrix.one_mul, Matrix.one_kronecker_one]
  · rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, bundleMerge_range, h1, hZ]

/-- **The merged left multiplications of the old reference through the bundle merges** are those through all the
merges: both are the left multiplication beside the pairs. -/
theorem mergedLeft_bundleMerge (a : Matrix (Fin O.k) Unit ℂ) :
    Fine.mergedLeft (bundleMerge F O C.RankZero) (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
        (1 : Matrix ({a // ¬ C.RankZero a} → F.X false × F.X true) ({a // ¬ C.RankZero a} → F.X false × F.X true) ℂ))
      = Fine.mergedLeft (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum)
          (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a) := by
  rw [mergedLeft_mergeCoord F G M C O a]
  have term : ∀ cB : {a // C.RankZero a} → PositionPair F O,
      bundleMerge F O C.RankZero cB * (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
        (1 : Matrix ({a // ¬ C.RankZero a} → F.X false × F.X true) ({a // ¬ C.RankZero a} → F.X false × F.X true)
          ℂ)) * (bundleMerge F O C.RankZero cB)ᴴ =
      ((mergeCoord F O {a // C.RankZero a} (Fintype.equivFin _) cB *
          (mergeCoord F O {a // C.RankZero a} (Fintype.equivFin _) cB)ᴴ *
          (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
            (1 : Matrix ({a // C.RankZero a} → F.X false × F.X true) ({a // C.RankZero a} → F.X false × F.X true)
              ℂ))) ⊗ₖ
        (1 : Matrix ({a // ¬ C.RankZero a} → F.X false × F.X true) ({a // ¬ C.RankZero a} → F.X false × F.X true)
          ℂ)).submatrix (sortedColEquiv C.RankZero (F.X false × F.X true) O.k)
          (sortedColEquiv C.RankZero (F.X false × F.X true) O.k) := by
    intro cB
    rw [bundleMerge_conj, Matrix.mul_assoc (mergeCoord F O {a // C.RankZero a} (Fintype.equivFin _) cB),
      Matrix.mul_assoc (mergeCoord F O {a // C.RankZero a} (Fintype.equivFin _) cB),
      mergeCoord_adjoint_leftAction F G M O {a // C.RankZero a} (Fintype.equivFin _) cB a]
  unfold Fine.mergedLeft
  simp only [term]
  rw [sum_submatrix_eq, mergeSum_kron_one, ← Matrix.sum_mul, mergeCoord_sum, Matrix.one_mul,
    kron_one_sortedCol]

/-- **The bundle copy of the presentation carries every right multiplication of the regular frame to a map commuting
with the left multiplications of the old reference** beside the points of the other pairs and the cell word (hLL at
`c_B`; Lemma 15.17). -/
theorem copy_presentReg_leftLin_bundle (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hRL : RelLeftOn F G emb lw eI rel (fun t => C.rank (Sum.inr t) = 0))
    (hRM : RelMix F G M rel) (hRC : RelCross F G Pcar emb lw eI rel)
    (cB : {a // C.RankZero a} → PositionPair F O) (v : Matrix (Fin k') Unit ℂ) :
    ∃ σ : Matrix ((Fin O.k × ({a // ¬ C.RankZero a} → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw))
        ((Fin O.k × ({a // ¬ C.RankZero a} → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ,
      (bundleMerge F O C.RankZero cB ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
          (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ * adjoinedPresentReg F G M C O Pcar emb lw eI R'' *
          Fine.frobRight (C.compMul R''.ι) v =
        σ * ((bundleMerge F O C.RankZero cB ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
            (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ * adjoinedPresentReg F G M C O Pcar emb lw eI R'') ∧
      ∀ a, ((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
          (1 : Matrix ({a // ¬ C.RankZero a} → F.X false × F.X true) ({a // ¬ C.RankZero a} → F.X false × F.X true)
            ℂ)) ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))
          * σ =
        σ * ((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
          (1 : Matrix ({a // ¬ C.RankZero a} → F.X false × F.X true) ({a // ¬ C.RankZero a} → F.X false × F.X true)
            ℂ)) ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))
          := by
  have hiso := adjoinedPresentReg_iso F G M C O Pcar emb lw eI R'' hemb
  have hLadj : ∀ a : Matrix (Fin O.k) Unit ℂ, ∃ a', (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
      (1 : Matrix ({a // ¬ C.RankZero a} → F.X false × F.X true) ({a // ¬ C.RankZero a} → F.X false × F.X true) ℂ))ᴴ =
      frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a' ⊗ₖ
      (1 : Matrix ({a // ¬ C.RankZero a} → F.X false × F.X true) ({a // ¬ C.RankZero a} → F.X false × F.X true) ℂ) :=
    fun a => ⟨_, by rw [conjTranspose_kronecker, conjTranspose_one,
      ← leftAction_pointAdjoint O.res.specialDaggerFrobenius a]⟩
  have hZ : ∃ Z : Matrix (Fin k') (Fin k') ℂ, ((bundleMerge F O C.RankZero cB * (bundleMerge F O C.RankZero cB)ᴴ) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
      adjoinedPresentReg F G M C O Pcar emb lw eI R'' = adjoinedPresentReg F G M C O Pcar emb lw eI R'' * Z ∧
      Z * Fine.frobRight (C.compMul R''.ι) v = Fine.frobRight (C.compMul R''.ι) v * Z := by
    obtain ⟨Z, h1, h2⟩ := bundle_presentReg F G M C O Pcar emb lw eI rel R'' hRL hRM hRC cB
    exact ⟨Z, by rw [bundleMerge_range]; exact h1, h2 v⟩
  have hΛ : ∀ a, ∃ Λ : Matrix (Fin k') (Fin k') ℂ,
      (Fine.mergedLeft (bundleMerge F O C.RankZero) (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
        (1 : Matrix ({a // ¬ C.RankZero a} → F.X false × F.X true) ({a // ¬ C.RankZero a} → F.X false × F.X true)
          ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresentReg F G M C O Pcar emb lw eI R'' = adjoinedPresentReg F G M C O Pcar emb lw eI R'' * Λ ∧
      Λ * Fine.frobRight (C.compMul R''.ι) v = Fine.frobRight (C.compMul R''.ι) v * Λ := by
    intro a
    obtain ⟨Λ, h1, h2⟩ := mergedLeft_presentReg F G M C O Pcar emb lw eI R'' a
    exact ⟨Λ, by rw [mergedLeft_bundleMerge]; exact h1, h2 v⟩
  obtain ⟨σ, hσ1, hσ2⟩ := Fine.copy_carried_leftLin_idx (fun a => frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
      (1 : Matrix ({a // ¬ C.RankZero a} → F.X false × F.X true) ({a // ¬ C.RankZero a} → F.X false × F.X true) ℂ))
    hLadj (adjoinedPresentReg F G M C O Pcar emb lw eI R'') hiso (bundleMerge F O C.RankZero)
    (bundleMerge_adjoint_mul F O C.RankZero) (Fine.frobRight (C.compMul R''.ι) v) cB hZ hΛ
  refine ⟨σ, ?_, hσ2⟩
  rw [conjTranspose_kronecker, conjTranspose_one]
  exact hσ1

end BundleLaws

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
