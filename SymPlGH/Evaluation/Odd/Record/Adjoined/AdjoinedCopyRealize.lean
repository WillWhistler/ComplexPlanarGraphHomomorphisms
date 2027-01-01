module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRealize

/-!
# The realization along the chain through a copy of the presentation (Section 15)

Lemmas 13.19 and 15.17.

* `passBeside`, `passBeside_natural`, `passBeside_adjoint_natural`: a passage beside a strand, reassociated, natural
  for the merges and their adjoints when the passage is;
* `copy_mergedSum`: at one copy the merged copies of a map are the map (orthogonal isometric merges);
* `copy_realize`: **a copy `(m_c ⊗ 1)ᴴ i` of a presentation carrying `Rf` to the merged copies of `f` passed back
  through `Π′` carries `Rf` to `f` passed back through `Π`**;
* `cellWordPass_adjoint_merge`, `adjoinedPresentCopy_realizeMat`: at the presentation over the adjoined frame, the
  realization of `f` along the chain through the copy `i_c` is `f` passed back through the cell word, the same `f` at
  every copy (C3 at the copy).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

section CopyRealize

variable {W K Kc Z Y : Type} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K] [Fintype Kc] [DecidableEq Kc]
  [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]

/-- A passage beside a strand, reassociated: `(Π ⊗ 1)` read on `W × (K × Z) ← (K × W) × Z`. -/
abbrev passBeside (Pi : Matrix (W × K) (K × W) ℂ) (Z : Type) [Fintype Z] [DecidableEq Z] :
    Matrix (W × (K × Z)) ((K × W) × Z) ℂ :=
  (Pi ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc W K Z).symm id

/-- **A matrix of the frames beside the strand passes the passage beside it**: from `Π′ᴴ (1 ⊗ m) = (m ⊗ 1) Πᴴ`. -/
theorem passBeside_adjoint_natural (Pi' : Matrix (W × Kc) (Kc × W) ℂ) (Pi : Matrix (W × K) (K × W) ℂ)
    (m : Matrix Kc K ℂ) (h : Pi'ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ m) = (m ⊗ₖ (1 : Matrix W W ℂ)) * Piᴴ) :
    (passBeside Pi' Z)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Z Z ℂ))) =
      ((m ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Z Z ℂ)) * (passBeside Pi Z)ᴴ := by
  ext ⟨⟨a, w⟩, z⟩ ⟨w', ⟨k, z'⟩⟩
  have e := congrFun (congrFun h (a, w)) (w', k)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id] at e ⊢
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, apply_ite star, star_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e ⊢
  by_cases hz : z = z'
  · subst hz
    simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
    exact e
  · simp [hz, Ne.symm hz]

/-- **The passage beside the strand passes a matrix of the frames**: from `Π′ (m ⊗ 1) = (1 ⊗ m) Π`. -/
theorem passBeside_natural (Pi' : Matrix (W × Kc) (Kc × W) ℂ) (Pi : Matrix (W × K) (K × W) ℂ)
    (m : Matrix Kc K ℂ) (h : Pi' * (m ⊗ₖ (1 : Matrix W W ℂ)) = ((1 : Matrix W W ℂ) ⊗ₖ m) * Pi) :
    passBeside Pi' Z * ((m ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Z Z ℂ))) * passBeside Pi Z := by
  ext ⟨w, ⟨a, z⟩⟩ ⟨⟨k, w'⟩, z'⟩
  have e := congrFun (congrFun h (w, a)) (k, w')
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id] at e ⊢
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at e ⊢
  by_cases hz : z = z'
  · subst hz
    simp only [↓reduceIte]
    exact e
  · simp [hz]

/-- **The merged copies of a map, at one copy**: `(m_c ⊗ 1)ᴴ Σ_c' (m_c' ⊗ 1) f (m_c' ⊗ 1)ᴴ = f (m_c ⊗ 1)ᴴ` for
merges with orthogonal isometric ranges. -/
theorem copy_mergedSum {ι : Type} [Fintype ι] [DecidableEq ι] (mm : ι → Matrix Kc K ℂ) (c : ι)
    (horth : ∀ c', (mm c)ᴴ * mm c' = if c = c' then 1 else 0) (f : Matrix (K × Z) (K × Y) ℂ) :
    (mm c ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * ∑ c', (mm c' ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (mm c' ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ =
      f * (mm c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
  rw [Matrix.mul_sum]
  have term : ∀ c', (mm c ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * ((mm c' ⊗ₖ (1 : Matrix Z Z ℂ)) * f *
      (mm c' ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) = if c = c' then f * (mm c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ else 0 := by
    intro c'
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, horth c']
    split_ifs with hc
    · subst hc
      rw [Matrix.one_kronecker_one, Matrix.one_mul]
    · rw [Matrix.zero_kronecker, Matrix.zero_mul, Matrix.zero_mul]
  simp only [term, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The realization through the presentation, at one copy** (Lemma 15.17; C3 per copy): if `i`
carries `Rf` to the merged copies of `f` passed back through `Π′`, and `Π′` is natural for the merge `m_c` with the
passage `Π` of the old frame, then the copy `(m_c ⊗ 1)ᴴ i` carries `Rf` to `f` passed back through `Π`. -/
theorem copy_realize {ι K' : Type} [Fintype ι] [DecidableEq ι] [Fintype K'] [DecidableEq K']
    (Pi' : Matrix (W × Kc) (Kc × W) ℂ) (Pi : Matrix (W × K) (K × W) ℂ) (mm : ι → Matrix Kc K ℂ) (c : ι)
    (i : Matrix (Kc × W) K' ℂ) (Rf : Matrix (K' × Z) (K' × Y) ℂ) (f : Matrix (K × Z) (K × Y) ℂ)
    (h1 : Pi' * (mm c ⊗ₖ (1 : Matrix W W ℂ)) = ((1 : Matrix W W ℂ) ⊗ₖ mm c) * Pi)
    (h2 : Pi'ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ mm c) = (mm c ⊗ₖ (1 : Matrix W W ℂ)) * Piᴴ)
    (horth : ∀ c', (mm c)ᴴ * mm c' = if c = c' then 1 else 0)
    (hC3 : (i ⊗ₖ (1 : Matrix Z Z ℂ)) * Rf = (passBeside Pi' Z)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ
      ∑ c', (mm c' ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (mm c' ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) * passBeside Pi' Y *
        (i ⊗ₖ (1 : Matrix Y Y ℂ))) :
    (((mm c ⊗ₖ (1 : Matrix W W ℂ))ᴴ * i) ⊗ₖ (1 : Matrix Z Z ℂ)) * Rf =
      (passBeside Pi Z)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ f) * passBeside Pi Y *
        (((mm c ⊗ₖ (1 : Matrix W W ℂ))ᴴ * i) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have ha := congrArg conjTranspose (passBeside_natural (Z := Z) Pi' Pi (mm c) h1)
  have hc := congrArg conjTranspose (passBeside_adjoint_natural (Z := Y) Pi' Pi (mm c) h2)
  rw [conjTranspose_mul, conjTranspose_mul] at ha hc
  rw [conjTranspose_conjTranspose] at hc
  rw [conjTranspose_conjTranspose] at hc
  have hk : ∀ {A B C D' : Type} [Fintype B] [Fintype D'] [DecidableEq D'] (X₁ : Matrix A B ℂ) (X₂ : Matrix B C ℂ),
      (X₁ * X₂) ⊗ₖ (1 : Matrix D' D' ℂ) = (X₁ ⊗ₖ (1 : Matrix D' D' ℂ)) * (X₂ ⊗ₖ (1 : Matrix D' D' ℂ)) := by
    intros
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hW : ∀ {A B C : Type} [Fintype B] (X₁ : Matrix A B ℂ) (X₂ : Matrix B C ℂ),
      (1 : Matrix W W ℂ) ⊗ₖ (X₁ * X₂) = ((1 : Matrix W W ℂ) ⊗ₖ X₁) * ((1 : Matrix W W ℂ) ⊗ₖ X₂) := by
    intros
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [hk, Matrix.mul_assoc, hC3]
  calc ((mm c ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * ((passBeside Pi' Z)ᴴ *
        ((1 : Matrix W W ℂ) ⊗ₖ ∑ c', (mm c' ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (mm c' ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) *
        passBeside Pi' Y * (i ⊗ₖ (1 : Matrix Y Y ℂ)))
      = (passBeside Pi Z)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ ((mm c ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ *
          ∑ c', (mm c' ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (mm c' ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ)) *
          passBeside Pi' Y * (i ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [show (mm c ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Z Z ℂ) =
            ((mm c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ by
              rw [conjTranspose_kronecker _ (1 : Matrix Z Z ℂ), conjTranspose_one],
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, hW]
        simp only [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
    _ = (passBeside Pi Z)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ f) * (((1 : Matrix W W ℂ) ⊗ₖ
          (mm c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) * passBeside Pi' Y) * (i ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [copy_mergedSum mm c horth f, hW]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [show (1 : Matrix W W ℂ) ⊗ₖ (mm c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ =
          ((1 : Matrix W W ℂ) ⊗ₖ (mm c ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ by
            rw [conjTranspose_kronecker (1 : Matrix W W ℂ), conjTranspose_one], hc, hk]
        simp only [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]

end CopyRealize

section Cell

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The passage of the cell word is natural for the merges, backwards**: `Π′ᴴ (1 ⊗ m_c) = (m_c ⊗ 1) Πᴴ`. -/
theorem cellWordPass_adjoint_merge (c : (Σ t, C.X (Sum.inr t)) → PositionPair F O) :
    (cellWordPass F G M C O Pcar lw)ᴴ *
        ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
          mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c) =
      (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        (F.compPass (Fine.wordCar Pcar (newCellWord F G M C lw)) O.sort O.res.ι)ᴴ := by
  have hco := (compPass_old_unitary F O (Fine.wordCar Pcar (newCellWord F G M C lw))).2
  calc (cellWordPass F G M C O Pcar lw)ᴴ *
        ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
          mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c)
      = (cellWordPass F G M C O Pcar lw)ᴴ *
        (((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
          mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c) *
          F.compPass (Fine.wordCar Pcar (newCellWord F G M C lw)) O.sort O.res.ι) *
          (F.compPass (Fine.wordCar Pcar (newCellWord F G M C lw)) O.sort O.res.ι)ᴴ := by
        simp only [Matrix.mul_assoc, hco, Matrix.mul_one]
    _ = _ := by
        rw [← cellWordPass_merge, ← Matrix.mul_assoc, cellWordPass_iso, Matrix.one_mul]

variable {F G M C O Pcar emb lw eI} {k' : ℕ} {R'' : C.FrameResolution k'}

/-- **The realization along the chain through the copy `i_c = (m_c ⊗ 1)ᴴ i_R` of the presentation** (C3 at the copy,
Lemma 15.17): `(i_c ⊗ 1) realize f = (Πᴴ ⊗ 1)(1 ⊗ f)(Π ⊗ 1)(i_c ⊗ 1)`, `Π` the passage of the old regular
frame through the carrier of the cell word: the same `f` at every copy. -/
theorem adjoinedPresentCopy_realizeMat (h : PresentRight F G M C O Pcar emb lw eI R'') {Y Z : Type} [Fintype Y]
    [DecidableEq Y] [Fintype Z] [DecidableEq Z] {f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ}
    (hf : LeftLin (F.compMulOf O.sort O.res.ι) f) (c : (Σ t, C.X (Sum.inr t)) → PositionPair F O) :
    (((mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ *
        adjoinedPresentReg F G M C O Pcar emb lw eI R'') ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (frameChainOf F G M C O R'').realizeMat f =
      (passBeside (F.compPass (Fine.wordCar Pcar (newCellWord F G M C lw)) O.sort O.res.ι) Z)ᴴ *
        ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ f) *
        passBeside (F.compPass (Fine.wordCar Pcar (newCellWord F G M C lw)) O.sort O.res.ι) Y *
        (((mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ *
          adjoinedPresentReg F G M C O Pcar emb lw eI R'') ⊗ₖ (1 : Matrix Y Y ℂ)) :=
  copy_realize (cellWordPass F G M C O Pcar lw) _ (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum) c _ _ f
    (cellWordPass_merge F G M C O Pcar lw c) (cellWordPass_adjoint_merge F G M C O Pcar lw c)
    (fun c' => mergeCoord_adjoint_mul F O _ _ c c') (adjoinedPresentReg_realizeMat h hf)

end Cell

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
