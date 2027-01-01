module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPassage

/-!
# The passage of the regular frame through a carrier, presented over the old regular frame (Section 15)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a
bundle, and its embedding respects the passage of `X^c`; the passage of `X^c` through this object
uses its passage through
`A` and then through `T`), Lemma 13.19 (the passage of the frame through a carrier is the cable over the frame
word; the cable passes every code diagram; over the old word it is the passage of the old frame).

For a family `F` of COPY codes on two sorts, new codes `G` with mixed crossings `M`, coordinates `C` of the family of
both, an opening `O` of `F`, a resolution `R''` of the regular frame, and a carrier `W` of the family of both whose
old codes pass it as a carrier `V` of `F`:

* `presentOld`: the presentation of the regular frame over the old regular frame beside the word of the new codes,
  `(ιᴴ ⊗ 1)` after the old points put first, on the regular frame of the resolution;
* `carrierPass_presentOld`: **through `presentOld`, the compressed passage of the regular frame through `W` is the
  compressed passage of the old frame through `V`, then the new codes letter by letter**
  (`cable_oldNew_natural`: the cable over the frame word with the old points first; `compPass_natural_iota_adjoint`:
  the compression to the regular part);
* `adjoinedPresentReg_eq`: **the presentation `i_R` on the regular part factors through `presentOld`**: the
  regrouping of the pairs and the isometries of the new codes beside the old regular frame, after `presentOld`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

namespace FrameChain

section PresentPass

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) (W : (F.toFrob.sum G M).Carrier Y)

/-- The cable of a carrier of the sum over a word of new letters, read in the new codes. -/
theorem cable_map_inr_block : ∀ (ts : List τ) (a b : (F.toFrob.sum G M).word (ts.map Sum.inr)),
    passageBlock (W.cable (ts.map Sum.inr)) a b =
      passageBlock (listSrc (G := G) (fun t => W.pass (Sum.inr t)) ts) (wordMapInr F G M ts a)
        (wordMapInr F G M ts b)
  | [], _, _ => by
    ext y z
    rfl
  | t :: ts, ⟨a, a'⟩, ⟨b, b'⟩ => by
    show passageBlock (W.pass (Sum.inr t)) a b * passageBlock (W.cable (ts.map Sum.inr)) a' b' =
      passageBlock (W.pass (Sum.inr t)) a b *
        passageBlock (listSrc (G := G) (fun t => W.pass (Sum.inr t)) ts) (wordMapInr F G M ts a')
          (wordMapInr F G M ts b')
    rw [cable_map_inr_block ts a' b']

/-- The cable over a word, read on the coordinates of an equal word. -/
theorem cable_cast_block {w w' : List (Bool ⊕ τ)} (h : w = w') (a b : (F.toFrob.sum G M).word w) :
    passageBlock (W.cable w) a b =
      passageBlock (W.cable w') (Equiv.cast (congrArg (F.toFrob.sum G M).word h) a)
        (Equiv.cast (congrArg (F.toFrob.sum G M).word h) b) := by
  subst h
  rfl

variable {V W} in
/-- **The cable over the frame word with the old points first is the old frame, then the new codes**, on the tuples
of the opening beside the coordinates of the new word in the new codes. -/
theorem cable_oldNew_natural (hW : ∀ s, W.pass (Sum.inl s) = V.pass s) :
    MatrixPassNatural (W.cable (oldWord τ O.sort ++ newWord F G M C))
      (successiveCablePassage (F.framePassage V O.sort)
        (listSrc (G := G) (fun t => W.pass (Sum.inr t)) (newSorts F G M C)))
      (ofEquiv (oldNewEquiv F G M C O)) := by
  refine matrixPassNatural_ofEquiv _ fun a b => ?_
  rw [FrobCodeFamily.Carrier.cable_append]
  show _ = passageBlock (W.cable (oldWord τ O.sort))
      ((wordAppend (fun x => ((F.toFrob.sum G M).code x).H) (oldWord τ O.sort) (newWord F G M C)) a).1
      ((wordAppend (fun x => ((F.toFrob.sum G M).code x).H) (oldWord τ O.sort) (newWord F G M C)) b).1 *
    passageBlock (W.cable (newWord F G M C))
      ((wordAppend (fun x => ((F.toFrob.sum G M).code x).H) (oldWord τ O.sort) (newWord F G M C)) a).2
      ((wordAppend (fun x => ((F.toFrob.sum G M).code x).H) (oldWord τ O.sort) (newWord F G M C)) b).2
  rw [cable_oldWord F G M V W hW O.sort, cable_cast_block F G M W (newWord_eq_map F G M C),
    cable_map_inr_block F G M W]
  rfl

/-- **The compressed passage of the old frame is natural for the adjoint of the coordinates** of the regular part. -/
theorem compPass_natural_iota_adjoint :
    MatrixPassNatural (F.framePassage V O.sort) (F.compPass V O.sort O.res.ι) O.res.ιᴴ := by
  unfold MatrixPassNatural CodeFamily.compPass
  have hreg := F.framePassage_regular V O.sort
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, O.res.range, Matrix.mul_assoc, hreg,
    ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← O.res.range, ← Matrix.mul_assoc, O.res.iso, Matrix.one_mul]

/-- **The presentation of the regular frame over the old regular frame beside the word of the new codes**:
`(ιᴴ ⊗ 1)` after the tuples of the opening beside the new word, after the old points put first, on the regular frame
of a resolution. -/
def presentOld {k' : ℕ} (R'' : C.FrameResolution k') : Matrix (Fin O.k × G.word (newSorts F G M C)) (Fin k') ℂ :=
  (O.res.ιᴴ ⊗ₖ (1 : Matrix (G.word (newSorts F G M C)) (G.word (newSorts F G M C)) ℂ)) *
    (ofEquiv (oldNewEquiv F G M C O) * (mat (framePermDiag F G M C O) * Jw F G M C R''))

variable {V W} in
/-- **The passage of the regular frame through a carrier, presented over the old regular frame**
(Lemmas 13.19 and 15.17): through `presentOld`, the compressed passage of the regular frame through
a carrier of the family of
both is the compressed passage of the old frame, then the new codes letter by letter. -/
theorem carrierPass_presentOld {k' : ℕ} (R'' : C.FrameResolution k') (hW : ∀ s, W.pass (Sum.inl s) = V.pass s) :
    MatrixPassNatural (R''.carrierPass W)
      (successiveCablePassage (F.compPass V O.sort O.res.ι)
        (listSrc (G := G) (fun t => W.pass (Sum.inr t)) (newSorts F G M C)))
      (presentOld F G M C O R'') := by
  have hJ : MatrixPassNatural (R''.carrierPass W) (C.framePass W) R''.ι := by
    unfold MatrixPassNatural FrobCodeFamily.Coords.FrameResolution.carrierPass passCompress
    have h := R''.framePass_range W
    unfold MatrixPassNatural at h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← h,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, R''.iso, Matrix.mul_one]
  have hP : MatrixPassNatural (C.framePass W) (W.cable (oldWord τ O.sort ++ newWord F G M C))
      (mat (framePermDiag F G M C O)) :=
    W.cable_natural (mat_isDiagram (framePermDiag F G M C O))
  exact ((compPass_natural_iota_adjoint F O V).kronecker (MatrixPassNatural.one _)).mul
    ((cable_oldNew_natural F G M C O hW).mul (hP.mul hJ))

variable {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The coordinates of the old regular frame beside the regrouped pairs and the cell word**, the pairs numbered
by the new points. -/
abbrev presentRegroupEquiv :
    Fin O.k × ((Fin (newSorts F G M C).length → F.X false × F.X true) × Fine.wordTy Yl (newCellWord F G M C lw)) ≃
      (Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw) :=
  ((Equiv.refl (Fin O.k)).prodCongr (((newPlaces F G M C).arrowCongr
      (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
    (Equiv.prodAssoc _ _ _).symm

/-- **The presentation on the regular part factors through the old regular frame beside the new word** (Section 15):
`i_R` is the regrouping of the pairs and the isometries of the new codes, beside the old regular frame, after
`presentOld`. -/
theorem adjoinedPresentReg_eq {k' : ℕ} (R'' : C.FrameResolution k') :
    adjoinedPresentReg F G M C O Pcar emb lw eI R'' =
      (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
          (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) *
        presentOld F G M C O R'').submatrix (presentRegroupEquiv F G M C O lw).symm id := by
  have h1 : ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI =
      ((O.res.ι ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)
          ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresentProd F G M C O Pcar emb lw eI := by
    have e : ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) =
      ((O.res.ι ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)
          ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)).submatrix
          id ((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)) := by
      ext ⟨a, w⟩ ⟨b, w'⟩
      rfl
    rw [e]
    exact Matrix.submatrix_mul_equiv _ _ _ _ _
  have h2 : ((O.res.ι ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)
          ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        ofEquiv (((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
          (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
          (Equiv.prodAssoc _ _ _).symm) =
      (O.res.ιᴴ ⊗ₖ
        (1 : Matrix ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
            Fine.wordTy Yl (newCellWord F G M C lw))
          ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
            Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)).submatrix
        (presentRegroupEquiv F G M C O lw).symm id := by
    ext ⟨⟨a, f⟩, w⟩ ⟨t, g, w'⟩
    simp only [Matrix.mul_apply, ofEquiv_apply, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    have e : (presentRegroupEquiv F G M C O lw).symm ((a, f), w) =
        (a, (((newPlaces F G M C).arrowCongr (Equiv.refl (F.X false × F.X true))).symm f, w)) := rfl
    rw [Matrix.submatrix_apply, e]
    show _ = star (O.res.ι t a) * (1 : Matrix ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
      Fine.wordTy Yl (newCellWord F G M C lw)) ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
      Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)
        (((newPlaces F G M C).arrowCongr (Equiv.refl (F.X false × F.X true))).symm f, w) (g, w')
    rw [Matrix.one_apply]
    obtain ⟨f, rfl⟩ := ((newPlaces F G M C).arrowCongr (Equiv.refl (F.X false × F.X true))).surjective f
    rw [Equiv.symm_apply_apply]
    simp only [(Equiv.injective _).eq_iff]
    by_cases hw : w = w' <;> by_cases hf : g = f <;> simp [hw, hf, eq_comm]
  have h3 : (O.res.ιᴴ ⊗ₖ
        (1 : Matrix ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
            Fine.wordTy Yl (newCellWord F G M C lw))
          ((Fin (newSorts F G M C).length → F.X false × F.X true) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        ((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
          (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
          (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) *
        (O.res.ιᴴ ⊗ₖ (1 : Matrix (G.word (newSorts F G M C)) (G.word (newSorts F G M C)) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have h0 : adjoinedPresentProd F G M C O Pcar emb lw eI =
      ofEquiv (((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
          (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
          (Equiv.prodAssoc _ _ _).symm) *
        (((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
          (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) *
        (ofEquiv (oldNewEquiv F G M C O) * mat (framePermDiag F G M C O))) := by
    unfold adjoinedPresentProd
    simp only [Matrix.mul_assoc]
  have hR : adjoinedPresentReg F G M C O Pcar emb lw eI R'' =
      ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI * Jw F G M C R'' := rfl
  rw [hR, h1, h0, presentOld]
  simp only [Matrix.mul_assoc]
  have hs : ∀ {X X' Z₁ Z₂ : Type} [Fintype Z₁] (e : X' ≃ X) (P : Matrix X Z₁ ℂ) (Q : Matrix Z₁ Z₂ ℂ),
      P.submatrix e id * Q = (P * Q).submatrix e id := by
    intro X X' Z₁ Z₂ _ e P Q
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [← Matrix.mul_assoc _ (ofEquiv _), h2, hs, ← Matrix.mul_assoc (O.res.ιᴴ ⊗ₖ _), h3, Matrix.mul_assoc]

end PresentPass

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
