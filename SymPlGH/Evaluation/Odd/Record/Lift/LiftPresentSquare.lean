module

public import SymPlGH.Evaluation.Odd.Record.CableRuleTransport
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws
public import SymPlGH.Evaluation.Odd.Fine.LiftComposite
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedCableNatural

/-!
# The square of a lift cable carried back through the presentation (Section 15)

Lemma 15.16 (in the proof, an `A`-bimodule projection on `F_A(T)` is a `K'`-bimodule projection of this realisation,
the lemma applies, and transporting back through the two free presentations gives the identity over `A`).

* `present_iso_of`, `FrameChain.adjoinedPresentReg_kron_iso`: **the presentation `i_R = Ωᴴ i ι` on the regular part is
  an isometry**, beside every identity;
* `presentW_iso`, `present_compress_assoc`: the presentation beside the second word, `ι = i_R ⊗ 1_W`, is an isometry
  and carries a map intertwined by `i_R ⊗ 1_W`, read on the regrouped coordinates;
* `liftPresent_natural`: **naturality carried back through the presentation**: a cable carrying `1 ⊗ ι` to
  `(ι ⊗ 1) F`, natural for `J′` with `J′ ι = ι J`, gives `F` natural for `J`;
* `FrameChain.adjoinedLift_present_natural`: the same at the compression `J′` of the lift of a full-power
  representative (`adjoinedCompress_intertwine`), which is `pairsCompressAssoc` of the lift
  (`FrameChain.pairsCompressAssoc_adjoinedLift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

/-- **The presentation on the regular part is an isometry**: for `iᴴ i = P`, `P ι = ι`, `Ω Ωᴴ i ι = i ι` and
`ιᴴ ι = 1`, `(Ωᴴ i ι)ᴴ (Ωᴴ i ι) = 1`. -/
theorem present_iso_of {H A K K₂ : Type} [Fintype H] [Fintype A] [Fintype K] [Fintype K₂] [DecidableEq K]
    (i : Matrix A H ℂ) (P : Matrix H H ℂ) (ι : Matrix H K ℂ) (Ω : Matrix A K₂ ℂ) (hiP : iᴴ * i = P)
    (hPι : P * ι = ι) (hΩi : Ω * Ωᴴ * (i * ι) = i * ι) (hι : ιᴴ * ι = 1) :
    (Ωᴴ * i * ι)ᴴ * (Ωᴴ * i * ι) = 1 := by
  calc (Ωᴴ * i * ι)ᴴ * (Ωᴴ * i * ι) = (i * ι)ᴴ * (Ω * Ωᴴ * (i * ι)) := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = ιᴴ * (iᴴ * i) * ι := by rw [hΩi]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hiP, Matrix.mul_assoc, hPι, hι]

section Present

variable {K T W X A : Type} [Fintype K] [DecidableEq K] [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

/-- **The presentation beside the second word is an isometry** when the presentation beside it is. -/
theorem presentW_iso (i : Matrix (K × T) A ℂ)
    (hi : (i ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (i ⊗ₖ (1 : Matrix W W ℂ)) = 1) :
    (presentW (W := W) i)ᴴ * presentW (W := W) i = 1 := by
  unfold presentW
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hi, Matrix.submatrix_id_id]

/-- **The presentation beside the second word carries a map intertwined by the presentation**, read on the regrouped
coordinates. -/
theorem present_compress_assoc (i : Matrix (K × T) A ℂ) {Jc : Matrix ((K × T) × W) ((K × T) × W) ℂ}
    {Jp : Matrix (A × W) (A × W) ℂ}
    (h : Jc * (i ⊗ₖ (1 : Matrix W W ℂ)) = (i ⊗ₖ (1 : Matrix W W ℂ)) * Jp) :
    Jc.submatrix (Equiv.prodAssoc K T W).symm (Equiv.prodAssoc K T W).symm * presentW (W := W) i =
      presentW (W := W) i * Jp := by
  unfold presentW
  calc Jc.submatrix (Equiv.prodAssoc K T W).symm (Equiv.prodAssoc K T W).symm *
        (i ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc K T W).symm id
      = (Jc * (i ⊗ₖ (1 : Matrix W W ℂ))).submatrix (Equiv.prodAssoc K T W).symm id :=
        Matrix.submatrix_mul_equiv _ _ _ _ _
    _ = ((i ⊗ₖ (1 : Matrix W W ℂ)) * Jp).submatrix (Equiv.prodAssoc K T W).symm id := by rw [h]
    _ = (i ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc K T W).symm id * Jp :=
        (Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id).trans (by rw [Matrix.submatrix_id_id])

/-- **Naturality carried back through the presentation** (Lemma 15.16; transporting back through the two free
presentations): if the cable `OldU` carries `1 ⊗ ι` to `(ι ⊗ 1) F`, is natural for `J′`, and `J′ ι = ι J` with
`ιᴴ ι = 1`, then `F` is natural for `J`. -/
theorem liftPresent_natural {S Sx : Type} [Fintype S] [DecidableEq S] [Fintype Sx] [DecidableEq Sx]
    (ι : Matrix S Sx ℂ) {OldU : Matrix (S × X) (X × S) ℂ} {F : Matrix (Sx × X) (X × Sx) ℂ}
    {J' : Matrix S S ℂ} {J : Matrix Sx Sx ℂ} (hι : ιᴴ * ι = 1)
    (hU : OldU * ((1 : Matrix X X ℂ) ⊗ₖ ι) = (ι ⊗ₖ (1 : Matrix X X ℂ)) * F) (hJ : J' * ι = ι * J)
    (hsq : OldU * ((1 : Matrix X X ℂ) ⊗ₖ J') = (J' ⊗ₖ (1 : Matrix X X ℂ)) * OldU) :
    F * ((1 : Matrix X X ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix X X ℂ)) * F := by
  refine matrix_natural_transport (σs := (1 : Matrix X X ℂ) ⊗ₖ ι) (σt := ι ⊗ₖ (1 : Matrix X X ℂ)) ?_ hU ?_ ?_ hsq
  · rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hι, Matrix.one_mul, one_kronecker_one]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, hJ, Matrix.one_mul]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, hJ, Matrix.one_mul]

end Present

namespace FrameChain

section Square

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y]
  {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The presentation on the regular part is an isometry beside every identity** (Section 15). -/
theorem adjoinedPresentReg_kron_iso (hemb : ∀ t, (emb t)ᴴ * emb t = 1) :
    (adjoinedPresentReg F G M C O Pcar emb lw eI R'' ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
      (adjoinedPresentReg F G M C O Pcar emb lw eI R'' ⊗ₖ (1 : Matrix Y Y ℂ)) = 1 := by
  have hiP : (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
      (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) =
      frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    exact congrArg (fun X => X ⊗ₖ (1 : Matrix Y Y ℂ)) (adjoinedPresent_iso F G M C O Pcar emb lw eI hemb)
  have hPι : (frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix Y Y ℂ)) * (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
      R''.ι ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
    exact congrArg (fun X => X ⊗ₖ (1 : Matrix Y Y ℂ)) (wordProj_mul_Jw F G M C R'')
  have hΩΩ : ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ)) * ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ))ᴴ = ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum *
        (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hDι : frameDiagMat C (oldRegDiag F G M C O) * R''.ι = R''.ι := oldRegDiag_mul_Jw F G M C O R''
  have hΩi := presentFrame_oldReg_kron F G M C O Pcar emb lw eI (Y := Y)
  have hΩi' : ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ)) * ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ))ᴴ * ((presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) * (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [hΩΩ, ← Matrix.mul_assoc, hΩi, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hDι]
  have hι : (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, R''.iso, Matrix.one_mul,
      one_kronecker_one]
  have hiR : adjoinedPresentReg F G M C O Pcar emb lw eI R'' ⊗ₖ (1 : Matrix Y Y ℂ) =
      ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ))ᴴ * (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    simp only [conjTranspose_kronecker, conjTranspose_one]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rfl
  rw [hiR]
  exact present_iso_of _ _ _ _ hiP hPι hΩi' hι

/-- **The compression `J′` of the lift is the compression of the frame with the pairs**, read on the tensor of the
two words. -/
theorem pairsCompressAssoc_adjoinedLift (Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ) :
    pairsCompressAssoc F O (Σ t, C.X (Sum.inr t)) C.newEnum (adjoinedLift F G M C O Pcar emb lw eI Gm) =
      (adjoinedCompress F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ Y).symm
        (Equiv.prodAssoc _ _ Y).symm :=
  rfl

/-- **The square of a lift cable carried back through the presentation** (Section 15): if the cable `OldU` carries
`1 ⊗ ι` to `(ι ⊗ 1) F` for `ι = i_R ⊗ 1_Y`, and is natural for the compression `J′` of the lift of a full-power
representative `Gm` with restriction `Jp`, then `F` is natural for `Jp`. -/
theorem adjoinedLift_present_natural (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    {c : Matrix (Y × C.frameCode.H) (C.frameCode.H × Y) ℂ} {Jp : Matrix (Fin k' × Y) (Fin k' × Y) ℂ}
    {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ} (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm)
    {X : Type} [Fintype X] [DecidableEq X]
    {OldU : Matrix (((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) ×
        (Fine.wordTy Yl (newCellWord F G M C lw) × Y)) × X)
      (X × ((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) ×
        (Fine.wordTy Yl (newCellWord F G M C lw) × Y))) ℂ}
    {Fm : Matrix ((Fin k' × Y) × X) (X × (Fin k' × Y)) ℂ}
    (hU : OldU * ((1 : Matrix X X ℂ) ⊗ₖ presentW (W := Y) (adjoinedPresentReg F G M C O Pcar emb lw eI R'')) =
      (presentW (W := Y) (adjoinedPresentReg F G M C O Pcar emb lw eI R'') ⊗ₖ (1 : Matrix X X ℂ)) * Fm)
    (hsq : OldU * ((1 : Matrix X X ℂ) ⊗ₖ
        pairsCompressAssoc F O (Σ t, C.X (Sum.inr t)) C.newEnum (adjoinedLift F G M C O Pcar emb lw eI Gm)) =
      (pairsCompressAssoc F O (Σ t, C.X (Sum.inr t)) C.newEnum (adjoinedLift F G M C O Pcar emb lw eI Gm) ⊗ₖ
        (1 : Matrix X X ℂ)) * OldU) :
    Fm * ((1 : Matrix X X ℂ) ⊗ₖ Jp) = (Jp ⊗ₖ (1 : Matrix X X ℂ)) * Fm :=
  liftPresent_natural _ (presentW_iso _ (adjoinedPresentReg_kron_iso F G M C O Pcar emb lw eI R'' hemb)) hU
    (by
      rw [pairsCompressAssoc_adjoinedLift]
      exact present_compress_assoc _ (adjoinedCompress_intertwine F G M C O Pcar emb lw eI R'' hemb hG))
    hsq

end Square

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
