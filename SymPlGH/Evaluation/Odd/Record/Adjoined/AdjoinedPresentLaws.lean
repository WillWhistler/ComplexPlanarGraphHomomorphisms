module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresent
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws
public import SymPlGH.Evaluation.Odd.Codes.FrobSlotExchange
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameHead
public import SymPlGH.Evaluation.Odd.Record.FullPowerRep

/-!
# The presentation over the adjoined frame: unitarity and the projection rule (Section 15)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a
bundle; an `A`-bimodule projection on `F_A(T)` is a `K'`-bimodule projection of this realisation,
extended by zero on its
ambient word through the isometric inclusion), Lemma 13.19 (the coordinate rule: the code diagrams read as
COPY with literal crossings; the full slotwise product of the frame word).

For the presentation `i` of the frame word over the old slots with one pair for each new point:

* `i` is an isometry onto the codes: `iᴴ i` is the identity of the frame word in the code diagrams, and `i` absorbs it
  (`adjoinedPresent_iso`, `adjoinedPresent_wordProj`). The permutation diagram of the places is unitary on the codes
  (`mat_framePermDiag_iso`), the passages of the pairs and the regrouping are unitary (`slotPairsPass_unitary`,
  `regroupMat_iso`), and the isometries of the new codes give an isometry of the new word (`listEmb_iso`).
* A diagram of a word read as a diagonal indicator is a map of left modules of the slotwise product
  (`wordMul_comp_of_read_dInd`); on the frame word it is the self-adjoint left multiplication of the full product by
  its value at the unit (`frameDiagMat_eq_leftMulM`, `frameDiagMat_conjTranspose`).
* The regular projection `ι′ ι′ᴴ ⊗ 1` of the old slots of the adjoined frame is carried by `i` to the regular
  projection of the old points of the frame word (`adjoinedPresent_oldReg`; `oldRegDiag`, read as the indicator of the
  points whose old points are regular), which fixes the regular part (`oldRegDiag_mul_Jw`).
* For a full-power representative `G` of a projection `J`, the lift `i G iᴴ` (`adjoinedLift`) commutes with
  `ι′ ι′ᴴ ⊗ 1` (`adjoinedLift_comm_iota`). For `G` self-adjoint its compression `J′ = (ι′ᴴ ⊗ 1)(i G iᴴ)(ι′ ⊗ 1)`
  (`adjoinedCompress`) is a self-adjoint idempotent commuting with `i_R i_Rᴴ ⊗ 1`, and its compression by `i_R` is `J`
  (`adjoinedCompress_spec`, by the algebra of `compress_presentation`). For every full-power representative, `J′`
  intertwines `i_R ⊗ 1` with `J` (`adjoinedCompress_intertwine`, `compress_presentation_intertwine`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_adj ofEquiv_trans ofEquiv_refl)
open SymPlGH.Record.Direct (copyProduct)
open scoped Matrix Kronecker

section Isometries

private theorem ofEquiv_adj_mul {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] (e : X ≃ Z) :
    (ofEquiv e)ᴴ * ofEquiv e = 1 := by
  rw [ofEquiv_adj, ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]

private theorem ofEquiv_mul_adj {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] (e : X ≃ Z) :
    ofEquiv e * (ofEquiv e)ᴴ = 1 := by
  rw [ofEquiv_adj, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]

private theorem isometry_mul {X Z W : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype W]
    [DecidableEq W] {A : Matrix X Z ℂ} {B : Matrix Z W ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]

private theorem isometry_mul_left {X Z W : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype W] [DecidableEq W] {A : Matrix X Z ℂ} (hA : Aᴴ * A = 1) (B : Matrix Z W ℂ) :
    (A * B)ᴴ * (A * B) = Bᴴ * B := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul]

private theorem isometry_kronecker {X Z X' Z' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype X'] [DecidableEq X'] [Fintype Z'] [DecidableEq Z'] {A : Matrix X Z ℂ} {B : Matrix X' Z' ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA, hB, one_kronecker_one]

end Isometries

/-! ### The permutation diagram of the places is unitary -/

namespace FrameChain

section PermUnitary

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F)

/-- The frame permutation followed by its adjoint is the identity. -/
theorem framePermDiag_comp_adjoint :
    framePermDiag F G M C O ≫ (Diag.monoidalDagger (F.toFrob.sum G M)).adjoint (framePermDiag F G M C O) = 𝟙 _ :=
  C.read_injective _ _ (by
    rw [C.read_comp, C.read_adjoint, C.read_id, framePermDiag, C.read_permDiag]
    exact ofEquiv_adj_mul _)

/-- The adjoint of the frame permutation followed by the permutation is the identity. -/
theorem adjoint_comp_framePermDiag :
    (Diag.monoidalDagger (F.toFrob.sum G M)).adjoint (framePermDiag F G M C O) ≫ framePermDiag F G M C O = 𝟙 _ :=
  C.read_injective _ _ (by
    rw [C.read_comp, C.read_adjoint, C.read_id, framePermDiag, C.read_permDiag]
    exact ofEquiv_mul_adj _)

/-- **The permutation diagram of the places is an isometry onto the codes**: `Pᴴ P` is the identity of the frame word
in the code diagrams. -/
theorem mat_framePermDiag_iso :
    (mat (framePermDiag F G M C O))ᴴ * mat (framePermDiag F G M C O) = (F.toFrob.sum G M).wordProj C.frameWord := by
  have h := congrArg mat (framePermDiag_comp_adjoint F G M C O)
  rw [mat_comp, mat_adjoint] at h
  exact h

/-- The matrix of the frame permutation times its adjoint is the word projection of the old word followed by the new
word. -/
theorem mat_framePermDiag_coiso :
    mat (framePermDiag F G M C O) * (mat (framePermDiag F G M C O))ᴴ =
      (F.toFrob.sum G M).wordProj (oldWord τ O.sort ++ newWord F G M C) := by
  have h := congrArg mat (adjoint_comp_framePermDiag F G M C O)
  rw [mat_comp, mat_adjoint] at h
  exact h

/-- The matrix of the frame permutation absorbs the word projection of the frame word. -/
theorem mat_framePermDiag_wordProj :
    mat (framePermDiag F G M C O) * (F.toFrob.sum G M).wordProj C.frameWord = mat (framePermDiag F G M C O) :=
  (F.toFrob.sum G M).mul_wordProj (mat_isDiagram _)

/-- The coordinates of a resolution of the regular frame lie in the codes. -/
theorem wordProj_mul_Jw {k' : ℕ} (R'' : C.FrameResolution k') :
    (F.toFrob.sum G M).wordProj C.frameWord * Jw F G M C R'' = Jw F G M C R'' := by
  calc (F.toFrob.sum G M).wordProj C.frameWord * Jw F G M C R''
      = (F.toFrob.sum G M).wordProj C.frameWord * (Jw F G M C R'' * (Jw F G M C R'')ᴴ) * Jw F G M C R'' := by
        rw [Matrix.mul_assoc _ (Jw F G M C R'' * _), Matrix.mul_assoc (Jw F G M C R''), Jw_iso, Matrix.mul_one]
    _ = Jw F G M C R'' * (Jw F G M C R'')ᴴ * Jw F G M C R'' := by
        rw [Jw_range, (F.toFrob.sum G M).wordProj_mul (mat_isDiagram _)]
    _ = Jw F G M C R'' := by rw [Matrix.mul_assoc, Jw_iso, Matrix.mul_one]

end PermUnitary

end FrameChain

/-! ### The passages of the pairs and the regrouping are unitary -/

section RegroupUnitary

variable {F : CodeFamily Bool}

/-- The passage of a carrier through one slot pair is unitary. -/
theorem slotPairPass_unitary {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) :
    (slotPairPass Pc)ᴴ * slotPairPass Pc = 1 ∧ slotPairPass Pc * (slotPairPass Pc)ᴴ = 1 :=
  successiveCablePassage_unitary _ _ (Pc.unitary false).1 (Pc.unitary false).2 (Pc.unitary true).1
    (Pc.unitary true).2

/-- The passage of no pairs is the identity of the carrier, read on the swapped coordinates. -/
theorem slotPairsPass_zero {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) :
    slotPairsPass Pc 0 = ofEquiv (Equiv.prodComm (Fin 0 → F.X false × F.X true) Y) := by
  ext ⟨y, f⟩ ⟨f', y'⟩
  have hf : f = f' := Subsingleton.elim _ _
  subst hf
  simp only [slotPairsPass, Matrix.of_apply, SymPlGH.OrderedCoordinateMatrix.ofEquiv_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Prod.mk.injEq, and_true]

/-- The passage of a carrier through `n` slot pairs is unitary. -/
theorem slotPairsPass_unitary {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) : ∀ n : ℕ,
    (slotPairsPass Pc n)ᴴ * slotPairsPass Pc n = 1 ∧ slotPairsPass Pc n * (slotPairsPass Pc n)ᴴ = 1
  | 0 => by
    rw [slotPairsPass_zero]
    exact ⟨ofEquiv_adj_mul _, ofEquiv_mul_adj _⟩
  | n + 1 => by
    have h := successiveCablePassage_unitary _ _ (slotPairPass_unitary Pc).1 (slotPairPass_unitary Pc).2
      (slotPairsPass_unitary Pc n).1 (slotPairsPass_unitary Pc n).2
    have e : slotPairsPass Pc (n + 1) = (successiveCablePassage (slotPairPass Pc) (slotPairsPass Pc n)).submatrix
        ((Equiv.refl Y).prodCongr (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm)
        ((Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm.prodCongr (Equiv.refl Y)) := rfl
    rw [e, conjTranspose_submatrix]
    constructor
    · rw [submatrix_mul_equiv, h.1, submatrix_one_equiv]
    · rw [submatrix_mul_equiv, h.2, submatrix_one_equiv]

variable {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {τ : Type} (I : τ → Type) [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (lw : τ → Word L)
  (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The regrouping is an isometry.** -/
theorem regroupMat_iso : ∀ ts : List τ, (regroupMat Pcar I lw eI ts)ᴴ * regroupMat Pcar I lw eI ts = 1
  | [] => by
    change ((Matrix.of fun _ _ => (1 : ℂ) : Matrix ((Fin 0 → F.X false × F.X true) × Unit) Unit ℂ))ᴴ *
      (Matrix.of fun _ _ => (1 : ℂ) : Matrix ((Fin 0 → F.X false × F.X true) × Unit) Unit ℂ) =
        (1 : Matrix Unit Unit ℂ)
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
    simp
  | t :: ts => by
    have hB : ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ
        ((slotPairsPass (Fine.wordCar Pcar (lw t)) ts.length)ᴴ ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts)) (Fine.wordTy Yl (regroupWord lw ts)) ℂ)))ᴴ *
        ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ
        ((slotPairsPass (Fine.wordCar Pcar (lw t)) ts.length)ᴴ ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts)) (Fine.wordTy Yl (regroupWord lw ts)) ℂ))) = 1 := by
      refine isometry_kronecker (by rw [conjTranspose_one, Matrix.one_mul]) (isometry_kronecker ?_
        (by rw [conjTranspose_one, Matrix.one_mul]))
      rw [conjTranspose_conjTranspose]
      exact (slotPairsPass_unitary _ ts.length).2
    exact isometry_mul (isometry_mul (isometry_mul (ofEquiv_adj_mul _) hB) (ofEquiv_adj_mul _))
      (isometry_kronecker (ofEquiv_adj_mul _) (regroupMat_iso ts))

end RegroupUnitary

/-! ### The presentation is an isometry onto the codes -/

namespace FrameChain

section PresentIso

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

variable {G} in
/-- The Kronecker product of isometries of the new codes is an isometry. -/
theorem listEmb_iso {emb : ∀ t, Matrix (I t) (G.code t).H ℂ} (hemb : ∀ t, (emb t)ᴴ * emb t = 1) :
    ∀ ts : List τ, (listEmb emb ts)ᴴ * listEmb emb ts = 1
  | [] => by
    change ((Matrix.of fun _ _ => (1 : ℂ) : Matrix Unit Unit ℂ))ᴴ *
      (Matrix.of fun _ _ => (1 : ℂ) : Matrix Unit Unit ℂ) = (1 : Matrix Unit Unit ℂ)
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply]
  | t :: ts => isometry_kronecker (hemb t) (listEmb_iso hemb ts)

/-- **The presentation in product form is an isometry onto the codes**: `iᴴ i` is the identity of the frame word in
the code diagrams. -/
theorem adjoinedPresentProd_iso (hemb : ∀ t, (emb t)ᴴ * emb t = 1) :
    (adjoinedPresentProd F G M C O Pcar emb lw eI)ᴴ * adjoinedPresentProd F G M C O Pcar emb lw eI =
      (F.toFrob.sum G M).wordProj C.frameWord := by
  have hK := isometry_kronecker (A := (1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ))
    (by rw [conjTranspose_one, Matrix.one_mul])
    (isometry_mul (regroupMat_iso Pcar I lw eI (newSorts F G M C)) (listEmb_iso hemb (newSorts F G M C)))
  unfold adjoinedPresentProd
  refine (isometry_mul_left ?_ _).trans (mat_framePermDiag_iso F G M C O)
  exact isometry_mul (isometry_mul (ofEquiv_adj_mul _) hK) (ofEquiv_adj_mul _)

/-- The adjoined presentation is its product form read through the identification of the tuples of the adjoined sorts.
-/
theorem adjoinedPresent_eq : adjoinedPresent F G M C O Pcar emb lw eI =
    (adjoinedPresentProd F G M C O Pcar emb lw eI).submatrix
      ((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)) id := rfl

/-- **The presentation is an isometry onto the codes.** -/
theorem adjoinedPresent_iso (hemb : ∀ t, (emb t)ᴴ * emb t = 1) :
    (adjoinedPresent F G M C O Pcar emb lw eI)ᴴ * adjoinedPresent F G M C O Pcar emb lw eI =
      (F.toFrob.sum G M).wordProj C.frameWord := by
  rw [adjoinedPresent_eq, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  exact adjoinedPresentProd_iso F G M C O Pcar emb lw eI hemb

/-- The product form of the adjoined presentation absorbs the word projection of the frame word. -/
theorem adjoinedPresentProd_wordProj :
    adjoinedPresentProd F G M C O Pcar emb lw eI * (F.toFrob.sum G M).wordProj C.frameWord =
      adjoinedPresentProd F G M C O Pcar emb lw eI := by
  unfold adjoinedPresentProd
  rw [Matrix.mul_assoc _ (mat (framePermDiag F G M C O)), mat_framePermDiag_wordProj]

/-- **The presentation absorbs the identity of the frame word.** -/
theorem adjoinedPresent_wordProj :
    adjoinedPresent F G M C O Pcar emb lw eI * (F.toFrob.sum G M).wordProj C.frameWord =
      adjoinedPresent F G M C O Pcar emb lw eI := by
  ext x y
  have h := congrFun (congrFun (adjoinedPresentProd_wordProj F G M C O Pcar emb lw eI)
    (Prod.map (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum) id x)) y
  rw [Matrix.mul_apply] at h
  simpa only [adjoinedPresent, Matrix.mul_apply, Matrix.submatrix_apply, id] using h

end PresentIso

end FrameChain

/-! ### The projection rule over the adjoined frame, as algebra -/

section Algebra

variable {H A K K₂ : Type} [Fintype H] [Fintype A] [Fintype K] [Fintype K₂]

/-- **The compression of a representative intertwines the presentation on the regular part**: for `iᴴ i = P`,
`P ι = ι`, `Ω Ωᴴ i ι = i ι`, `ιᴴ ι = 1` and `G` commuting with `ι ιᴴ` with compression `J`, the compression
`J′ = Ωᴴ i G iᴴ Ω` satisfies `J′ i_R = i_R J` for `i_R = Ωᴴ i ι`; no self-adjointness is used. -/
theorem compress_presentation_intertwine [DecidableEq K] (i : Matrix A H ℂ) (P : Matrix H H ℂ) (ι : Matrix H K ℂ)
    (Ω : Matrix A K₂ ℂ) (G : Matrix H H ℂ) (J : Matrix K K ℂ) (hiP : iᴴ * i = P) (hPι : P * ι = ι)
    (hΩi : Ω * Ωᴴ * (i * ι) = i * ι) (hι : ιᴴ * ι = 1) (proj : ι * ιᴴ * G = G * (ι * ιᴴ))
    (restrict : ιᴴ * G * ι = J) :
    Ωᴴ * i * G * iᴴ * Ω * (Ωᴴ * i * ι) = Ωᴴ * i * ι * J := by
  have hGι : G * ι = ι * J := by
    calc G * ι = G * (ι * ιᴴ) * ι := by rw [Matrix.mul_assoc G, Matrix.mul_assoc ι, hι, Matrix.mul_one]
      _ = ι * J := by rw [← proj, ← restrict]; simp only [Matrix.mul_assoc]
  calc Ωᴴ * i * G * iᴴ * Ω * (Ωᴴ * i * ι) = Ωᴴ * i * G * iᴴ * (Ω * Ωᴴ * (i * ι)) := by
        simp only [Matrix.mul_assoc]
    _ = Ωᴴ * i * (G * (P * ι)) := by rw [hΩi, ← hiP]; simp only [Matrix.mul_assoc]
    _ = Ωᴴ * i * ι * J := by rw [hPι, hGι]; simp only [Matrix.mul_assoc]

end Algebra

/-! ### Diagrams read as diagonal indicators are left multiplications of the full product -/

section ReadDiagonal

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-- **A diagram read as a diagonal indicator is a map of left modules of the slotwise product**: multiplying, then
applying it, is applying it to the first factor, then multiplying. -/
theorem wordMul_comp_of_read_dInd {w : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w⟩) (p : wordOf C.X w → Prop)
    [DecidablePred p] (hf : C.read w w f = dInd p) : F.wordMul w ≫ f = (f ⊗ₘ 𝟙 (⟨w⟩ : F.Diag)) ≫ F.wordMul w :=
  C.read_injective _ _ (by
    have h1 : C.read (w ++ w) w ((f ⊗ₘ 𝟙 (⟨w⟩ : F.Diag)) ≫ F.wordMul w) =
        C.read (w ++ w) w (F.wordMul w) * C.read (w ++ w) (w ++ w) (f ⊗ₘ 𝟙 (⟨w⟩ : F.Diag)) := C.read_comp _ _
    rw [h1, C.read_comp, hf, C.read_kron, hf, C.read_id, C.read_wordMul,
      submatrix_mul_equiv, copyProduct_mul_dInd_kronecker_one]
    ext z v
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id])

/-- The left multiplication by a column is its left action. -/
theorem leftMulM_col {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) (a : Matrix X Unit ℂ) :
    leftMulM m (fun g => a g ()) = frobeniusLeftAction m a := by
  ext i j
  rw [frobeniusLeftAction_apply]
  rfl

/-- The matrix of a diagram of the frame word, on the coordinates of the frame code. -/
abbrev frameDiagMat (f : (⟨C.frameWord⟩ : F.Diag) ⟶ ⟨C.frameWord⟩) : Matrix C.frameCode.H C.frameCode.H ℂ := mat f

/-- **A diagram of the frame word read as a diagonal indicator commutes with the full product.** -/
theorem frameDiagMat_intertwines {f : (⟨C.frameWord⟩ : F.Diag) ⟶ ⟨C.frameWord⟩} {p : wordOf C.X C.frameWord → Prop}
    [DecidablePred p] (hf : C.read C.frameWord C.frameWord f = dInd p) :
    IntertwinesRightProduct C.fullMul (frameDiagMat C f) := by
  have h := congrArg mat (wordMul_comp_of_read_dInd C f p hf)
  rw [mat_comp, mat_comp] at h
  have habs : mat (F.wordMul C.frameWord) * wordKron (mat f) (1 : Matrix (F.word C.frameWord) (F.word C.frameWord) ℂ) =
      mat (F.wordMul C.frameWord) * wordKron (mat f) (F.wordProj C.frameWord) := by
    conv_lhs => rw [← F.mul_wordProj (mat_isDiagram (F.wordMul C.frameWord)), F.wordProj_append,
      Matrix.mul_assoc, wordKron_mul, Matrix.mul_one, F.wordProj_mul (mat_isDiagram f)]
  show mat f * wordPairMul (mat (F.wordMul C.frameWord)) =
    wordPairMul (mat (F.wordMul C.frameWord)) * (mat f ⊗ₖ (1 : Matrix (F.word C.frameWord) (F.word C.frameWord) ℂ))
  rw [wordPairMul_mul_kronecker, habs]
  have h' : mat (F.wordMul C.frameWord) * wordKron (mat f) (F.wordProj C.frameWord) =
      mat f * mat (F.wordMul C.frameWord) := h.symm
  rw [h']
  ext z v
  simp only [wordPairMul, Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- **A diagram of the frame word read as a diagonal indicator is the left multiplication by its value at the unit**
of the full product. -/
theorem frameDiagMat_eq_leftMulM {f : (⟨C.frameWord⟩ : F.Diag) ⟶ ⟨C.frameWord⟩} {p : wordOf C.X C.frameWord → Prop}
    [DecidablePred p] (hf : C.read C.frameWord C.frameWord f = dInd p) :
    frameDiagMat C f = leftMulM C.fullMul (fun g => (frameDiagMat C f * C.fullUnit) g ()) := by
  have e : frameDiagMat C f = frobeniusLeftAction C.fullMul (frameDiagMat C f * C.fullUnit) :=
    IntertwinesRightProduct.eq_leftAction C.fullMul_laws.leftUnit (F.mul_wordProj (mat_isDiagram f))
      (frameDiagMat_intertwines C hf)
  rw [leftMulM_col]
  exact e

/-- **A diagram of the frame word read as a diagonal indicator is self-adjoint.** -/
theorem frameDiagMat_conjTranspose {f : (⟨C.frameWord⟩ : F.Diag) ⟶ ⟨C.frameWord⟩} {p : wordOf C.X C.frameWord → Prop}
    [DecidablePred p] (hf : C.read C.frameWord C.frameWord f = dInd p) : (frameDiagMat C f)ᴴ = frameDiagMat C f := by
  have h : (Diag.monoidalDagger F).adjoint f = f :=
    C.read_injective _ _ (by rw [C.read_adjoint, hf, dInd_conjTranspose])
  have h' := congrArg mat h
  rw [mat_adjoint] at h'
  exact h'

/-- The identity of the frame word is the left multiplication by the unit of the full product. -/
theorem wordProj_eq_leftMulM :
    (F.wordProj C.frameWord : Matrix C.frameCode.H C.frameCode.H ℂ) =
      leftMulM C.fullMul (fun g => C.fullUnit g ()) := by
  rw [leftMulM_col]
  exact C.fullMul_laws.leftUnit.symm

end ReadDiagonal

/-! ### The regular projection of the old points -/

namespace FrameChain

section OldRegular

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F)

/-- The regular projection of the old word beside the identity of the new word. -/
def oldNewProj : (⟨oldWord τ O.sort ++ newWord F G M C⟩ : (F.toFrob.sum G M).Diag) ⟶
    ⟨oldWord τ O.sort ++ newWord F G M C⟩ :=
  (F.toFrob.sum G M).injProj (oldWord τ O.sort) ⊗ₘ 𝟙 (⟨newWord F G M C⟩ : (F.toFrob.sum G M).Diag)

/-- **The regular projection of the old points of the frame word**: the permutation diagram putting the old points
first, the regular projection of the old word beside the identity of the new word, and back. -/
def oldRegDiag : (⟨C.frameWord⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨C.frameWord⟩ :=
  framePermDiag F G M C O ≫ oldNewProj F G M C O ≫
    (Diag.monoidalDagger (F.toFrob.sum G M)).adjoint (framePermDiag F G M C O)

/-- The points of the frame word whose old points, at the slots of the opening, are regular. -/
abbrev OldRegular (x : wordOf C.X C.frameWord) : Prop :=
  Regular C.X (oldWord τ O.sort) (wordAppend C.X (oldWord τ O.sort) (newWord F G M C)
    (permEquiv C.X C.frameWord (oldWord τ O.sort ++ newWord F G M C) (placesOld F G M C O).symm
      (placesOld_symm_get F G M C O) x)).1

/-- The reading of the old-and-new projection is the diagonal indicator of the regular points of the old part. -/
theorem read_oldNewProj :
    C.read (oldWord τ O.sort ++ newWord F G M C) (oldWord τ O.sort ++ newWord F G M C) (oldNewProj F G M C O) =
      dInd fun x => Regular C.X (oldWord τ O.sort) (wordAppend C.X (oldWord τ O.sort) (newWord F G M C) x).1 := by
  have h := C.read_kron ((F.toFrob.sum G M).injProj (oldWord τ O.sort))
    (𝟙 (⟨newWord F G M C⟩ : (F.toFrob.sum G M).Diag))
  rw [C.read_injProj, C.read_id, dInd_kronecker_one, submatrix_dInd] at h
  exact h

/-- The reading of the old regular diagonal is the diagonal indicator of the old regular points. -/
theorem read_oldRegDiag :
    C.read C.frameWord C.frameWord (oldRegDiag F G M C O) = dInd (OldRegular F G M C O) := by
  rw [oldRegDiag, C.read_comp, C.read_comp, C.read_adjoint, read_oldNewProj, framePermDiag, C.read_permDiag,
    ofEquiv_adj]
  exact ofEquiv_symm_mul_dInd_mul _ _

/-- **The regular points of the frame word have regular old points.** -/
theorem injProj_comp_oldRegDiag :
    (F.toFrob.sum G M).injProj C.frameWord ≫ oldRegDiag F G M C O = (F.toFrob.sum G M).injProj C.frameWord :=
  C.read_injective _ _ (by
    rw [C.read_comp, read_oldRegDiag, C.read_injProj, dInd_mul_dInd]
    refine dInd_congr fun x => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hr := (regular_permEquiv C.X C.frameWord (oldWord τ O.sort ++ newWord F G M C) (placesOld F G M C O).symm
      (placesOld_symm_get F G M C O) x).mpr h
    refine ((regular_append_iff C.X (oldWord τ O.sort) (newWord F G M C) (fun s hs hs' => ?_) _).mp hr).1
    exact newWord_disjoint F G M C O s hs' hs)

end OldRegular

end FrameChain


/-! ### The old regular projection through the presentation -/

namespace FrameChain

section Intertwine

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- The old regular projection on the split coordinates is, on the codes, the regular projection of the old word
beside the identity of the new word. -/
theorem oldNewEquiv_regular :
    (ofEquiv (oldNewEquiv F G M C O))ᴴ * ((F.regularProjectionOn O.sort ⊗ₖ
      (1 : Matrix (G.word (newSorts F G M C)) (G.word (newSorts F G M C)) ℂ)) * ofEquiv (oldNewEquiv F G M C O)) *
      (F.toFrob.sum G M).wordProj (oldWord τ O.sort ++ newWord F G M C) = mat (oldNewProj F G M C O) := by
  have hR : (F.regularProjectionOn O.sort).submatrix (tupWord F G M O.sort) (tupWord F G M O.sort) =
      mat ((F.toFrob.sum G M).injProj (oldWord τ O.sort)) := by
    rw [← injProj_tup F G M O, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  have hQ : (ofEquiv (oldNewEquiv F G M C O))ᴴ * ((F.regularProjectionOn O.sort ⊗ₖ
      (1 : Matrix (G.word (newSorts F G M C)) (G.word (newSorts F G M C)) ℂ)) * ofEquiv (oldNewEquiv F G M C O)) =
      (mat ((F.toFrob.sum G M).injProj (oldWord τ O.sort)) ⊗ₖ
        (1 : Matrix ((F.toFrob.sum G M).word (newWord F G M C))
          ((F.toFrob.sum G M).word (newWord F G M C)) ℂ)).submatrix
        (wordAppend (fun x => ((F.toFrob.sum G M).code x).H) (oldWord τ O.sort) (newWord F G M C))
        (wordAppend (fun x => ((F.toFrob.sum G M).code x).H) (oldWord τ O.sort) (newWord F G M C)) := by
    rw [ofEquiv_adj, SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv, SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul,
      Equiv.symm_symm, ← hR]
    ext x y
    simp only [Matrix.submatrix_apply, id, oldNewEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
      Matrix.kroneckerMap_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [hQ, (F.toFrob.sum G M).wordProj_append, wordKron, submatrix_mul_equiv, ← mul_kronecker_mul,
    (F.toFrob.sum G M).mul_wordProj (mat_isDiagram _), Matrix.one_mul]
  rfl

/-- Conjugated by the old-and-new identification, the regular projection on the old sorts followed
    by the frame permutation equals the frame permutation followed by the old regular diagonal. -/
theorem oldNewEquiv_regular_perm :
    (ofEquiv (oldNewEquiv F G M C O))ᴴ * ((F.regularProjectionOn O.sort ⊗ₖ
      (1 : Matrix (G.word (newSorts F G M C)) (G.word (newSorts F G M C)) ℂ)) * ofEquiv (oldNewEquiv F G M C O)) *
      mat (framePermDiag F G M C O) = mat (framePermDiag F G M C O) * mat (oldRegDiag F G M C O) := by
  have hD : mat (oldRegDiag F G M C O) =
      (mat (framePermDiag F G M C O))ᴴ * mat (oldNewProj F G M C O) * mat (framePermDiag F G M C O) := by
    rw [oldRegDiag, mat_comp, mat_comp, mat_adjoint]
  have hR1 : mat (framePermDiag F G M C O) * mat (oldRegDiag F G M C O) =
      mat (oldNewProj F G M C O) * mat (framePermDiag F G M C O) := by
    rw [hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mat_framePermDiag_coiso,
      (F.toFrob.sum G M).wordProj_mul (mat_isDiagram _)]
  rw [hR1, ← oldNewEquiv_regular F G M C O, Matrix.mul_assoc _ ((F.toFrob.sum G M).wordProj _),
    (F.toFrob.sum G M).wordProj_mul (mat_isDiagram _)]

/-- The reindexing of the tuples of the old slots, the points of the pairs and the cell word of the new points. -/
abbrev presentReindex : F.Tup O.sort × ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
      Fine.wordTy Yl (newCellWord F G M C lw)) ≃
    (F.Tup O.sort × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw) :=
  ((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
      (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
      (Equiv.prodAssoc _ _ _).symm

/-- The regular projection on the old sorts beside the pairs and the cell word passes through the reindexing of the
presentation. -/
theorem presentReindex_regular :
    ((F.regularProjectionOn O.sort ⊗ₖ
      (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)).submatrix id
      (presentReindex F G M C O lw) =
    (F.regularProjectionOn O.sort ⊗ₖ
      (1 : Matrix ((Fin (newSorts F G M C).length → F.X false × F.X true) × Fine.wordTy Yl (newCellWord F G M C lw))
        ((Fin (newSorts F G M C).length → F.X false × F.X true) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)).submatrix
      (presentReindex F G M C O lw).symm id := by
  ext ⟨⟨a, b⟩, w⟩ ⟨a', f, w'⟩
  simp only [Matrix.submatrix_apply, id, presentReindex, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply, Equiv.prodAssoc_symm_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, Equiv.symm_apply_eq]
  by_cases hb : b = ((newPlaces F G M C).arrowCongr (Equiv.refl (F.X false × F.X true))) f <;>
    by_cases hw : w = w' <;> simp [hb, hw]

/-- **The presentation in product form carries the regular projection of the old slots to the regular projection of
the old points.** -/
theorem adjoinedPresentProd_oldReg :
    ((F.regularProjectionOn O.sort ⊗ₖ
      (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
      adjoinedPresentProd F G M C O Pcar emb lw eI =
    adjoinedPresentProd F G M C O Pcar emb lw eI * mat (oldRegDiag F G M C O) := by
  have hK : ∀ N : Matrix (F.Tup O.sort × G.word (newSorts F G M C)) ((F.toFrob.sum G M).word C.frameWord) ℂ,
      @Eq (Matrix (F.Tup O.sort × ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
        Fine.wordTy Yl (newCellWord F G M C lw))) ((F.toFrob.sum G M).word C.frameWord) ℂ)
      ((F.regularProjectionOn O.sort ⊗ₖ
        (1 : Matrix ((Fin (newSorts F G M C).length → F.X false × F.X true) × Fine.wordTy Yl (newCellWord F G M C lw))
          ((Fin (newSorts F G M C).length → F.X false × F.X true) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        (((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
          (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) * N))
      (((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
          (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) *
        ((F.regularProjectionOn O.sort ⊗ₖ
          (1 : Matrix (G.word (newSorts F G M C)) (G.word (newSorts F G M C)) ℂ)) * N)) := fun N => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hE : @Eq (Matrix (F.Tup O.sort × G.word (newSorts F G M C)) ((F.toFrob.sum G M).word C.frameWord) ℂ)
      ((F.regularProjectionOn O.sort ⊗ₖ
        (1 : Matrix (G.word (newSorts F G M C)) (G.word (newSorts F G M C)) ℂ)) *
        (ofEquiv (oldNewEquiv F G M C O) * mat (framePermDiag F G M C O)))
      (ofEquiv (oldNewEquiv F G M C O) * (mat (framePermDiag F G M C O) * mat (oldRegDiag F G M C O))) := by
    rw [← oldNewEquiv_regular_perm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ofEquiv_adj, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl, Matrix.one_mul]
  unfold adjoinedPresentProd
  change _ * (ofEquiv (presentReindex F G M C O lw) * _ * _ * _) =
    ofEquiv (presentReindex F G M C O lw) * _ * _ * _ * _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (ofEquiv (presentReindex F G M C O lw)), SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv,
    presentReindex_regular, ← SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul, Matrix.mul_assoc, hK, hE]

/-- **The presentation carries the regular projection of the old slots of the adjoined frame to the regular
projection of the old points** (Lemma 15.17: the old slots of `K′` are the old slots of the frame word). -/
theorem adjoinedPresent_oldReg :
    ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
      adjoinedPresent F G M C O Pcar emb lw eI =
    adjoinedPresent F G M C O Pcar emb lw eI * mat (oldRegDiag F G M C O) := by
  rw [adjoinedIota_range, adjoinedPresent_eq]
  have hk : ((F.regularProjectionOn O.sort ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)
      ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)).submatrix (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t))
          C.newEnum)
      (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) =
      ((F.regularProjectionOn O.sort ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)
      ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)).submatrix
      ((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _))
      ((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)) := by
    ext ⟨x, u⟩ ⟨y, v⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  rw [hk, submatrix_mul_equiv, adjoinedPresentProd_oldReg]
  ext x y
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- The regular points of the frame word have regular old points: the old regular projection fixes the coordinates
of a resolution. -/
theorem oldRegDiag_mul_Jw {k' : ℕ} (R'' : C.FrameResolution k') :
    mat (oldRegDiag F G M C O) * Jw F G M C R'' = Jw F G M C R'' := by
  have h := congrArg mat (injProj_comp_oldRegDiag F G M C O)
  rw [mat_comp] at h
  calc mat (oldRegDiag F G M C O) * Jw F G M C R''
      = mat (oldRegDiag F G M C O) * (Jw F G M C R'' * (Jw F G M C R'')ᴴ) * Jw F G M C R'' := by
        rw [Matrix.mul_assoc _ (Jw F G M C R'' * _), Matrix.mul_assoc (Jw F G M C R''), Jw_iso, Matrix.mul_one]
    _ = Jw F G M C R'' * (Jw F G M C R'')ᴴ * Jw F G M C R'' := by rw [Jw_range, frameP, h]
    _ = Jw F G M C R'' := by rw [Matrix.mul_assoc, Jw_iso, Matrix.mul_one]

end Intertwine

end FrameChain


/-! ### The projection rule over the adjoined frame: the lift and its compression -/

namespace FrameChain

section Rule

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The presentation `i` on the coordinates of the frame code.** -/
abbrev presentFrame : Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ×
    Fine.wordTy Yl (newCellWord F G M C lw)) C.frameCode.H ℂ :=
  adjoinedPresent F G M C O Pcar emb lw eI

/-- **The lift `(i ⊗ 1) G (i ⊗ 1)ᴴ` of a map of the frame code beside `Y` to the adjoined frame.** -/
def adjoinedLift (Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ) :
    Matrix ((F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ×
      Fine.wordTy Yl (newCellWord F G M C lw)) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ×
      Fine.wordTy Yl (newCellWord F G M C lw)) × Y) ℂ :=
  (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm *
    (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ

/-- **The compression `J′ = (ι′ᴴ ⊗ 1)(i G iᴴ)(ι′ ⊗ 1)` of the lift** to the regular coordinates of the old slots and
all the points of the pairs. -/
def adjoinedCompress (Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ) :
    Matrix (((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw)) × Y)
      (((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw)) × Y)
      ℂ :=
  ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ ⊗ₖ
      (1 : Matrix Y Y ℂ)) * adjoinedLift F G M C O Pcar emb lw eI Gm *
    ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ))

variable {k' : ℕ} (R'' : C.FrameResolution k') {c : Matrix (Y × C.frameCode.H) (C.frameCode.H × Y) ℂ}
  {Jp : Matrix (Fin k' × Y) (Fin k' × Y) ℂ} {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ}

/-- A full-power representative commutes with the regular projection of the old points. -/
theorem oldReg_comm_rep (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm) :
    (frameDiagMat C (oldRegDiag F G M C O) ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm =
      Gm * (frameDiagMat C (oldRegDiag F G M C O) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [frameDiagMat_eq_leftMulM C (read_oldRegDiag F G M C O)]
  exact hG.left _

/-- A full-power representative commutes with the identity of the frame word in the code diagrams. -/
theorem frameProj_comm_rep (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm) :
    (frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm = Gm * (frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [show frameDiagMat C (𝟙 _) = leftMulM C.fullMul (fun g => C.fullUnit g ()) from wordProj_eq_leftMulM C]
  exact hG.left _

/-- The presentation carries the regular projection of the old slots of the adjoined frame to the regular
projection of the old points, beside `Y`. -/
theorem presentFrame_oldReg_kron :
    (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ)) * (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) =
    (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (frameDiagMat C (oldRegDiag F G M C O) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
  exact congrArg (fun X => X ⊗ₖ (1 : Matrix Y Y ℂ)) (adjoinedPresent_oldReg F G M C O Pcar emb lw eI)

/-- **(b) The lift of a full-power representative commutes with the regular projection of the old slots of the
adjoined frame** (Lemma 15.17: the old regular unit of `K′` acts on `A` as the regular projection of the old points). -/
theorem adjoinedLift_comm_iota (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm) :
    (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ)) * adjoinedLift F G M C O Pcar emb lw eI Gm =
    adjoinedLift F G M C O Pcar emb lw eI Gm *
      (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ)) := by
  have h1 := presentFrame_oldReg_kron F G M C O Pcar emb lw eI (Y := Y)
  have hDh : (frameDiagMat C (oldRegDiag F G M C O) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ =
      frameDiagMat C (oldRegDiag F G M C O) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [conjTranspose_kronecker, frameDiagMat_conjTranspose C (read_oldRegDiag F G M C O), conjTranspose_one]
  have hΩh : (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * (adjoinedIota F O (Σ t, C.X (Sum.inr t))
      C.newEnum)ᴴ) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ))ᴴ = (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum *
        (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_one, conjTranspose_one]
  have h2 := congrArg conjTranspose h1
  rw [conjTranspose_mul, conjTranspose_mul, hΩh, hDh] at h2
  have h3 := oldReg_comm_rep F G M C O R'' hG
  unfold adjoinedLift
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc _ (frameDiagMat C (oldRegDiag F G M C O) ⊗ₖ _), h3,
    Matrix.mul_assoc, Matrix.mul_assoc, ← h2]
  simp only [Matrix.mul_assoc]

end Rule

end FrameChain


namespace FrameChain

section RuleC

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y]
  {k' : ℕ} (R'' : C.FrameResolution k') {c : Matrix (Y × C.frameCode.H) (C.frameCode.H × Y) ℂ}
  {Jp : Matrix (Fin k' × Y) (Fin k' × Y) ℂ} {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ}

/-- **(c′) The compression `J′` of the lift intertwines the presentation on the regular part with `J`**,
`J′ (i_R ⊗ 1) = (i_R ⊗ 1) J` (Lemma 15.17: an `A`-bimodule map is the restriction of its `K′`-realisation, for every
full-power representative, self-adjoint or not). -/
theorem adjoinedCompress_intertwine (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm) :
    adjoinedCompress F G M C O Pcar emb lw eI Gm * (adjoinedPresentReg F G M C O Pcar emb lw eI R'' ⊗ₖ
        (1 : Matrix Y Y ℂ)) =
      (adjoinedPresentReg F G M C O Pcar emb lw eI R'' ⊗ₖ (1 : Matrix Y Y ℂ)) * Jp := by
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
  have hproj : (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * Gm =
      Gm * ((R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    exact hG.proj
  have hrestrict : (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * Gm * (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) = Jp := by
    rw [conjTranspose_kronecker, conjTranspose_one]
    exact hG.restrict
  have key := compress_presentation_intertwine (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))
    (frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix Y Y ℂ)) (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ))
    ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ)) Gm Jp hiP hPι hΩi' hι hproj hrestrict
  have hJ' : adjoinedCompress F G M C O Pcar emb lw eI Gm =
      ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ))ᴴ * (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm *
        (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
      ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ)) := by
    unfold adjoinedCompress adjoinedLift
    simp only [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
  have hiR : adjoinedPresentReg F G M C O Pcar emb lw eI R'' ⊗ₖ (1 : Matrix Y Y ℂ) =
      ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ))ᴴ * (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    simp only [conjTranspose_kronecker, conjTranspose_one]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rfl
  rw [hJ', hiR]
  exact key

end RuleC

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
