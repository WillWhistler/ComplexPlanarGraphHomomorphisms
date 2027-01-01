module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandCable
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyMaps
public import SymPlGH.Evaluation.Odd.Fine.LiftCableMerge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The old cable of the vacuum lift of the cell through a word beside a word of all the shores (Lemmas 15.17 and 15.16)

Lemma 15.17 (the passage through a juxtaposition is the cable of the passages; `F_R(X_)` is the direct sum over
the position pairs `c` of the transported `X^c`, each with its passage),
Lemma 15.16 (the passage of `X^c` through this object uses its passage through `A` and then
through `T`),
Lemma 13.19 (for a word take successive passages).

* `ltensorMat_submatrix_words`, `cable_tensor_plain`: the left tensor rule under bijections of the coordinates of the
  moved matrix; the cable through two words from the cables through each, on plain coordinates;
* `rtensor_id_mul_pairsRead`, `pairsRead_strand_tensor`, `pairsOld_tensor`: at an abstract reading (a transport taking
  composites to products and tensor products to the two tensor rules through unitary passages of the reference),
  **the transported passage through `U ⊗ V`, read on the triples of coordinates, is the left tensor rule through `U` of
  the passage through `V` after the passage through `U` beside `V`**, the transport of the identity of `U` absorbed by
  the passage through `U` and that of `V` being `1`; so the old cable through `U ⊗ V` is the cable `liftWordCable` of
  the passage through `V` after the old cable through `U`;
* `copyOld_tensor`: **the old cable of the vacuum lift of the cell through `U ⊗ V`, read on the pairs of coordinates,
  is `liftWordCable` of the transported passage of the lift through `V` after the old cable through `U`**, at a word `V`
  whose identity transports to `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Plain

variable {X Z Y₂ Y₂' Y₃ Y₃' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₂'] [DecidableEq Y₂'] [Fintype Y₃] [DecidableEq Y₃]
  [Fintype Y₃'] [DecidableEq Y₃']

/-- The passage of the reference through a carrier beside a word, under a bijection of the coordinates of the word. -/
theorem passInMat_submatrix_words (e : Y₂ ≃ Y₂') (c : Matrix (Z × X) (X × Z) ℂ) :
    (passInMat c Y₂').submatrix ((Equiv.refl Z).prodCongr ((Equiv.refl X).prodCongr e))
        ((Equiv.refl X).prodCongr ((Equiv.refl Z).prodCongr e)) = passInMat c Y₂ := by
  ext ⟨z, x, y⟩ ⟨x', z', y'⟩
  simp [passInMat, Matrix.one_apply, e.apply_eq_iff_eq]

/-- The identity beside a matrix, under bijections of the coordinates of the matrix. -/
theorem one_kronecker_submatrix_words (e₂ : Y₂ ≃ Y₂') (e₃ : Y₃ ≃ Y₃') (g : Matrix (X × Y₂') (X × Y₃') ℂ) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ g).submatrix ((Equiv.refl Z).prodCongr ((Equiv.refl X).prodCongr e₂))
        ((Equiv.refl Z).prodCongr ((Equiv.refl X).prodCongr e₃)) =
      (1 : Matrix Z Z ℂ) ⊗ₖ g.submatrix ((Equiv.refl X).prodCongr e₂) ((Equiv.refl X).prodCongr e₃) := by
  ext ⟨z, x, y⟩ ⟨z', x', y'⟩
  simp [Matrix.kroneckerMap_apply]

/-- The left tensor rule under bijections of the coordinates of the moved matrix. -/
theorem ltensorMat_submatrix_words (e₂ : Y₂ ≃ Y₂') (e₃ : Y₃ ≃ Y₃') (c : Matrix (Z × X) (X × Z) ℂ)
    (g : Matrix (X × Y₂') (X × Y₃') ℂ) :
    ltensorMat c (g.submatrix ((Equiv.refl X).prodCongr e₂) ((Equiv.refl X).prodCongr e₃)) =
      (ltensorMat c g).submatrix ((Equiv.refl X).prodCongr ((Equiv.refl Z).prodCongr e₂))
        ((Equiv.refl X).prodCongr ((Equiv.refl Z).prodCongr e₃)) := by
  unfold ltensorMat
  rw [← passInMat_submatrix_words e₂ c, ← passInMat_submatrix_words e₃ c, ← one_kronecker_submatrix_words e₂ e₃,
    conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

end Plain

section Plain2

variable {K Yu Yv Yz : Type} [Fintype K] [DecidableEq K] [Fintype Yu] [DecidableEq Yu] [Fintype Yv]
  [DecidableEq Yv] [Fintype Yz] [DecidableEq Yz]

/-- **The right tensor rule of a passage beside a word, before the lift passing the frame beside both words, is the
cable beside the word of the passage after the lift passing the frame.** -/
theorem rtensorMat_frame_cableBeside (Gu : Matrix (K × (Yu × Yz)) (K × (Yz × Yu)) ℂ)
    (P0 : Matrix (K × Yz) (Yz × K) ℂ) :
    ((rtensorMat Gu Yv).submatrix ((Equiv.refl K).prodCongr (Equiv.prodAssoc Yu Yz Yv).symm)
        ((Equiv.refl K).prodCongr (Equiv.prodAssoc Yz Yu Yv).symm)).submatrix (Equiv.prodAssoc K Yu (Yz × Yv)) id *
      (P0 ⊗ₖ (1 : Matrix (Yu × Yv) (Yu × Yv) ℂ)).submatrix (Equiv.prodAssoc K Yz (Yu × Yv)).symm
        (Equiv.prodAssoc Yz K (Yu × Yv)).symm =
      (cableBesideW (W := Yv) (Gu.submatrix (Equiv.prodAssoc K Yu Yz) id *
        (P0 ⊗ₖ (1 : Matrix Yu Yu ℂ)).submatrix (Equiv.prodAssoc K Yz Yu).symm
          (Equiv.prodAssoc Yz K Yu).symm)).submatrix id ((Equiv.refl Yz).prodCongr (Equiv.prodAssoc K Yu Yv)).symm := by
  ext ⟨⟨i, u⟩, z, v⟩ ⟨z', i', u', v'⟩
  simp only [cableBesideW, rtensorMat, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
    id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Prod.mk.injEq]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **The cable through two words from the cables through each** (plain coordinates): the left tensor rule through
the first word of the passage through the second, after the passage through the first word beside the second, after
the lift passing the frame beside both, is the cable of the passage through the second word after the cable through the
first word beside it. -/
theorem cable_tensor_plain (cU : Matrix (Yu × K) (K × Yu) ℂ) (Gv : Matrix (K × (Yv × Yz)) (K × (Yz × Yv)) ℂ)
    (Gu : Matrix (K × (Yu × Yz)) (K × (Yz × Yu)) ℂ) (P0 : Matrix (K × Yz) (Yz × K) ℂ) :
    ((ltensorMat cU Gv).submatrix ((Equiv.refl K).prodCongr (Equiv.prodAssoc Yu Yv Yz)) id *
        (rtensorMat Gu Yv).submatrix ((Equiv.refl K).prodCongr (Equiv.prodAssoc Yu Yz Yv).symm)
          ((Equiv.refl K).prodCongr (Equiv.prodAssoc Yz Yu Yv).symm)).submatrix
        (Equiv.prodAssoc K (Yu × Yv) Yz) id *
      (P0 ⊗ₖ (1 : Matrix (Yu × Yv) (Yu × Yv) ℂ)).submatrix (Equiv.prodAssoc K Yz (Yu × Yv)).symm
        (Equiv.prodAssoc Yz K (Yu × Yv)).symm =
      liftWordCable cU Gv (Gu.submatrix (Equiv.prodAssoc K Yu Yz) id *
        (P0 ⊗ₖ (1 : Matrix Yu Yu ℂ)).submatrix (Equiv.prodAssoc K Yz Yu).symm (Equiv.prodAssoc Yz K Yu).symm) := by
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc K Yu (Yz × Yv)) _, Matrix.mul_assoc,
    rtensorMat_frame_cableBeside, liftWordCable, ltensorMat_eq_openWhiskerLeft, Matrix.submatrix_submatrix]
  rfl

end Plain2

section Generic

variable {Ca : Type*} [Category Ca] [MonoidalCategory Ca] [Preadditive Ca] [Linear ℂ Ca]
  [MonoidalPreadditive Ca] [MonoidalLinear ℂ Ca] {La : Type} {fa : La → Ca} {k : ℕ} {Wd : Type}
  (Yt : Wd → Type) [∀ w, Fintype (Yt w)] [∀ w, DecidableEq (Yt w)]
  (bw : Detectors.Alpha.AWords fa → Wd)
  (T : ∀ {U W : Detectors.Alpha.AWords fa}, (U ⟶ W) →
    Matrix (Fin k × Yt (bw W)) (Fin k × Yt (bw U)) ℂ)
  (ae : ∀ A B : Detectors.Alpha.AWords fa, Yt (bw (A ⊗ B)) ≃ Yt (bw A) × Yt (bw B))
  (c : ∀ W : Detectors.Alpha.AWords fa, Matrix (Yt (bw W) × Fin k) (Fin k × Yt (bw W)) ℂ)
  (hcomp : ∀ {U U' W : Detectors.Alpha.AWords fa} (g : U ⟶ U') (h : U' ⟶ W),
    T (g ≫ h) = T h * T g)
  (hten : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm)
      ((Equiv.refl (Fin k)).prodCongr (ae A B).symm) = ltensorMat (c A') (T h) * rtensorMat (T g) (Yt (bw B)))
  (hten' : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm)
      ((Equiv.refl (Fin k)).prodCongr (ae A B).symm) = rtensorMat (T g) (Yt (bw B')) * ltensorMat (c A) (T h))

/-- A transported map read on the pairs of coordinates of the factors of its source and target. -/
abbrev pairsRead {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⊗ B ⟶ A' ⊗ B') :
    Matrix (Fin k × (Yt (bw A') × Yt (bw B'))) (Fin k × (Yt (bw A) × Yt (bw B))) ℂ :=
  (T g).submatrix ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm) ((Equiv.refl (Fin k)).prodCongr (ae A B).symm)

include hcomp hten' in
/-- **A transported passage absorbs the transport of the identity of its target word beside the moved word**: the
right tensor rule of the transport of `𝟙 U` before the passage `Z ⊗ U ⟶ U ⊗ Z` read on pairs. -/
theorem rtensor_id_mul_pairsRead (Z U : Detectors.Alpha.AWords fa) (g : Z ⊗ U ⟶ U ⊗ Z) :
    rtensorMat (T (𝟙 U)) (Yt (bw Z)) * pairsRead Yt bw T ae g = pairsRead Yt bw T ae g := by
  have tcomp : pairsRead Yt bw T ae (g ≫ (𝟙 U ⊗ₘ 𝟙 Z)) =
      pairsRead Yt bw T ae (𝟙 U ⊗ₘ 𝟙 Z) * pairsRead Yt bw T ae g := by
    unfold pairsRead
    beta_reduce
    rw [hcomp]
    exact (Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (Fin k)).prodCongr (ae U Z).symm) _).symm
  have hexit : rtensorMat (T (𝟙 U)) (Yt (bw Z)) * ltensorMat (c U) (T (𝟙 Z)) * pairsRead Yt bw T ae g =
      pairsRead Yt bw T ae g := by
    rw [← hten', ← tcomp, MonoidalCategory.id_tensorHom_id, Category.comp_id]
  have idm : T (𝟙 U) * T (𝟙 U) = T (𝟙 U) := by rw [← hcomp, Category.comp_id]
  calc rtensorMat (T (𝟙 U)) (Yt (bw Z)) * pairsRead Yt bw T ae g =
        rtensorMat (T (𝟙 U)) (Yt (bw Z)) * (rtensorMat (T (𝟙 U)) (Yt (bw Z)) * ltensorMat (c U) (T (𝟙 Z)) *
          pairsRead Yt bw T ae g) := by rw [hexit]
    _ = rtensorMat (T (𝟙 U) * T (𝟙 U)) (Yt (bw Z)) * ltensorMat (c U) (T (𝟙 Z)) * pairsRead Yt bw T ae g := by
        rw [rtensorMat_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = pairsRead Yt bw T ae g := by rw [idm, hexit]


section Cable

variable (asc : ∀ A B C : Detectors.Alpha.AWords fa,
    Yt (bw (A ⊗ (B ⊗ C))) ≃ Yt (bw ((A ⊗ B) ⊗ C)))
  (hasc : ∀ A B C, asc A B C = (ae A (B ⊗ C)).trans (((Equiv.refl _).prodCongr (ae B C)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (((ae A B).symm.prodCongr (Equiv.refl _)).trans (ae (A ⊗ B) C).symm))))
  (hcu : ∀ W, (c W)ᴴ * c W = 1)

include hcomp hten hten' hasc hcu in
/-- **The transported passage through a tensor product of words, read on the triples of coordinates**, is the left
tensor rule through the first word of the passage through the second word, after the passage through the first word
beside the second word, the identity of the second word transporting to `1`. -/
theorem pairsRead_strand_tensor (Z U V : Detectors.Alpha.AWords fa)
    (p : ∀ W, Z ⊗ W ⟶ W ⊗ Z)
    (hcable : T (p (U ⊗ V)) =
      (T (𝟙 U ⊗ₘ p V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U V Z)).symm id *
        (T (p U ⊗ₘ 𝟙 V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U Z V))
          ((Equiv.refl (Fin k)).prodCongr (asc Z U V)))
    (hV : T (𝟙 V) = 1) :
    (T (p (U ⊗ V))).submatrix
        ((Equiv.refl (Fin k)).prodCongr (((ae U V).symm.prodCongr (Equiv.refl _)).trans (ae (U ⊗ V) Z).symm))
        ((Equiv.refl (Fin k)).prodCongr (((Equiv.refl _).prodCongr (ae U V).symm).trans (ae Z (U ⊗ V)).symm)) =
      (ltensorMat (c U) (pairsRead Yt bw T ae (p V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id *
        (rtensorMat (pairsRead Yt bw T ae (p U)) (Yt (bw V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) := by
  rw [hcable]
  rw [← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (Fin k)).prodCongr
    (((Equiv.refl (Yt (bw U))).prodCongr (ae Z V).symm).trans (ae U (Z ⊗ V)).symm)) _]
  have f1 : ((T (𝟙 U ⊗ₘ p V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U V Z)).symm id).submatrix
      ((Equiv.refl (Fin k)).prodCongr (((ae U V).symm.prodCongr (Equiv.refl _)).trans (ae (U ⊗ V) Z).symm))
      ((Equiv.refl (Fin k)).prodCongr
        (((Equiv.refl (Yt (bw U))).prodCongr (ae Z V).symm).trans (ae U (Z ⊗ V)).symm)) =
      (ltensorMat (c U) (pairsRead Yt bw T ae (p V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id *
        rtensorMat (T (𝟙 U)) (Yt (bw Z) × Yt (bw V)) := by
    have e : ((T (𝟙 U ⊗ₘ p V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U V Z)).symm id).submatrix
        ((Equiv.refl (Fin k)).prodCongr (((ae U V).symm.prodCongr (Equiv.refl _)).trans (ae (U ⊗ V) Z).symm))
        ((Equiv.refl (Fin k)).prodCongr
          (((Equiv.refl (Yt (bw U))).prodCongr (ae Z V).symm).trans (ae U (Z ⊗ V)).symm)) =
        ((T (𝟙 U ⊗ₘ p V)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae U (V ⊗ Z)).symm)
          ((Equiv.refl (Fin k)).prodCongr (ae U (Z ⊗ V)).symm)).submatrix
          ((Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).trans
            ((Equiv.refl (Yt (bw U))).prodCongr (ae V Z).symm)))
          ((Equiv.refl (Fin k)).prodCongr ((Equiv.refl (Yt (bw U))).prodCongr (ae Z V).symm)) := by
      simp only [Matrix.submatrix_submatrix]
      congr 1
      funext ⟨i, ⟨u, v⟩, z⟩
      simp [hasc]
    rw [e, hten (𝟙 U) (p V), ← Matrix.submatrix_mul_equiv _ _ _
      ((Equiv.refl (Fin k)).prodCongr ((Equiv.refl (Yt (bw U))).prodCongr (ae Z V).symm)) _]
    congr 1
    · rw [pairsRead, ltensorMat_submatrix_words, Matrix.submatrix_submatrix]
      rfl
    · rw [rtensorMat_reindex_words]
      simp
  have f2 : ((T (p U ⊗ₘ 𝟙 V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U Z V))
      ((Equiv.refl (Fin k)).prodCongr (asc Z U V))).submatrix
      ((Equiv.refl (Fin k)).prodCongr
        (((Equiv.refl (Yt (bw U))).prodCongr (ae Z V).symm).trans (ae U (Z ⊗ V)).symm))
      ((Equiv.refl (Fin k)).prodCongr (((Equiv.refl _).prodCongr (ae U V).symm).trans (ae Z (U ⊗ V)).symm)) =
      (rtensorMat (pairsRead Yt bw T ae (p U)) (Yt (bw V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) := by
    have h2 := hten' (p U) (𝟙 V)
    rw [hV, ltensorMat_one _ (hcu _), Matrix.mul_one] at h2
    have e : ((T (p U ⊗ₘ 𝟙 V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U Z V))
        ((Equiv.refl (Fin k)).prodCongr (asc Z U V))).submatrix
        ((Equiv.refl (Fin k)).prodCongr
          (((Equiv.refl (Yt (bw U))).prodCongr (ae Z V).symm).trans (ae U (Z ⊗ V)).symm))
        ((Equiv.refl (Fin k)).prodCongr (((Equiv.refl _).prodCongr (ae U V).symm).trans (ae Z (U ⊗ V)).symm)) =
        ((T (p U ⊗ₘ 𝟙 V)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae (U ⊗ Z) V).symm)
          ((Equiv.refl (Fin k)).prodCongr (ae (Z ⊗ U) V).symm)).submatrix
          ((Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((ae U Z).symm.prodCongr (Equiv.refl (Yt (bw V))))))
          ((Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((ae Z U).symm.prodCongr (Equiv.refl (Yt (bw V)))))) := by
      simp only [Matrix.submatrix_submatrix]
      congr 1
      · funext ⟨i, u, z, v⟩
        simp [hasc]
      · funext ⟨i, z, u, v⟩
        simp [hasc]
    rw [e, h2]
    have r := rtensorMat_reindex_words (X := Fin k) (ae U Z).symm (ae Z U).symm (Equiv.refl (Yt (bw V)))
      (T (p U))
    rw [pairsRead, ← r, Matrix.submatrix_submatrix]
    rfl
  rw [f1, f2, Matrix.mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have hR : rtensorMat (T (𝟙 U)) (Yt (bw Z) × Yt (bw V)) =
      (rtensorMat (rtensorMat (T (𝟙 U)) (Yt (bw Z))) (Yt (bw V))).submatrix
        ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
        ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) := by
    ext ⟨i, u, z, v⟩ ⟨i', u', z', v'⟩
    simp only [rtensorMat, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map_apply, id, Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hR, Matrix.submatrix_mul_equiv, ← rtensorMat_mul,
    rtensor_id_mul_pairsRead Yt bw T ae c hcomp hten' Z U (p U)]

include hcomp hten hten' hasc hcu in
/-- The old cable through a tensor product of words is determined by the cable through the second
    word, reindexed by associativity. -/
theorem pairsOld_tensor (Z U V : Detectors.Alpha.AWords fa)
    (p : ∀ W, Z ⊗ W ⟶ W ⊗ Z) (P0 : Matrix (Fin k × Yt (bw Z)) (Yt (bw Z) × Fin k) ℂ)
    (hcable : T (p (U ⊗ V)) =
      (T (𝟙 U ⊗ₘ p V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U V Z)).symm id *
        (T (p U ⊗ₘ 𝟙 V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U Z V))
          ((Equiv.refl (Fin k)).prodCongr (asc Z U V)))
    (hV : T (𝟙 V) = 1) :
    (pairsLetterPass Yt bw T ae Z p (U ⊗ V) * (P0 ⊗ₖ (1 : Matrix (Yt (bw (U ⊗ V))) (Yt (bw (U ⊗ V))) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
        (Prod.map (Prod.map id (ae U V).symm) id) (Prod.map id (Prod.map id (ae U V).symm)) =
      liftWordCable (c U) (pairsRead Yt bw T ae (p V)) (pairsLetterPass Yt bw T ae Z p U *
        (P0 ⊗ₖ (1 : Matrix (Yt (bw U)) (Yt (bw U)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm) := by
  rw [← Matrix.submatrix_mul_equiv _ _ _
    ((Equiv.refl (Fin k)).prodCongr ((Equiv.refl (Yt (bw Z))).prodCongr (ae U V).symm)) _]
  have e1 : (pairsLetterPass Yt bw T ae Z p (U ⊗ V)).submatrix (Prod.map (Prod.map id (ae U V).symm) id)
      ((Equiv.refl (Fin k)).prodCongr ((Equiv.refl (Yt (bw Z))).prodCongr (ae U V).symm)) =
      ((T (p (U ⊗ V))).submatrix
        ((Equiv.refl (Fin k)).prodCongr (((ae U V).symm.prodCongr (Equiv.refl _)).trans (ae (U ⊗ V) Z).symm))
        ((Equiv.refl (Fin k)).prodCongr (((Equiv.refl _).prodCongr (ae U V).symm).trans
          (ae Z (U ⊗ V)).symm))).submatrix (Equiv.prodAssoc _ _ _) id := by
    unfold pairsLetterPass
    simp only [Matrix.submatrix_submatrix]
    rfl
  have e2 : ((P0 ⊗ₖ (1 : Matrix (Yt (bw (U ⊗ V))) (Yt (bw (U ⊗ V))) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
      ((Equiv.refl (Fin k)).prodCongr ((Equiv.refl (Yt (bw Z))).prodCongr (ae U V).symm))
      (Prod.map id (Prod.map id (ae U V).symm)) =
      (P0 ⊗ₖ (1 : Matrix (Yt (bw U) × Yt (bw V)) (Yt (bw U) × Yt (bw V)) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    ext ⟨i, z, a⟩ ⟨z', i', a'⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [e1, e2, pairsRead_strand_tensor Yt bw T ae c hcomp hten hten' asc hasc hcu Z U V p hcable hV]
  exact cable_tensor_plain (c U) _ _ P0

end Cable

end Generic


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl

/-- The right tensor rule at the base word of a word of all the shores is the right tensor rule on its coordinates. -/
theorem copy_rtensor_eq_rtensorMat (W : Detectors.Alpha.AWords (FObjY)) {u v : Word (ShoreCharged ⊕ Bool)}
    (g : Matrix (Fin Y.O.k × Fine.wordTy (YB) v) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ) :
    Fine.rtensor ((FBaseY) W) g = rtensorMat g FYw[W] := by
  unfold Fine.rtensor rtensorMat
  rfl

/-- **The tensor rule of the transport on the pairs of coordinates**, through the passage of the reference past the
base word. -/
theorem copyTransport_tensorHom_mats {A B A' B' : Detectors.Alpha.AWords (FObjY)} (g : A ⟶ A') (h : B ⟶ B') :
    ((FCTY) (g ⊗ₘ h)).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y A' B').symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y A B).symm) =
      ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) A')) Y.O.sort Y.O.res.ι) ((FCTY) h) *
        rtensorMat ((FCTY) g) FYw[B] := by
  have a := copyTransport_realize_tensorHom Y g h
  have l := ltensor_eq_ltensorMat Y ((FBaseY) A') ((FCTY) h)
  have r := copy_rtensor_eq_rtensorMat Y B ((FCTY) g)
  exact a.trans (congrArg₂ (· * ·) l r)

/-- **The interchanged tensor rule of the transport on the pairs of coordinates.** -/
theorem copyTransport_tensorHom_mats' {A B A' B' : Detectors.Alpha.AWords (FObjY)} (g : A ⟶ A') (h : B ⟶ B') :
    ((FCTY) (g ⊗ₘ h)).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y A' B').symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y A B).symm) =
      rtensorMat ((FCTY) g) FYw[B'] *
        ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) A)) Y.O.sort Y.O.res.ι) ((FCTY) h) := by
  have a := copyTransport_realize_tensorHom' Y g h
  have l := ltensor_eq_ltensorMat Y ((FBaseY) A) ((FCTY) h)
  have r := copy_rtensor_eq_rtensorMat Y B' ((FCTY) g)
  exact a.trans (congrArg₂ (· * ·) r l)

/-- **The old cable of a cut strand `x` of the cell through a word beside a word of all the
shores** (Section 15): read on the pairs of coordinates of `U ⊗ V`, the old cable through `U ⊗ V` is the cable
`liftWordCable` of the transported passage of the lift through `V` (on the pairs of coordinates) after the old cable
through `U`, through the passage of the reference through the base word of `U`, when the identity of `V` transports
to `1`. -/
theorem strandCopyOld_tensor (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (htens : CopyPassesTensor Y (Z := Z) p) (U V : Detectors.Alpha.AWords (FObjY)) (hV : (FCTY) (𝟙 V) = 1) :
    (strandCopyOld Y Z p (U ⊗ V)).submatrix (Prod.map (Prod.map id (copyAppendEquiv Y U V).symm) id)
        (Prod.map id (Prod.map id (copyAppendEquiv Y U V).symm)) =
      liftWordCable (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι)
        (((FCTY) (p V)).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y V Z).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y Z V).symm))
        (strandCopyOld Y Z p U) := by
  unfold strandCopyOld strandCopyLetterPass strandCopyFramePassW
  exact pairsOld_tensor (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (fun W => S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) W)) Y.O.sort Y.O.res.ι) (copyTransport_comp Y)
    (copyTransport_tensorHom_mats Y) (copyTransport_tensorHom_mats' Y)
    (copyAssocCoords Y) (copyAssocCoords_eq_append Y)
    (fun W => (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) ((FBaseY) W))).1)
    Z U V p (strandCopyFramePass Y Z) (strandCopyTransport_pass_tensor Y Z p htens U V) hV

/-- **The old cable of the vacuum lift `x` of the cell through a word beside a word of all the
shores** (Section 15): read on the pairs of coordinates of `U ⊗ V`, the old cable through `U ⊗ V` is the cable
`liftWordCable` of the transported passage of the lift through `V` (on the pairs of coordinates) after the old cable
through `U`, through the passage of the reference through the base word of `U`, when the identity of `V` transports
to `1`. -/
theorem copyOld_tensor (x : Bool) (U V : Detectors.Alpha.AWords (FObjY)) (hV : (FCTY) (𝟙 V) = 1) :
    (copyOld Y x (U ⊗ V)).submatrix (Prod.map (Prod.map id (copyAppendEquiv Y U V).symm) id)
        (Prod.map id (Prod.map id (copyAppendEquiv Y U V).symm)) =
      liftWordCable (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι)
        (((FCTY) (copyStrandPassF Y x V)).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y V FXl[x]).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y FXl[x] V).symm))
        (copyOld Y x U) :=
  by kernel_exact strandCopyOld_tensor (Z := copyLiftLetter Y x) (p := copyStrandPassF Y x) (U := U) (V := V) (hV := hV) (htens := vacStrand_copyPassesTensor Y x) ..

end RNatCell

end SymPlGH.Evaluation.Odd.Record
