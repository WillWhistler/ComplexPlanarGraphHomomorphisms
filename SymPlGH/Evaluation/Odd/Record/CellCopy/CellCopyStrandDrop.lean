module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandCons
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transported passage of the lift through a juxtaposition, without the identity of the second word (Lemma 15.17)

Lemma 15.17 (the passage through a juxtaposition is the cable of the passages), Lemmas 15.17 and 13.19.

* `pairsRead_strand_tensor_drop`: **the transported passage through `U ⊗ V`, read on the triples of coordinates, is
  the left tensor rule through `U` of the passage through `V` after the passage through `U` beside `V`**: the
  transported identity of `V` in `pairsRead_strand_tensor_proj` is absorbed, since the passage through `V` already
  carries it (the transport of the identity of a triple does not depend on the bracketing).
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

variable (asc : ∀ A B C : Detectors.Alpha.AWords fa,
    Yt (bw (A ⊗ (B ⊗ C))) ≃ Yt (bw ((A ⊗ B) ⊗ C)))
  (hasc : ∀ A B C, asc A B C = (ae A (B ⊗ C)).trans (((Equiv.refl _).prodCongr (ae B C)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (((ae A B).symm.prodCongr (Equiv.refl _)).trans (ae (A ⊗ B) C).symm))))

include hcomp hten hten' hasc in
/-- **The transported passage through a tensor product of words, read on the triples of coordinates, without the
identity of the second word**: the left tensor rule through the first word of the passage through the second word,
after the passage through the first word beside the second word, when the transport of the identity of the triple does
not depend on the bracketing (`hidA`). -/
theorem pairsRead_strand_tensor_drop (Z U V : Detectors.Alpha.AWords fa)
    (p : ∀ W, Z ⊗ W ⟶ W ⊗ Z)
    (hcable : T (p (U ⊗ V)) =
      (T (𝟙 U ⊗ₘ p V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U V Z)).symm id *
        (T (p U ⊗ₘ 𝟙 V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U Z V))
          ((Equiv.refl (Fin k)).prodCongr (asc Z U V)))
    (hidA : T (𝟙 (U ⊗ (Z ⊗ V))) = (T (𝟙 ((U ⊗ Z) ⊗ V))).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U Z V))
      ((Equiv.refl (Fin k)).prodCongr (asc U Z V))) :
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
  have g1 : (T (p U ⊗ₘ 𝟙 V)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae (U ⊗ Z) V).symm)
      ((Equiv.refl (Fin k)).prodCongr (ae (Z ⊗ U) V).symm) =
      (T (𝟙 ((U ⊗ Z) ⊗ V))).submatrix ((Equiv.refl (Fin k)).prodCongr (ae (U ⊗ Z) V).symm)
        ((Equiv.refl (Fin k)).prodCongr (ae (U ⊗ Z) V).symm) * rtensorMat (T (p U)) (Yt (bw V)) := by
    have a1 := hten (p U) (𝟙 V)
    have a2 := hten (𝟙 (U ⊗ Z)) (𝟙 V)
    rw [MonoidalCategory.id_tensorHom_id] at a2
    rw [a1, a2, Matrix.mul_assoc, ← rtensorMat_mul, ← hcomp, Category.comp_id]
  have f2 : ((T (p U ⊗ₘ 𝟙 V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U Z V))
      ((Equiv.refl (Fin k)).prodCongr (asc Z U V))).submatrix
      ((Equiv.refl (Fin k)).prodCongr
        (((Equiv.refl (Yt (bw U))).prodCongr (ae Z V).symm).trans (ae U (Z ⊗ V)).symm))
      ((Equiv.refl (Fin k)).prodCongr (((Equiv.refl _).prodCongr (ae U V).symm).trans (ae Z (U ⊗ V)).symm)) =
      (T (𝟙 (U ⊗ (Z ⊗ V)))).submatrix
        ((Equiv.refl (Fin k)).prodCongr
          (((Equiv.refl (Yt (bw U))).prodCongr (ae Z V).symm).trans (ae U (Z ⊗ V)).symm))
        ((Equiv.refl (Fin k)).prodCongr
          (((Equiv.refl (Yt (bw U))).prodCongr (ae Z V).symm).trans (ae U (Z ⊗ V)).symm)) *
        (rtensorMat (pairsRead Yt bw T ae (p U)) (Yt (bw V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) := by
    let σ1 : Fin k × (Yt (bw U) × (Yt (bw Z) × Yt (bw V))) ≃ Fin k × (Yt (bw (U ⊗ Z)) × Yt (bw V)) :=
      (Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        ((ae U Z).symm.prodCongr (Equiv.refl (Yt (bw V)))))
    let σ2 : Fin k × (Yt (bw Z) × (Yt (bw U) × Yt (bw V))) ≃ Fin k × (Yt (bw (Z ⊗ U)) × Yt (bw V)) :=
      (Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        ((ae Z U).symm.prodCongr (Equiv.refl (Yt (bw V)))))
    have e : ((T (p U ⊗ₘ 𝟙 V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U Z V))
        ((Equiv.refl (Fin k)).prodCongr (asc Z U V))).submatrix
        ((Equiv.refl (Fin k)).prodCongr
          (((Equiv.refl (Yt (bw U))).prodCongr (ae Z V).symm).trans (ae U (Z ⊗ V)).symm))
        ((Equiv.refl (Fin k)).prodCongr (((Equiv.refl _).prodCongr (ae U V).symm).trans (ae Z (U ⊗ V)).symm)) =
        ((T (p U ⊗ₘ 𝟙 V)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae (U ⊗ Z) V).symm)
          ((Equiv.refl (Fin k)).prodCongr (ae (Z ⊗ U) V).symm)).submatrix σ1 σ2 := by
      simp only [Matrix.submatrix_submatrix]
      congr 1
      · funext ⟨i, u, z, v⟩
        simp [σ1, hasc]
      · funext ⟨i, z, u, v⟩
        simp [σ2, hasc]
    rw [e, g1, ← Matrix.submatrix_mul_equiv _ _ _ σ1 _, Matrix.submatrix_submatrix]
    congr 1
    · rw [hidA, Matrix.submatrix_submatrix]
      congr 1 <;>
      · funext ⟨i, u, z, v⟩
        simp [σ1, hasc]
  have hR : rtensorMat (T (𝟙 U)) (Yt (bw Z) × Yt (bw V)) =
      (rtensorMat (rtensorMat (T (𝟙 U)) (Yt (bw Z))) (Yt (bw V))).submatrix
        ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
        ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) := by
    ext ⟨i, u, z, v⟩ ⟨i', u', z', v'⟩
    simp only [rtensorMat, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map_apply, id, Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hRB := rtensor_id_mul_pairsRead Yt bw T ae c hcomp hten' Z U (p U)
  have hX1 : T (𝟙 U ⊗ₘ p V) * T (𝟙 (U ⊗ (Z ⊗ V))) = T (𝟙 U ⊗ₘ p V) := by
    rw [← hcomp, Category.id_comp]
  have hX1s : (T (𝟙 U ⊗ₘ p V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U V Z)).symm id *
      T (𝟙 (U ⊗ (Z ⊗ V))) = (T (𝟙 U ⊗ₘ p V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U V Z)).symm id := by
    calc _ = (T (𝟙 U ⊗ₘ p V) * T (𝟙 (U ⊗ (Z ⊗ V)))).submatrix
          ((Equiv.refl (Fin k)).prodCongr (asc U V Z)).symm id := by
          ext i j
          simp [Matrix.mul_apply]
      _ = _ := by rw [hX1]
  rw [f2, ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv, hX1s, f1, Matrix.mul_assoc, hR,
    Matrix.submatrix_mul_equiv, ← rtensorMat_mul, hRB]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl

set_option hygiene false in


omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- A matrix read through `e.symm` on the columns, equal to `N` read through `f` on the rows, is `N` read through `f`
and `e`. -/
theorem eq_submatrix_of_symm_eq {m n m' n' : Type} (M : Matrix m n ℂ) (N : Matrix m' n' ℂ) (f : m → m') (e : n ≃ n')
    (h : M.submatrix id e.symm = N.submatrix f id) : M = N.submatrix f e := by
  ext i j
  have := congrFun (congrFun h i) (e j)
  simpa using this

/-- The transport of the identity of a triple of words does not depend on the bracketing. -/
theorem copyTransport_id_assoc (A B Cw : Detectors.Alpha.AWords (FObjY)) :
    (FCTY) (𝟙 (A ⊗ (B ⊗ Cw))) = ((FCTY) (𝟙 ((A ⊗ B) ⊗ Cw))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocCoords Y A B Cw))
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocCoords Y A B Cw)) := by
  have h1 := copyTransport_associator_hom_comp Y A B Cw (A ⊗ (B ⊗ Cw)) (𝟙 _)
  have h2 := copyTransport_comp_associator_hom Y A B Cw ((A ⊗ B) ⊗ Cw) (𝟙 _)
  have hm := copyTransport_congr_hom Y (f := (α_ A B Cw).hom ≫ 𝟙 (A ⊗ (B ⊗ Cw)))
    (g := 𝟙 ((A ⊗ B) ⊗ Cw) ≫ (α_ A B Cw).hom) (by simp only [Category.comp_id, Category.id_comp])
  exact eq_submatrix_of_symm_eq _ _ _ _ (h1.symm.trans (hm.trans h2))

/-- **The transported passage of a strand through `U ⊗ V`, read on the triples of
coordinates, without the identity of `V`**: the left tensor rule through the base word of `U` of the passage through
`V`, after the passage through `U` beside `V`. -/
theorem strandCopyTransport_strandPass_drop (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (htens : CopyPassesTensor Y (Z := Z) p) (U V : Detectors.Alpha.AWords (FObjY)) :
    ((FCTY) (p (U ⊗ V))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr
          (((copyAppendEquiv Y U V).symm.prodCongr (Equiv.refl _)).trans (copyAppendEquiv Y (U ⊗ V) Z).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr
          (((Equiv.refl _).prodCongr (copyAppendEquiv Y U V).symm).trans (copyAppendEquiv Y Z (U ⊗ V)).symm)) =
      (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (p V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id *
        (rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (p U)) FYw[V]).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) :=
  pairsRead_strand_tensor_drop (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (fun W => S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) W)) Y.O.sort Y.O.res.ι) (copyTransport_comp Y)
    (copyTransport_tensorHom_mats Y) (copyTransport_tensorHom_mats' Y)
    (copyAssocCoords Y) (copyAssocCoords_eq_append Y) Z U V (p)
    (strandCopyTransport_pass_tensor Y Z p htens U V) (copyTransport_id_assoc Y U Z V)


/-- **The transported passage of the strand of the vacuum lift `x` of the cell through `U ⊗ V`, read on the triples of
coordinates, without the identity of `V`**: the left tensor rule through the base word of `U` of the passage through
`V`, after the passage through `U` beside `V`. -/
theorem copyTransport_strandPass_drop (x : Bool) (U V : Detectors.Alpha.AWords (FObjY)) :
    ((FCTY) (copyStrandPassF Y x (U ⊗ V))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr
          (((copyAppendEquiv Y U V).symm.prodCongr (Equiv.refl _)).trans (copyAppendEquiv Y (U ⊗ V) FXl[x]).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr
          (((Equiv.refl _).prodCongr (copyAppendEquiv Y U V).symm).trans (copyAppendEquiv Y FXl[x] (U ⊗ V)).symm)) =
      (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (copyStrandPassF Y x V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id *
        (rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (copyStrandPassF Y x U)) FYw[V]).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) := by
  kernel_exact strandCopyTransport_strandPass_drop Y (copyLiftLetter Y x) (copyStrandPassF Y x) (fun U U' => copyStrandPassF_tensor Y x U U') U V

/-- The adjoint of a product of two matrices read through bijections. -/
theorem prod2_reix_adj {A A' M1 M1' M2 M2' : Type} [Fintype M1] [Fintype M1'] [Fintype M2] [Fintype M2']
    (L : Matrix A M1 ℂ) (Bm : Matrix M1 M2 ℂ) (ρ : A' ≃ A) (μ : M1' ≃ M1) (σ : M2' ≃ M2) :
    ((L * Bm).submatrix ρ σ)ᴴ = (Bm.submatrix μ σ)ᴴ * (L.submatrix ρ μ)ᴴ := by
  rw [← Matrix.submatrix_mul_equiv _ _ _ μ _, Matrix.conjTranspose_mul]

section ConsDrop

variable {Xc Wu Wv : Type} [Fintype Xc] [DecidableEq Xc] [Fintype Wu] [DecidableEq Wu] [Fintype Wv] [DecidableEq Wv]

/-- **The transported copy through `U ⊗ V` without the identity of `V`** (Lemma 15.17): the transported adjoint
passage of the strand through `U ⊗ V`, on the coordinates of the copy, is the adjoint passage through `V`
through the passage of the reference past `U`, then the adjoint passage through `U` beside `V`. -/
theorem strandCopyTransport_strandAdj_cons_drop (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U) (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (htens : CopyPassesTensor Y (Z := Z) p) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[Z] ≃ Xc)
    (eU : FYw[U] ≃ Wu) (eV : FYw[V] ≃ Wv) :
    ((FCTY) (κ (U ⊗ V))).submatrix
        (strandConsRows Y Z U V lB eU eV) (strandConsCols Y Z U V lB eU eV) =
      (((rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (p U)) FYw[V]).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)).submatrix
        (strandConsSplitM Y Z U V lB eU eV) (strandConsSplitL Y Z U V lB eU eV))ᴴ *
      (((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (p V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id).submatrix
        (strandConsSplitR Y Z U V lB eU eV) (strandConsSplitM Y Z U V lB eU eV))ᴴ := by
  have h1 := strandCopyTransport_strandAdj_words Y Z p κ hadj (U ⊗ V)
  have h2 := strandCopyTransport_strandPass_drop Y Z p htens U V
  have e1 := adj_reix_four h1
    ((Equiv.refl (Fin Y.O.k)).prodCongr
      (((copyAppendEquiv Y U V).symm.prodCongr (Equiv.refl _)).trans (copyAppendEquiv Y (U ⊗ V) Z).symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr
      (((Equiv.refl _).prodCongr (copyAppendEquiv Y U V).symm).trans (copyAppendEquiv Y Z (U ⊗ V)).symm))
    (strandConsSplitR Y Z U V lB eU eV) (strandConsSplitL Y Z U V lB eU eV)
    (strandConsRows Y Z U V lB eU eV) (strandConsCols Y Z U V lB eU eV)
    (fun _ => rfl) (fun _ => rfl)
  have e2 := congrArg (fun N => (Matrix.submatrix N (strandConsSplitR Y Z U V lB eU eV) (strandConsSplitL Y Z U V lB eU eV))ᴴ) h2
  have e12 := e1.trans e2
  have e123 := e12.trans (prod2_reix_adj _ _ _ (strandConsSplitM Y Z U V lB eU eV) _)
  exact e123


/-- **The transported copy through `U ⊗ V` without the identity of `V`** (Lemma 15.17): the transported adjoint
passage of the strand of the lift through `U ⊗ V`, on the coordinates of the copy, is the adjoint passage through `V`
through the passage of the reference past `U`, then the adjoint passage through `U` beside `V`. -/
theorem copyTransport_strandAdj_cons_drop (x : Bool) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[FXl[x]] ≃ Xc)
    (eU : FYw[U] ≃ Wu) (eV : FYw[V] ≃ Wv) :
    ((FCTY) (copyStrandPassFAdj Y x (U ⊗ V))).submatrix
        (consRows Y x U V lB eU eV) (consCols Y x U V lB eU eV) =
      (((rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (copyStrandPassF Y x U)) FYw[V]).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)).submatrix
        (consSplitM Y x U V lB eU eV) (consSplitL Y x U V lB eU eV))ᴴ *
      (((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (copyStrandPassF Y x V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id).submatrix
        (consSplitR Y x U V lB eU eV) (consSplitM Y x U V lB eU eV))ᴴ := by
  kernel_exact strandCopyTransport_strandAdj_cons_drop Y (copyLiftLetter Y x) (copyStrandPassF Y x) (copyStrandPassFAdj Y x) (copyTransport_strandAdj Y x) (fun U U' => copyStrandPassF_tensor Y x U U') U V lB eU eV

/-- **The transported identity of `V` beside the strand and `U` is absorbed by the transported copy through `U ⊗ V`**:
the identity factor of `copyTransport_strandAdj_cons` can be dropped. -/
theorem strandCopyTransport_strandAdj_cons_absorb (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U) (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (htens : CopyPassesTensor Y (Z := Z) p) (U V : Detectors.Alpha.AWords (FObjY))
    (lB : FYw[Z] ≃ Xc) (eU : FYw[U] ≃ Wu) (eV : FYw[V] ≃ Wv) :
      (((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (Z ⊗ U))) Y.O.sort Y.O.res.ι)
            ((FCTY) (𝟙 V))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((copyAppendEquiv Y Z U).symm.prodCongr (Equiv.refl FYw[V]))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((copyAppendEquiv Y Z U).symm.prodCongr (Equiv.refl FYw[V]))))).submatrix
        (strandConsSplitL Y Z U V lB eU eV) (strandConsSplitL Y Z U V lB eU eV))ᴴ *
      (((rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (p U)) FYw[V]).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)).submatrix
        (strandConsSplitM Y Z U V lB eU eV) (strandConsSplitL Y Z U V lB eU eV))ᴴ *
      (((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (p V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id).submatrix
        (strandConsSplitR Y Z U V lB eU eV) (strandConsSplitM Y Z U V lB eU eV))ᴴ =
      (((rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (p U)) FYw[V]).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)).submatrix
        (strandConsSplitM Y Z U V lB eU eV) (strandConsSplitL Y Z U V lB eU eV))ᴴ *
      (((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (p V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id).submatrix
        (strandConsSplitR Y Z U V lB eU eV) (strandConsSplitM Y Z U V lB eU eV))ᴴ :=
  (strandCopyTransport_strandAdj_cons Y Z p κ hadj htens U V lB eU eV).symm.trans (strandCopyTransport_strandAdj_cons_drop Y Z p κ hadj htens U V lB eU eV)


/-- **The transported identity of `V` beside the lift and `U` is absorbed by the transported copy through `U ⊗ V`**:
the identity factor of `copyTransport_strandAdj_cons` can be dropped. -/
theorem copyTransport_strandAdj_cons_absorb (x : Bool) (U V : Detectors.Alpha.AWords (FObjY))
    (lB : FYw[FXl[x]] ≃ Xc) (eU : FYw[U] ≃ Wu) (eV : FYw[V] ≃ Wv) :
      (((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (FXl[x] ⊗ U))) Y.O.sort Y.O.res.ι)
            ((FCTY) (𝟙 V))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((copyAppendEquiv Y FXl[x] U).symm.prodCongr (Equiv.refl FYw[V]))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((copyAppendEquiv Y FXl[x] U).symm.prodCongr (Equiv.refl FYw[V]))))).submatrix
        (consSplitL Y x U V lB eU eV) (consSplitL Y x U V lB eU eV))ᴴ *
      (((rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (copyStrandPassF Y x U)) FYw[V]).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)).submatrix
        (consSplitM Y x U V lB eU eV) (consSplitL Y x U V lB eU eV))ᴴ *
      (((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (copyStrandPassF Y x V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id).submatrix
        (consSplitR Y x U V lB eU eV) (consSplitM Y x U V lB eU eV))ᴴ =
      (((rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (copyStrandPassF Y x U)) FYw[V]).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)).submatrix
        (consSplitM Y x U V lB eU eV) (consSplitL Y x U V lB eU eV))ᴴ *
      (((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (copyStrandPassF Y x V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id).submatrix
        (consSplitR Y x U V lB eU eV) (consSplitM Y x U V lB eU eV))ᴴ := by
  kernel_exact strandCopyTransport_strandAdj_cons_absorb Y (copyLiftLetter Y x) (copyStrandPassF Y x) (copyStrandPassFAdj Y x) (copyTransport_strandAdj Y x) (fun U U' => copyStrandPassF_tensor Y x U U') U V lB eU eV

end ConsDrop

end RNatCell

end SymPlGH.Evaluation.Odd.Record
