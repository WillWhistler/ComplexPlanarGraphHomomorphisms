module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinIdent
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transported passage of the lift through a juxtaposition, with the identity of the second word (Lemma 15.17)

Lemma 15.17 (the passage through a juxtaposition is the cable of the passages), Lemmas 15.17 and 13.19.

At an abstract reading (a transport taking composites to products and tensor products to the two tensor rules through
unitary passages `c` of the reference):

* `pairsRead_strand_tensor_proj`: **the transported passage through `U ⊗ V`, read on the triples of coordinates, is
  the left tensor rule through `U` of the passage through `V`, after the passage through `U` beside `V`, after the left
  tensor rule through `Z ⊗ U` of the transported identity of `V`** (no assumption on the transport of `𝟙 V`);
* `copyTransport_strandPass_triples`: the same for the transported passage of the strand of the vacuum lift of the
  cell through a juxtaposition of words of all the shores;
* `copyTransport_strandAdj_cons`: **the transported adjoint passage through `U ⊗ V`, on the coordinates of the copy**
  (`consRows`, `consCols`), is the adjoint passage through `V` through the passage of the reference past `U`, then
  the adjoint passage through `U` beside `V`, then the transported identity of `V` beside the lift and `U`.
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
/-- **The transported passage through a tensor product of words, read on the triples of coordinates**, is the left
tensor rule through the first word of the passage through the second word, after the passage through the first word
beside the second word, after the left tensor rule through `Z ⊗ U` of the transported identity of the second word. -/
theorem pairsRead_strand_tensor_proj (Z U V : Detectors.Alpha.AWords fa)
    (p : ∀ W, Z ⊗ W ⟶ W ⊗ Z)
    (hcable : T (p (U ⊗ V)) =
      (T (𝟙 U ⊗ₘ p V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U V Z)).symm id *
        (T (p U ⊗ₘ 𝟙 V)).submatrix ((Equiv.refl (Fin k)).prodCongr (asc U Z V))
          ((Equiv.refl (Fin k)).prodCongr (asc Z U V))) :
    (T (p (U ⊗ V))).submatrix
        ((Equiv.refl (Fin k)).prodCongr (((ae U V).symm.prodCongr (Equiv.refl _)).trans (ae (U ⊗ V) Z).symm))
        ((Equiv.refl (Fin k)).prodCongr (((Equiv.refl _).prodCongr (ae U V).symm).trans (ae Z (U ⊗ V)).symm)) =
      (ltensorMat (c U) (pairsRead Yt bw T ae (p V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id *
        (rtensorMat (pairsRead Yt bw T ae (p U)) (Yt (bw V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) *
        (ltensorMat (c (Z ⊗ U)) (T (𝟙 V))).submatrix
          ((Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((ae Z U).symm.prodCongr (Equiv.refl (Yt (bw V))))))
          ((Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((ae Z U).symm.prodCongr (Equiv.refl (Yt (bw V)))))) := by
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
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) *
        (ltensorMat (c (Z ⊗ U)) (T (𝟙 V))).submatrix
          ((Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((ae Z U).symm.prodCongr (Equiv.refl (Yt (bw V))))))
          ((Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((ae Z U).symm.prodCongr (Equiv.refl (Yt (bw V)))))) := by
    have h2 := hten' (p U) (𝟙 V)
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
    rw [e, h2, ← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
      ((ae Z U).symm.prodCongr (Equiv.refl (Yt (bw V)))))) _]
    congr 1
  have hR : rtensorMat (T (𝟙 U)) (Yt (bw Z) × Yt (bw V)) =
      (rtensorMat (rtensorMat (T (𝟙 U)) (Yt (bw Z))) (Yt (bw V))).submatrix
        ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
        ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) := by
    ext ⟨i, u, z, v⟩ ⟨i', u', z', v'⟩
    simp only [rtensorMat, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map_apply, id, Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hRB := rtensor_id_mul_pairsRead Yt bw T ae c hcomp hten' Z U (p U)
  rw [f1, f2]
  calc _ = (ltensorMat (c U) (pairsRead Yt bw T ae (p V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id *
        ((rtensorMat (T (𝟙 U)) (Yt (bw Z) × Yt (bw V)) *
        (rtensorMat (pairsRead Yt bw T ae (p U)) (Yt (bw V))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)) *
        (ltensorMat (c (Z ⊗ U)) (T (𝟙 V))).submatrix
          ((Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((ae Z U).symm.prodCongr (Equiv.refl (Yt (bw V))))))
          ((Equiv.refl (Fin k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((ae Z U).symm.prodCongr (Equiv.refl (Yt (bw V))))))) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hR, Matrix.submatrix_mul_equiv, ← rtensorMat_mul, hRB, Matrix.mul_assoc]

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

/-- **The transported passage of a strand through `U ⊗ V`, read on the triples of
coordinates** (Lemma 15.17): the left tensor rule through the base word of `U` of the passage through `V`, after
the passage through `U` beside `V`, after the left tensor rule through the base word of the lift beside `U` of the
transported identity of `V`. -/
theorem strandCopyTransport_strandPass_triples (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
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
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) *
        (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (Z ⊗ U))) Y.O.sort Y.O.res.ι)
            ((FCTY) (𝟙 V))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((copyAppendEquiv Y Z U).symm.prodCongr (Equiv.refl FYw[V]))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((copyAppendEquiv Y Z U).symm.prodCongr (Equiv.refl FYw[V])))) :=
  pairsRead_strand_tensor_proj (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (fun W => S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) W)) Y.O.sort Y.O.res.ι) (copyTransport_comp Y)
    (copyTransport_tensorHom_mats Y) (copyTransport_tensorHom_mats' Y)
    (copyAssocCoords Y) (copyAssocCoords_eq_append Y) Z U V (p)
    (strandCopyTransport_pass_tensor Y Z p htens U V)


/-- **The transported passage of the strand of the vacuum lift `x` of the cell through `U ⊗ V`, read on the triples of
coordinates** (Lemma 15.17): the left tensor rule through the base word of `U` of the passage through `V`, after
the passage through `U` beside `V`, after the left tensor rule through the base word of the lift beside `U` of the
transported identity of `V`. -/
theorem copyTransport_strandPass_triples (x : Bool) (U V : Detectors.Alpha.AWords (FObjY)) :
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
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm) *
        (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (FXl[x] ⊗ U))) Y.O.sort Y.O.res.ι)
            ((FCTY) (𝟙 V))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((copyAppendEquiv Y FXl[x] U).symm.prodCongr (Equiv.refl FYw[V]))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
            ((copyAppendEquiv Y FXl[x] U).symm.prodCongr (Equiv.refl FYw[V])))) := by
  kernel_exact strandCopyTransport_strandPass_triples Y (copyLiftLetter Y x) (copyStrandPassF Y x) (fun U U' => copyStrandPassF_tensor Y x U U') U V

section ReixAlgebra

variable {A B A' B' A'' B'' M1 M2 M1' M2' : Type} [Fintype M1] [Fintype M2] [Fintype M1'] [Fintype M2']

/-- The adjoint of a matrix read through composites of bijections. -/
theorem adj_reix_four {K : Matrix B A ℂ} {M : Matrix A B ℂ} (hK : K = Mᴴ) (R : A' ≃ A) (C : B' ≃ B) (ρ : A'' ≃ A')
    (σ : B'' ≃ B') (r : B'' ≃ B) (c : A'' ≃ A) (hr : ∀ y, r y = C (σ y)) (hc : ∀ y, c y = R (ρ y)) :
    K.submatrix r c = ((M.submatrix R C).submatrix ρ σ)ᴴ := by
  subst hK
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, hr, hc]

/-- The adjoint of a product of three matrices read through bijections. -/
theorem prod3_reix_adj (L : Matrix A M1 ℂ) (Bm : Matrix M1 M2 ℂ) (E : Matrix M2 M2 ℂ) (ρ : A' ≃ A) (μ : M1' ≃ M1)
    (σ : M2' ≃ M2) :
    ((L * Bm * E).submatrix ρ σ)ᴴ = (E.submatrix σ σ)ᴴ * (Bm.submatrix μ σ)ᴴ * (L.submatrix ρ μ)ᴴ := by
  rw [← Matrix.submatrix_mul_equiv _ _ _ σ _, ← Matrix.submatrix_mul_equiv _ _ _ μ _, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

end ReixAlgebra

section Cons

variable {Xc Wu Wv : Type} [Fintype Xc] [DecidableEq Xc] [Fintype Wu] [DecidableEq Wu] [Fintype Wv] [DecidableEq Wv]

/-- The pairs of coordinates of the strand and of `U ⊗ V`, read through `lB`, `eU`, `eV`. -/
abbrev strandConsSplitL (Z : Detectors.Alpha.AWords (FObjY)) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[Z] ≃ Xc) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv) : Fin Y.O.k × (Xc × (Wu × Wv)) ≃ Fin Y.O.k × (FYw[Z] × (FYw[U] × FYw[V])) :=
  (Equiv.refl _).prodCongr (lB.symm.prodCongr (eU.symm.prodCongr eV.symm))

/-- The pairs of coordinates of the lift and of `U ⊗ V`, read through `lB`, `eU`, `eV`. -/
abbrev consSplitL (x : Bool) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[FXl[x]] ≃ Xc) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv) : Fin Y.O.k × (Xc × (Wu × Wv)) ≃ Fin Y.O.k × (FYw[FXl[x]] × (FYw[U] × FYw[V])) :=
  strandConsSplitL Y (copyLiftLetter Y x) U V lB eU eV

/-- The coordinates after the passage through `V`, read through `lB`, `eU`, `eV`. -/
abbrev strandConsSplitM (Z : Detectors.Alpha.AWords (FObjY)) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[Z] ≃ Xc) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv) : Fin Y.O.k × (Wu × (Xc × Wv)) ≃ Fin Y.O.k × (FYw[U] × (FYw[Z] × FYw[V])) :=
  (Equiv.refl _).prodCongr (eU.symm.prodCongr (lB.symm.prodCongr eV.symm))

/-- The coordinates after the passage through `V`, read through `lB`, `eU`, `eV`. -/
abbrev consSplitM (x : Bool) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[FXl[x]] ≃ Xc) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv) : Fin Y.O.k × (Wu × (Xc × Wv)) ≃ Fin Y.O.k × (FYw[U] × (FYw[FXl[x]] × FYw[V])) :=
  strandConsSplitM Y (copyLiftLetter Y x) U V lB eU eV

/-- The columns of the passage through `U ⊗ V`, read through `lB`, `eU`, `eV`. -/
abbrev strandConsSplitR (Z : Detectors.Alpha.AWords (FObjY)) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[Z] ≃ Xc) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv) : (Fin Y.O.k × (Wu × Wv)) × Xc ≃ Fin Y.O.k × ((FYw[U] × FYw[V]) × FYw[Z]) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr ((eU.symm.prodCongr eV.symm).prodCongr lB.symm))

/-- The columns of the passage through `U ⊗ V`, read through `lB`, `eU`, `eV`. -/
abbrev consSplitR (x : Bool) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[FXl[x]] ≃ Xc) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv) : (Fin Y.O.k × (Wu × Wv)) × Xc ≃ Fin Y.O.k × ((FYw[U] × FYw[V]) × FYw[FXl[x]]) :=
  strandConsSplitR Y (copyLiftLetter Y x) U V lB eU eV

/-- The transported adjoint passage of a strand through a word of all the shores is the adjoint of the
transported passage (stated on the words of all the shores). -/
theorem strandCopyTransport_strandAdj_words (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U) (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ) (U : Detectors.Alpha.AWords (FObjY)) :
    (FCTY) (κ U) = ((FCTY) (p U))ᴴ :=
  hadj U

/-- The transported adjoint passage of the strand of the lift through a word of all the shores is the adjoint of the
transported passage (stated on the words of all the shores). -/
theorem copyTransport_strandAdj_words (x : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    (FCTY) (copyStrandPassFAdj Y x U) = ((FCTY) (copyStrandPassF Y x U))ᴴ := by
  kernel_exact strandCopyTransport_strandAdj_words Y (copyLiftLetter Y x) (copyStrandPassF Y x) (copyStrandPassFAdj Y x) (copyTransport_strandAdj Y x) U

/-- The coordinates of the base word of `L ⊗ (U ⊗ V)`, read through `lB`, `eU`, `eV`. -/
abbrev strandConsRows (Z : Detectors.Alpha.AWords (FObjY)) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[Z] ≃ Xc) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv) : Fin Y.O.k × (Xc × (Wu × Wv)) ≃ Fin Y.O.k × FYw[Z ⊗ (U ⊗ V)] :=
  (Equiv.refl (Fin Y.O.k)).prodCongr ((lB.symm.prodCongr ((copyAppendEquiv Y U V).trans (eU.prodCongr eV)).symm).trans
    (copyAppendEquiv Y Z (U ⊗ V)).symm)

/-- The coordinates of the base word of `L ⊗ (U ⊗ V)`, read through `lB`, `eU`, `eV`. -/
abbrev consRows (x : Bool) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[FXl[x]] ≃ Xc) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv) : Fin Y.O.k × (Xc × (Wu × Wv)) ≃ Fin Y.O.k × FYw[FXl[x] ⊗ (U ⊗ V)] :=
  strandConsRows Y (copyLiftLetter Y x) U V lB eU eV

/-- The coordinates of the base word of `(U ⊗ V) ⊗ L`, read through `eU`, `eV`, `lB`. -/
abbrev strandConsCols (Z : Detectors.Alpha.AWords (FObjY)) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[Z] ≃ Xc) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv) : (Fin Y.O.k × (Wu × Wv)) × Xc ≃ Fin Y.O.k × FYw[(U ⊗ V) ⊗ Z] :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl (Fin Y.O.k)).prodCongr
    ((((copyAppendEquiv Y U V).trans (eU.prodCongr eV)).symm.prodCongr lB.symm).trans
      (copyAppendEquiv Y (U ⊗ V) Z).symm))

/-- The coordinates of the base word of `(U ⊗ V) ⊗ L`, read through `eU`, `eV`, `lB`. -/
abbrev consCols (x : Bool) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[FXl[x]] ≃ Xc) (eU : FYw[U] ≃ Wu)
    (eV : FYw[V] ≃ Wv) : (Fin Y.O.k × (Wu × Wv)) × Xc ≃ Fin Y.O.k × FYw[(U ⊗ V) ⊗ FXl[x]] :=
  strandConsCols Y (copyLiftLetter Y x) U V lB eU eV

/-- **The transported copy through `U ⊗ V`** (Lemma 15.17): the transported adjoint passage of the strand of the
lift through `U ⊗ V`, on the coordinates of the copy, is the adjoint passage through `V` through the passage of the
reference past `U`, then the adjoint passage through `U` beside `V`, then the transported identity of `V` beside the
lift and `U`. -/
theorem strandCopyTransport_strandAdj_cons (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U) (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (htens : CopyPassesTensor Y (Z := Z) p) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[Z] ≃ Xc)
    (eU : FYw[U] ≃ Wu) (eV : FYw[V] ≃ Wv) :
    ((FCTY) (κ (U ⊗ V))).submatrix
        (strandConsRows Y Z U V lB eU eV) (strandConsCols Y Z U V lB eU eV) =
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
        (strandConsSplitR Y Z U V lB eU eV) (strandConsSplitM Y Z U V lB eU eV))ᴴ := by
  have h1 := strandCopyTransport_strandAdj_words Y Z p κ hadj (U ⊗ V)
  have h2 := strandCopyTransport_strandPass_triples Y Z p htens U V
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
  have e123 := e12.trans (prod3_reix_adj _ _ _ _ (strandConsSplitM Y Z U V lB eU eV) _)
  exact e123

/-- **The transported copy through `U ⊗ V`** (Lemma 15.17): the transported adjoint passage of the strand of the
lift through `U ⊗ V`, on the coordinates of the copy, is the adjoint passage through `V` through the passage of the
reference past `U`, then the adjoint passage through `U` beside `V`, then the transported identity of `V` beside the
lift and `U`. -/
theorem copyTransport_strandAdj_cons (x : Bool) (U V : Detectors.Alpha.AWords (FObjY)) (lB : FYw[FXl[x]] ≃ Xc)
    (eU : FYw[U] ≃ Wu) (eV : FYw[V] ≃ Wv) :
    ((FCTY) (copyStrandPassFAdj Y x (U ⊗ V))).submatrix
        (consRows Y x U V lB eU eV) (consCols Y x U V lB eU eV) =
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
        (consSplitR Y x U V lB eU eV) (consSplitM Y x U V lB eU eV))ᴴ := by
  kernel_exact strandCopyTransport_strandAdj_cons Y (copyLiftLetter Y x) (copyStrandPassF Y x) (copyStrandPassFAdj Y x) (copyTransport_strandAdj Y x) (fun U U' => copyStrandPassF_tensor Y x U U') U V lB eU eV

end Cons

end RNatCell

end SymPlGH.Evaluation.Odd.Record
