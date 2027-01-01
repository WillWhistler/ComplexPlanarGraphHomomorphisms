module

public import SymPlGH.Evaluation.Odd.Record.PhysMemberUnit
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootShape

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint of an opened map whose value at the unit is realized

Lemma 13.28 (the regular projection is central for the full product of the frame; reflection takes the
adjoint), Lemma 13.19 (in the central case restriction at `1_K` is inverse to the extension), Lemma 15.17.

A left-linear opened map is the reference multiplied into its value at the unit `φ`, so the value at the unit of its
adjoint is `(1 ⊗ φ^*)(m^* η ⊗ 1)`. When the product `m = ι^* F (ι ⊗ ι)` is compressed from a product `F` for which the
range projection `ι ι^*` is central, the adjoint of `F` carries `U` to the coproduct of the compressed unit `ι^* U`
read on the first leg, `(ι^* ⊗ 1) F^* U = (1 ⊗ ι) m^* ι^* U` (`kron_conjTranspose_fullMul`). So at a placement of the
member frame, given a member of the frame into two frames carrying a member state of the unit to the coproduct of the
unit read on the first leg, the palette being closed under adjoints, the adjoint of a member realizing `φ` beside the
frame after that member on the frame state beside the identity realizes the value at the unit of the adjoint
(`LinePlacement.uRealized_oadj_of_comul`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Typed PhysicalFrame RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

/-- **The coproduct of the unit read through an isometry onto a range central for the product** (Lemma 13.28: the
regular projection is central for the full product of the frame): when `P = ι ι^*` passes the product on either
factor, `(ι^* ⊗ 1) F^* U = (1 ⊗ ι) μ^* ι^* U` for the compressed product `μ = ι^* F (ι ⊗ ι)`. -/
theorem kron_conjTranspose_fullMul {T Rg : Type} [Fintype T] [DecidableEq T] [Fintype Rg] [DecidableEq Rg]
    (ι : Matrix T Rg ℂ) (hι : ιᴴ * ι = 1) (F : Matrix T (T × T) ℂ) (U : Matrix T Unit ℂ)
    (hL : F * ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) = ι * ιᴴ * F)
    (hR : F * ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * F) :
    (ιᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (Fᴴ * U) = ((1 : Matrix Rg Rg ℂ) ⊗ₖ ι) * ((ιᴴ * F * (ι ⊗ₖ ι))ᴴ * (ιᴴ * U)) := by
  have hP : (ι * ιᴴ)ᴴ = ι * ιᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hLa : ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) * Fᴴ = Fᴴ * (ι * ιᴴ) := by
    have h := congrArg Matrix.conjTranspose hL
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hP,
      Matrix.conjTranspose_one] at h
  have hRa : ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) * Fᴴ = Fᴴ * (ι * ιᴴ) := by
    have h := congrArg Matrix.conjTranspose hR
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hP,
      Matrix.conjTranspose_one] at h
  have hιP : ιᴴ * (ι * ιᴴ) = ιᴴ := by rw [← Matrix.mul_assoc, hι, Matrix.one_mul]
  have hPP : ι * ιᴴ * (ι * ιᴴ) = ι * ιᴴ := by rw [Matrix.mul_assoc, hιP]
  have eL : (ιᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (Fᴴ * U) = (ιᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (Fᴴ * (ι * ιᴴ * U)) := by
    calc (ιᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (Fᴴ * U)
        = ((ιᴴ * (ι * ιᴴ)) ⊗ₖ ((1 : Matrix T T ℂ) * 1)) * (Fᴴ * U) := by rw [hιP, Matrix.one_mul]
      _ = (ιᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) * Fᴴ) * U) := by
          rw [Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hLa, Matrix.mul_assoc]
  have eR : ((1 : Matrix Rg Rg ℂ) ⊗ₖ ι) * ((ιᴴ * F * (ι ⊗ₖ ι))ᴴ * (ιᴴ * U)) =
      (ιᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (Fᴴ * (ι * ιᴴ * U)) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose]
    have k1 : ((1 : Matrix Rg Rg ℂ) ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ) =
        (ιᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    calc ((1 : Matrix Rg Rg ℂ) ⊗ₖ ι) * ((ιᴴ ⊗ₖ ιᴴ) * (Fᴴ * ι) * (ιᴴ * U))
        = (((1 : Matrix Rg Rg ℂ) ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ)) * Fᴴ * (ι * (ιᴴ * U)) := by simp only [Matrix.mul_assoc]
      _ = (ιᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) * Fᴴ) * (ι * (ιᴴ * U)) := by
          rw [k1]; simp only [Matrix.mul_assoc]
      _ = (ιᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (Fᴴ * (ι * ιᴴ)) * (ι * (ιᴴ * U)) := by rw [hRa]
      _ = _ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ιᴴ ι, hι, Matrix.one_mul]
  rw [eL, eR]

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (ι : Matrix T D.Reg ℂ) (laws : D.Laws)

variable {Lp ι laws}

/-- **The value at the unit of the adjoint of an opened map commuting with the left multiplications is realized when
that of the map is** (Lemmas 13.19, 13.28 and 15.17), given a member `W` of the frame into two frames whose value on a
member state `w` compressing the unit is the coproduct of the unit read through the isometry on the second leg,
`(ι^* ⊗ 1) W w = (1 ⊗ ι) m^* η`, the palette being closed under adjoints: the adjoint of the member of the map beside
the frame, after `W` on the frame state beside the identity. -/
theorem uRealized_oadj_of_comul (adj : Rp.AdjointClosed) {w : T → ℂ}
    (hw : (Matrix.of fun t (_ : Unit) => w t : Matrix T Unit ℂ) ∈ Rp.ScaledMem
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart)
    (hunit : ∀ r, L.complexEmbedding (D.unit r) = (ιᴴ *ᵥ w) r)
    {Wμ : Matrix (Shape.Idx T D.letterDim (.prod .ref .ref)) (Shape.Idx T D.letterDim .ref) ℂ}
    (hWμ : Lp.ShapeMem .ref (.prod .ref .ref) Wμ)
    (hK : (ιᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (Wμ * Matrix.of fun t (_ : Unit) => w t) =
      ((1 : Matrix D.Reg D.Reg ℂ) ⊗ₖ ι) * ((D.mulMat.map L.complexEmbedding)ᴴ *
        (ιᴴ * Matrix.of fun t (_ : Unit) => w t)))
    {u v : List (Fin D.letters)} {f : D.OMap u v} (hc : D.LeftComm laws f) (h : Lp.URealized ι laws f) :
    Lp.URealized ι laws (oadj laws f) := by
  obtain ⟨M, hM, hO⟩ := h
  set wc : Matrix T Unit ℂ := Matrix.of fun t (_ : Unit) => w t with hwc
  refine ⟨((1 : Matrix T T ℂ) ⊗ₖ Mᴴ) *
      (((1 : Matrix (Shape.Idx T D.letterDim (.prod (.prod .ref .ref) (.word v)))
        (Shape.Idx T D.letterDim (.prod (.prod .ref .ref) (.word v))) ℂ).submatrix (Equiv.prodAssoc _ _ _).symm id) *
      ((Wμ ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) * frameStateBeside w v)), ?_, ?_⟩
  · exact Lp.shapeMem_comp (Lp.shapeMem_comp (Lp.shapeMem_comp (Lp.shapeMem_frameStateBeside hw v)
      (Lp.shapeMem_kron hWμ (Lp.shapeMem_one (.word v))))
      (Lp.shapeMem_assoc .ref .ref (.word v))) (Lp.shapeMem_kron (Lp.shapeMem_one .ref) (Lp.shapeMem_adjoint adj hM))
  · have eX := eq_mul_unitRead laws hc
    ext ⟨r, y⟩ z
    have hKe : ∀ t₂ : T, ∑ t : T, star (ι t r) * (Wμ * wc) (t, t₂) () =
        ∑ b : D.Reg, ι t₂ b * ∑ r' : D.Reg, star (L.complexEmbedding (D.mul r' (r, b))) *
          L.complexEmbedding (D.unit r') := by
      intro t₂
      have e := congrFun (congrFun hK (r, t₂)) ()
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply, Matrix.map_apply, mulMat, hwc, Matrix.mulVec, dotProduct, hunit,
        Finset.mul_sum] using e
    have hRe : ((D.unitRead (atUnit (D.regAlgebra laws) (oadj laws f))).map L.complexEmbedding) (r, y) z =
        ∑ r' : D.Reg, L.complexEmbedding (D.unit r') *
          star (L.complexEmbedding (atUnit (D.regAlgebra laws) f (r', z) (r, y))) := by
      simp only [Matrix.map_apply, RecordDatum.unitRead, Matrix.of_apply, map_sum, map_mul, atUnit_oadj]
      refine Finset.sum_congr rfl fun r' _ => ?_
      have e := congrFun (congrFun (laws.map_adj (atUnit (D.regAlgebra laws) f)) (r, y)) (r', z)
      rw [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.map_apply] at e
      rw [e]
    have hXe : ∀ r' : D.Reg, atUnit (D.regAlgebra laws) f (r', z) (r, y) =
        ∑ b : D.Reg, D.mul r' (r, b) * D.unitRead (atUnit (D.regAlgebra laws) f) (b, z) y := by
      intro r'
      rw [congrFun (congrFun eX (r', z)) (r, y)]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
        Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, RecordDatum.regAlgebra, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, one_mul]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have hΦ : ∀ b : D.Reg, L.complexEmbedding (D.unitRead (atUnit (D.regAlgebra laws) f) (b, z) y) =
        ∑ t₂ : T, star (ι t₂ b) * M (t₂, z) y := by
      intro b
      have e := congrFun (congrFun hO (b, z)) y
      rw [Matrix.map_apply] at e
      rw [← e]
      simp only [lineOpenR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    have hM' : ∀ t : T, (((1 : Matrix T T ℂ) ⊗ₖ Mᴴ) *
        (((1 : Matrix (Shape.Idx T D.letterDim (.prod (.prod .ref .ref) (.word v)))
          (Shape.Idx T D.letterDim (.prod (.prod .ref .ref) (.word v))) ℂ).submatrix (Equiv.prodAssoc _ _ _).symm id) *
        ((Wμ ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) * frameStateBeside w v))) (t, y) z =
        ∑ t₂ : T, star (M (t₂, z) y) * (Wμ * wc) (t, t₂) () := by
      intro t
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, frameStateBeside, Matrix.of_apply,
        Matrix.conjTranspose_apply, id, hwc, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, mul_ite, mul_zero]
    rw [hRe]
    have hL : (lineOpenR ι (.prod .ref (.word u)) * (((1 : Matrix T T ℂ) ⊗ₖ Mᴴ) *
        (((1 : Matrix (Shape.Idx T D.letterDim (.prod (.prod .ref .ref) (.word v)))
          (Shape.Idx T D.letterDim (.prod (.prod .ref .ref) (.word v))) ℂ).submatrix (Equiv.prodAssoc _ _ _).symm id) *
        ((Wμ ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) * frameStateBeside w v)))) (r, y) z =
        ∑ t : T, star (ι t r) * (((1 : Matrix T T ℂ) ⊗ₖ Mᴴ) *
        (((1 : Matrix (Shape.Idx T D.letterDim (.prod (.prod .ref .ref) (.word v)))
          (Shape.Idx T D.letterDim (.prod (.prod .ref .ref) (.word v))) ℂ).submatrix (Equiv.prodAssoc _ _ _).symm id) *
        ((Wμ ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) * frameStateBeside w v)))
          (t, y) z := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [lineOpenR, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, mul_ite,
        mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hL]
    simp only [hM', Finset.mul_sum]
    rw [Finset.sum_comm]
    have e1 : ∀ t₂ : T, ∑ t : T, star (ι t r) * (star (M (t₂, z) y) * (Wμ * wc) (t, t₂) ()) =
        star (M (t₂, z) y) * ∑ b : D.Reg, ι t₂ b * ∑ r' : D.Reg, star (L.complexEmbedding (D.mul r' (r, b))) *
          L.complexEmbedding (D.unit r') := by
      intro t₂
      rw [← hKe t₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp only [e1, hXe, map_sum, map_mul, hΦ, _root_.star_sum, star_mul', Finset.mul_sum]
    have hswap : ∀ F : T → D.Reg → D.Reg → ℂ, ∑ t, ∑ b, ∑ r', F t b r' = ∑ r', ∑ b, ∑ t, F t b r' := by
      intro F
      rw [Finset.sum_comm]
      calc ∑ b, ∑ t, ∑ r', F t b r' = ∑ b, ∑ r', ∑ t, F t b r' :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ r', ∑ b, ∑ t, F t b r' := Finset.sum_comm
    refine (hswap fun t b r' => star (M (t, z) y) * (ι t b * (star (L.complexEmbedding (D.mul r' (r, b))) *
      L.complexEmbedding (D.unit r')))).trans ?_
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
    rw [_root_.star_star]
    ring



end LinePlacement

end SymPlGH.Evaluation.Odd.Record
