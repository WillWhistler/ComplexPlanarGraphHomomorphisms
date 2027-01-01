module

public import SymPlGH.Evaluation.Frames.CarrierRightUnit
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndAction
public import SymPlGH.Core.SquareBundlePassage
public import SymPlGH.Core.ProbeHalfBraidRangeChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# Mates and cables of natural passages (Lemmas 13.4 and 15.16)

Lemma 15.16 and Theorem 15.11 (the genuine mates).

A carrier `P` is *self-mate* when the block of every code passage at `(a, b)` is the transpose of the
block at `(b, a)`; a carrier `Y'` is the *mate* of `Y` when its blocks are the transposed blocks of `Y`
at the exchanged labels. For a passage `c : P ⊗ Y → Y ⊗ P` natural for the codes, its genuine mate
`checkerboardMatePassage c` is natural from `P ⊗ Y'` to `Y' ⊗ P` when `P` is self-mate
(`Carrier.Hom.mate`); the successive passage of two natural passages through `Y ⊗ Z` is natural
(`Carrier.Hom.successive`). On matrices, the transport by a chart commutes with mates (conjugating the
chart), with successive passages (tensoring the charts) and with compression
(`checkerboardMatePassage_transport`, `successiveCarrierPassage_transport`,
`restrictProbePassage_transport`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {X Y Z D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D]

/-- **The mate of a transported passage** is the transport of the mate by the conjugate chart. -/
theorem checkerboardMatePassage_transport (U : Matrix Y X ℂ) (L : Matrix (X × D) (D × X) ℂ) :
    checkerboardMatePassage (transportCodePassage U L) =
      transportCodePassage (U.map star) (checkerboardMatePassage L) := by
  ext ⟨i, a⟩ ⟨b, j⟩
  change passageBlock (transportCodePassage U L) b a j i =
    passageBlock (transportCodePassage (U.map star) (checkerboardMatePassage L)) a b i j
  have block : passageBlock (checkerboardMatePassage L) a b = (passageBlock L b a)ᵀ := by
    ext x y
    rfl
  have t1 : (Uᴴ)ᵀ = U.map star := by ext; simp
  have t2 : (U.map star)ᴴ = Uᵀ := by ext; simp
  rw [transportCodePassage_block, transportCodePassage_block, block, t2,
    ← transpose_apply (U * passageBlock L b a * Uᴴ) i j, transpose_mul, transpose_mul, t1,
    Matrix.mul_assoc]

/-- **The successive passage of transported passages** is the transport by the tensor of the charts. -/
theorem successiveCarrierPassage_transport {X' Y' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y']
    [DecidableEq Y'] (U : Matrix X' X ℂ) (V : Matrix Y' Y ℂ) (p : Matrix (X × D) (D × X) ℂ)
    (q : Matrix (Y × D) (D × Y) ℂ) :
    successiveCarrierPassage (transportCodePassage U p) (transportCodePassage V q) =
      transportCodePassage (U ⊗ₖ V) (successiveCarrierPassage p q) := by
  ext ⟨u, d⟩ ⟨d', u'⟩
  change passageBlock (successiveCarrierPassage (transportCodePassage U p) (transportCodePassage V q))
      d d' u u' = passageBlock (transportCodePassage (U ⊗ₖ V) (successiveCarrierPassage p q)) d d' u u'
  rw [passageBlock_successiveCarrierPassage, transportCodePassage_block,
    passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_mul]
  simp only [transportCodePassage_block, conjTranspose_kronecker, mul_kronecker_mul]

/-- **The compression of a transported passage** is the compression by the pulled-back chart. -/
theorem restrictProbePassage_transport {X' A : Type} [Fintype X'] [DecidableEq X'] [Fintype A]
    (J : Matrix X' A ℂ) (U : Matrix X' X ℂ) (R : Matrix (X × D) (D × X) ℂ) :
    restrictProbePassage J (transportCodePassage U R) = restrictProbePassage (Uᴴ * J) R := by
  ext ⟨i, a⟩ ⟨b, j⟩
  simp only [restrictProbePassage, of_apply, transportCodePassage_block, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

end SymPlGH.CopyPartition

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The successive passage through `Y ⊗ Z`** is the composite of the two passages with the
associators. -/
theorem successiveCarrierPassage_eq_assocMat (g : Matrix (Y × X) (X × Y) ℂ)
    (h : Matrix (Z × X) (X × Z) ℂ) :
    successiveCarrierPassage g h = assocMat Y Z X * (((1 : Matrix Y Y ℂ) ⊗ₖ h) *
      ((assocMat Y X Z)ᴴ * ((g ⊗ₖ (1 : Matrix Z Z ℂ)) * assocMat X Y Z))) := by
  ext ⟨⟨a, b⟩, x⟩ ⟨x', ⟨a', b'⟩⟩
  rw [assocMat_mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply, assocMat, of_apply]
  change passageBlock (successiveCarrierPassage g h) x x' (a, b) (a', b') = _
  rw [passageBlock_successiveCarrierPassage]
  simp only [Matrix.sum_apply, kroneckerMap_apply, passageBlock]
  simp only [ite_and, apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- **The successive passage of two natural passages is natural.** -/
theorem Hom.successive {P : F.Carrier X} {Q : F.Carrier Y} {R : F.Carrier Z}
    {g : Matrix (Y × X) (X × Y) ℂ} {h : Matrix (Z × X) (X × Z) ℂ}
    (hg : Hom (P.tensor Q) (Q.tensor P) g) (hh : Hom (P.tensor R) (R.tensor P) h) :
    Hom (P.tensor (Q.tensor R)) ((Q.tensor R).tensor P) (successiveCarrierPassage g h) := by
  rw [successiveCarrierPassage_eq_assocMat]
  exact ((((Hom.assoc P Q R).comp (hg.kron (Hom.id R))).comp (Hom.assoc Q P R).adjoint).comp
    ((Hom.id Q).kron hh)).comp (Hom.assoc Q R P)

/-- The blocks of a tensor carrier. -/
theorem passageBlock_tensor (P : F.Carrier X) (Q : F.Carrier Y) (s : σ) (a b : F.X s) :
    passageBlock ((P.tensor Q).pass s) a b =
      ∑ k, passageBlock (P.pass s) k b ⊗ₖ passageBlock (Q.pass s) a k := by
  rw [tensor_pass, passageBlock_successiveCarrierPassage]

/-- **The genuine mate of a natural passage is natural** for the mate carrier, when the passed carrier
is self-mate. -/
theorem Hom.mate {P : F.Carrier X} {Q Q' : F.Carrier Y} {c : Matrix (Y × X) (X × Y) ℂ}
    (hP : ∀ s a b, passageBlock (P.pass s) a b = (passageBlock (P.pass s) b a)ᵀ)
    (hQ : ∀ s a b, passageBlock (Q'.pass s) a b = (passageBlock (Q.pass s) b a)ᵀ)
    (h : Hom (P.tensor Q) (Q.tensor P) c) :
    Hom (P.tensor Q') (Q'.tensor P) (checkerboardMatePassage c) := by
  intro s a b
  have mate : checkerboardMatePassage c = cᵀ.submatrix (Equiv.prodComm Y X) (Equiv.prodComm X Y) := by
    ext ⟨i, x⟩ ⟨x', j⟩
    rfl
  have left : passageBlock ((Q'.tensor P).pass s) a b =
      ((passageBlock ((P.tensor Q).pass s) b a)ᵀ).submatrix (Equiv.prodComm Y X)
        (Equiv.prodComm Y X) := by
    rw [passageBlock_tensor, passageBlock_tensor]
    ext ⟨y, x⟩ ⟨y', x'⟩
    simp only [Matrix.sum_apply, submatrix_apply, transpose_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, kroneckerMap_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hQ s k b, hP s a k]
    simp only [transpose_apply]
    ring
  have right : passageBlock ((P.tensor Q').pass s) a b =
      ((passageBlock ((Q.tensor P).pass s) b a)ᵀ).submatrix (Equiv.prodComm X Y)
        (Equiv.prodComm X Y) := by
    rw [passageBlock_tensor, passageBlock_tensor]
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Matrix.sum_apply, submatrix_apply, transpose_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, kroneckerMap_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hP s k b, hQ s a k]
    simp only [transpose_apply]
    ring
  rw [left, right, mate, submatrix_mul_equiv, submatrix_mul_equiv, ← transpose_mul, ← transpose_mul,
    h s b a]

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier
