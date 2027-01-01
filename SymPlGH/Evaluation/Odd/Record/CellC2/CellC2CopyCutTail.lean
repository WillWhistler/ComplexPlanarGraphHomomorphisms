module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutKCons
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutRelCons
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation


/-!
# The tail of the cell-level cut at a list of codes with one more code (Lemmas 15.17 and 13.19)

Lemma 15.17 (the copies over the position pairs, the merges made one pair at a time),
Lemma 13.19 (the passage through a word is the successive passage through its letters).

At `t :: ts` and the pairs `cs`, the transported copy is the product of three factors (`cutK_cons`,
`copyTransport_strandAdj_cons`); the first is the passage of the lift through the copy word of the later codes, moved
past the cell word of `t` by the passage of the frame.

* `passInMat_merge_natural`, `adjoint_merge_flip`: a passage natural for a merge of the passed object stays natural in
  front of a spectator, and in the adjoint direction;
* `copyCutTail_algebra` (matrix algebra): the adjoint of a passage `g` moved past a word `Wt` by `Pw`, after the merge
  `s m` of all the pairs, is the merge `m` of the later pairs after the passage relative to the later pairs moved past
  `Wt` by the passage `A` of `Wt` through the frame with the later pairs, after the first merge `s`; from the cut at the
  later pairs on the range `Vr`, the naturality `A (m ⊗ 1) = (1 ⊗ m) Pw`, and the range condition `hR`;
* `copyCut_K_tailPass`, `copyCut_L_tailPass`: the transported copy of the later codes is the adjoint of their passage,
  and the first factor at `t :: ts` is that passage moved past the cell word of `t`, on the coordinates of the cell
  words;
* `copyCut_tail`: **the tail of the cut at `t :: ts`**: the first factor of the transported copy after the merge at
  `cs` is the merge of the later pairs after the passage of the lift through the later codes relative to their pairs,
  moved past the cell word of `t` by its passage through the frame with the later pairs, after the merge of the first
  pair; from the cut at `ts` and the later pairs in star form, on the range named in `hR`;
* `strandCopyCut_K_tailPass`, `strandCopyCut_L_tailPass`, `strandCopyCut_tail`: the same at a cut strand `A` with the
  cut `e`, its carried word `Z` read through `eZ`, its passages `p` and the adjoint passages `κ` with transports the
  adjoints (`hadj`); the vacuum statements are their instances at the lift.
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

section TailAlgebra

/-- A map beside two spectators, read on reassociated coordinates. -/
theorem kron_one_one_reassoc {A B Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    (m : Matrix A B ℂ) :
    ((m ⊗ₖ (1 : Matrix Z Z ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc A Z Y).symm
        (Equiv.prodAssoc B Z Y).symm = m ⊗ₖ (1 : Matrix (Z × Y) (Z × Y) ℂ) := by
  ext ⟨a, z, y⟩ ⟨b, z', y'⟩
  simp only [Matrix.submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    Prod.mk.injEq]
  split_ifs <;> simp_all

/-- A map between two spectators, read on reassociated coordinates. -/
theorem one_kron_one_reassoc {A B Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    (m : Matrix A B ℂ) :
    (((1 : Matrix Z Z ℂ) ⊗ₖ m) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Z A Y).symm
        (Equiv.prodAssoc Z B Y).symm = (1 : Matrix Z Z ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨z, a, y⟩ ⟨z', b, y'⟩
  simp only [Matrix.submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply]
  ring

/-- The passage in front of `Y` is the passage beside `Y`, reassociated. -/
theorem passInMat_kron_reassoc {Z Xa Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Z × Xa) (Xa × Z) ℂ) :
    passInMat c Y = (c ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Z Xa Y).symm
      (Equiv.prodAssoc Xa Z Y).symm := by
  ext ⟨z, a, y⟩ ⟨a', z', y'⟩
  simp [passInMat, Matrix.kroneckerMap_apply]

/-- **A passage natural for a map of the passed object, in front of a spectator**: if `c' (m ⊗ 1) = (1 ⊗ m) c`,
the passages in front of `Y` satisfy the same relation. -/
theorem passInMat_merge_natural {Z Xa Xb Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Xa] [DecidableEq Xa]
    [Fintype Xb] [DecidableEq Xb] [Fintype Y] [DecidableEq Y] (c' : Matrix (Z × Xb) (Xb × Z) ℂ)
    (c : Matrix (Z × Xa) (Xa × Z) ℂ) (m : Matrix Xb Xa ℂ)
    (h : c' * (m ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ m) * c) :
    passInMat c' Y * (m ⊗ₖ (1 : Matrix (Z × Y) (Z × Y) ℂ)) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Y Y ℂ))) * passInMat c Y := by
  have hk : (c' ⊗ₖ (1 : Matrix Y Y ℂ)) * ((m ⊗ₖ (1 : Matrix Z Z ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (((1 : Matrix Z Z ℂ) ⊗ₖ m) ⊗ₖ (1 : Matrix Y Y ℂ)) * (c ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, h, mul_kronecker_mul]
  rw [passInMat_kron_reassoc c', passInMat_kron_reassoc c, ← kron_one_one_reassoc m, ← one_kron_one_reassoc m,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hk]

variable {T Zr ZT Wt Wr X Cr C : Type} [Fintype T] [DecidableEq T] [Fintype Zr] [DecidableEq Zr] [Fintype ZT]
  [DecidableEq ZT] [Fintype Wt] [DecidableEq Wt] [Fintype Wr] [DecidableEq Wr] [Fintype X] [DecidableEq X]
  [Fintype Cr] [Fintype C]

omit [Fintype T] [DecidableEq T] [Fintype Zr] [DecidableEq Zr] [Fintype ZT] [DecidableEq ZT] [Fintype Wt]
  [DecidableEq Wt] [Fintype Wr] [DecidableEq Wr] [Fintype X] [DecidableEq X] [Fintype Cr] [Fintype C] in
/-- A product read through a bijection of the inner coordinates on the left factor. -/
theorem tail_submatrix_id_mul {A B B' D : Type} [Fintype B] [Fintype B'] (M : Matrix A B ℂ) (e : B' ≃ B)
    (N : Matrix B' D ℂ) : M.submatrix id e * N = M * N.submatrix e.symm id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [← e.sum_comp]
  simp

/-- The merge of two successive merges beside the word, then beside the lift. -/
theorem merge_comp_beside {W : Type} [Fintype W] [DecidableEq W] (s : Matrix (T × ZT) (T × Zr) ℂ)
    (m : Matrix (T × Zr) T ℂ) (V' : Matrix (((T × ZT) × W) × X) C ℂ) :
    (((s * m) ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V' =
      ((m ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) *
        (((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V') := by
  have e : (s * m) ⊗ₖ (1 : Matrix W W ℂ) = (s ⊗ₖ (1 : Matrix W W ℂ)) * (m ⊗ₖ (1 : Matrix W W ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [e, conjTranspose_mul, ← Matrix.mul_assoc]
  first | refine congrArg (fun t => t * _) ?_ | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- The merge beside the cell words and the lift, read with the lift last. -/
theorem merge_beside_rows {W : Type} [Fintype W] [DecidableEq W] (eW : W ≃ Wt × Wr) (m : Matrix (T × Zr) T ℂ) :
    ((m ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)).submatrix
        ((Equiv.prodAssoc T W X).trans ((Equiv.refl T).prodCongr ((eW.prodCongr (Equiv.refl X)).trans
          (Equiv.prodAssoc Wt Wr X)))).symm
        (((Equiv.refl (T × Zr)).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
          (eW.symm.prodCongr (Equiv.refl X)))).trans (Equiv.prodAssoc (T × Zr) W X).symm) =
      mᴴ ⊗ₖ (1 : Matrix (Wt × (Wr × X)) (Wt × (Wr × X)) ℂ) := by
  ext ⟨a, u, v, x⟩ ⟨b, u', v', x'⟩
  simp only [Matrix.submatrix_apply, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, Prod.mk.injEq, star_mul', star_one, star_zero,
    apply_ite star, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> simp_all

/-- The merge beside a word and the lift, read with the lift last. -/
theorem merge_beside_rows' {Wv : Type} [Fintype Wv] [DecidableEq Wv] (m : Matrix (T × Zr) T ℂ) :
    ((m ⊗ₖ (1 : Matrix Wv Wv ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc T Wv X).symm
        (Equiv.prodAssoc (T × Zr) Wv X).symm =
      mᴴ ⊗ₖ (1 : Matrix (Wv × X) (Wv × X) ℂ) := by
  ext ⟨a, v, x⟩ ⟨b, v', x'⟩
  simp only [Matrix.submatrix_apply, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply,
    Equiv.prodAssoc_symm_apply, Prod.mk.injEq, star_mul', star_one, star_zero, apply_ite star]
  split_ifs <;> simp_all

/-- The merge beside the lift, then beside a word, read on the lift and the word. -/
theorem merge_beside_cols {Wv : Type} [Fintype Wv] [DecidableEq Wv] (m : Matrix (T × Zr) T ℂ) :
    (((mᴴ ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix Wv Wv ℂ)).submatrix (Equiv.prodAssoc T X Wv).symm id).submatrix id
        (Equiv.prodAssoc (T × Zr) X Wv).symm =
      mᴴ ⊗ₖ (1 : Matrix (X × Wv) (X × Wv) ℂ) := by
  ext ⟨a, x, v⟩ ⟨b, x', v'⟩
  simp only [Matrix.submatrix_apply, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, id,
    Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **The tail of the cut at `t :: ts`** (matrix algebra): the adjoint of the passage through the later word moved
past the first word, after the merge of all the pairs, is the merge of the later pairs after the passage relative to
the later pairs moved past the first word by the passage of the first word through the frame with the later pairs,
after the merge of the first pair; from the cut at the later pairs on the range `Vr`, the naturality of the passage
of the first word for the merge of the later pairs, and the range condition `hR`. -/
theorem copyCutTail_algebra {W : Type} [Fintype W] [DecidableEq W] (eW : W ≃ Wt × Wr)
    (Pw : Matrix (Wt × T) (T × Wt) ℂ) (A : Matrix (Wt × (T × Zr)) ((T × Zr) × Wt) ℂ)
    (m : Matrix (T × Zr) T ℂ) (s : Matrix (T × ZT) (T × Zr) ℂ) (g : Matrix (T × (Wr × X)) (T × (X × Wr)) ℂ)
    (Or : Matrix (((T × Zr) × X) × Wr) (((T × Zr) × Wr) × X) ℂ) (Vr : Matrix (((T × Zr) × Wr) × X) Cr ℂ)
    (V' : Matrix (((T × ZT) × W) × X) C ℂ) (Ψ : Matrix (Wt × Cr) C ℂ)
    (hN : A * (m ⊗ₖ (1 : Matrix Wt Wt ℂ)) = ((1 : Matrix Wt Wt ℂ) ⊗ₖ m) * Pw)
    (hN' : Pw * (mᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) = ((1 : Matrix Wt Wt ℂ) ⊗ₖ mᴴ) * A)
    (IH : ((mᴴ ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix Wr Wr ℂ)).submatrix (Equiv.prodAssoc T X Wr).symm id * Or *
        Vr = ((g.submatrix (Equiv.prodAssoc T Wr X) id)ᴴ) * (((m ⊗ₖ (1 : Matrix Wr Wr ℂ))ᴴ ⊗ₖ
          (1 : Matrix X X ℂ)) * Vr))
    (hR : passInMat A (Wr × X) * ((((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V').submatrix
        (((Equiv.refl (T × Zr)).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
          (eW.symm.prodCongr (Equiv.refl X)))).trans (Equiv.prodAssoc (T × Zr) W X).symm) id) =
      ((1 : Matrix Wt Wt ℂ) ⊗ₖ Vr.submatrix (Equiv.prodAssoc (T × Zr) Wr X).symm id) * Ψ) :
    ((ltensorMat Pw g).submatrix ((Equiv.prodAssoc T W X).trans ((Equiv.refl T).prodCongr
        ((eW.prodCongr (Equiv.refl X)).trans (Equiv.prodAssoc Wt Wr X)))) id)ᴴ *
        ((((s * m) ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V') =
      (mᴴ ⊗ₖ (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ)) *
        (ltensorMat A (Or.submatrix (Equiv.prodAssoc (T × Zr) X Wr).symm (Equiv.prodAssoc (T × Zr) Wr X).symm) *
          ((((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V').submatrix
            (((Equiv.refl (T × Zr)).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
              (eW.symm.prodCongr (Equiv.refl X)))).trans (Equiv.prodAssoc (T × Zr) W X).symm) id)) := by
  have hρρ : ∀ {Q : Type} (M : Matrix Q (T × (Wt × (Wr × X))) ℂ) (N : Matrix (T × (Wt × (Wr × X))) C ℂ),
      M.submatrix id ((Equiv.prodAssoc T W X).trans ((Equiv.refl T).prodCongr
        ((eW.prodCongr (Equiv.refl X)).trans (Equiv.prodAssoc Wt Wr X)))) *
        N.submatrix ((Equiv.prodAssoc T W X).trans ((Equiv.refl T).prodCongr
          ((eW.prodCongr (Equiv.refl X)).trans (Equiv.prodAssoc Wt Wr X)))) id = M * N := fun M N => by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have h1 : ((m ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) *
      (((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V') =
      ((mᴴ ⊗ₖ (1 : Matrix (Wt × (Wr × X)) (Wt × (Wr × X)) ℂ)) *
        ((((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V').submatrix
          (((Equiv.refl (T × Zr)).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
            (eW.symm.prodCongr (Equiv.refl X)))).trans (Equiv.prodAssoc (T × Zr) W X).symm) id)).submatrix
        ((Equiv.prodAssoc T W X).trans ((Equiv.refl T).prodCongr ((eW.prodCongr (Equiv.refl X)).trans
          (Equiv.prodAssoc Wt Wr X)))) id := by
    rw [← merge_beside_rows (X := X) eW m, Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix]
    simp only [Equiv.symm_comp_self, Function.id_comp, Matrix.submatrix_id_id]
  have hP : passInMat Pw (Wr × X) * (mᴴ ⊗ₖ (1 : Matrix (Wt × (Wr × X)) (Wt × (Wr × X)) ℂ)) =
      ((1 : Matrix Wt Wt ℂ) ⊗ₖ (mᴴ ⊗ₖ (1 : Matrix (Wr × X) (Wr × X) ℂ))) * passInMat A (Wr × X) :=
    passInMat_merge_natural Pw A mᴴ hN'
  have hP' : (passInMat Pw (X × Wr))ᴴ * ((1 : Matrix Wt Wt ℂ) ⊗ₖ (mᴴ ⊗ₖ (1 : Matrix (X × Wr) (X × Wr) ℂ))) =
      (mᴴ ⊗ₖ (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ)) * (passInMat A (X × Wr))ᴴ := by
    have h := congrArg Matrix.conjTranspose (passInMat_merge_natural (Y := X × Wr) A Pw m hN)
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using h.symm
  have hIH : gᴴ * ((mᴴ ⊗ₖ (1 : Matrix (Wr × X) (Wr × X) ℂ)) *
        Vr.submatrix (Equiv.prodAssoc (T × Zr) Wr X).symm id) =
      (mᴴ ⊗ₖ (1 : Matrix (X × Wr) (X × Wr) ℂ)) * (Or.submatrix (Equiv.prodAssoc (T × Zr) X Wr).symm
        (Equiv.prodAssoc (T × Zr) Wr X).symm * Vr.submatrix (Equiv.prodAssoc (T × Zr) Wr X).symm id) := by
    have e1 : (g.submatrix (Equiv.prodAssoc T Wr X) id)ᴴ * (((m ⊗ₖ (1 : Matrix Wr Wr ℂ))ᴴ ⊗ₖ
        (1 : Matrix X X ℂ)) * Vr) = gᴴ * ((mᴴ ⊗ₖ (1 : Matrix (Wr × X) (Wr × X) ℂ)) *
          Vr.submatrix (Equiv.prodAssoc (T × Zr) Wr X).symm id) := by
      rw [conjTranspose_submatrix, tail_submatrix_id_mul, ← merge_beside_rows' (X := X) m,
        Matrix.submatrix_mul_equiv]
    have e2 : ((mᴴ ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix Wr Wr ℂ)).submatrix (Equiv.prodAssoc T X Wr).symm id *
        Or * Vr = (mᴴ ⊗ₖ (1 : Matrix (X × Wr) (X × Wr) ℂ)) * (Or.submatrix (Equiv.prodAssoc (T × Zr) X Wr).symm
          (Equiv.prodAssoc (T × Zr) Wr X).symm * Vr.submatrix (Equiv.prodAssoc (T × Zr) Wr X).symm id) := by
      rw [← merge_beside_cols (X := X) (Wv := Wr) m, ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    rw [← e1, ← e2, IH]
  have hk : ∀ {Q₁ Q₂ Q₃ : Type} [Fintype Q₂] (a : Matrix Q₁ Q₂ ℂ) (b : Matrix Q₂ Q₃ ℂ),
      ((1 : Matrix Wt Wt ℂ) ⊗ₖ a) * ((1 : Matrix Wt Wt ℂ) ⊗ₖ b) = (1 : Matrix Wt Wt ℂ) ⊗ₖ (a * b) :=
    fun a b => by rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [merge_comp_beside, h1, conjTranspose_submatrix, hρρ, ltensorMat_adjoint, ltensorMat, ltensorMat]
  generalize ((((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V').submatrix
    (((Equiv.refl (T × Zr)).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
      (eW.symm.prodCongr (Equiv.refl X)))).trans (Equiv.prodAssoc (T × Zr) W X).symm) id) = Y0 at hR ⊢
  have s1 : (passInMat Pw (X × Wr))ᴴ * ((1 : Matrix Wt Wt ℂ) ⊗ₖ gᴴ) * passInMat Pw (Wr × X) *
        ((mᴴ ⊗ₖ (1 : Matrix (Wt × (Wr × X)) (Wt × (Wr × X)) ℂ)) * Y0) =
      (passInMat Pw (X × Wr))ᴴ * ((1 : Matrix Wt Wt ℂ) ⊗ₖ (gᴴ * ((mᴴ ⊗ₖ (1 : Matrix (Wr × X) (Wr × X) ℂ)) *
          Vr.submatrix (Equiv.prodAssoc (T × Zr) Wr X).symm id))) * Ψ := by
    rw [← hk, ← hk]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (passInMat Pw (Wr × X)), hP]
    simp only [Matrix.mul_assoc, hR]
  have s2 : (passInMat Pw (X × Wr))ᴴ * ((1 : Matrix Wt Wt ℂ) ⊗ₖ (gᴴ * ((mᴴ ⊗ₖ (1 : Matrix (Wr × X) (Wr × X) ℂ)) *
          Vr.submatrix (Equiv.prodAssoc (T × Zr) Wr X).symm id))) * Ψ =
      (mᴴ ⊗ₖ (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ)) * ((passInMat A (X × Wr))ᴴ *
        ((1 : Matrix Wt Wt ℂ) ⊗ₖ Or.submatrix (Equiv.prodAssoc (T × Zr) X Wr).symm
          (Equiv.prodAssoc (T × Zr) Wr X).symm) * passInMat A (Wr × X) * Y0) := by
    rw [hIH, ← hk, ← hk]
    simp only [Matrix.mul_assoc, hR]
    rw [← Matrix.mul_assoc (passInMat Pw (X × Wr))ᴴ, hP', Matrix.mul_assoc]
  exact s1.trans s2

/-- The naturality of a passage for a merge, from that of its adjoint. -/
theorem adjoint_merge_flip {Wt T F : Type} [Fintype Wt] [DecidableEq Wt] [Fintype T] [Fintype F]
    (Pw : Matrix (Wt × T) (T × Wt) ℂ) (A : Matrix (Wt × F) (F × Wt) ℂ) (m : Matrix F T ℂ)
    (h : Aᴴ * ((1 : Matrix Wt Wt ℂ) ⊗ₖ m) = (m ⊗ₖ (1 : Matrix Wt Wt ℂ)) * Pwᴴ) :
    Pw * (mᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) = ((1 : Matrix Wt Wt ℂ) ⊗ₖ mᴴ) * A := by
  have e := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at e
  exact e.symm

/-- The coordinates of a passage beside a word in front of a second word and the lift, read on the cons coordinates,
are those read through the three identifications, reassociated. -/
theorem tail_reix_cons {K Z Z' V V' X X' Q : Type} (M : Matrix (K × (Z' × (V' × X'))) Q ℂ) (f : Z' ≃ Z) (eV : V' ≃ V)
    (lB : X' ≃ X) {R : Type} {cM : R → Q} :
    (M.submatrix ((Equiv.refl K).prodCongr (Equiv.prodAssoc Z' V' X')) id).submatrix
        ((Equiv.prodAssoc K (Z × V) X).trans ((Equiv.refl K).prodCongr ((f.symm.prodCongr eV.symm).prodCongr
          lB.symm))) cM =
      (M.submatrix ((Equiv.refl K).prodCongr (f.symm.prodCongr (eV.symm.prodCongr lB.symm))) cM).submatrix
        ((Equiv.prodAssoc K (Z × V) X).trans ((Equiv.refl K).prodCongr (Equiv.prodAssoc Z V X))) id := by
  ext ⟨⟨a, u, v⟩, w⟩ j
  rfl

end TailAlgebra

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY
  Notation.FRngY Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY
  Notation.FEWY Notation.FBWY Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl
  Notation.XC Notation.WT_WR_etc Notation.ZR_ZT Notation.UT_VR Notation.LObjY

section Tail

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

set_option hygiene false in
local notation "XCA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix XCA XCA ℂ)

set_option hygiene false in
local notation "VRA" => strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)

set_option hygiene false in
local notation "VTA" => strandListPresentProj Y N Sw e (t :: ts) * (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA)

set_option hygiene false in
local notation "RHOA" => ((Equiv.refl (Fin Y.O.k × ZR)).prodCongr ((Equiv.prodAssoc WT WR XCA).symm.trans
  ((Equiv.refl WTT).symm.prodCongr (Equiv.refl XCA)))).trans (Equiv.prodAssoc (Fin Y.O.k × ZR) WTT XCA).symm

set_option hygiene false in
local notation "GRA" => (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
  (p VR)).submatrix
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((pairsEquiv Y N Sw ts (fun i => cs i.succ)).symm.prodCongr eZ.symm))
  ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (pairsEquiv Y N Sw ts (fun i => cs i.succ)).symm))

/-- **The transported copy of the later codes is the adjoint of their passage**, at a cut strand,
, on the coordinates of the copy. -/
theorem strandCopyCut_K_tailPass (A : Detectors.Alpha.AWords (LObjY)) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ) (ts : List N.τ)
    (rs : Fin ts.length → PositionPair S.outer Y.O) :
    ((FCTY) (κ (copyCellWord Y Sw (codesAtPairs Y N ts rs)))).submatrix
        (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts rs)) eZ
          (pairsEquiv Y N Sw ts rs))
        (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts rs)) eZ
          (pairsEquiv Y N Sw ts rs)) =
      (((pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
          (p (copyCellWord Y Sw (codesAtPairs Y N ts rs)))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr ((pairsEquiv Y N Sw ts rs).symm.prodCongr eZ.symm))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr
            (pairsEquiv Y N Sw ts rs).symm))).submatrix (Equiv.prodAssoc _ _ _) id)ᴴ := by
  have h1 := hadj (copyCellWord Y Sw (codesAtPairs Y N ts rs))
  have e1 := adj_reix_four h1
    ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyCellWord Y Sw (codesAtPairs Y N ts rs))
      Z).symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y Z
      (copyCellWord Y Sw (codesAtPairs Y N ts rs))).symm)
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl (Fin Y.O.k)).prodCongr
      ((pairsEquiv Y N Sw ts rs).symm.prodCongr eZ.symm)))
    ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (pairsEquiv Y N Sw ts rs).symm))
    (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts rs)) eZ
      (pairsEquiv Y N Sw ts rs))
    (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts rs)) eZ
      (pairsEquiv Y N Sw ts rs))
    (fun _ => rfl) (fun _ => rfl)
  refine e1.trans ?_
  ext i j
  rfl

/-- **The transported copy of the later codes is the adjoint of their passage**, on the coordinates of the copy. -/
theorem copyCut_K_tailPass (x : Bool) (ts : List N.τ) (rs : Fin ts.length → PositionPair S.outer Y.O) :
    ((FCTY) (copyStrandPassFAdj Y x (copyCellWord Y Sw (codesAtPairs Y N ts rs)))).submatrix
        (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts rs)) (liftBaseEquiv Y x)
          (pairsEquiv Y N Sw ts rs))
        (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts rs)) (liftBaseEquiv Y x)
          (pairsEquiv Y N Sw ts rs)) =
      (((pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
          (copyStrandPassF Y x (copyCellWord Y Sw (codesAtPairs Y N ts rs)))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr ((pairsEquiv Y N Sw ts rs).symm.prodCongr (liftBaseEquiv Y x).symm))
          ((Equiv.refl (Fin Y.O.k)).prodCongr ((liftBaseEquiv Y x).symm.prodCongr
            (pairsEquiv Y N Sw ts rs).symm))).submatrix (Equiv.prodAssoc _ _ _) id)ᴴ := by
  kernel_exact strandCopyCut_K_tailPass Y N Sw (cellLiftLetter Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassF Y x) (copyStrandPassFAdj Y x) (copyTransport_strandAdj_words Y x) ts rs

/-- **The first factor of the transported copy of `t :: ts`** is the passage of the lift through the copy word of the
later codes moved past the cell word of `t` by the passage of the frame, on the cons coordinates, at a cut strand. -/
theorem strandCopyCut_L_tailPass (A : Detectors.Alpha.AWords (LObjY)) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (t : N.τ) (ts : List N.τ)
    (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O) :
    ((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) UT)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (p VR))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id).submatrix
        (strandConsSplitR Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t))
          (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
        (strandConsSplitM Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t))
          (pairsEquiv Y N Sw ts (fun i => cs i.succ))) =
      (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι)
          ((pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (p VR)).submatrix
            ((Equiv.refl (Fin Y.O.k)).prodCongr ((pairsEquiv Y N Sw ts (fun i => cs i.succ)).symm.prodCongr
              eZ.symm))
            ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr
              (pairsEquiv Y N Sw ts (fun i => cs i.succ)).symm)))).submatrix
        ((Equiv.prodAssoc (Fin Y.O.k) (WT × WR) XCA).trans
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.prodAssoc WT WR XCA))) id := by
  have h := compPass_copyBase Y (cs 0) (Sw t)
  have hc := congrArg (fun c => ((ltensorMat c (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y)
      (copyAppendEquiv Y) (p VR))).submatrix ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _))
        id).submatrix
      (strandConsSplitR Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t))
        (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
      (strandConsSplitM Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t))
        (pairsEquiv Y N Sw ts (fun i => cs i.succ)))) h
  have hr := ltensorMat_reindex_words (copyBaseEquiv Y (cs 0) (Sw t))
    ((pairsEquiv Y N Sw ts (fun i => cs i.succ)).symm.prodCongr eZ.symm)
    (eZ.symm.prodCongr (pairsEquiv Y N Sw ts (fun i => cs i.succ)).symm)
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι)
    (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y) (p VR))
  exact hc.trans ((tail_reix_cons _ (copyBaseEquiv Y (cs 0) (Sw t)) (pairsEquiv Y N Sw ts (fun i => cs i.succ))
    eZ).trans (congrArg (fun M => M.submatrix ((Equiv.prodAssoc (Fin Y.O.k) (WT × WR) XCA).trans
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.prodAssoc WT WR XCA))) id) hr))

/-- **The first factor of the transported copy of `t :: ts`** is the passage of the lift through the copy word of the
later codes moved past the cell word of `t` by the passage of the frame, on the cons coordinates. -/
theorem copyCut_L_tailPass (x : Bool) (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O) :
    ((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) UT)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (copyStrandPassF Y x VR))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id).submatrix
        (consSplitR Y x UT VR (liftBaseEquiv Y x) (copyBaseEquiv Y (cs 0) (Sw t))
          (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
        (consSplitM Y x UT VR (liftBaseEquiv Y x) (copyBaseEquiv Y (cs 0) (Sw t))
          (pairsEquiv Y N Sw ts (fun i => cs i.succ))) =
      (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι)
          ((pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (copyStrandPassF Y x VR)).submatrix
            ((Equiv.refl (Fin Y.O.k)).prodCongr ((pairsEquiv Y N Sw ts (fun i => cs i.succ)).symm.prodCongr
              (liftBaseEquiv Y x).symm))
            ((Equiv.refl (Fin Y.O.k)).prodCongr ((liftBaseEquiv Y x).symm.prodCongr
              (pairsEquiv Y N Sw ts (fun i => cs i.succ)).symm)))).submatrix
        ((Equiv.prodAssoc (Fin Y.O.k) (WT × WR) XC).trans
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.prodAssoc WT WR XC))) id := by
  kernel_exact strandCopyCut_L_tailPass Y N Sw (cellLiftLetter Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassF Y x) t ts cs

open scoped Notation.VTT_VRR_etc_2

/-- **The tail of the cut at `t :: ts`, at a cut strand** (Lemmas 15.17 and 13.19): the adjoint of the passage of the
strand through the copy word of the later codes, moved past the cell word of `t`, after the merge of all the pairs, is
the merge of the later pairs after the passage relative to the later pairs moved past the cell word of `t` by its
passage through the frame with the later pairs, after the merge of the first pair; from the cut at the later pairs in
star form and the range condition `hR` (the realized projection at `t :: ts`, after the first merge and the passage of
the cell word of `t`, lies beside the realized projection at `ts`). -/
theorem strandCopyCut_tail {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        A))) ℂ) (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (Ψ : Matrix (WT × ((Fin Y.O.k × N.G.word ts) × XCA)) ((Fin Y.O.k × N.G.word (t :: ts)) × XCA) ℂ)
    (IH : (((MR)ᴴ ⊗ₖ ONEA) ⊗ₖ (1 : Matrix WR WR ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q ts).submatrix relRows relCols *
        (VRA) =
      ((FCTY) (κ VR)).submatrix
          (copyRowsAt Y Z VR eZ (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
          (copyColsAt Y Z VR eZ (pairsEquiv Y N Sw ts (fun i => cs i.succ))) *
        ((((MR) ⊗ₖ (1 : Matrix WR WR ℂ))ᴴ ⊗ₖ ONEA) * (VRA)))
    (hR : passInMat (AT) (WR × XCA) * (((((ST) ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEA) * (VTA)).submatrix (RHOA) id) =
      ((1 : Matrix WT WT ℂ) ⊗ₖ (VRA).submatrix (Equiv.prodAssoc (Fin Y.O.k × ZR) WR XCA).symm id) * Ψ) :
    ((((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) UT)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (p VR))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id).submatrix
        (strandConsSplitR Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t))
          (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
        (strandConsSplitM Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t))
          (pairsEquiv Y N Sw ts (fun i => cs i.succ))))ᴴ :
          Matrix (Fin Y.O.k × (WT × (XCA × WR))) ((Fin Y.O.k × WTT) × XCA) ℂ) *
        (((mergeCoordOn S.outer Y.O (ts.length + 1) cs ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEA) * (VTA)) =
      ((MR)ᴴ ⊗ₖ (1 : Matrix (WT × (XCA × WR)) (WT × (XCA × WR)) ℂ)) *
        (ltensorMat (AT) ((((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q ts).submatrix
            relRows relCols).submatrix (Equiv.prodAssoc (Fin Y.O.k × ZR) XCA WR).symm
            (Equiv.prodAssoc (Fin Y.O.k × ZR) WR XCA).symm) *
          (((((ST) ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEA) * (VTA)).submatrix (RHOA) id)) := by
  have hK := strandCopyCut_K_tailPass Y N Sw A Z eZ p κ hadj ts (fun i => cs i.succ)
  have IH' := IH.trans (congrArg (fun K => K * ((((MR) ⊗ₖ (1 : Matrix WR WR ℂ))ᴴ ⊗ₖ ONEA) * (VRA))) hK)
  have hN := adjoinedPass_merge S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length
    (fun i => cs i.succ)
  have hN' := adjoint_merge_flip _ _ _ (adjoinedPass_adjoint_merge S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) (Sw t)))
    ts.length (fun i => cs i.succ))
  have hL := strandCopyCut_L_tailPass Y N Sw A Z eZ p t ts cs
  have hm := mergeCoordOn_succ S.outer Y.O ts.length cs
  have hg := copyCutTail_algebra (T := Fin Y.O.k) (Wt := WT) (Wr := WR) (X := XCA) (W := WTT) (Equiv.refl WTT)
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι) (AT) (MR) (ST) (GRA)
    (((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q ts).submatrix relRows relCols)
    (VRA) (VTA) Ψ hN hN' IH' hR
  exact (congrArg₂ (fun (L : Matrix ((Fin Y.O.k × WTT) × XCA) (Fin Y.O.k × (WT × (XCA × WR))) ℂ)
    (M : Matrix (Fin Y.O.k × ZT) (Fin Y.O.k) ℂ) => Lᴴ * (((M ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEA) * (VTA))) hL hm).trans
    hg

open scoped Notation.ONEX_2 Notation.GR

/-- **The tail of the cut at `t :: ts`** (Lemmas 15.17 and 13.19): the adjoint of the passage of the lift through the
copy word of the later codes, moved past the cell word of `t`, after the merge of all the pairs, is the merge of the
later pairs after the passage relative to the later pairs moved past the cell word of `t` by its passage through the
frame with the later pairs, after the merge of the first pair; from the cut at the later pairs in star form and the
range condition `hR` (the realized projection at `t :: ts`, after the first merge and the passage of the cell word of
`t`, lies beside the realized projection at `ts`). -/
theorem copyCut_tail (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        (cellLiftLetter Y x)))) ℂ) (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (Ψ : Matrix (WT × ((Fin Y.O.k × N.G.word ts) × XC)) ((Fin Y.O.k × N.G.word (t :: ts)) × XC) ℂ)
    (IH : (((MR)ᴴ ⊗ₖ ONEX) ⊗ₖ (1 : Matrix WR WR ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ listRelPass Y N Sw eI x Q ts).submatrix relRows relCols *
        (VRR) =
      ((FCTY) (copyStrandPassFAdj Y x VR)).submatrix
          (copyRowsAt Y (copyLiftLetter Y x) VR (liftBaseEquiv Y x) (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
          (copyColsAt Y (copyLiftLetter Y x) VR (liftBaseEquiv Y x) (pairsEquiv Y N Sw ts (fun i => cs i.succ))) *
        ((((MR) ⊗ₖ (1 : Matrix WR WR ℂ))ᴴ ⊗ₖ ONEX) * (VRR)))
    (hR : passInMat (AT) (WR × XC) * (((((ST) ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEX) * (VTT)).submatrix (RHOY) id) =
      ((1 : Matrix WT WT ℂ) ⊗ₖ (VRR).submatrix (Equiv.prodAssoc (Fin Y.O.k × ZR) WR XC).symm id) * Ψ) :
    ((((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) UT)) Y.O.sort Y.O.res.ι)
          (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
            (copyStrandPassF Y x VR))).submatrix
          ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) id).submatrix
        (consSplitR Y x UT VR (liftBaseEquiv Y x) (copyBaseEquiv Y (cs 0) (Sw t))
          (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
        (consSplitM Y x UT VR (liftBaseEquiv Y x) (copyBaseEquiv Y (cs 0) (Sw t))
          (pairsEquiv Y N Sw ts (fun i => cs i.succ))))ᴴ :
          Matrix (Fin Y.O.k × (WT × (XC × WR))) ((Fin Y.O.k × WTT) × XC) ℂ) *
        (((mergeCoordOn S.outer Y.O (ts.length + 1) cs ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEX) * (VTT)) =
      ((MR)ᴴ ⊗ₖ (1 : Matrix (WT × (XC × WR)) (WT × (XC × WR)) ℂ)) *
        (ltensorMat (AT) ((((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ listRelPass Y N Sw eI x Q ts).submatrix
            relRows relCols).submatrix (Equiv.prodAssoc (Fin Y.O.k × ZR) XC WR).symm
            (Equiv.prodAssoc (Fin Y.O.k × ZR) WR XC).symm) *
          (((((ST) ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEX) * (VTT)).submatrix (RHOY) id)) := by
  kernel_exact strandCopyCut_tail Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassF Y x) (copyStrandPassFAdj Y x) (copyTransport_strandAdj_words Y x) Q t ts cs Ψ IH hR

end Tail

end RNatCell

end SymPlGH.Evaluation.Odd.Record
