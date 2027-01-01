module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedFactorMoves
public import SymPlGH.Evaluation.Odd.Record.TermRight

/-!
# Reference factors moved through a concatenation of words (Lemmas 15.17 and 13.19)

Lemmas 13.19 and 15.17 (the passage of the
reference through a word is the cable of the passages of its letters).

The right multiplication by `y` moved through the passage of a word is the right action of `y` on the opened word
(`RecordDatum.rightCutMat_wordPassC_rightMul`). If the passage of `w` moves a family of factors `A_x = R(y_x)` as
`∑_z A_z ⊗ B'_(z x)` and the passage of `u` moves them as `∑_t A_t ⊗ B_(t z)`, the passage of `u ++ w` moves them as
`∑_t A_t ⊗ ∑_z B_(t z) ⊗ B'_(z x)` (`RecordDatum.rightCutMat_wordPassC_append_moves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- **Factors moved back through a passage by a unitary family are moved forward by its adjoint** (Lemma 13.19): if
`A_x ⊗ 1 = ∑_z c⁻¹ (1 ⊗ A_z) c (1 ⊗ D_(z x))` and `∑ₓ D_(z x) D_(z' x)ᴴ = δ_(z z')`, then
`c⁻¹ (1 ⊗ A_z) c = ∑ₓ A_x ⊗ D_(z x)ᴴ`. -/
theorem rightCutMat_moves_of_back {Λ Y Ξ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    [Fintype Ξ] [DecidableEq Ξ] (P : RefPassage Λ Y ℂ) (A : Ξ → Matrix Λ Λ ℂ) (D : Ξ → Ξ → Matrix Y Y ℂ)
    (hback : ∀ x, A x ⊗ₖ (1 : Matrix Y Y ℂ) =
      ∑ z, RecordDatum.rightCutMat P (A z) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ D z x))
    (hD : ∀ z z', ∑ x, D z x * (D z' x)ᴴ = if z = z' then 1 else 0) (z : Ξ) :
    RecordDatum.rightCutMat P (A z) = ∑ x, A x ⊗ₖ (D z x)ᴴ := by
  have e : ∀ x, A x ⊗ₖ (D z x)ᴴ = (A x ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ (D z x)ᴴ) := by
    intro x
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have ks : ∀ z', ∑ x, ((1 : Matrix Λ Λ ℂ) ⊗ₖ (D z' x * (D z x)ᴴ)) =
      (1 : Matrix Λ Λ ℂ) ⊗ₖ ∑ x, D z' x * (D z x)ᴴ := by
    intro z'
    ext a b
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  simp only [e, hback, Matrix.sum_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [Finset.sum_comm]
  simp only [← Matrix.mul_sum, ks, hD]
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte, Matrix.one_kronecker_one, Matrix.mul_one]
  · intro z' _ hz
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ z) h

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The right multiplication moved through the passage of a word is the right action on the opened word.** -/
theorem rightCutMat_wordPassC_rightMul (u : List (Fin R.letters)) (y : R.Reg → L.K) :
    rightCutMat (R.wordPassC laws u) ((R.rightMul y).map L.complexEmbedding) =
      (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) y).map L.complexEmbedding := by
  change rightCutMat ((wordPassage (R.refPassage laws) u).mapRing L.complexEmbedding) _ = _
  rw [rightCutMat_mapRing, rightCutMat, passRightAct]
  rfl

/-- **Factors moved through two words are moved through their concatenation** (Lemmas 15.17 and 13.19). -/
theorem rightCutMat_wordPassC_append_moves (u w : List (Fin R.letters)) {Λ : Type} [Fintype Λ]
    (y : Λ → R.Reg → L.K) (Bu : Λ → Λ → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (Bw : Λ → Λ → Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) ℂ)
    (hu : ∀ x, rightCutMat (R.wordPassC laws u) ((R.rightMul (y x)).map L.complexEmbedding) =
      ∑ t, (R.rightMul (y t)).map L.complexEmbedding ⊗ₖ Bu t x)
    (hw : ∀ x, rightCutMat (R.wordPassC laws w) ((R.rightMul (y x)).map L.complexEmbedding) =
      ∑ z, (R.rightMul (y z)).map L.complexEmbedding ⊗ₖ Bw z x) (x : Λ) :
    rightCutMat (R.wordPassC laws (u ++ w)) ((R.rightMul (y x)).map L.complexEmbedding) =
      ∑ t, (R.rightMul (y t)).map L.complexEmbedding ⊗ₖ
        (∑ z, Bu t z ⊗ₖ Bw z x).submatrix (appendEquiv R.letterDim u w) (appendEquiv R.letterDim u w) := by
  rw [rightCutMat_wordPassC_rightMul, R.passRightAct_append laws, rightAct_cable_eq, ← Matrix.submatrix_map]
  have e1 : passFirstInv (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim w) *
      onSecond (WordIdx R.letterDim u) (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) (y x)) *
      passFirst (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim w) =
      R.loopMap (wordPassage (R.refPassage laws) u)
        (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) (y x)) := rfl
  rw [e1, loopMap_map, ← rightCutMat_wordPassC_rightMul laws w, hw x,
    loopC_sum_kron _ _ _ (κ := fun _ => Λ) (fun _ t => (R.rightMul (y t)).map L.complexEmbedding)
      (fun z t => Bu t z) hu]
  ext ⟨r, p⟩ ⟨s, q⟩
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_sigma,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.mul_sum]

/-- **Factors moved through a word are moved through every word read on it by a unitary on the letters**
(Lemmas 15.17 and 13.19): if `φ : u → w` is a map of words read as `1 ⊗ U` with `U Uᴴ = 1`, and the passage of `u`
moves `R(y_x)` as `∑_z R(y_z) ⊗ B_(z x)`, the passage of `w` moves it as `∑_z R(y_z) ⊗ U B_(z x) Uᴴ`. -/
theorem rightCutMat_wordPassC_moves_of_iso {u w : List (Fin R.letters)} {φ : R.OMap u w} (hφ : R.OBimod laws φ)
    {U : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim u) ℂ}
    (hU : R.unitValC laws φ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) (hUU : U * Uᴴ = 1) {Λ : Type} [Fintype Λ]
    (y : Λ → R.Reg → L.K) (B : Λ → Λ → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (hu : ∀ x, rightCutMat (R.wordPassC laws u) ((R.rightMul (y x)).map L.complexEmbedding) =
      ∑ z, (R.rightMul (y z)).map L.complexEmbedding ⊗ₖ B z x) (x : Λ) :
    rightCutMat (R.wordPassC laws w) ((R.rightMul (y x)).map L.complexEmbedding) =
      ∑ z, (R.rightMul (y z)).map L.complexEmbedding ⊗ₖ (U * B z x * Uᴴ) := by
  have hm : R.leftMulC (y x) ∈ R.refAlgebra laws := Submodule.subset_span ⟨y x, rfl⟩
  have hr := (wordRd laws φ).right_comm (MulOpposite.op ⟨R.leftMulC (y x), hm⟩)
  change wordMatChart laws (wordRd laws φ) * R.openedRight laws u (R.leftMulC (y x)) =
    R.openedRight laws w (R.leftMulC (y x)) * wordMatChart laws (wordRd laws φ) at hr
  rw [wordMatChart_wordRd laws hφ, hU, openedRight_leftMulC, openedRight_leftMulC,
    ← rightCutMat_wordPassC_rightMul, ← rightCutMat_wordPassC_rightMul, hu x] at hr
  have e : (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U * (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ Uᴴ = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU, Matrix.one_kronecker_one]
  calc rightCutMat (R.wordPassC laws w) ((R.rightMul (y x)).map L.complexEmbedding)
      = rightCutMat (R.wordPassC laws w) ((R.rightMul (y x)).map L.complexEmbedding) *
          ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U * (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ Uᴴ) := by rw [e, Matrix.mul_one]
    _ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U * (∑ z, (R.rightMul (y z)).map L.complexEmbedding ⊗ₖ B z x) *
          (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ Uᴴ := by rw [← Matrix.mul_assoc, ← hr]
    _ = _ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **A factor passing a word multiplies moved factors without changing the moves**: if `L(c)` commutes with the
passage of `u` and the passage of `u` moves `R(y_x)` as `∑_z R(y_z) ⊗ B_(z x)`, it moves `R(c y_x)` as
`∑_z R(c y_z) ⊗ B_(z x)`. -/
theorem rightCutMat_wordPassC_moves_cut {u : List (Fin R.letters)} {c : R.Reg → L.K}
    (hc : R.SlotComm (wordPassage (R.refPassage laws) u) (R.rightMul c)) {Λ : Type} [Fintype Λ]
    (y : Λ → R.Reg → L.K) (B : Λ → Λ → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (hu : ∀ x, rightCutMat (R.wordPassC laws u) ((R.rightMul (y x)).map L.complexEmbedding) =
      ∑ z, (R.rightMul (y z)).map L.complexEmbedding ⊗ₖ B z x) (x : Λ) :
    rightCutMat (R.wordPassC laws u) ((R.rightMul (R.prod c (y x))).map L.complexEmbedding) =
      ∑ z, (R.rightMul (R.prod c (y z))).map L.complexEmbedding ⊗ₖ B z x := by
  have hmul : ∀ M N : Matrix R.Reg R.Reg ℂ, rightCutMat (R.wordPassC laws u) (M * N) =
      rightCutMat (R.wordPassC laws u) M * rightCutMat (R.wordPassC laws u) N := by
    intro M N
    unfold rightCutMat
    set P := R.wordPassC laws u
    have e : ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ M) *
        ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ N) =
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ (M * N) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [← e]
    calc P.cinv * (((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ M) *
          ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ N)) * P.c
        = P.cinv * (((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ M) * (P.c * P.cinv) *
          ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ N)) * P.c := by
          rw [P.c_cinv, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hc' := rightCutMat_wordPassC_of_slotComm laws hc
  simp only [← R.rightMul_mul_rightMul laws, Matrix.map_mul, hmul, hu x, hc', Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

variable (R) in
/-- **The moves of factors through a concatenation**: `∑_z B_(t z) ⊗ B'_(z x)` on the coordinates of `u ++ w`. -/
def movesAppend {u w : List (Fin R.letters)} {Λ : Type} [Fintype Λ]
    (Bu : Λ → Λ → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (Bw : Λ → Λ → Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) ℂ) (t x : Λ) :
    Matrix (WordIdx R.letterDim (u ++ w)) (WordIdx R.letterDim (u ++ w)) ℂ :=
  (∑ z, Bu t z ⊗ₖ Bw z x).submatrix (appendEquiv R.letterDim u w) (appendEquiv R.letterDim u w)

/-- **Factors moved through a word are moved through four copies of it** (Lemma 15.17): by
`movesAppend`, three times. -/
theorem rightCutMat_wordPassC_four_moves (u : List (Fin R.letters)) {Λ : Type} [Fintype Λ]
    (y : Λ → R.Reg → L.K) (B : Λ → Λ → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (hu : ∀ x, rightCutMat (R.wordPassC laws u) ((R.rightMul (y x)).map L.complexEmbedding) =
      ∑ z, (R.rightMul (y z)).map L.complexEmbedding ⊗ₖ B z x) (x : Λ) :
    rightCutMat (R.wordPassC laws (u ++ (u ++ (u ++ u)))) ((R.rightMul (y x)).map L.complexEmbedding) =
      ∑ z, (R.rightMul (y z)).map L.complexEmbedding ⊗ₖ
        R.movesAppend B (R.movesAppend B (R.movesAppend B B)) z x :=
  rightCutMat_wordPassC_append_moves laws u _ y B _ hu
    (rightCutMat_wordPassC_append_moves laws u _ y B _ hu
      (rightCutMat_wordPassC_append_moves laws u u y B B hu hu)) x

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
