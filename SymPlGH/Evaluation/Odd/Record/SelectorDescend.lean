module

public import SymPlGH.Evaluation.Odd.Record.PositionMapCupSum

/-!
# A selector found in complex coordinates descends to the field (Lemma 15.17)

See Lemma 15.17.

Centrality, the passage square and the right image are a linear system in the selector vector; a linear retraction
of the embedding preserves it (`selector_field_retraction`, `RecordDatum.descend_selector_image`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker Matrix
namespace SymPlGH.Evaluation.Odd.Record

/-- Every field embedding into `ℂ` has an additive retraction that is linear over the field. -/
theorem selector_field_retraction {K : Type} [Field K] (ι : K →+* ℂ) :
    ∃ p : ℂ →+ K, (∀ b, p (ι b) = b) ∧ (∀ b a, p (ι b * a) = b * p a) := by
  let _ : Algebra K ℂ := ι.toAlgebra
  let f := Algebra.linearMap K ℂ
  obtain ⟨r,hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ι.injective)
  exact ⟨r.toAddMonoidHom, fun b => LinearMap.congr_fun hr b, fun b a => r.map_smul b a⟩

namespace RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {Y U X : Type}
    [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- A selector image whose complex image is `B` descends to the field. -/
theorem descend_selector_image (R : RecordDatum L)
    (P : Matrix (Y × R.Reg) (R.Reg × Y) L.K)
    (V B : Matrix (R.Reg × U) X L.K) (z : R.Reg → ℂ)
    (hc : leftMulM (R.mul.map L.complexEmbedding) z = rightMulM (R.mul.map L.complexEmbedding) z)
    (hp : MatrixPassNatural (P.map L.complexEmbedding) (P.map L.complexEmbedding)
      (leftMulM (R.mul.map L.complexEmbedding) z))
    (he : (leftMulM (R.mul.map L.complexEmbedding) z ⊗ₖ (1 : Matrix U U ℂ)) *
        V.map L.complexEmbedding = B.map L.complexEmbedding) :
    ∃ g, R.IsCentral g ∧ MatrixPassNatural (P.map L.complexEmbedding) (P.map L.complexEmbedding) (R.leftMulC g) ∧
      (R.leftMulC g ⊗ₖ (1 : Matrix U U ℂ)) * V.map L.complexEmbedding = B.map L.complexEmbedding := by
  let ι := L.complexEmbedding
  obtain ⟨p,hpι,hpm⟩ := selector_field_retraction ι
  let g := fun i => p (z i)
  let G := leftMulM (R.mul.map ι) z
  have hpm' (a : ℂ) (b : L.K) : p (a * ι b) = p a * b := by rw [mul_comm, hpm, mul_comm]
  have hL : G.map p = R.leftMul g := by
    ext i j
    simp only [G, g, leftMul, leftMulM, Matrix.map_apply, Matrix.of_apply, map_sum, hpm]
  have hc' : R.leftMul g = R.rightMul g := by
    rw [← hL]
    unfold G
    rw [show leftMulM (R.mul.map ι) z = rightMulM (R.mul.map ι) z from hc]
    ext i j
    simp only [g, rightMul, rightMulM, Matrix.map_apply, Matrix.of_apply, map_sum, hpm]
  have h1 {d : Type} [DecidableEq d] :
      (G ⊗ₖ (1 : Matrix d d ℂ)).map p = R.leftMul g ⊗ₖ (1 : Matrix d d L.K) := by
    rw [← hL]
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, apply_ite p]
  have h2 : ((1 : Matrix Y Y ℂ) ⊗ₖ G).map p = (1 : Matrix Y Y L.K) ⊗ₖ R.leftMul g := by
    rw [← hL]
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, apply_ite p]
  have mulR {m n k : Type} [Fintype n] (A : Matrix m n ℂ) (D : Matrix n k L.K) :
      (A * D.map ι).map p = A.map p * D := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, hpm']
  have mulL {m n k : Type} [Fintype n] (A : Matrix m n L.K) (D : Matrix n k ℂ) :
      (A.map ι * D).map p = A * D.map p := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, hpm]
  have back {m n : Type} (D : Matrix m n L.K) : (D.map ι).map p = D := by ext; exact hpι _
  have up1 {d : Type} [DecidableEq d] :
      (R.leftMul g ⊗ₖ (1 : Matrix d d L.K)).map ι = R.leftMulC g ⊗ₖ (1 : Matrix d d ℂ) := by
    ext i j
    simp [leftMulC, ι, Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite L.complexEmbedding]
  have up2 : ((1 : Matrix Y Y L.K) ⊗ₖ R.leftMul g).map ι = (1 : Matrix Y Y ℂ) ⊗ₖ R.leftMulC g := by
    ext i j
    simp [leftMulC, ι, Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite L.complexEmbedding]
  refine ⟨g,hc',?_,?_⟩
  · change P.map ι * (G ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ G) * P.map ι at hp
    have e := congrArg (fun a => a.map p) hp
    rw [mulL, mulR, h1, h2] at e
    have e' := congrArg (fun a => a.map ι) e
    rw [Matrix.map_mul, Matrix.map_mul, up1, up2] at e'
    exact e'
  · change (G ⊗ₖ (1 : Matrix U U ℂ)) * V.map ι = B.map ι at he
    have e := congrArg (fun a => a.map p) he
    rw [mulR, h1, back] at e
    have e' := congrArg (fun a => a.map ι) e
    rw [Matrix.map_mul, up1] at e'
    exact e'

end RecordDatum
end SymPlGH.Evaluation.Odd.Record
