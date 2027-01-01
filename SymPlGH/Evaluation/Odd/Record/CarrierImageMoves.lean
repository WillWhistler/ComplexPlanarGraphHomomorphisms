module

public import SymPlGH.Evaluation.Odd.Codes.FrobCoproductCarrier
public import SymPlGH.Evaluation.Odd.Record.FrobFusedTies
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedFactorCable

/-!
# The images of the points moved through a carrier (Lemmas 13.19 and 15.17)

See Lemmas 13.19 and 15.17.

The right multiplication by the image `γ_j(e_h)` of a point of a code of sort `s`, moved through the passage of the
regular frame through a carrier, is the sum over the points `h'` of the right multiplications by `γ_j(e_(h'))` beside
the adjoint blocks of the passage of the code through the carrier:
`c⁻¹ (1 ⊗ R(γ_j(e_z))) c = ∑_h R(γ_j(e_h)) ⊗ (P_(z h))ᴴ`
(`FrobCodeFamily.Coords.FrameResolution.rightCutMat_carrierPass_image`). This is the moving form of Lemma 15.17 with the
moving matrices read from the code passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Fine (frobRight)
open scoped Matrix Kronecker

namespace FrobCodeFamily.Coords.FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)

/-- **The blocks of a unitary passage form a unitary family**: `∑_h P_(z h) P_(z' h)ᴴ = δ_(z z')`. -/
theorem passageBlock_unitary (s : σ) (z z' : (F.code s).H) :
    ∑ h, passageBlock (V.pass s) z h * (passageBlock (V.pass s) z' h)ᴴ = if z = z' then 1 else 0 := by
  have hc := (V.laws s).coiso
  ext y y'
  have e := congrFun (congrFun hc (y, z)) (y', z')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply,
    Prod.mk.injEq] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
  rw [e]
  by_cases hz : z = z' <;> by_cases hy : y = y' <;> simp [hz, hy, Matrix.one_apply]

/-- **The image of a point moved through a carrier** (Lemmas 13.19 and 15.17): for a reference passage `P` with
`c = c_V` and `c⁻¹ = c_Vᴴ`, `c⁻¹ (1 ⊗ R(γ_j(e_z))) c = ∑_h R(γ_j(e_h)) ⊗ (P_(z h))ᴴ`. -/
theorem rightCutMat_carrierPass_image (s : σ) (j : C.PlaceQ) (P : SymPlGH.Evaluation.Odd.Record.RefPassage (Fin k) Y ℂ)
    (hPc : P.c = R.carrierPass V) (hPi : P.cinv = (R.carrierPass V)ᴴ) (z : (F.code s).H) :
    SymPlGH.Evaluation.Odd.Record.RecordDatum.rightCutMat P (frobRight (C.compMul R.ι) (R.image ⟨s, z⟩ j)) =
      ∑ h, frobRight (C.compMul R.ι) (R.image ⟨s, h⟩ j) ⊗ₖ (passageBlock (V.pass s) z h)ᴴ := by
  refine SymPlGH.Evaluation.Odd.Record.rightCutMat_moves_of_back P
    (fun h => frobRight (C.compMul R.ι) (R.image ⟨s, h⟩ j)) (fun h' h => passageBlock (V.pass s) h' h)
    (fun h => ?_) (passageBlock_unitary V s) z
  have e := R.carrierPass_mul_frobRight_image V s h j
  have e2 := congrArg (fun M => (R.carrierPass V)ᴴ * M) e
  simp only at e2
  rw [← Matrix.mul_assoc, (R.carrierPass_unitary V).1, Matrix.one_mul, Matrix.mul_sum] at e2
  rw [e2]
  refine Finset.sum_congr rfl fun h' _ => ?_
  simp only [SymPlGH.Evaluation.Odd.Record.RecordDatum.rightCutMat, hPc, hPi, passBlockOn, Matrix.mul_assoc]

end FrobCodeFamily.Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Fine (frobRight)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

/-- **A reference passage is determined by its forward matrix**: equal `c` give equal right cuts. -/
theorem rightCutMat_congr_c {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    {P Q : RefPassage Λ Y ℂ} (h : P.c = Q.c) (M : Matrix Λ Λ ℂ) :
    RecordDatum.rightCutMat P M = RecordDatum.rightCutMat Q M := by
  have hi : P.cinv = Q.cinv := by
    calc P.cinv = P.cinv * (Q.c * Q.cinv) := by rw [Q.c_cinv, Matrix.mul_one]
      _ = (P.cinv * P.c) * Q.cinv := by rw [h, Matrix.mul_assoc]
      _ = Q.cinv := by rw [P.cinv_c, Matrix.one_mul]
  unfold RecordDatum.rightCutMat
  rw [h, hi]

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The images of the points moved through a letter read on a carrier** (Lemmas 13.19 and 15.17):
at a letter `a` whose
passage is the passage of the regular frame of a resolution through a carrier `V`, with the product of the record the
compressed product, the right multiplications by lifts `y_h` of the images `γ_j(e_h)` move through the word `[a]` as
`∑_h R(y_h) ⊗ (P_(z h))ᴴ`, `P` the passage of the code through `V`. -/
theorem rightCutMat_letter_carrier_moves {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    {Cd : F.Coords} (Rr : Cd.FrameResolution R.rdim) (a : Fin R.letters) (V : F.Carrier (Fin (R.letterDim a)))
    (hpass : ∀ y'' r r' y, L.complexEmbedding (R.passage a (y'', r) (r', y)) = Rr.carrierPass V (y'', r) (r', y))
    (hmul : ∀ i b c, L.complexEmbedding (R.mul i (b, c)) = Cd.compMul Rr.ι i (b, c)) (s : σ) (j : Cd.PlaceQ)
    (y : (F.code s).H → R.Reg → L.K) (hy : ∀ h t, L.complexEmbedding (y h t) = Rr.image ⟨s, h⟩ j t ())
    (z : (F.code s).H) :
    rightCutMat (R.wordPassC laws [a]) ((R.rightMul (y z)).map L.complexEmbedding) =
      ∑ h, (R.rightMul (y h)).map L.complexEmbedding ⊗ₖ
        (passageBlock (V.pass s) z h)ᴴ.submatrix (Equiv.prodPUnit _) (Equiv.prodPUnit _) := by
  have hR : ∀ h, (R.rightMul (y h)).map L.complexEmbedding = frobRight (Cd.compMul Rr.ι) (Rr.image ⟨s, h⟩ j) := by
    intro h
    ext i b
    simp only [Matrix.map_apply, RecordDatum.rightMul, frobRight, Matrix.of_apply, map_sum, map_mul, hmul, hy]
  let V' : F.Carrier (WordIdx R.letterDim [a]) := V.ofEquiv (Equiv.prodPUnit _)
  let Q : RefPassage R.Reg (WordIdx R.letterDim [a]) ℂ :=
    { c := Rr.carrierPass V'
      cinv := (Rr.carrierPass V')ᴴ
      c_cinv := (Rr.carrierPass_unitary V').2
      cinv_c := (Rr.carrierPass_unitary V').1 }
  have hc : (R.wordPassC laws [a]).c = Q.c := by
    change ((wordPassage (R.refPassage laws) [a]).c).map L.complexEmbedding = Rr.carrierPass V'
    rw [Rr.carrierPass_ofEquiv (Equiv.prodPUnit _) V, wordPassage_c]
    ext ⟨⟨y'', ⟨⟩⟩, r⟩ ⟨r', ⟨y, ⟨⟩⟩⟩
    simp only [Matrix.map_apply, wordC, Matrix.of_apply]
    simp [refPassage, hpass, reindexCarrierPassage]
  rw [rightCutMat_congr_c hc, hR z,
    FrobCodeFamily.Coords.FrameResolution.rightCutMat_carrierPass_image Rr V' s j Q rfl rfl z]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hR h]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
