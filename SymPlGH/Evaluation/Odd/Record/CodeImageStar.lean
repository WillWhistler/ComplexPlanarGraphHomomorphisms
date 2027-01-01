module

public import SymPlGH.Evaluation.Odd.Record.CodeImageCentral
public import SymPlGH.Evaluation.Odd.Record.CentralIdem

/-!
# The image of a self-adjoint vector of a code at a slot is self-adjoint (Lemmas 13.19 and 15.17)

Lemma 13.19 (a code is a special dagger Frobenius algebra, its star `v ↦ m^* η` beside the
conjugate; the slot embeddings `γ_i` carry the star of a code to the star of the regular frame),
Lemma 15.17.

* `rightMulM_codeImage`: the right multiplication by the image `γ_i(v)` is `∑_h v_h z_(h,i)`, the slot readers;
* `conjTranspose_rightMulM_codeImage`: for a vector fixed by the star of the code, `∑_h' cup(h, h') conj(v_h') = v_h`,
  this right multiplication is self-adjoint (`FrameResolution.conjTranspose_z`: the slot embeddings are star maps);
* `conjTranspose_leftMulM_codeImage`: for a vector crossing every code as a unit, so is the left multiplication;
* `RecordDatum.star_eq_of_complex`: an element of a record datum whose complex left multiplication is self-adjoint is
  fixed by the involution; `RecordDatum.map_rightMul`: the complex reading of a right multiplication;
  `codeImage_mem_range`: the image of a vector with entries in a subring, at images in the subring, lies in it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker Matrix

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **The right multiplication by the image of a vector is the sum of the slot readers** (Lemma 13.19):
`R(γ_i(v)) = ∑_h v_h z_(h,i)`. -/
theorem rightMulM_codeImage (s : σ) (i : Fin (Fintype.card (C.X s))) (v : (F.code s).H → ℂ) :
    rightMulM R.toSlotFrame.mul (codeImage R s i v) =
      ∑ h, v h • R.z s h ((Fintype.equivFin (C.X s)).symm i) := by
  have e : ∀ h, R.z s h ((Fintype.equivFin (C.X s)).symm i) = rightMulM R.toSlotFrame.mul (R.copyImage s i h) :=
    fun h => (R.rightMulM_copyImage s i h).symm
  simp only [e]
  ext a b
  simp only [rightMulM, codeImage, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The right multiplication by the image of a vector fixed by the star of the code is self-adjoint** (Lemma 13.19):
the slot embeddings carry the star of the code, `(z_(h,x))ᴴ = ∑_h' cup(h', h) z_(h',x)`, to the adjoint. -/
theorem conjTranspose_rightMulM_codeImage (s : σ) (i : Fin (Fintype.card (C.X s))) (v : (F.code s).H → ℂ)
    (hv : ∀ h, ∑ h', (F.code s).cup h h' * star (v h') = v h) :
    (rightMulM R.toSlotFrame.mul (codeImage R s i v))ᴴ = rightMulM R.toSlotFrame.mul (codeImage R s i v) := by
  rw [rightMulM_codeImage, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, R.conjTranspose_z, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [← hv h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The left multiplication by the image of a self-adjoint vector crossing every code as a unit is self-adjoint**,
for codes on their whole spaces: it is the right multiplication (`codeImage_central`). -/
theorem conjTranspose_leftMulM_codeImage (hP : ∀ s, (F.code s).P = 1) (s : σ) (i : Fin (Fintype.card (C.X s)))
    (v : (F.code s).H → ℂ)
    (hE : FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC F) (F.lineCarrier s) (vecCol v))
    (hv : ∀ h, ∑ h', (F.code s).cup h h' * star (v h') = v h) :
    (leftMulM R.toSlotFrame.mul (codeImage R s i v))ᴴ = leftMulM R.toSlotFrame.mul (codeImage R s i v) := by
  rw [codeImage_central R hP i v hE]
  exact conjTranspose_rightMulM_codeImage R s i v hv

end Frame

namespace RecordDatum

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The complex reading of a right multiplication** is the right multiplication by the complex reading for the
complex reading of the product. -/
theorem map_rightMul (m : Matrix R.Reg (R.Reg × R.Reg) ℂ)
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b)) (g : R.Reg → L.K) :
    (R.rightMul g).map L.complexEmbedding = rightMulM m (fun i => L.complexEmbedding (g i)) := by
  ext a b
  simp only [Matrix.map_apply, RecordDatum.rightMul, rightMulM, Matrix.of_apply, map_sum, map_mul, hm]

/-- **An element whose complex left multiplication is self-adjoint is fixed by the involution** (Section 13: the
involution is the adjoint of the left multiplication applied to the unit). -/
theorem star_eq_of_complex (laws : R.Laws) (m : Matrix R.Reg (R.Reg × R.Reg) ℂ)
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b)) (g : R.Reg → L.K)
    (h : (leftMulM m (fun i => L.complexEmbedding (g i)))ᴴ = leftMulM m (fun i => L.complexEmbedding (g i))) :
    R.star g = g := by
  have e1 : ∀ j t, L.complexEmbedding (R.leftMul g j t) = leftMulM m (fun i => L.complexEmbedding (g i)) j t := by
    intro j t
    simp only [RecordDatum.leftMul, leftMulM, Matrix.of_apply, map_sum, map_mul, hm]
  have hc : ∀ j t, R.conj (R.leftMul g j t) = R.leftMul g t j := by
    intro j t
    apply L.complexEmbedding.injective
    have e := congrFun (congrFun h t) j
    rw [Matrix.conjTranspose_apply] at e
    rw [laws.conj_embedding, e1, e1, ← e]
    rfl
  funext t
  simp only [RecordDatum.star, hc]
  have e := congrFun (R.prod_unit_right' laws g) t
  simp only [RecordDatum.prod] at e
  rw [← e]
  simp only [RecordDatum.leftMul, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
