module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealizeAt
public import SymPlGH.Evaluation.Odd.Record.ChargedInputsOver

/-!
# Central elements of the frame are block sums at charged data (Lemma 15.17)

See Section 15.

At charged data on a resolved frame, the reference read at the kept letters has the product of the frame. So:

* `blockE_sum`: the block units `E_α` sum to `1`;
* `blockE_ne_zero`: every `E_α` is nonzero (its trace is `n_α² ≠ 0`);
* `rightMulM_eq_blockSum_of_central`: the right multiplication by a central vector of the frame is a block sum
  `Σ c_α E_α` (the input of `pointImages_partition` from the centrality of the images of the centre).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- The product of the reference read at the kept letters is the product of the frame. -/
theorem complexDataK_mul_eq (i a b : Fin k) : X.complexDataK.mul i (a, b) = Fr.mul i (a, b) :=
  (X.hfK _ (X.complexDataK.mul_mem i (a, b))).symm.trans (X.embK_mul_eq i a b)

/-- The left multiplications of the reference read at the kept letters are those of the frame. -/
theorem complexDataK_leftMul_eq (w : Fin k → ℂ) : X.complexDataK.leftMul w = leftMulM Fr.mul w := by
  ext i b
  simp only [ComplexRecordData.leftMul, Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun t => t * w a) (X.complexDataK_mul_eq i a b)

/-- The right multiplications of the reference read at the kept letters are those of the frame. -/
theorem complexDataK_rightMul_eq (w : Fin k → ℂ) : X.complexDataK.rightMul w = rightMulM Fr.mul w := by
  ext i b
  simp only [ComplexRecordData.rightMul, Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun t => t * w a) (X.complexDataK_mul_eq i b a)

/-- **The block units are nonzero.** -/
theorem blockE_ne_zero (α : Fin X.refUnits.blocks) : X.blockE α ≠ 0 := by
  intro h
  have e := X.trace_blockE α
  rw [h, Matrix.trace_zero] at e
  have hs : (X.refUnits.size α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (X.refUnits.size_pos α).ne'
  exact mul_ne_zero hs hs e.symm

/-- **A central vector of the frame has a block sum as right multiplication** (Lemma 15.17). -/
theorem rightMulM_eq_blockSum_of_central (w : Fin k → ℂ) (hw : leftMulM Fr.mul w = rightMulM Fr.mul w) :
    ∃ c : Fin X.refUnits.blocks → ℂ, rightMulM Fr.mul w = ∑ α, c α • X.blockE α := by
  have hc : X.complexDataK.IsCentral w := by
    change X.complexDataK.leftMul w = X.complexDataK.rightMul w
    rw [complexDataK_leftMul_eq, complexDataK_rightMul_eq, hw]
  have hz := ComplexRecordData.central_eq_sum_blockUnit X.refUnits X.claws.to_reference_laws hc
  refine ⟨fun α => ((X.refUnits.size α : ℂ)⁻¹ *
    ComplexRecordData.cinner (X.refUnits.unit α (X.refUnits.first α) (X.refUnits.first α)) w), ?_⟩
  rw [← hw, ← X.complexDataK_leftMul_eq w]
  conv_lhs => rw [hz]
  rw [ComplexRecordData.leftMul_sum_smul]
  rfl

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
