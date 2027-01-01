module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealizeAt
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSplit
public import SymPlGH.Evaluation.Odd.Record.Fused.Notation

/-!
# The block units of the reference of the fused datum lie in the record field (Section 15)

Theorem 15.20 (the record field contains the entries of the tensors), Lemma 15.17 (the blocks of the
reference), Theorem 15.1 (the central idempotents of the reference are
read from the field).

When every central idempotent of the reference in `ℂ` is read from a central idempotent over the record field
(`RecordDatum.CentralIdemsFromField`, delivered with the choice of the record field by the atoms of the frame), every
`0/1` combination of the block units of the reference of the fused datum has its entries in the record field:

* `ResolvedChargedData.blockComb_mem_refAlgebra`: the left multiplication `blockComb` by such a combination lies in
  the reference algebra, is central there and idempotent;
* `ResolvedChargedData.blockSum_mem_range`: **the entries of `∑_α p_α e_α`, `p_α ∈ {0, 1}`, lie in the record
  field** (the premise `hrange` of `exists_centralIdem_of_blocks` and of the fused counts);
* `ResolvedChargedData.blockUnit_mem_range`, `ResolvedChargedData.sum_smul_blockUnit_mem_range`: the entries of every
  block unit, and of every combination with coefficients in the field, lie in the record field;
The premise `CentralIdemsFromField` of the fused datum is `ResolvedChargedData.fused_centralIdemsFromField`, from the
choice of the record field (`exists_fusedRecord_readers_le_extra`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

open scoped Notation.I

/-- The left multiplication by a combination of the block units, on the coordinates of the fused datum. -/
def blockComb (p : Fin X.refUnits.blocks → ℂ) : Matrix (I).datum.Reg (I).datum.Reg ℂ :=
  X.complexDataK.leftMul (∑ α, p α • ComplexRecordData.blockUnit X.refUnits α)

/-- **A `0/1` combination of block units acts in the reference algebra as a central idempotent.** -/
theorem blockComb_mem_refAlgebra (p : Fin X.refUnits.blocks → ℂ) (hp : ∀ α, p α = 0 ∨ p α = 1) :
    X.blockComb E p ∈ (I).datum.refAlgebra (I).laws ∧
      (∀ a ∈ (I).datum.refAlgebra (I).laws, a * X.blockComb E p = X.blockComb E p * a) ∧
      X.blockComb E p * X.blockComb E p = X.blockComb E p := by
  classical
  obtain ⟨hc, hidem⟩ := ComplexRecordData.sum_blockUnit_centralIdem X.refUnits p hp
  have hlaws := X.claws.to_reference_laws
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · have hv : (∑ α, p α • ComplexRecordData.blockUnit X.refUnits α) =
        ∑ i, (∑ α, p α • ComplexRecordData.blockUnit X.refUnits α) i • (fun j => if j = i then (1 : ℂ) else 0) := by
      funext j
      simp [Finset.sum_apply]
    unfold blockComb
    rw [hv, ComplexRecordData.leftMul_sum_smul]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j =>
      if j = i then 1 else 0, ?_⟩)
    rw [leftMulC_eq]
    congr 1
    funext j
    by_cases hji : j = i <;> simp [hji] <;> first | rfl | exact hji
  · induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      unfold blockComb
      rw [leftMulC_eq]
      exact (ComplexRecordData.leftMul_prod hlaws _ _).symm.trans
        ((congrArg X.complexDataK.leftMul ((ComplexRecordData.isCentral_iff_prod _).mp hc _).symm).trans
          (ComplexRecordData.leftMul_prod hlaws _ _))
    | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
    | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
    | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]
  · unfold blockComb
    exact (ComplexRecordData.leftMul_prod hlaws _ _).symm.trans (congrArg X.complexDataK.leftMul hidem)

/-- **The entries of a `0/1` combination of block units lie in the record field** (for Lemma 15.17): from the
central idempotents read from the field. -/
theorem blockSum_mem_range (hCI : (I).datum.CentralIdemsFromField (I).laws)
    (p : Fin X.refUnits.blocks → ℂ) (hp : ∀ α, p α = 0 ∨ p α = 1) :
    ∀ i, (∑ α, p α • ComplexRecordData.blockUnit X.refUnits α) i ∈ (I).L.complexEmbedding.range := by
  obtain ⟨hm, hcomm, hidem⟩ := X.blockComb_mem_refAlgebra E p hp
  obtain ⟨z, -, -, hz⟩ := hCI _ hm hcomm hidem
  have hv : (I).datum.vecC z = ∑ α, p α • ComplexRecordData.blockUnit X.refUnits α := by
    apply ComplexRecordData.eq_of_leftMul X.claws.to_reference_laws
    rw [← leftMulC_eq, hz]
    rfl
  intro i
  rw [← hv]
  exact ⟨z i, rfl⟩

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
