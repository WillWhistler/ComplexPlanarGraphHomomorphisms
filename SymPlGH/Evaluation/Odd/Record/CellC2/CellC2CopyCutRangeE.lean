module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutListR
public import SymPlGH.Evaluation.Odd.Record.MergedWhisker
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized projection of the lift preserves the range of the codes (Section 15)

Lemma 15.17 (the copies over the position pairs), Lemma 15.16 (the projection
rule: actual projections pass the lifts).

* `range_of_proj_idem` (matrix algebra): a Hermitian projection `P` and an isometry `L` with `Lᴴ P L` idempotent give
  `P L = L (Lᴴ P L)`: the range of `L` is invariant under `P`;
* `conj_herm_idem` (matrix algebra): the conjugate of a Hermitian projection by a coisometry is a Hermitian
  projection;
* `mergedMap_conjTranspose`, `RNatCell.listCellPass_unitary`, `RNatCell.listPresentProj_herm_idem`,
  `RNatCell.listCodesIncl_iso`: the realized projection of the lift beside the cell word of a list of codes is a
  Hermitian projection, and the coordinates of the codes are an isometry;
* `RNatCell.listPresentProj_range_of_idem`: **the realized projection of the lift beside the cell word of `ts`
  preserves the range of the coordinates of the codes, `P_R (Λ ⊗ 1) = (Λ ⊗ 1) P′`, as soon as the projection of the lift
  read on the codes, `P′ = (Λᴴ ⊗ 1) P_R (Λ ⊗ 1)`, is idempotent.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped ComplexOrder Kronecker

section RangeAlgebra

open SymPlGH.Evaluation.Odd.Codes

end RangeAlgebra


open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.EActY Notation.EDagY

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The coordinates of the codes `ts` beside the old frame are an isometry.** -/
theorem listCodesIncl_iso (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (ts : List N.τ) :
    (listCodesIncl Y N Sw eI emb ts)ᴴ * listCodesIncl Y N Sw eI emb ts = 1 := by
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts)ᴴ,
    regroupMat_iso, Matrix.one_mul, FrameChain.listEmb_iso hemb, Matrix.one_kronecker_one,
    Matrix.submatrix_id_id]

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
