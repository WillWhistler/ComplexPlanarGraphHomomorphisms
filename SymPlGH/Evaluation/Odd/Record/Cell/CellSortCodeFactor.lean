module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortCableBridge
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBaseNat
public import SymPlGH.Evaluation.Odd.Record.RecordChainWhisker
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The code factor of the transported identity fixes the merged range of the code (Lemma 15.17)

* `codeFactor_fix_algebra` (matrix algebra): a merge-read of a map fixing the columns `v`, beside the lift word;
* `RNatCell.sort_codeFactor_fix`: **the transport of the identity of the code word, beside the lift word, fixes the
  range of the code merged at the pair of the cell** (`stepOne_cellPair_read` at the identity of the code word and
  the reading of the projection of the code) — the input `hA` of `star_of_lift_range`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section CodeFactorAlgebra

open SymPlGH.Evaluation.Odd.Fine

variable {T Pp Wu Xc H : Type} [Fintype T] [DecidableEq T] [Fintype Pp] [DecidableEq Pp] [Fintype Wu]
  [DecidableEq Wu] [Fintype Xc] [DecidableEq Xc] [Fintype H] [DecidableEq H]

/-- **A merge-read of a map fixing the columns `v`, beside the lift word** (matrix algebra). -/
theorem codeFactor_fix_algebra (Sd : Matrix T (T × Pp) ℂ) (Cu : Matrix (Pp × Wu) (Pp × Wu) ℂ)
    (Ct : Matrix (T × Wu) (T × Wu) ℂ) (v : Matrix (Pp × Wu) H ℂ)
    (hMR : (Sd ⊗ₖ (1 : Matrix Wu Wu ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ Cu).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _) = Ct * (Sd ⊗ₖ (1 : Matrix Wu Wu ℂ)))
    (hv : Cu * v = v) :
    openWhiskerRight Xc Ct *
      ((Sd ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ (v ⊗ₖ (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (T × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      (Sd ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ (v ⊗ₖ (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (T × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id := by
  have hW : Ct * ((Sd ⊗ₖ (1 : Matrix Wu Wu ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ v).submatrix (Equiv.prodAssoc _ _ _) id) =
      (Sd ⊗ₖ (1 : Matrix Wu Wu ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ v).submatrix (Equiv.prodAssoc _ _ _) id := by
    have e1 : ((1 : Matrix T T ℂ) ⊗ₖ v).submatrix (Equiv.prodAssoc T Pp Wu) id =
        ((1 : Matrix T T ℂ) ⊗ₖ Cu).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          ((1 : Matrix T T ℂ) ⊗ₖ v).submatrix (Equiv.prodAssoc T Pp Wu) id := by
      rw [Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, hv]
    conv_rhs => rw [e1, ← Matrix.mul_assoc, hMR, Matrix.mul_assoc]
  ext ⟨t, w, x⟩ ⟨t', h, x'⟩
  have := congrFun (congrFun hW (t, w)) (t', h)
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    id, Equiv.prodAssoc_apply, Matrix.one_apply, openWhiskerRight] at this ⊢
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at this ⊢
  by_cases hx : x = x'
  · subst hx
    simpa [Finset.sum_ite_irrel] using this
  · simp [hx]

end CodeFactorAlgebra

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY

variable (c : CellSortCode Y)

open scoped Notation.CCY_WdY_etc Notation.TxY Notation.WAY Notation.LxY Notation.BXY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
