module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutRel
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutListR
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# The side of the mirror cut relative to the frame with the pairs (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

* `side_rel_algebra` (matrix algebra): a compressed passage `Bcᴴ (L Pr V)`, when `L` carries the passage `Bw` of the
  frame with the pairs to `Bc Mm` and `Bw` is unitary, is `Mm (Bwᴴ Pr) V`;
* `cutSide_rel`: **the side of the mirror cut at `ts`, `cs` is the merge beside the lift and the word after the
  passage relative to the pairs beside the old frame, on the coordinates of the codes**: the old frame passage
  cancels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

section SideAlgebra

variable {R0 R1 R2 R3 R4 C0 : Type} [Fintype R0] [Fintype R1] [Fintype R2] [Fintype R3] [DecidableEq R3] [Fintype R4]

/-- **The side relative to the pairs entrywise**: the merge contracts the old coordinates and the pairs of the
passage relative to the pairs on the coordinates of the codes. -/
theorem side_rel_apply {T Z X W D : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Fintype X]
    [DecidableEq X] [Fintype W] [DecidableEq W] [Fintype D] (m : Matrix (T × Z) T ℂ)
    (Rel : Matrix ((Z × X) × W) ((Z × W) × X) ℂ) (Lm : Matrix (Z × W) D ℂ) (a b : T) (x x' : X) (w : W) (ω : D) :
    (((mᴴ ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc T X W).symm id *
        (((1 : Matrix T T ℂ) ⊗ₖ Rel).submatrix relRows relCols *
          (((1 : Matrix T T ℂ) ⊗ₖ Lm).submatrix (Equiv.prodAssoc T Z W) id ⊗ₖ (1 : Matrix X X ℂ))))
        (a, x, w) ((b, ω), x') =
      ∑ f : Z, star (m (b, f) a) * (Rel * (Lm ⊗ₖ (1 : Matrix X X ℂ))) ((f, x), w) (ω, x') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id, relRows,
    relCols, Equiv.coe_fn_mk, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single b (fun x₁ _ hx => Finset.sum_eq_zero fun x₂ _ => by
      rw [Finset.sum_eq_zero fun x₃ _ => Finset.sum_eq_zero fun x₄ _ => Finset.sum_eq_zero fun x₅ _ => by
        split_ifs with h1 h2
        · exact absurd (h2.trans h1) hx
        · rfl
        · rfl, mul_zero]) (by simp)]
  refine Finset.sum_congr rfl fun f _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [Finset.sum_eq_single b (fun x₃ _ hx => Finset.sum_eq_zero fun x₄ _ => Finset.sum_eq_zero fun x₅ _ => by
    rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]) (by simp)]
  simp only [ite_true]

end SideAlgebra

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.EActY_cellC2



section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))

  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.ONEX Notation.ONEW

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
