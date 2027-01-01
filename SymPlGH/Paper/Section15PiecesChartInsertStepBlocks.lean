module

public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsData
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftOnePiece
public import SymPlGH.Paper.Section15PiecesT2_1572StringPass
public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE

/-!
# Inserting a map from the empty word through a cut piece

Take the output block of the one-piece transport rule, with the empty input
strand reindexed to the right of the doubled wire. The coefficients of the map
are read before passage through the wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


section Blocks

variable {k : ℕ} {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

private def swapLast (α : Type) (Y : Type) : (α × Y) × Unit ≃ (α × Unit) × Y where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype Y] [DecidableEq Y] in
private theorem swapLast_sub_mul {X Z : Type} [Fintype X] (A : Matrix Z X ℂ)
    (B : Matrix X ((Fin k × Unit) × Y) ℂ) :
    (A * B).submatrix id (swapLast _ _) = A * (B.submatrix id (swapLast _ _)) := by
  ext i j
  rfl

omit [Fintype Y] in
private theorem swapLast_nil :
    (liftStrandPass (k := k) (Matrix.of fun (p : Y × Unit) (r : Unit × Y) =>
      if p.1 = r.2 then (1 : ℂ) else 0)).submatrix id (swapLast _ _) = 1 := by
  ext ⟨⟨i,x⟩,⟨⟩⟩ ⟨⟨j,y⟩,⟨⟩⟩
  simp [liftStrandPass, swapLast, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

omit [DecidableEq W] in
private theorem swapLast_block (P : Matrix (Y × W) (W × Y) ℂ)
    (g : Matrix (Fin k × W) (Fin k × Unit) ℂ) (w' : W) :
    sliceBlock ((liftStrandPass (k := k) P * (g ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix id (swapLast _ _)) w' () =
      ∑ w, sliceBlock g w () ⊗ₖ passageBlock P w' w := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [liftStrandPass, swapLast, sliceBlock, passageBlock, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, mul_comm]

theorem chart_insert_blocks (P : Matrix (Y × W) (W × Y) ℂ)
    (g : Matrix (Fin k × W) (Fin k × Unit) ℂ) (E : Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (H : Matrix ((Fin k × Y) × W) ((Fin k × Y) × Unit) ℂ)
    (h : ((E ⊗ₖ (1 : Matrix W W ℂ)) * liftStrandPass (k := k) P) * (g ⊗ₖ (1 : Matrix Y Y ℂ)) =
      H * ((E ⊗ₖ (1 : Matrix Unit Unit ℂ)) * liftStrandPass (k := k)
        (Matrix.of fun (p : Y × Unit) (r : Unit × Y) => if p.1 = r.2 then (1 : ℂ) else 0))) (w' : W) :
    ∑ w, E * (sliceBlock g w () ⊗ₖ passageBlock P w' w) = sliceBlock H w' () * E := by
  rw [Matrix.mul_assoc] at h
  have hb := congrArg (fun F => sliceBlock (F.submatrix id (swapLast _ _)) w' ()) h
  rw [swapLast_sub_mul, sliceBlock_kron_mul, swapLast_block, Matrix.mul_sum] at hb
  rwa [swapLast_sub_mul H, swapLast_sub_mul, swapLast_nil, Matrix.mul_one, sliceBlock_mul_kron] at hb

end Blocks

end SymPlGH.Paper.Section15Steps
