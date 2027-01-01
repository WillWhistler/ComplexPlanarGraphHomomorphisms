module

public import SymPlGH.Paper.Section15PiecesChartArcBend
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd

/-!
# The bent action is a morphism of carriers

Tensor the cup with the identity, change the grouping of the three
output factors, and then apply the action beside the last carrier.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker
set_option autoImplicit false

variable {σ W Y T : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
    (V : F.Carrier W) (A : F.Carrier Y) (U : F.Carrier T)
    {B : Matrix Y (W × Y) ℂ} {c : Matrix (Y × T) Unit ℂ}

/-- Bending the action with a cup from any carrier with the unit passage. -/
theorem chart_arc_bend_hom (N : F.Carrier Unit)
    (hn : ∀ s a b, passageBlock (N.pass s) a b = if a = b then 1 else 0)
    (hB : (V.tensor A).Hom A B) (hc : N.Hom (A.tensor U) c) :
    V.Hom (A.tensor U) (chartArcBend B c) :=
  frobHom_comp
    (frobHom_submatrix (sameBlocks_tensor_unit hn V).symm (sameBlocks_assoc V A U)
      (frobHom_tensor (frobHom_one V) hc))
    (frobHom_tensor hB (frobHom_one U))

/-- Specialization to the unit carrier of the code family. -/
theorem chart_arc_bend_hom_unit (hB : (V.tensor A).Hom A B)
    (hc : (FrobCodeFamily.Carrier.unitC F).Hom (A.tensor U) c) :
    V.Hom (A.tensor U) (chartArcBend B c) :=
  chart_arc_bend_hom V A U (FrobCodeFamily.Carrier.unitC F)
    (fun s a b => by rw [FrobCodeFamily.Carrier.unitC_pass, coordinateCodeExchange_block]) hB hc

end SymPlGH.Paper.Section15Steps
