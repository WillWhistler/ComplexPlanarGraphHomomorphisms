module

public import SymPlGH.Problem.Marked.MarkedOwnerPayment

/-!
# Coefficients of an ordered owner recipe

The marked leaf tables and their ordered contractions are evaluated in
the original field. The only formal adjoints in the recipe syntax
reverse structural basis permutations, so their field read is a
transpose.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut

open SymPlGH CategoryTheory
open SymPlGH.MixedMatrixWord (Index)
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ}

local notation "I[" X "]" => Index (Fin l ⊕ Fin r) Unit X
local notation "T[" X "," Y "]" => Matrix I[Y] I[X] P.field.K

private def permutation {A B : Type} [DecidableEq B] (e : A ≃ B) :
    Matrix B A P.field.K :=
  Matrix.of fun y x => if y = e x then 1 else 0

private def fieldRead : {X Y : MixedMatrixWord} → MixedMatrixDiagram (Placement R) X Y → T[X,Y]
  | _,_,.generator g => g.marked.table.submatrix (g.output.numbering _) (g.input.numbering _)
  | _,_,.identity _ => 1
  | _,_,.associate X Y Z => permutation (Equiv.prodAssoc I[X] I[Y] I[Z])
  | _,_,.leftUnit X => permutation (Equiv.uniqueProd I[X] Unit)
  | _,_,.rightUnit X => permutation (Equiv.prodUnique I[X] Unit)
  | _,_,.compose f g => fieldRead g * fieldRead f
  | _,_,.parallel f g => fieldRead f ⊗ₖ fieldRead g
  | _,_,.adjoint f => (fieldRead f)ᵀ

namespace PaidMap

variable {A B : MarkedOwnerCut.Category R embed}
  {a : MeasuredCut A} {b : MeasuredCut B} {f : A ⟶ B}

end PaidMap
end SymPlGH.TwoSorted.MarkedOwnerCut
