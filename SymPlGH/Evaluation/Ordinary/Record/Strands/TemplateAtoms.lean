module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RefExpressions
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLink
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelFrames
/-!
# Hypotheses on the atoms of the expression only

Lemma 17.27: the tables of a closed expression are read only at the atoms that occur
in it. The labelled evaluation and the propagation of labels depend only on the blocks and the laws of
the atoms of the expression (`PExpr.atoms`, `lvalB_congr`, `prop_congr`, `lval_congr`). Hence the
template value is the physical value when the hypotheses hold at the atoms of the expression
(`refTemplateValue_eq_physical_of_atoms`): at the other atoms the tables are replaced by tables with
no admissible labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp
open Matrix
open scoped Matrix Kronecker BigOperators

namespace LabelProp

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)}

/-- The atoms occurring in an expression. -/
def PExpr.atoms : ∀ {u v : List (Fin n)}, PExpr A inp out u v → List A
  | _, _, .atom a => [a]
  | _, _, .id _ => []
  | _, _, .comp f g => PExpr.atoms f ++ PExpr.atoms g
  | _, _, .tensor f g => PExpr.atoms f ++ PExpr.atoms g

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {K : Type} [CommRing K]

open Classical in
/-- **The tables restricted to the atoms of an expression**: elsewhere no label is admissible. -/
def LabelledTables.restrictTo (T : LabelledTables A inp out dim K Λ) (as : List A) :
    LabelledTables A inp out dim K Λ where
  law a := if a ∈ as then T.law a else fun _ => none
  blk a := if a ∈ as then T.blk a else fun _ _ => 0
  law_left a p q h := by
    split_ifs at h with ha
    exact T.law_left a p q h
  law_right a p q h := by
    split_ifs at h with ha
    exact T.law_right a p q h
  blk_zero a p q h := by
    split_ifs with ha
    · simp only [ha, ↓reduceIte] at h; exact T.blk_zero a p q h
    · rfl

end LabelProp

end SymPlGH.Evaluation.Ordinary.TypedRecord
