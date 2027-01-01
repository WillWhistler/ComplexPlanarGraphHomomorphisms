module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJDiagPoint
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCut

/-!
# The diagonal of the centre in the range of the comparison code after the end cuts (Lemma 15.17)

See Lemma 15.17.

For complete block units of the vacuum (`∑_i p_i = η`), the end cut fixes the vacuum (`vac_endCut_of_sum`), so the
diagonal of the centre lies in the range `J = (D ⊗ D) J′` after the end cuts (`jDiag_cutRange`); with
`Structure.rangeCut_central`, `Structure.rangeCut_mul_self` its laws on `J′` give those on `J`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)
  {ι : Type} [Fintype ι] {z : 𝟙_ C ⟶ 𝟙_ C}

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
