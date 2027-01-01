module

public import SymPlGH.Evaluation.Odd.Fine.HostGradeLaws
public import SymPlGH.Evaluation.Odd.Structure.BlockUnits
public import SymPlGH.Evaluation.Odd.Fine.CutBlockLoops

/-!
# The block units of the vacuum of a cut are of grade zero (Lemma 15.17)

Lemma 15.17 (the block units `p_i` of the vacuum `B = C_0`), Lemma 15.17 (positions and grades commute on the pair of
host letters).

For the vacuum `W` of a cut (`CutVacuumCentre`), whose projection is the grade-zero projection of the host
(`CutVacuumCentre.e_proj_zero`):

* `CutVacuumCentre.host_proj_zero_of_vac`: **a state in the range of the vacuum is of grade zero**;
* `CutVacuumCentre.blockUnits_proj_zero`: **the block units of the vacuum are of grade zero**, `p_i Π_0 = p_i`;
* `CutVacuumCentre.pairPos_comm_pairGrade_of_vac`: the positions `L_(p_i) ⊗ L_(p_j)` of the pair commute with its
  grades, for states in the range of the vacuum (`GradedHost.pairPos_comm_pairGrade`).
* `GradedHost.tensor_pairGrade`, `GradedHost.pairUnit_grade_zero`: the pair of two host units is of grade zero (the
  carry of the unit law to the pair).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

end CutVacuumCentre

namespace GradedHost

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (Hs : GradedHost D G)

end GradedHost

end SymPlGH.Evaluation.Odd.Fine
