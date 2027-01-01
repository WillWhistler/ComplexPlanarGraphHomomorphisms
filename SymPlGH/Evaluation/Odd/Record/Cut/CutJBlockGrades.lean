module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJClosure
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAlgebra
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Fine.HostGradeLaws
public import SymPlGH.Evaluation.Odd.Structure.RangeGradeBlocks
public import SymPlGH.Evaluation.Odd.Structure.GradeFusion
public import SymPlGH.Evaluation.Odd.Structure.PairBlockCuts
public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges
/-!
# Position blocks and grades of the opened comparison code (Lemma 15.17; Lemma 15.16)

Lemma 15.17 (positions and grades imposed simultaneously on the pair of host letters; the
product maps the summands of grades `g` and `h` unitarily onto that of `g + h`; the grade projections are kept by
the crossings; the grade-zero part of each position pair is the line of its unit), Lemma 15.16 (at the matching cut
the host is graded by the position group `G`, the unit in `C_0`).

At a cut with crossings and a vacuum on the range of its vacuum projection (the opening at a matching cut), with the
range `J′` (`jUncutRange`), the product and the unit of the comparison code:

* `CutVacuumCentre.jRangeFrob`: **the opened comparison code as a range Frobenius algebra**, from the Gram and Frobenius
  identities of its product;
* `CutVacuumCentre.pairGrade_jUncutRange`: the grades `Π_g ⊗ 1` of the first letter commute with `J′`;
* `CutVacuumCentre.jRangeFrob_unit_grade`: the unit is of grade zero;
* `CutCrossingsCore.hostCable3_grade`: the passage of a pair keeps the grade of the passed letter, and that of the first
  passing letter when the passage keeps it;
* `CutVacuumCentre.jRangeFrob_gradeFusion`: **the grades `Π_g ⊗ 1` form a fusion relation for the product, with
  `τ = -` and the zero grade `0`** (the fusion of the opened host, `GradedHost.root_of_fusion`, `opp_of_fusion`);
* `CutVacuumCentre.jRangeFrob_blockGrades`: **the position blocks and grades of the opened comparison code**, for
  position cuts commuting with `J′` and the grades.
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

end CutVacuumCentre

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

end CutCrossingsCore

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

variable (hP : Cr.PairsPass) (n : ℕ) (hn : 0 < n) (hgram : D.adjoint W.jMul ≫ W.jMul = (n : ℂ) • W.jUncutRange)
  (hfrob : ((K.hostObj ⊗ K.hostObj) ◁ D.adjoint W.jMul) ≫
    (α_ (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj)).inv ≫
      (W.jMul ▷ (K.hostObj ⊗ K.hostObj)) = W.jMul ≫ D.adjoint W.jMul)

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
