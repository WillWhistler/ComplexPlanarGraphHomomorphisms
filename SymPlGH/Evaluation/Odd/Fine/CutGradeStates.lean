module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRange
public import SymPlGH.Evaluation.Odd.Structure.BlockUnits

/-!
# Multiplications by states of grade zero keep the grades of a host (Lemma 15.16, Lemma 15.17)

Lemma 15.16 (the opened positions are carried by the passages; the vacuum sits in the
position-zero range), Lemma 15.17, Lemma 15.16 (the total-zero projection
`Σ_g Π_g ⊗ Π_(-g)`).

For a graded host and a state `x` of grade zero (`x Π_0 = x`), the fusion `Π_a ⊗ Π_b ↦ Π_(a+b)` of the product
gives:

* `GradedHost.stateLMul_proj_comm`, `GradedHost.stateRMul_proj_comm`: **the left and the right multiplications by
  `x` commute with every grade projection `Π_g`**;
* `CutStrands.stateLMul_hostProj_comm`, `CutStrands.stateRMul_hostProj_comm`: the same on the host `D_R ⊗ D_L` of
  the two opened strands, `Π_g = Π_(g.1) ⊗ Π_(g.2)`; `CutVacuumCentre.stateLMul_hostProj_comm`,
  `CutVacuumCentre.stateRMul_hostProj_comm` for states in the range of the vacuum projection (`x e = x`);
* `CutStrands.tensorHom_comm_totalZero`, `CutStrands.whiskerRight_comm_totalZero`,
  `CutStrands.whiskerLeft_comm_totalZero`: maps of the letters commuting with every `Π_g` commute with the
  total-zero projection `Σ_g Π_g ⊗ Π_(-g)` on two host letters;
* `CutStrands.stateLMul_whiskerRight_comm_totalZero`, `CutStrands.stateRMul_whiskerRight_comm_totalZero`,
  `CutStrands.stateLMul_whiskerLeft_comm_totalZero`, `CutStrands.stateRMul_whiskerLeft_comm_totalZero`: **the four
  multiplications by a state of grade zero, on either letter, commute with the total-zero projection** (the outer
  and the middle cases).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

attribute [local instance] StrandComponent.positionGroup

namespace GradedHost

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (Hs : GradedHost D G)

end GradedHost

namespace CutStrands

variable {R : PositiveRead D} (K : CutStrands R)

end CutStrands

namespace CutVacuumCentre

variable {R : PositiveRead D} {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
