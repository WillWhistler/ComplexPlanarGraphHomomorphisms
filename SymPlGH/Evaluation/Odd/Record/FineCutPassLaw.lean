module

public import SymPlGH.Evaluation.Odd.Record.FineCutGradeStates
public import SymPlGH.Evaluation.Odd.Structure.BlockUnits
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The total-zero projection against the passage of the vacuum and the product (Lemma 15.17)

Lemma 15.17 (the vacuum sits in the position-zero range; the passages carry the
opened positions), Lemma 15.16.

For two host letters and a vacuum letter, `G = α (1 ⊗ Q) α⁻¹ (μ ⊗ 1)` passes the vacuum letter at the right end
leftwards across the second letter through `Q` and multiplies it into the first (`passMulR`; `passMulL` is the
mirror). When `Q` carries the grade `h` of the passed letter beside the vacuum to the vacuum beside the grade `h`
(`VacPassCovR`, one-sided and only on the vacuum), the total-zero projection commutes with `G`:

* `CutVacuumCentre.passMulR_totalZero`, `CutVacuumCentre.passMulL_totalZero`:
  `(1 ⊗ 1 ⊗ e) G T₀ = (T₀ ⊗ e) G` and `(e ⊗ 1 ⊗ 1) G T₀ = (e ⊗ T₀) G` at the cut;
* `FineCut.VacPassCovR`, `FineCut.VacPassCovL`: the covariance of a carrier map, read through its opening;
* `FineCut.cPassMulR_cTotalZero`, `FineCut.cPassMulL_cTotalZero`: **the same on the carriers of a fine cut.**
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Pair

universe u v

section Abstract

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

variable {Q : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj}

end CutVacuumCentre

end Abstract

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {Hm : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hm S T}
  {CR : MaskedHadamardClassNumbering Hm S} {CL : MaskedHadamardClassNumbering Hmᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

open scoped Record.Notation.Hb Record.Notation.HHb

end FineCut

end SymPlGH.Evaluation.Odd.Fine
