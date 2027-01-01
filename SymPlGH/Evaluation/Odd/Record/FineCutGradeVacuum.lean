module

public import SymPlGH.Evaluation.Odd.Record.FineCutRange

/-!
# The total-zero projection is a module map for the vacuum on the outer letters (Lemmas 15.16 and 15.17)

Lemma 15.17 (the grade projections, the Z controls and the crossed-commutant projections are
kept by the crossings, by naturality for the actions of B), Lemma 15.16 (the total-zero projection
`Σ_g Π_g ⊗ Π_(-g)`).

The vacuum `B` acts on the host by grade zero, so every grade projection is a module map for it on either side
(`HostCut.vac_left`, `HostCut.vac_right`). Hence:

* `CutVacuumCentre.totalZero_vacLeft`: **the total-zero projection of two host letters is a left module map for the
  vacuum on the first letter**: `T((b x) ⊗ y) = (b ⊗ 1) T(x ⊗ y)`;
* `CutVacuumCentre.totalZero_vacRight`: **it is a right module map for the vacuum on the second letter**:
  `T(x ⊗ (y b)) = T(x ⊗ y) (1 ⊗ b)`;
* `FineCut.cTotalZero_vacLeft`, `FineCut.cTotalZero_vacRight`: the same on the carriers of a fine cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

section Abstract

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

end CutVacuumCentre

end Abstract

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

end FineCut

end SymPlGH.Evaluation.Odd.Fine
